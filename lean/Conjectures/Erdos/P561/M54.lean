import Mathlib.Order.Lattice.Nat
import Conjectures.Erdos.P561.M22
import Conjectures.Erdos.P561.M24
import Conjectures.Erdos.P561.M25
import Conjectures.Erdos.P561.M26
import Conjectures.Erdos.P561.M52
import Conjectures.Erdos.P561.M53
/- Adapted from github.com/rleshner/erdos-561 (1abd4cd12c3782d22916dbf41f4dfaf26c8f4cbc), MIT License, Copyright (c) 2026 Robert Leshner. -/
section Mod346
open SimpleGraph Finset
open scoped Classical
namespace Erdos561
def PureBranchIResidualShift : Prop :=
  ∀ {N D : ℕ}, 5 ≤ D → ∀ {G : SimpleGraph (Fin N)},
    (∀ v : Fin N, G.degree v ≤ D) →
    ∀ {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
      {d : ℕ} {S : Finset ℕ}, (∀ x ∈ S, x ≤ d) →
    ArrowsFam G (shiftFam n m d S 0) →
    ellFam (shiftFam n m d S 0) 2 = D + 1 →
    matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1 →
    IH_shift_k0 (targetLFam (shiftFam n m d S 0)) →
    ∀ (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S 0),
    3 ≤ a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) →
    3 ≤ b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) →
    a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) +
      b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = D + 2 →
    layerW (shiftFam n m d S 0) (D + 1) ≤
      tauAB G (a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) - 1)
              (b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) - 1) →
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard
theorem pureBranchI_residual_shift_of_caseII
    (dispatch : ∀ c : CaseIICtx, CaseIITopData c → c.Goal) : PureBranchIResidualShift := by
  intro N D hD G hdeg n m hn hm d S hS hG hell hnu hIH a_top b_top hmem ha3 hb3 hsum hWtop
  rcases gap2_caseI_k0_or_untrapped hD hdeg hn hm hS hG hell a_top b_top hmem ha3 hb3 hsum hWtop with
    done | ⟨e, h1_untrapped⟩
  · exact done
  let Ks := e.Ks
  let X := e.X
  let F := shiftFam n m d S 0
  let Δ := (Ks.map (fun K => K.card / 2)).sum + X.card
  let F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0
  have hW_bd := hWtop.trans e.htau
  set T := trappedLayers D Δ F F'
  have hF_v := isValidFam_shiftFam hn hm d S 0
  have hWtop_ec : layerW F (D + 1) ≤ prefixCredit G D Ks :=
    hW_bd.trans ((Nat.le_add_right ..).trans e.hbudget)
  by_cases hbudget : ExtractionTrapBudget G D n m d S Ks X
  · have hWpos : 1 ≤ layerW F (D+1) := by
      have hpos : 1 ≤ a_top.length := isValidSeq_length_pos (hF_v _ hmem).1
      have hpos' : 1 ≤ b_top.length := isValidSeq_length_pos (hF_v _ hmem).2
      have hlen : a_top.length + b_top.length - 1 ≤ lenFam F :=
        Finset.le_sup (f := fun r : List ℕ × List ℕ => r.1.length + r.2.length - 1) hmem
      exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨le_rfl,by omega⟩,hell.ge⟩⟩
    exact extraction_close_of_trap_budget (by omega) hn hm hS hG hell hIH e.hnd e.hdisj
      e.oddComponents e.hcover e.hedges hWpos hWtop_ec hbudget
  by_cases hT_ne : T.Nonempty
  · have hw_pos : 1 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum := by
      have hm := List.le_sum_of_mem (List.mem_map_of_mem
        (f := fun K : Finset (Fin N) => (K.card - 1) / 2) (List.head_mem e.hne))
      have hc := (e.oddComponents _ (List.head_mem e.hne)).hge
      exact (show 1 ≤ ((e.Ks.head e.hne).card - 1) / 2 by omega).trans hm
    have hF'_lt : targetLFam F' < targetLFam F := by
      dsimp only [F', Δ]
      rw [e.hweight]
      exact targetLFam_shiftFam_extract_lt (by omega : 3 ≤ D) hn hm hS hell e.hnd e.oddComponents
        (hw_pos.trans (Nat.le_add_right ..))
    have he_tot : D * Δ + (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum +
        (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤ G.edgeSet.ncard := by
      have hmul : D * Δ = D * (Ks.map (fun K => (K.card - 1) / 2)).sum + D * X.card := by
        dsimp only [Δ]; rw [e.hweight, Nat.mul_add]
      rw [hmul, e.hedges]
      linarith only [e.hcover]
    let ctx : CaseIICtx :=
      { N := N, D := D, L_bound := targetLFam F, α := e.α, β := e.β, need := layerW F (D + 1)
        hD5 := hD, hα3 := e.hα, hβ2 := e.hβ, hsum := e.hsum
        G := G, hdegG := hdeg
        n := n, m := m, hn := hn, hm := hm
        d := d, k := 0, S := S, hS := hS, hG := hG, hIH := hIH
        Ks := Ks, hnd := e.hnd, hdisj := e.hdisj, hne := e.hne
        hcomp := fun K hK => (e.hcomp K hK).toSmallBdryComp, X := X
        hdegH := e.hdeg, he_tot := he_tot
        hF'_lt := hF'_lt
        hFsub_lt := fun F_sub hFs hle hArr =>
          targetLFam_lt_of_deg_lt_ell (by omega : 2 ≤ D) e.hdeg hF_v hFs hArr hell hle
        hneed_bdry := hW_bd
        hWD1 := hW_bd
        h1_untrapped := h1_untrapped
        hT_ne := hT_ne }
    have htop : CaseIITopData ctx :=
      { hk0 := rfl
        hell := hell
        hnu := hnu
        hL_eq := rfl
        hneed_eq := rfl
        hb_pos_Ks2 := e.hmultiple
        hbdry_bonus := fun K hK => by
          change bdryDef G D K ≤ (e.Ks.map (fun C => (D - bdryDef G D C) / 2)).sum -
            layerW F (D + 1)
          have h₁ := e.hbdry3 K hK
          have h₂ := (Nat.add_le_add_right hWtop ((D - 1) / 3)).trans e.htau_reserve
          change layerW F (D + 1) + (D - 1) / 3 ≤ _ at h₂
          omega
        hbdry3 := e.hbdry3
        hbdry7 := e.hbdry7
        hfive_pair := fun degree three need => by
          have le := hWtop.trans_lt (e.htau_five_strict degree)
          change layerW F (D+1)<e.Ks.length at le
          change e.Ks.length=3 at three
          change layerW F (D+1)=3 at need
          omega
        hneed_count := fun B cap => (e.htau_count B cap).imp hWtop.trans
          (fun x => ⟨hWtop.trans x.1,x.2⟩)
        hneed_omit := fun K hK two => hWtop.trans (e.htau_omit K hK two)
        hsum_bd := e.hbudget
        hex_top := ⟨a_top, b_top, hmem, by omega, by omega, hsum, hWtop⟩ }
    rw [targetLFam_eq_sum_layerW_D hF_v hell, Finset.sum_Icc_succ_top (by omega)]
    exact dispatch ctx htop
  · rw [Finset.not_nonempty_iff_eq_empty] at hT_ne
    refine gap3_case0_close (by omega : 3 ≤ D) hn hm hS hG hell hIH Ks e.hnd e.hdisj e.hne
      e.oddComponents X e.hcover hWtop_ec (fun h hh => ?_)
    rw [← e.hweight]
    by_cases h1 : h = 1
    · subst h1; exact h1_untrapped
    · have hh2D : h ∈ Finset.Icc 2 D :=
        Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩
      by_contra hgt; push Not at hgt
      have hmemT : h ∈ T := mem_trappedLayers_iff.mpr ⟨hh2D, hgt⟩
      rw [hT_ne] at hmemT
      exact Finset.notMem_empty h hmemT
end Erdos561
end Mod346
section Mod347
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
theorem pureBranchI_residual_shift : PureBranchIResidualShift :=
  pureBranchI_residual_shift_of_caseII gap2_caseII_close
end Erdos561
end Mod347
section Mod348
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private lemma targetLFam_eq_sum_Icc_add_top {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d D : ℕ} (hD : 1 ≤ D) {S : Finset ℕ}
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1) :
    targetLFam (shiftFam n m d S 0) =
      (∑ h ∈ Finset.Icc 1 D, layerW (shiftFam n m d S 0) h) +
        layerW (shiftFam n m d S 0) (D + 1) := by
  have h1 := targetLFam_eq_sum_layerW (isValidFam_shiftFam hn hm d S 0)
  rw [hell] at h1
  have hIcc : Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp), add_comm] at h1
  exact h1
lemma OddDegDComp.toSmallBdryComp_one {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {K : Finset (Fin N)} (hK : OddDegDComp G D K) : SmallBdryComp G D 1 K :=
  { hconn := hK.hconn
    hodd := hK.hodd
    hge := hK.hge
    hge_odd := hK.hge_odd
    hdeg_G := hK.hdeg_G
    hb_le := hK.hb_le
    hb_par := hK.hb_par
    hab_lt := by have := hK.hb_le; omega }
lemma leaf3_close_by_dpZ {N D M : ℕ} (hD : 3 ≤ D) (hM1 : 1 ≤ M) (hMD : M ≤ D)
    {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)}
    (hΔ_pos : 1 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (αf βf : ℕ → ℕ)
    (hspec : ∀ h ∈ Finset.Icc (M + 1) D,
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h))))
    (hgoal : (∑ h ∈ Finset.Icc 1 D, layerW (shiftFam n m d S 0) h) +
        layerW (shiftFam n m d S 0) (D + 1) ≤
      D * ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum +
      (∑ h ∈ Finset.Icc 1 M, layerW
        (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S (achievableSet Ks X)) 0) h) +
      ∑ h ∈ Finset.Icc (M + 1) D,
        tauAB (deleteVertsEdges (delIntEdgesList G Ks) X) (αf h) (βf h)) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
  set S' := finsetAdd S (achievableSet Ks X)
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  rw [targetLFam_eq_sum_Icc_add_top hn hm (by omega) hell]
  have hw_eq : (Ks.map (fun K => K.card / 2)).sum = (Ks.map (fun K => (K.card - 1) / 2)).sum := by
    congr 1; exact List.map_congr_left fun K hKm => by
      have := oddDegDComp_card_eq (hcomp K hKm); omega
  have hS' : ∀ z ∈ S', z ≤ d + Δ := fun z hz => by
    rcases mem_finsetAdd_iff.mp hz with ⟨x, hx, w, hw, rfl⟩
    have := hS x hx; have := achievableSet_le_delta hnd hw
    dsimp only [Δ]; omega
  have hH_arr : ArrowsFam H (shiftFam n m (d + Δ) S' 0) := by
    have h := arrowsFam_shiftFam_of_oddDegD_extract hn hm hS hG Ks hnd hdisj X
    dsimp only at h; rw [hw_eq] at h; exact h
  have hF'_lt : targetLFam (shiftFam n m (d + Δ) S' 0) < targetLFam (shiftFam n m d S 0) :=
    targetLFam_shiftFam_extract_lt hD hn hm hS hell hnd hcomp hΔ_pos
  have he_tot : D * Δ + (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + H.edgeSet.ncard ≤
      G.edgeSet.ncard := by
    have hmul : D * Δ = D * (Ks.map (fun K => (K.card - 1) / 2)).sum + D * X.card := Nat.mul_add ..
    change D * Δ + (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum +
      (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤ G.edgeSet.ncard
    linarith only [he_del, he_X, hmul]
  exact close_by_dpZ hM1 hMD hn hm hS' hH_arr hIH hF'_lt he_tot αf βf hspec hgoal
end Erdos561
end Mod348
section Mod349
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
def IsZOCoveredL3 {N : ℕ} (H : SimpleGraph (Fin N)) (Δ : ℕ)
    (F : Finset (List ℕ × List ℕ)) (h : ℕ) : Prop :=
  ∃ α β : ℕ, α + β = h - 1 ∧ (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) ∧
    layerW F h ≤ Δ + tauAB H α β
lemma leaf3_minK_dpZ_close {N D h_min : ℕ} (hD : 4 ≤ D) (hh2 : 2 ≤ h_min) (hhD : h_min ≤ D)
    {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {Ks_min : List (Finset (Fin N))} {X_min : Finset (Fin N)}
    (hnd_min : Ks_min.Nodup) (hdisj_min : Ks_min.Pairwise Disjoint)
    (hcomp_min : ∀ K ∈ Ks_min, OddDegDComp G D K)
    (hΔ_pos : 1 ≤ (Ks_min.map (fun K => (K.card - 1) / 2)).sum + X_min.card)
    (hW_le_min : layerW (shiftFam n m d S 0) (D + 1) ≤
      (Ks_min.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (he_del_min : G.edgeSet.ncard = D * (Ks_min.map (fun K => (K.card - 1) / 2)).sum +
      (Ks_min.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks_min).edgeSet.ncard)
    (he_X_min : D * X_min.card + (deleteVertsEdges (delIntEdgesList G Ks_min) X_min).edgeSet.ncard ≤
      (delIntEdgesList G Ks_min).edgeSet.ncard)
    (hlo : ∀ h ∈ Finset.Icc 1 (h_min - 1),
      layerW (shiftFam n m d S 0) h ≤
        ((Ks_min.map (fun K => (K.card - 1) / 2)).sum + X_min.card) +
        layerW (shiftFam n m (d + ((Ks_min.map (fun K => (K.card - 1) / 2)).sum + X_min.card))
          (finsetAdd S (achievableSet Ks_min X_min)) 0) h)
    (hzo : ∀ h ∈ Finset.Icc h_min D,
      IsZOCoveredL3 (deleteVertsEdges (delIntEdgesList G Ks_min) X_min)
        ((Ks_min.map (fun K => (K.card - 1) / 2)).sum + X_min.card) (shiftFam n m d S 0) h) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set Δ := (Ks_min.map (fun K => (K.card - 1) / 2)).sum + X_min.card
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks_min X_min)) 0
  set H := deleteVertsEdges (delIntEdgesList G Ks_min) X_min
  set M := h_min - 1
  have hM1 : 1 ≤ M := by omega
  have hMD : M ≤ D := by omega
  have hMp1 : M + 1 = h_min := by omega
  let αf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc (M + 1) D then (hzo h (hMp1 ▸ hh)).choose else 0
  let βf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc (M + 1) D then (hzo h (hMp1 ▸ hh)).choose_spec.choose else 0
  have hspec : ∀ h ∈ Finset.Icc (M + 1) D,
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h))) := by
    intro h hh
    simp only [αf, βf, dif_pos hh]
    have hs := (hzo h (hMp1 ▸ hh)).choose_spec.choose_spec
    exact ⟨hs.1, hs.2.1⟩
  have hhi : ∀ h ∈ Finset.Icc (M + 1) D, layerW F h ≤ Δ + tauAB H (αf h) (βf h) := by
    intro h hh
    simp only [αf, βf, dif_pos hh]
    exact (hzo h (hMp1 ▸ hh)).choose_spec.choose_spec.2.2
  have hsplit : Finset.Icc 1 D = Finset.Icc 1 M ∪ Finset.Icc (M + 1) D := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj_I : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) D) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega
  have hsum_lo : ∑ h ∈ Finset.Icc 1 M, layerW F h ≤ M * Δ + ∑ h ∈ Finset.Icc 1 M, layerW F' h := by
    calc ∑ h ∈ Finset.Icc 1 M, layerW F h
        ≤ ∑ h ∈ Finset.Icc 1 M, (Δ + layerW F' h) := Finset.sum_le_sum hlo
      _ = (∑ _h ∈ Finset.Icc 1 M, Δ) + ∑ h ∈ Finset.Icc 1 M, layerW F' h := Finset.sum_add_distrib
      _ = M * Δ + ∑ h ∈ Finset.Icc 1 M, layerW F' h := by rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; simp
  have hsum_hi : ∑ h ∈ Finset.Icc (M + 1) D, layerW F h ≤
      (D - M) * Δ + ∑ h ∈ Finset.Icc (M + 1) D, tauAB H (αf h) (βf h) := by
    calc ∑ h ∈ Finset.Icc (M + 1) D, layerW F h
        ≤ ∑ h ∈ Finset.Icc (M + 1) D, (Δ + tauAB H (αf h) (βf h)) := Finset.sum_le_sum hhi
      _ = (∑ _h ∈ Finset.Icc (M + 1) D, Δ) + ∑ h ∈ Finset.Icc (M + 1) D, tauAB H (αf h) (βf h) := Finset.sum_add_distrib
      _ = (D - M) * Δ + ∑ h ∈ Finset.Icc (M + 1) D, tauAB H (αf h) (βf h) := by
          rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; congr 2; omega
  have hDΔ : M * Δ + (D - M) * Δ = D * Δ := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hMD]
  have hgoal : (∑ h ∈ Finset.Icc 1 D, layerW F h) + layerW F (D + 1) ≤
      D * Δ + (Ks_min.map (fun K => (D - bdryDef G D K) / 2)).sum +
      (∑ h ∈ Finset.Icc 1 M, layerW F' h) +
      ∑ h ∈ Finset.Icc (M + 1) D, tauAB H (αf h) (βf h) := by
    rw [hsplit, Finset.sum_union hdisj_I]
    linarith only [hsum_lo, hsum_hi, hDΔ, hW_le_min]
  exact leaf3_close_by_dpZ (by omega) hM1 hMD hn hm hS hG hell hIH hnd_min hdisj_min hcomp_min
    hΔ_pos he_del_min he_X_min αf βf hspec hgoal
lemma leaf3_minK_trapped_witness {N D h : ℕ} (_hD : 4 ≤ D) (hh2 : 2 ≤ h) (_hhD : h ≤ D)
    {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    {Ks_min : List (Finset (Fin N))} {X_min : Finset (Fin N)}
    (hnd_min : Ks_min.Nodup) (hcomp_min : ∀ K ∈ Ks_min, OddDegDComp G D K)
    (htrap : ((Ks_min.map (fun K => (K.card - 1) / 2)).sum + X_min.card) +
      layerW (shiftFam n m (d + ((Ks_min.map (fun K => (K.card - 1) / 2)).sum + X_min.card))
        (finsetAdd S (achievableSet Ks_min X_min)) 0) h <
      layerW (shiftFam n m d S 0) h) :
    ∃ (x u v : ℕ) (K_star : Finset (Fin N)) (Ks₁ : Finset (Finset (Fin N))),
      x ∈ S ∧ 1 ≤ u ∧ 1 ≤ v ∧ u + v = h + 1 ∧
      K_star ∈ Ks_min ∧ Ks₁ ⊆ Ks_min.toFinset.erase K_star ∧
      let W₁ := ∑ K ∈ Ks₁, K.card / 2
      let W₂ := ∑ K ∈ (Ks_min.toFinset.erase K_star) \ Ks₁, K.card / 2
      let w_star := K_star.card / 2
      let a := n.drop x
      let b := m.drop (d - x)
      let x_u := countGe (a.drop W₁) u
      let y_v := countGe (b.drop (W₂ + X_min.card)) v
      (a, b) ∈ shiftFam n m d S 0 ∧
      layerW (shiftFam n m d S 0) h = (W₁ + W₂ + X_min.card) + x_u + y_v - 1 ∧
      X_min.card + 2 ≤ x_u ∧ x_u ≤ w_star ∧ 2 ≤ y_v ∧ y_v + X_min.card ≤ w_star ∧
      w_star + 2 ≤ x_u + y_v := by
  set F := shiftFam n m d S 0
  set w_tot := (Ks_min.map (fun K => (K.card - 1) / 2)).sum
  set Δ := w_tot + X_min.card
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks_min X_min)) 0
  have hw_eq : (Ks_min.map (fun K => K.card / 2)).sum = w_tot := by
    congr 1; exact List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hcomp_min K hK); omega
  have hWh_pos : 1 ≤ layerW F h := by omega
  obtain ⟨x, hxS, u, v, hu1, hv1, huv, hAn, hBm, hEq⟩ :=
    layerW_shiftFam_achieved_UV hn hm hS (by omega : 1 ≤ h) hWh_pos
  set a := n.drop x
  set b := m.drop (d - x)
  have hxd : x ≤ d := hS x hxS
  have hca_eq : countGe a u = countGe n u - x := ns_countGe_drop_antitone hn.2.2 x u
  have hcb_eq : countGe b v = countGe m v - (d - x) := ns_countGe_drop_antitone hm.2.2 (d - x) v
  have hca_pos : 1 ≤ countGe a u := by omega
  have hcb_pos : 1 ≤ countGe b v := by omega
  have hEq' : layerW F h = countGe a u + countGe b v - 1 := by
    dsimp only [F] at hEq ⊢; omega
  have hmem_ab : (a, b) ∈ F := by
    rw [mem_shiftFam_iff]
    refine ⟨?_, x, hxS, 0, le_rfl, ?_, ?_⟩
    · constructor
      · exact List.ne_nil_of_length_pos (by
          have : countGe a u ≤ a.length := List.length_filter_le ..
          dsimp only; omega)
      · exact List.ne_nil_of_length_pos (by
          have : countGe b v ≤ b.length := List.length_filter_le ..
          dsimp only; omega)
    · exact (dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))).symm
    · rw [Nat.sub_zero]; exact (dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))).symm
  have hno_hit : ∀ y ∈ achievableSet Ks_min X_min, y < countGe a u → Δ - y < countGe b v → False := by
    intro y hyA hya hyb
    have hdrop := layerW_drop_of_achievable_k0 hn hm hS hmem_ab hnd_min
      (fun K hK => (hcomp_min K hK).hodd) hyA (h := h) (u := u) (v := v) (by omega) (by omega) hya hyb
    change countGe a u + countGe b v - 1 ≤ Δ + layerW F' h at hdrop
    omega
  have hDelta_ach : Δ ∈ achievableSet Ks_min X_min := mem_achievableSet_iff.mpr
    ⟨Ks_min.toFinset, Finset.Subset.rfl, X_min.card, le_rfl, by rw [List.sum_toFinset _ hnd_min, hw_eq]⟩
  have hca_le_Δ : countGe a u ≤ Δ := by
    by_contra hlt; push Not at hlt; exact hno_hit Δ hDelta_ach hlt (by omega)
  have hnot_ach : countGe a u - 1 ∉ achievableSet Ks_min X_min := fun hach =>
    hno_hit (countGe a u - 1) hach (by omega) (by omega)
  obtain ⟨K_star, hK_mem, Ks₁, hKs₁_sub, hW1_lt, hW1K_ge⟩ :=
    exists_gap_partition_of_not_achievable Ks_min hnd_min X_min (t_val := countGe a u - 1)
      (by omega) hnot_ach
  set W₁ := ∑ K ∈ Ks₁, K.card / 2
  set W₂ := ∑ K ∈ (Ks_min.toFinset.erase K_star) \ Ks₁, K.card / 2
  set w_star := K_star.card / 2
  have hDelta_split : Δ = W₁ + W₂ + X_min.card + w_star := by
    have hsum_all : ∑ K ∈ Ks_min.toFinset, K.card / 2 = w_tot := by rw [List.sum_toFinset _ hnd_min, hw_eq]
    have herase : w_star + ∑ K ∈ Ks_min.toFinset.erase K_star, K.card / 2 = w_tot := by
      rw [← hsum_all]; exact Finset.add_sum_erase Ks_min.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hK_mem)
    have hpart : W₂ + W₁ = ∑ K ∈ Ks_min.toFinset.erase K_star, K.card / 2 := Finset.sum_sdiff hKs₁_sub
    omega
  have hW1r_ach : W₁ + X_min.card ∈ achievableSet Ks_min X_min := mem_achievableSet_iff.mpr
    ⟨Ks₁, Subset.trans hKs₁_sub (Finset.erase_subset _ _), X_min.card, le_rfl, by simp [W₁]⟩
  have hcb_le_rem : countGe b v ≤ Δ - (W₁ + X_min.card) := by
    by_contra hlt; push Not at hlt; exact hno_hit (W₁ + X_min.card) hW1r_ach (by omega) hlt
  have hxu_eq : countGe (a.drop W₁) u = countGe a u - W₁ :=
    ns_countGe_drop_antitone (isValidFam_shiftFam hn hm d S 0 _ hmem_ab).1.2.2 W₁ u
  have hyv_eq : countGe (b.drop (W₂ + X_min.card)) v = countGe b v - (W₂ + X_min.card) :=
    ns_countGe_drop_antitone (isValidFam_shiftFam hn hm d S 0 _ hmem_ab).2.2.2 (W₂ + X_min.card) v
  refine ⟨x, u, v, K_star, Ks₁, hxS, hu1, hv1, by omega, hK_mem, hKs₁_sub, hmem_ab, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only [a, b, W₁, W₂, w_star, Δ, F] at hEq' hxu_eq hyv_eq hDelta_split hcb_le_rem hW1_lt hW1K_ge htrap ⊢; omega
lemma leaf3_minK_zo_of_nonfit_or_evenTrig {N D h : ℕ} (hD : 4 ≤ D) (hh2 : 2 ≤ h)
    {G : SimpleGraph (Fin N)}
    {F : Finset (List ℕ × List ℕ)} (hF_val : IsValidFam F) (hG : ArrowsFam G F)
    {Ks_min : List (Finset (Fin N))} {X_min : Finset (Fin N)}
    (hnd_min : Ks_min.Nodup) (hcomp_min : ∀ K ∈ Ks_min, OddDegDComp G D K)
    {a b : List ℕ} (hmem : (a, b) ∈ F) {u v : ℕ} (hu1 : 1 ≤ u) (hv1 : 1 ≤ v) (huv : u + v = h + 1)
    {K_star : Finset (Fin N)} (hK_mem : K_star ∈ Ks_min)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁_sub : Ks₁ ⊆ Ks_min.toFinset.erase K_star)
    (hWh_eq : layerW F h =
      ((∑ K ∈ Ks₁, K.card / 2) + (∑ K ∈ (Ks_min.toFinset.erase K_star) \ Ks₁, K.card / 2) + X_min.card) +
      countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) u +
      countGe (b.drop ((∑ K ∈ (Ks_min.toFinset.erase K_star) \ Ks₁, K.card / 2) + X_min.card)) v - 1)
    (hxu_pos : 1 ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) u)
    (hxu_le : countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) u ≤ K_star.card / 2)
    (hyv_pos : 1 ≤ countGe (b.drop ((∑ K ∈ (Ks_min.toFinset.erase K_star) \ Ks₁, K.card / 2) + X_min.card)) v)
    (hyv_le : countGe (b.drop ((∑ K ∈ (Ks_min.toFinset.erase K_star) \ Ks₁, K.card / 2) + X_min.card)) v ≤ K_star.card / 2)
    (hcase :
      (u = 1 ∧ K_star.card < excessSum (a.drop (∑ K ∈ Ks₁, K.card / 2)) +
        2 * (a.drop (∑ K ∈ Ks₁, K.card / 2)).length) ∨
      (v = 1 ∧ K_star.card < excessSum (b.drop ((∑ K ∈ (Ks_min.toFinset.erase K_star) \ Ks₁, K.card / 2) + X_min.card)) +
        2 * (b.drop ((∑ K ∈ (Ks_min.toFinset.erase K_star) \ Ks₁, K.card / 2) + X_min.card)).length) ∨
      (2 ≤ u ∧ 2 ≤ v ∧ Even (u - 1) ∧ Even (v - 1) ∧
        (gap2Q (K_star.card / 2) (bdryDef G D K_star) u < countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) u ∨
         gap2Q (K_star.card / 2) (bdryDef G D K_star) v <
           countGe (b.drop ((∑ K ∈ (Ks_min.toFinset.erase K_star) \ Ks₁, K.card / 2) + X_min.card)) v))) :
    IsZOCoveredL3 (deleteVertsEdges (delIntEdgesList G Ks_min) X_min)
      ((Ks_min.map (fun K => (K.card - 1) / 2)).sum + X_min.card) F h := by
  set W₁ := ∑ K ∈ Ks₁, K.card / 2
  set W₂ := ∑ K ∈ (Ks_min.toFinset.erase K_star) \ Ks₁, K.card / 2
  set w_star := K_star.card / 2
  set Δ := (Ks_min.map (fun K => (K.card - 1) / 2)).sum + X_min.card
  set H := deleteVertsEdges (delIntEdgesList G Ks_min) X_min
  have ha_v : IsValidSeq a := (hF_val _ hmem).1
  have hb_v : IsValidSeq b := (hF_val _ hmem).2
  have hArr := hG (a, b) hmem
  have hK_card : K_star.card = 2 * w_star + 1 := by
    have := oddDegDComp_card_eq (hcomp_min K_star hK_mem); omega
  have hΔ_eq : Δ = W₁ + W₂ + X_min.card + w_star := by
    have hw_eq : (Ks_min.map (fun K => K.card / 2)).sum = (Ks_min.map (fun K => (K.card - 1) / 2)).sum := by
      congr 1; exact List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hcomp_min K hK); omega
    have hsum_all : ∑ K ∈ Ks_min.toFinset, K.card / 2 = (Ks_min.map (fun K => (K.card - 1) / 2)).sum := by
      rw [List.sum_toFinset _ hnd_min, hw_eq]
    have herase : w_star + ∑ K ∈ Ks_min.toFinset.erase K_star, K.card / 2 =
        (Ks_min.map (fun K => (K.card - 1) / 2)).sum := by
      rw [← hsum_all]; exact Finset.add_sum_erase Ks_min.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hK_mem)
    have hpart : W₂ + W₁ = ∑ K ∈ Ks_min.toFinset.erase K_star, K.card / 2 := Finset.sum_sdiff hKs₁_sub
    dsimp only [Δ]; omega
  rcases hcase with ⟨hu_eq, hnot⟩ | ⟨hv_eq, hnot⟩ | ⟨hu2, hv2, heu, hev, htrig⟩
  · subst hu_eq
    have hv_eq : v = h := by omega
    rw [hv_eq] at hWh_eq hyv_pos hyv_le
    have ha'_v : IsValidSeq (a.drop W₁) := isValidSeq_drop ha_v W₁ (by
      have := List.length_filter_le (fun z => decide (1 ≤ z)) (a.drop W₁)
      change countGe (a.drop W₁) 1 ≤ (a.drop W₁).length at this
      rw [List.length_drop] at this; omega)
    have hcg1 : countGe (a.drop W₁) 1 = (a.drop W₁).length := ns_countGe_one_eq_length ha'_v
    have hu43 := u43_m_obstruction_symm ha_v hb_v hArr hK_mem hKs₁_sub (X := X_min) hh2 hyv_pos hnot
    have hcap := starPackCap_le_half ha'_v w_star
    rw [← hK_card] at hcap
    refine ⟨0, h - 1, by omega, Or.inl rfl, ?_⟩
    dsimp only [W₁, W₂, w_star, H, Δ] at hu43 hWh_eq hΔ_eq hcg1 hcap ⊢; omega
  · subst hv_eq
    have hu_eq : u = h := by omega
    rw [hu_eq] at hWh_eq hxu_pos hxu_le
    have hb'_v : IsValidSeq (b.drop (W₂ + X_min.card)) := isValidSeq_drop hb_v (W₂ + X_min.card) (by
      have := List.length_filter_le (fun z => decide (1 ≤ z)) (b.drop (W₂ + X_min.card))
      change countGe (b.drop (W₂ + X_min.card)) 1 ≤ (b.drop (W₂ + X_min.card)).length at this
      rw [List.length_drop] at this; omega)
    have hcg1 : countGe (b.drop (W₂ + X_min.card)) 1 = (b.drop (W₂ + X_min.card)).length := ns_countGe_one_eq_length hb'_v
    have hu43 := u43_m_obstruction ha_v hb_v hArr hK_mem hKs₁_sub (X := X_min) hh2 hxu_pos hnot
    have hcap := starPackCap_le_half hb'_v w_star
    rw [← hK_card] at hcap
    refine ⟨h - 1, 0, by omega, Or.inr (Or.inl rfl), ?_⟩
    dsimp only [W₁, W₂, w_star, H, Δ] at hu43 hWh_eq hΔ_eq hcg1 hcap ⊢; omega
  · have hbstar_deg : ∑ x ∈ K_star, (delIntEdgesList G Ks_min).degree x ≤ bdryDef G D K_star :=
      sum_degree_delIntEdgesList_le_bdryDef hK_mem ((hcomp_min K_star hK_mem).toSmallBdryComp_one (by omega))
    refine ⟨u - 1, v - 1, by omega, Or.inr (Or.inr ⟨heu, hev⟩), ?_⟩
    rcases htrig with hxgt | hygt
    · have h43 := lemma43_q_obstruction ha_v hb_v hArr hK_mem hKs₁_sub (X := X_min) hbstar_deg hu2 hv1 hxgt hyv_pos
      dsimp only [W₁, W₂, w_star, H, Δ] at h43 hWh_eq hΔ_eq hxgt hxu_le ⊢
      omega
    · have h43 := lemma43_q_obstruction_symm ha_v hb_v hArr hK_mem hKs₁_sub (X := X_min) hbstar_deg hu1 hv2 hygt hxu_pos
      dsimp only [W₁, W₂, w_star, H, Δ] at h43 hWh_eq hΔ_eq hygt hyv_le ⊢
      omega
end Erdos561
end Mod349
section Mod350
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
structure FitBdryL3 where
  N : ℕ
  D : ℕ
  hD : 4 ≤ D
  G : SimpleGraph (Fin N)
  Ks : List (Finset (Fin N))
  hcomp : ∀ K ∈ Ks, OddDegDComp G D K
  X : Finset (Fin N)
  K_star : Finset (Fin N)
  hK : K_star ∈ Ks
  Ks₁ : Finset (Finset (Fin N))
  hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star
  a : List ℕ
  b : List ℕ
  ha : IsValidSeq a
  hb : IsValidSeq b
  hArr : Arrows G (starForestL a) (starForestL b)
namespace FitBdryL3
noncomputable def H (w : FitBdryL3) : SimpleGraph (Fin w.N) :=
  deleteVertsEdges (delIntEdgesList w.G w.Ks) w.X
noncomputable def w_star (w : FitBdryL3) : ℕ := w.K_star.card / 2
noncomputable def b_star (w : FitBdryL3) : ℕ := bdryDef w.G w.D w.K_star
noncomputable def W₁ (w : FitBdryL3) : ℕ := ∑ K ∈ w.Ks₁, K.card / 2
noncomputable def Ks₂ (w : FitBdryL3) : Finset (Finset (Fin w.N)) :=
  (w.Ks.toFinset.erase w.K_star) \ w.Ks₁
noncomputable def W₂ (w : FitBdryL3) : ℕ := ∑ K ∈ w.Ks₂, K.card / 2
noncomputable def a' (w : FitBdryL3) : List ℕ := w.a.drop w.W₁
noncomputable def b' (w : FitBdryL3) : List ℕ := w.b.drop (w.W₂ + w.X.card)
lemma hK_card (w : FitBdryL3) : w.K_star.card = 2 * w.w_star + 1 := by
  have := oddDegDComp_card_eq (w.hcomp w.K_star w.hK); dsimp only [w_star]; omega
end FitBdryL3
lemma fitBdryL3_red_gives_blue (w : FitBdryL3)
    (Z_R : Finset (Fin w.N)) (S_e : Finset (Sym2 (Fin w.N)))
    (hs_pos : 1 ≤ w.a'.length)
    (hcard : Z_R.card + S_e.card ≤ w.a'.length - 1) :
    Nonempty ((starForestL w.b).Copy (w.G \ redGraph_fbm w.G w.Ks₁ w.H Z_R S_e)) := by
  set R := redGraph_fbm w.G w.Ks₁ w.H Z_R S_e
  have hR_le : R ≤ w.G := fun u v h => by
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h1
    · exact (delIntEdgesList_le w.G w.Ks) ((deleteVertsEdges_le _ _) h1)
    · exact (delIntEdgesList_le w.G w.Ks) ((deleteVertsEdges_le _ _) h1)
  rcases w.hArr R hR_le with ⟨⟨cA⟩⟩ | ⟨⟨cB⟩⟩
  · exfalso
    let pickV : Sym2 (Fin w.N) → Fin w.N := fun e => e.out.1
    have hpick_mem : ∀ e : Sym2 (Fin w.N), pickV e ∈ e := fun e => by
      have h1 : s(e.out.1, e.out.2) = e := Quot.out_eq e
      have h2 : e.out.1 ∈ s(e.out.1, e.out.2) := Sym2.mem_mk_left ..
      rwa [h1] at h2
    let U_R := Z_R ∪ S_e.image pickV
    have hUR_le : U_R.card ≤ w.a'.length - 1 :=
      le_trans (Finset.card_union_le ..) (by have := Finset.card_image_le (s := S_e) (f := pickV); omega)
    have hJ₁ : (Finset.univ.filter (fun i : Fin w.a.length =>
        ∃ K ∈ w.Ks₁, ∃ l : Fin w.a[i], cA ⟨i, 0⟩ ∈ K ∧ cA ⟨i, l.succ⟩ ∈ K)).card ≤ w.W₁ := by
      let subR : SimpleGraph (Fin w.N) := {
        Adj := fun u v => w.G.Adj u v ∧ ∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K
        symm := ⟨fun _ _ ⟨h1, K, hK, hu, hv⟩ => ⟨h1.symm, K, hK, hv, hu⟩⟩
        loopless := ⟨fun x h => w.G.loopless.irrefl x h.1⟩
      }
      have hle := star_absorb_le_half_sum (R_K := subR) cA (fun _ _ h => h.2)
      refine le_trans (Finset.card_le_card (fun i hi => ?_)) hle
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rcases hi with ⟨K, hK, l, h0, hl⟩
      have hadj : w.G.Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩) :=
        hR_le (cA.toHom.map_rel (starForest_adj_center_leaf (s := w.a.length) (n := fun r => w.a[r]) i l))
      exact ⟨l, hadj, K, hK, h0, hl⟩
    have hJ₂ : (Finset.univ.filter (fun i : Fin w.a.length =>
        ∃ l : Fin (w.a[i] + 1), cA ⟨i, l⟩ ∈ U_R)).card ≤ U_R.card :=
      stars_touching_le_card cA U_R
    have hcov : (Finset.univ : Finset (Fin w.a.length)) ⊆
        Finset.univ.filter (fun i : Fin w.a.length =>
          ∃ K ∈ w.Ks₁, ∃ l : Fin w.a[i], cA ⟨i, 0⟩ ∈ K ∧ cA ⟨i, l.succ⟩ ∈ K) ∪
        Finset.univ.filter (fun i : Fin w.a.length =>
          ∃ l : Fin (w.a[i] + 1), cA ⟨i, l⟩ ∈ U_R) := by
      intro i _
      have hpos : 0 < w.a[i] := w.ha.2.1 _ (List.getElem_mem _)
      let l₀ : Fin w.a[i] := ⟨0, hpos⟩
      have hRadj : R.Adj (cA ⟨i, 0⟩) (cA ⟨i, l₀.succ⟩) :=
        cA.toHom.map_rel (starForest_adj_center_leaf (s := w.a.length) (n := fun r => w.a[r]) i l₀)
      rcases hRadj with ⟨_, K, hK, h0, hl⟩ | ⟨_, hZ⟩ | ⟨_, hSe⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, l₀, h0, hl⟩)
      · rcases hZ with h0 | hl
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, Finset.mem_union_left _ h0⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l₀.succ, Finset.mem_union_left _ hl⟩)
      · have hmem_pick := hpick_mem s(cA ⟨i, 0⟩, cA ⟨i, l₀.succ⟩)
        have hmemU : pickV s(cA ⟨i, 0⟩, cA ⟨i, l₀.succ⟩) ∈ U_R :=
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hSe, rfl⟩)
        rcases Sym2.mem_iff.mp hmem_pick with h0 | hl
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h0 ▸ hmemU⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l₀.succ, hl ▸ hmemU⟩)
    have hcard_a : w.a.length ≤ w.W₁ + U_R.card := by
      calc w.a.length = (Finset.univ : Finset (Fin w.a.length)).card := by simp
        _ ≤ _ := Finset.card_le_card hcov
        _ ≤ _ := Finset.card_union_le ..
        _ ≤ w.W₁ + U_R.card := Nat.add_le_add hJ₁ hJ₂
    have hslen : w.a'.length = w.a.length - w.W₁ := List.length_drop ..
    omega
  · exact ⟨cB⟩
lemma fitBdryL3_notfit_implies_s_le_ZH₀ (w : FitBdryL3)
    (_hs_pos : 1 ≤ w.a'.length)
    (hb_notfit : w.K_star.card < 2 * w.b'.length + excessSum w.b')
    (Z : Finset (Fin w.N)) :
    w.a'.length - 1 ≤ Z.card + (deleteVertsEdges w.H Z).edgeSet.ncard := by
  have pos : 1 ≤ w.b'.length := by
    by_contra! neg
    have nil : w.b' = [] := List.length_eq_zero_iff.mp (by omega)
    have zero : excessSum [] = 0 := Finset.sum_eq_zero fun i _ => Fin.elim0 i
    simp [nil, zero] at hb_notfit
  have bound := matchingNum_le_card_add_residual_edges w.H Z
  by_contra! small
  have nu : matchingNum w.H < w.a'.length := by omega
  have fit : excessSum w.b' + 2 * w.b'.length ≤ w.K_star.card :=
    (nu_vertex_isolation_symm w.ha w.hb w.hArr w.hK w.hKs₁ (X := w.X) pos nu).2
  omega
noncomputable def effExcessL3 (w : FitBdryL3) {G' : SimpleGraph (Fin w.N)}
    (cB : (starForestL w.b).Copy G') (Z_B : Finset (Fin w.N)) (i : Fin w.b.length) : ℕ :=
  if cB ⟨i, 0⟩ ∈ w.K_star ∧ cB ⟨i, 0⟩ ∈ Z_B then
    (Finset.univ.filter (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩ ∈ w.K_star)).card
  else w.b[i] - 1
lemma fitBdryL3_blue_star_bound (w : FitBdryL3)
    (Z Z_R Z_B : Finset (Fin w.N)) (S_e S_b E_bdry : Finset (Sym2 (Fin w.N)))
    (hH₀_deg : ∀ v : Fin w.N, (deleteVertsEdges w.H Z).degree v ≤ 1)
    (hZB_eq : Z_B = Z \ Z_R)
    (hE_bdry_eq : E_bdry = (deleteVertsEdges w.H Z).edgeFinset.filter (fun e => ∃ x ∈ w.K_star, x ∈ e))
    (hSb_sub_Se : S_b ⊆ S_e) (hSb_sub : S_b ⊆ E_bdry)
    (cB : (starForestL w.b).Copy (w.G \ redGraph_fbm w.G w.Ks₁ w.H Z_R S_e))
    (J_rem J_K J_ZB : Finset (Fin w.b.length))
    (hJK_def : J_K = J_rem.filter (fun i => cB ⟨i, 0⟩ ∈ w.K_star ∨
      (cB ⟨i, 0⟩ ∉ Z_B ∧ ∃ l : Fin w.b[i], cB ⟨i, l.succ⟩ ∈ w.K_star)))
    (hJZB_def : J_ZB = (J_rem \ J_K).filter (fun i => ∃ l : Fin (w.b[i] + 1), cB ⟨i, l⟩ ∈ Z_B))
    (hedge_H : ∀ i ∈ J_rem, ∀ l : Fin w.b[i],
      ¬ (cB ⟨i, 0⟩ ∈ w.K_star ∧ cB ⟨i, l.succ⟩ ∈ w.K_star) →
      w.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) ∧ cB ⟨i, 0⟩ ∉ Z_R ∧ cB ⟨i, l.succ⟩ ∉ Z_R ∧
        s(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩) ∉ S_e) :
    2 * J_K.card + 2 * J_ZB.card + ∑ i ∈ J_K, effExcessL3 w cB Z_B i ≤
      w.K_star.card + (E_bdry.card - S_b.card) + 2 * Z_B.card := by
  set H₀ := deleteVertsEdges w.H Z
  let V_K : Fin w.b.length → Finset (Fin w.N) := fun i =>
    ((Finset.univ : Finset (Fin (w.b[i] + 1))).image (fun l => cB ⟨i, l⟩)) ∩ w.K_star
  let E_b_i : Fin w.b.length → Finset (Sym2 (Fin w.N)) := fun i =>
    ((Finset.univ : Finset (Fin w.b[i])).image (fun l => s(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩))) ∩ (E_bdry \ S_b)
  let V_ZB : Fin w.b.length → Finset (Fin w.N) := fun i =>
    ((Finset.univ : Finset (Fin (w.b[i] + 1))).image (fun l => cB ⟨i, l⟩)) ∩ Z_B
  have hJK_per : ∀ i ∈ J_K, 2 + effExcessL3 w cB Z_B i ≤ (V_K i).card + (E_b_i i).card + 2 * (V_ZB i).card := by
    intro i hi
    rw [hJK_def] at hi
    have hi_rem := (Finset.mem_filter.mp hi).1
    have hcase := (Finset.mem_filter.mp hi).2
    have hleaf_inj : Function.Injective (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩) :=
      fun _ _ heq => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2)
    have hedge_inj : Function.Injective (fun l : Fin w.b[i] => s(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩)) := by
      intro l₁ l₂ heq
      dsimp only at heq
      have hmem : cB ⟨i, l₁.succ⟩ ∈ s(cB ⟨i, 0⟩, cB ⟨i, l₂.succ⟩) := by
        rw [← heq]; exact Sym2.mem_mk_right ..
      rcases Sym2.mem_iff.mp hmem with h0 | h1
      · exact absurd (eq_of_heq (Sigma.ext_iff.mp (cB.injective h0)).2) (Fin.succ_ne_zero _)
      · exact Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective h1)).2)
    by_cases hcK : cB ⟨i, 0⟩ ∈ w.K_star
    · let L_K := Finset.univ.filter (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩ ∈ w.K_star)
      let L_ZB := Finset.univ.filter (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩ ∉ w.K_star ∧ cB ⟨i, l.succ⟩ ∈ Z_B)
      let L_b := Finset.univ.filter (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩ ∉ w.K_star ∧ cB ⟨i, l.succ⟩ ∉ Z_B)
      have hLcov : w.b[i] ≤ L_K.card + L_ZB.card + L_b.card := by
        have hsub : (Finset.univ : Finset (Fin w.b[i])) ⊆ L_K ∪ L_ZB ∪ L_b := by
          intro l _; simp only [Finset.mem_union, Finset.mem_filter, L_K, L_ZB, L_b]; tauto
        calc w.b[i] = (Finset.univ : Finset (Fin w.b[i])).card := by simp
          _ ≤ (L_K ∪ L_ZB ∪ L_b).card := Finset.card_le_card hsub
          _ ≤ (L_K ∪ L_ZB).card + L_b.card := Finset.card_union_le ..
          _ ≤ L_K.card + L_ZB.card + L_b.card := Nat.add_le_add_right (Finset.card_union_le ..) _
      have hLK_le : L_K.card + 1 ≤ (V_K i).card := by
        have hsub : insert (cB ⟨i, 0⟩) (L_K.image (fun l => cB ⟨i, l.succ⟩)) ⊆ V_K i := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hcK⟩
          · rcases Finset.mem_image.mp hx' with ⟨l, hl, rfl⟩
            exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩,
              (Finset.mem_filter.mp hl).2⟩
        have hnotm : cB ⟨i, 0⟩ ∉ L_K.image (fun l => cB ⟨i, l.succ⟩) := by
          rintro hm; rcases Finset.mem_image.mp hm with ⟨l, _, heq⟩
          exact Fin.succ_ne_zero _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2)
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnotm, Finset.card_image_of_injective _ hleaf_inj] at hc; omega
      have hLZB_le : L_ZB.card ≤ (V_ZB i).card := by
        have hsub : L_ZB.image (fun l => cB ⟨i, l.succ⟩) ⊆ V_ZB i := fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨l, hl, rfl⟩
          exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩,
            (Finset.mem_filter.mp hl).2.2⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hleaf_inj] at hc; exact hc
      by_cases hcZB : cB ⟨i, 0⟩ ∈ Z_B
      · have hVZB_pos : 1 ≤ (V_ZB i).card := Finset.card_pos.mpr ⟨cB ⟨i, 0⟩,
          Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hcZB⟩⟩
        have heff : effExcessL3 w cB Z_B i = L_K.card := by
          dsimp only [effExcessL3, L_K]; rw [if_pos ⟨hcK, hcZB⟩]
        omega
      · have heff : effExcessL3 w cB Z_B i = w.b[i] - 1 := by
          dsimp only [effExcessL3]; rw [if_neg (fun h => hcZB h.2)]
        have hLb_le : L_b.card ≤ (E_b_i i).card := by
          have hsub : L_b.image (fun l => s(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩)) ⊆ E_b_i i := fun e he => by
            rcases Finset.mem_image.mp he with ⟨l, hl, rfl⟩
            have ⟨hnotK, hnotZBl⟩ := (Finset.mem_filter.mp hl).2
            obtain ⟨hH, h0nR, hlnR, hnSe⟩ := hedge_H i hi_rem l (fun h => hnotK h.2)
            have h0nZ : cB ⟨i, 0⟩ ∉ Z := fun h => hcZB (hZB_eq ▸ Finset.mem_sdiff.mpr ⟨h, h0nR⟩)
            have hlnZ : cB ⟨i, l.succ⟩ ∉ Z := fun h => hnotZBl (hZB_eq ▸ Finset.mem_sdiff.mpr ⟨h, hlnR⟩)
            have hH0 : H₀.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := ⟨hH, h0nZ, hlnZ⟩
            have hmemE : s(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩) ∈ E_bdry := by
              rw [hE_bdry_eq]
              exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hH0, ⟨cB ⟨i, 0⟩, hcK, Sym2.mem_mk_left ..⟩⟩
            exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩,
              Finset.mem_sdiff.mpr ⟨hmemE, fun hm => hnSe (hSb_sub_Se hm)⟩⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ hedge_inj] at hc; exact hc
        have hpos : 1 ≤ w.b[i] := w.hb.2.1 _ (List.getElem_mem _)
        omega
    · rcases hcase with hK | ⟨hc_notZB, l_K, hlK⟩
      · exact absurd hK hcK
      · have heff : effExcessL3 w cB Z_B i = w.b[i] - 1 := by
          dsimp only [effExcessL3]; rw [if_neg (fun h => hcK h.1)]
        have hpos : 1 ≤ w.b[i] := w.hb.2.1 _ (List.getElem_mem _)
        have hVK_pos : 1 ≤ (V_K i).card := Finset.card_pos.mpr ⟨cB ⟨i, l_K.succ⟩,
          Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l_K.succ, Finset.mem_univ _, rfl⟩, hlK⟩⟩
        let L_ZB := Finset.univ.filter (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩ ∈ Z_B)
        let L_H0 := Finset.univ.filter (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩ ∉ Z_B)
        have hLcov : w.b[i] ≤ L_ZB.card + L_H0.card := by
          have hsub : (Finset.univ : Finset (Fin w.b[i])) ⊆ L_ZB ∪ L_H0 := by
            intro l _; simp only [Finset.mem_union, Finset.mem_filter, L_ZB, L_H0]; tauto
          calc w.b[i] = (Finset.univ : Finset (Fin w.b[i])).card := by simp
            _ ≤ (L_ZB ∪ L_H0).card := Finset.card_le_card hsub
            _ ≤ L_ZB.card + L_H0.card := Finset.card_union_le ..
        have hLZB_le : L_ZB.card ≤ (V_ZB i).card := by
          have hsub : L_ZB.image (fun l => cB ⟨i, l.succ⟩) ⊆ V_ZB i := fun x hx => by
            rcases Finset.mem_image.mp hx with ⟨l, hl, rfl⟩
            exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩,
              (Finset.mem_filter.mp hl).2⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ hleaf_inj] at hc; exact hc
        have hLH0_le1 : L_H0.card ≤ 1 := by
          have hsub : L_H0.image (fun l => cB ⟨i, l.succ⟩) ⊆ H₀.neighborFinset (cB ⟨i, 0⟩) := fun x hx => by
            rcases Finset.mem_image.mp hx with ⟨l, hl, rfl⟩
            obtain ⟨hH, h0nR, hlnR, _⟩ := hedge_H i hi_rem l (fun h => hcK h.1)
            have h0nZ : cB ⟨i, 0⟩ ∉ Z := fun h => hc_notZB (hZB_eq ▸ Finset.mem_sdiff.mpr ⟨h, h0nR⟩)
            have hlnZ : cB ⟨i, l.succ⟩ ∉ Z := fun h => (Finset.mem_filter.mp hl).2 (hZB_eq ▸ Finset.mem_sdiff.mpr ⟨h, hlnR⟩)
            exact (mem_neighborFinset ..).mpr ⟨hH, h0nZ, hlnZ⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ hleaf_inj, H₀.card_neighborFinset_eq_degree] at hc
          exact le_trans hc (hH₀_deg (cB ⟨i, 0⟩))
        by_cases hlK_ZB : cB ⟨i, l_K.succ⟩ ∈ Z_B
        · have hVZB_pos : 1 ≤ (V_ZB i).card := Finset.card_pos.mpr ⟨cB ⟨i, l_K.succ⟩,
            Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l_K.succ, Finset.mem_univ _, rfl⟩, hlK_ZB⟩⟩
          omega
        · have hEb_pos : 1 ≤ (E_b_i i).card := by
            refine Finset.card_pos.mpr ⟨s(cB ⟨i, 0⟩, cB ⟨i, l_K.succ⟩), Finset.mem_inter.mpr
              ⟨Finset.mem_image.mpr ⟨l_K, Finset.mem_univ _, rfl⟩, ?_⟩⟩
            obtain ⟨hH, h0nR, hlnR, hnSe⟩ := hedge_H i hi_rem l_K (fun h => hcK h.1)
            have h0nZ : cB ⟨i, 0⟩ ∉ Z := fun h => hc_notZB (hZB_eq ▸ Finset.mem_sdiff.mpr ⟨h, h0nR⟩)
            have hlnZ : cB ⟨i, l_K.succ⟩ ∉ Z := fun h => hlK_ZB (hZB_eq ▸ Finset.mem_sdiff.mpr ⟨h, hlnR⟩)
            have hH0 : H₀.Adj (cB ⟨i, 0⟩) (cB ⟨i, l_K.succ⟩) := ⟨hH, h0nZ, hlnZ⟩
            have hmemE : s(cB ⟨i, 0⟩, cB ⟨i, l_K.succ⟩) ∈ E_bdry := by
              rw [hE_bdry_eq]
              exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hH0, ⟨cB ⟨i, l_K.succ⟩, hlK, Sym2.mem_mk_right ..⟩⟩
            exact Finset.mem_sdiff.mpr ⟨hmemE, fun hm => hnSe (hSb_sub_Se hm)⟩
          omega
  have hsum_VK : ∑ i ∈ J_K, (V_K i).card ≤ w.K_star.card := by
    have hd : (J_K : Set (Fin w.b.length)).PairwiseDisjoint V_K := by
      intro i₁ _ i₂ _ hne; change Disjoint (V_K i₁) (V_K i₂)
      rw [Finset.disjoint_left]; intro x h1 h2
      rcases Finset.mem_image.mp (Finset.mem_inter.mp h1).1 with ⟨l₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_inter.mp h2).1 with ⟨l₂, _, heq⟩
      exact hne (congrArg Sigma.fst (cB.injective heq.symm))
    rw [← Finset.card_biUnion hd]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
  have hsum_Eb : ∑ i ∈ J_K, (E_b_i i).card ≤ E_bdry.card - S_b.card := by
    have hd : (J_K : Set (Fin w.b.length)).PairwiseDisjoint E_b_i := by
      intro i₁ _ i₂ _ hne; change Disjoint (E_b_i i₁) (E_b_i i₂)
      rw [Finset.disjoint_left]; intro e h1 h2
      rcases Finset.mem_image.mp (Finset.mem_inter.mp h1).1 with ⟨l₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_inter.mp h2).1 with ⟨l₂, _, heq⟩
      have hm : cB ⟨i₁, 0⟩ ∈ s(cB ⟨i₂, 0⟩, cB ⟨i₂, l₂.succ⟩) := by rw [heq]; exact Sym2.mem_mk_left ..
      rcases Sym2.mem_iff.mp hm with h | h <;> exact hne (congrArg Sigma.fst (cB.injective h))
    rw [← Finset.card_biUnion hd]
    have hle : (J_K.biUnion E_b_i).card ≤ (E_bdry \ S_b).card :=
      Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
    have hs := Finset.card_sdiff_add_card_eq_card hSb_sub
    omega
  have hd_K_ZB : Disjoint J_K J_ZB := by
    rw [hJZB_def]; exact Finset.disjoint_of_subset_right (Finset.filter_subset ..) Finset.disjoint_sdiff
  have hsum_VZB : J_ZB.card + ∑ i ∈ J_K, (V_ZB i).card ≤ Z_B.card := by
    have hd : ((J_K ∪ J_ZB : Finset (Fin w.b.length)) : Set (Fin w.b.length)).PairwiseDisjoint V_ZB := by
      intro i₁ _ i₂ _ hne; change Disjoint (V_ZB i₁) (V_ZB i₂)
      rw [Finset.disjoint_left]; intro x h1 h2
      rcases Finset.mem_image.mp (Finset.mem_inter.mp h1).1 with ⟨l₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_inter.mp h2).1 with ⟨l₂, _, heq⟩
      exact hne (congrArg Sigma.fst (cB.injective heq.symm))
    have h1 : J_ZB.card ≤ ∑ i ∈ J_ZB, (V_ZB i).card := by
      calc J_ZB.card = ∑ _ ∈ J_ZB, 1 := by simp
        _ ≤ ∑ i ∈ J_ZB, (V_ZB i).card := Finset.sum_le_sum (fun i hi => by
            rw [hJZB_def] at hi
            obtain ⟨l, hl⟩ := (Finset.mem_filter.mp hi).2
            exact Finset.card_pos.mpr ⟨cB ⟨i, l⟩, Finset.mem_inter.mpr
              ⟨Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩, hl⟩⟩)
    have h2 : ∑ i ∈ J_K ∪ J_ZB, (V_ZB i).card ≤ Z_B.card := by
      rw [← Finset.card_biUnion hd]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
    rw [Finset.sum_union hd_K_ZB] at h2; omega
  have h1 : ∑ i ∈ J_K, (2 + effExcessL3 w cB Z_B i) = 2 * J_K.card + ∑ i ∈ J_K, effExcessL3 w cB Z_B i := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
  have h2 : ∑ i ∈ J_K, (2 + effExcessL3 w cB Z_B i) ≤
      (∑ i ∈ J_K, (V_K i).card) + (∑ i ∈ J_K, (E_b_i i).card) + 2 * (∑ i ∈ J_K, (V_ZB i).card) := by
    calc ∑ i ∈ J_K, (2 + effExcessL3 w cB Z_B i)
        ≤ ∑ i ∈ J_K, ((V_K i).card + (E_b_i i).card + 2 * (V_ZB i).card) := Finset.sum_le_sum hJK_per
      _ = (∑ i ∈ J_K, (V_K i).card) + (∑ i ∈ J_K, (E_b_i i).card) + 2 * (∑ i ∈ J_K, (V_ZB i).card) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  omega
private lemma fitBdryL3_hit_ZB_KZ_le_z {N D : ℕ} {H G' : SimpleGraph (Fin N)}
    {b : List ℕ} (cB : (starForestL b).Copy G')
    (K_star Z Z_B : Finset (Fin N)) (z : ℕ → ℕ)
    (hZB_sub : Z_B ⊆ Z)
    (J_ZB J_KZ : Finset (Fin b.length)) (hd : Disjoint J_ZB J_KZ)
    (hZB_adj : ∀ i ∈ J_ZB, ∀ l : Fin b[i], H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩))
    (hZB_hit : ∀ i ∈ J_ZB, ∃ l : Fin (b[i] + 1), cB ⟨i, l⟩ ∈ Z_B)
    (hKZ_adj : ∀ i ∈ J_KZ, ∀ l : Fin b[i], cB ⟨i, l.succ⟩ ∉ K_star → H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩))
    (hKZ_hit : ∀ i ∈ J_KZ, cB ⟨i, 0⟩ ∈ Z_B)
    (hhit_le_z : ∀ (b' : List ℕ) (G : SimpleGraph (Fin N)) (cB' : (starForestL b').Copy G)
      (J : Finset (Fin b'.length)),
      (∀ i ∈ J, ∀ l : Fin b'[i], H.Adj (cB' ⟨i, 0⟩) (cB' ⟨i, l.succ⟩)) →
      (∀ i ∈ J, ∃ l : Fin (b'[i] + 1), cB' ⟨i, l⟩ ∈ Z) →
      ∀ h ∈ Finset.Icc 2 D, (J.filter (fun i => h ≤ b'[i])).card ≤ z h) :
    ∀ h ∈ Finset.Icc 2 D,
      (J_ZB.filter (fun i => h ≤ b[i])).card +
      (J_KZ.filter (fun i => h ≤ (Finset.univ.filter (fun l : Fin b[i] => cB ⟨i, l.succ⟩ ∉ K_star)).card)).card ≤ z h := by
  let L_out : ∀ i : Fin b.length, Finset (Fin b[i]) := fun i =>
    Finset.univ.filter (fun l : Fin b[i] => cB ⟨i, l.succ⟩ ∉ K_star)
  let deg_H : Fin b.length → ℕ := fun i =>
    if i ∈ J_ZB then b[i] else (L_out i).card
  let b_H : List ℕ := List.ofFn deg_H
  have hbH_len : b_H.length = b.length := List.length_ofFn
  have hbH_get : ∀ i : Fin b_H.length, b_H[i.val] = deg_H (i.cast hbH_len) := fun i => List.getElem_ofFn ..
  let leaf (i : Fin b_H.length) : Fin b_H[i] ↪ Fin b[i.cast hbH_len] :=
    if kept : i.cast hbH_len ∈ J_ZB then
      (Fin.castOrderIso (by change b_H[i.val] = _; rw [hbH_get]; exact if_pos kept)).toEmbedding
    else
      ((Fin.castOrderIso (by change b_H[i.val] = _; rw [hbH_get]; exact if_neg kept)).toEmbedding.trans
        (L_out (i.cast hbH_len)).equivFin.symm.toEmbedding).trans (Function.Embedding.subtype _)
  let mapIdx (i : Fin b_H.length) : Fin (b_H[i] + 1) → Fin (b[i.cast hbH_len] + 1) :=
    Fin.cases 0 (fun j => (leaf i j).succ)
  have hmapIdx_inj (i : Fin b_H.length) : Function.Injective (mapIdx i) := by
    intro x y eq
    cases x using Fin.cases with
    | zero =>
      cases y using Fin.cases with
      | zero => rfl
      | succ y => exact ((Fin.succ_ne_zero _) eq.symm).elim
    | succ x =>
      cases y using Fin.cases with
      | zero => exact ((Fin.succ_ne_zero _) eq).elim
      | succ y => exact congrArg Fin.succ ((leaf i).injective (Fin.succ_injective _ eq))
  let mapV : (Σ i : Fin b_H.length, Fin (b_H[i] + 1)) → Fin N := fun p =>
    cB ⟨p.1.cast hbH_len, mapIdx p.1 p.2⟩
  have hmapV_inj : Function.Injective mapV := by
    intro p₁ p₂ heq
    rcases p₁ with ⟨i₁, j₁⟩; rcases p₂ with ⟨i₂, j₂⟩
    have hc := cB.injective heq
    have hi_eq : i₁ = i₂ := Fin.cast_injective hbH_len (congrArg Sigma.fst hc)
    subst hi_eq
    have hj_eq : mapIdx i₁ j₁ = mapIdx i₁ j₂ := eq_of_heq (Sigma.ext_iff.mp hc).2
    exact Sigma.ext rfl (heq_of_eq (hmapIdx_inj i₁ hj_eq))
  let cB_H : (starForestL b_H).Copy (⊤ : SimpleGraph (Fin N)) :=
    ⟨⟨mapV, fun h => hmapV_inj.ne h.ne⟩, hmapV_inj⟩
  let J_H : Finset (Fin b_H.length) :=
    (J_ZB ∪ J_KZ).map (Fin.castOrderIso hbH_len.symm).toEmbedding
  have member {i : Fin b_H.length} (hi : i ∈ J_H) : i.cast hbH_len ∈ J_ZB ∪ J_KZ := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    exact hj
  have hJH_adj : ∀ i ∈ J_H, ∀ l : Fin b_H[i], H.Adj (cB_H ⟨i, 0⟩) (cB_H ⟨i, l.succ⟩) := by
    intro i hi l
    change H.Adj (cB ⟨i.cast hbH_len, 0⟩) (cB ⟨i.cast hbH_len, (leaf i l).succ⟩)
    rcases Finset.mem_union.mp (member hi) with kept | cut
    · exact hZB_adj _ kept _
    · apply hKZ_adj _ cut
      have outside : i.cast hbH_len ∉ J_ZB := Finset.disjoint_right.mp hd cut
      simp only [leaf, dif_neg outside]
      exact (Finset.mem_filter.mp ((L_out _).equivFin.symm _).property).2
  have hJH_hit : ∀ i ∈ J_H, ∃ l : Fin (b_H[i] + 1), cB_H ⟨i, l⟩ ∈ Z := by
    intro i hi
    rcases Finset.mem_union.mp (member hi) with kept | cut
    · obtain ⟨j, hit⟩ := hZB_hit _ kept
      have size : b_H[i] = b[i.cast hbH_len] := by
        change b_H[i.val] = _; rw [hbH_get]; exact if_pos kept
      cases j using Fin.cases with
      | zero => exact ⟨0, hZB_sub hit⟩
      | succ l =>
        refine ⟨(l.cast size.symm).succ, ?_⟩
        change cB ⟨_, (leaf i (l.cast size.symm)).succ⟩ ∈ Z
        simpa [leaf, kept] using hZB_sub hit
    · exact ⟨0, hZB_sub (hKZ_hit _ cut)⟩
  intro h hh
  have hle := hhit_le_z b_H ⊤ cB_H J_H hJH_adj hJH_hit h hh
  have hd_filt : Disjoint (J_ZB.filter (fun i => h ≤ b[i])) (J_KZ.filter (fun i => h ≤ (L_out i).card)) :=
    Finset.disjoint_of_subset_left (Finset.filter_subset ..)
      (Finset.disjoint_of_subset_right (Finset.filter_subset ..) hd)
  have hcard_eq : (J_H.filter (fun i => h ≤ b_H[i])).card =
      (J_ZB.filter (fun i => h ≤ b[i])).card + (J_KZ.filter (fun i => h ≤ (L_out i).card)).card := by
    rw [← Finset.card_union_of_disjoint hd_filt]
    simp only [J_H, Finset.filter_map, Finset.card_map]
    congr 1
    ext i
    have entry : b_H[i.val]'(by rw [hbH_len]; exact i.isLt) = deg_H i := hbH_get (i.cast hbH_len.symm)
    simp only [Finset.mem_filter, Finset.mem_union, Function.comp_apply]
    change ((_ ∨ _) ∧ h ≤ b_H[i.val]'(by rw [hbH_len]; exact i.isLt)) ↔ _
    rw [entry]
    by_cases kept : i ∈ J_ZB
    · have outside : i ∉ J_KZ := Finset.disjoint_left.mp hd kept
      simp [deg_H, kept, outside]
    · simp [deg_H, kept]
  dsimp only [L_out] at hcard_eq
  omega
set_option maxHeartbeats 400000 in
lemma fitBdryL3_blue_accounting (w : FitBdryL3)
    (T_fb : Finset ℕ) (hT_sub : T_fb ⊆ Finset.Icc 2 w.D)
    (Z : Finset (Fin w.N)) (z : ℕ → ℕ)
    (hH₀_deg : ∀ v : Fin w.N, (deleteVertsEdges w.H Z).degree v ≤ 1)
    (hhit_le_z : ∀ (b : List ℕ) (G : SimpleGraph (Fin w.N)) (cB : (starForestL b).Copy G)
      (J : Finset (Fin b.length)),
      (∀ i ∈ J, ∀ l : Fin b[i], w.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩)) →
      (∀ i ∈ J, ∃ l : Fin (b[i] + 1), cB ⟨i, l⟩ ∈ Z) →
      ∀ h ∈ Finset.Icc 2 w.D, (J.filter (fun i => h ≤ b[i])).card ≤ z h)
    (hs_pos : 1 ≤ w.a'.length)
    (hs_le_ZH₀ : w.a'.length - 1 ≤ Z.card + (deleteVertsEdges w.H Z).edgeSet.ncard) :
    2 * (w.a'.length + w.b'.length - 1) + (∑ h ∈ T_fb, (countGe w.b' h - z h)) ≤
      2 * w.w_star + 1 + 2 * ((deleteVertsEdges w.H Z).edgeSet.ncard + Z.card) := by
  have hKcard := w.hK_card
  set s := w.a'.length
  set H₀ := deleteVertsEdges w.H Z
  set Ks₂ := (w.Ks.toFinset.erase w.K_star) \ w.Ks₁
  set E_bdry := H₀.edgeFinset.filter (fun e => ∃ x ∈ w.K_star, x ∈ e)
  set E_int := H₀.edgeFinset \ E_bdry
  have hE_part : E_int.card + E_bdry.card = H₀.edgeSet.ncard := by
    rw [← edgeFinset_card_eq_ncard_fbm H₀]
    exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset ..)
  obtain ⟨Z_R, hZR_sub, hZR_card⟩ := Finset.exists_subset_card_eq (Nat.min_le_right (s - 1) Z.card)
  have hrem1 : min (s - 1 - Z_R.card) E_int.card ≤ E_int.card := Nat.min_le_right ..
  obtain ⟨S_int, hSint_sub, hSint_card⟩ := Finset.exists_subset_card_eq hrem1
  have hrem2 : s - 1 - Z_R.card - S_int.card ≤ E_bdry.card := by omega
  obtain ⟨S_b, hSb_sub, hSb_card⟩ := Finset.exists_subset_card_eq hrem2
  have hd_S : Disjoint S_int S_b := by
    rw [Finset.disjoint_left]; intro e h1 h2
    exact (Finset.mem_sdiff.mp (hSint_sub h1)).2 (hSb_sub h2)
  set S_e := S_int ∪ S_b
  have hSe_card : S_e.card = S_int.card + S_b.card := Finset.card_union_of_disjoint hd_S
  have htot_R : Z_R.card + S_e.card = s - 1 := by omega
  obtain ⟨cB⟩ := fitBdryL3_red_gives_blue w Z_R S_e hs_pos (le_of_eq htot_R)
  set R := redGraph_fbm w.G w.Ks₁ w.H Z_R S_e
  set Z_B := Z \ Z_R
  have hZB_card : Z_B.card + Z_R.card = Z.card := Finset.card_sdiff_add_card_eq_card hZR_sub
  let J_X := Finset.univ.filter (fun i : Fin w.b.length => ∃ l : Fin (w.b[i] + 1), cB ⟨i, l⟩ ∈ w.X)
  let J_K2 := Finset.univ.filter (fun i : Fin w.b.length =>
    ∃ K ∈ Ks₂, ∃ l : Fin w.b[i], cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, l.succ⟩ ∈ K)
  set J_rem := Finset.univ \ (J_X ∪ J_K2)
  have hJX : J_X.card ≤ w.X.card := stars_touching_le_card cB w.X
  have hJK2 : J_K2.card ≤ w.W₂ := by
    let subB : SimpleGraph (Fin w.N) := {
      Adj := fun u v => w.G.Adj u v ∧ ∃ K ∈ Ks₂, u ∈ K ∧ v ∈ K
      symm := ⟨fun _ _ ⟨h1, K, hK, hu, hv⟩ => ⟨h1.symm, K, hK, hv, hu⟩⟩
      loopless := ⟨fun x h => w.G.loopless.irrefl x h.1⟩
    }
    have hle := star_absorb_le_half_sum (R_K := subB) cB (fun _ _ h => h.2)
    refine le_trans (Finset.card_le_card (fun i hi => ?_)) hle
    simp only [J_K2, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rcases hi with ⟨K, hK, l, h0, hl⟩
    have hadj : w.G.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) :=
      (cB.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l)).1
    exact ⟨l, hadj, K, hK, h0, hl⟩
  have hJrem_ge : w.b'.length ≤ J_rem.card := by
    have h1 : J_rem.card + (J_X ∪ J_K2).card = w.b.length := by
      simpa [J_rem, Fintype.card_fin] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (J_X ∪ J_K2))
    have h2 := Finset.card_union_le J_X J_K2
    have hblen : w.b'.length = w.b.length - (w.W₂ + w.X.card) := List.length_drop ..
    omega
  have hedge_H_of_not_inK : ∀ i ∈ J_rem, ∀ l : Fin w.b[i],
      ¬ (cB ⟨i, 0⟩ ∈ w.K_star ∧ cB ⟨i, l.succ⟩ ∈ w.K_star) →
      w.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) ∧ cB ⟨i, 0⟩ ∉ Z_R ∧ cB ⟨i, l.succ⟩ ∉ Z_R ∧
        s(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩) ∉ S_e := by
    intro i hi l hnotK
    have hnotu := (Finset.mem_sdiff.mp hi).2
    have hnotX : ∀ l' : Fin (w.b[i] + 1), cB ⟨i, l'⟩ ∉ w.X := fun l' hm =>
      hnotu (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l', hm⟩))
    have hnotK2 : ∀ K ∈ Ks₂, ∀ l' : Fin w.b[i], ¬ (cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, l'.succ⟩ ∈ K) :=
      fun K hK l' h => hnotu (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, l', h⟩))
    have hadj := cB.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l)
    have hHadj : w.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := by
      refine ⟨(delIntEdgesList_adj_iff w.G w.Ks _ _).mpr ⟨hadj.1, fun K hKm hK2 => ?_⟩,
        hnotX 0, hnotX l.succ⟩
      by_cases hKe : K = w.K_star
      · exact hnotK (hKe ▸ hK2)
      · by_cases hK1 : K ∈ w.Ks₁
        · exact hadj.2 (Or.inl ⟨hadj.1, K, hK1, hK2.1, hK2.2⟩)
        · exact hnotK2 K (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hKe, List.mem_toFinset.mpr hKm⟩, hK1⟩) l hK2
    exact ⟨hHadj, fun h0 => hadj.2 (Or.inr (Or.inl ⟨hHadj, Or.inl h0⟩)),
      fun hl => hadj.2 (Or.inr (Or.inl ⟨hHadj, Or.inr hl⟩)),
      fun hs => hadj.2 (Or.inr (Or.inr ⟨hHadj, hs⟩))⟩
  set J_K := J_rem.filter (fun i => cB ⟨i, 0⟩ ∈ w.K_star ∨
    (cB ⟨i, 0⟩ ∉ Z_B ∧ ∃ l : Fin w.b[i], cB ⟨i, l.succ⟩ ∈ w.K_star))
  set J_ZB := (J_rem \ J_K).filter (fun i => ∃ l : Fin (w.b[i] + 1), cB ⟨i, l⟩ ∈ Z_B)
  set J_good := (J_rem \ J_K) \ J_ZB
  have hd_K_ZB : Disjoint J_K J_ZB :=
    Finset.disjoint_of_subset_right (Finset.filter_subset ..) Finset.disjoint_sdiff
  have hd_KZB_g : Disjoint (J_K ∪ J_ZB) J_good := by
    rw [Finset.disjoint_left]; intro i hi hg
    have hg1 := Finset.mem_sdiff.mp hg
    rcases Finset.mem_union.mp hi with h1 | h2
    · exact (Finset.mem_sdiff.mp hg1.1).2 h1
    · exact hg1.2 h2
  have hpart_rem : J_rem = J_K ∪ J_ZB ∪ J_good := by
    have h1 : J_K ⊆ J_rem := Finset.filter_subset ..
    have h2 : J_ZB ⊆ J_rem \ J_K := Finset.filter_subset ..
    ext i; constructor
    · intro hi
      by_cases hK : i ∈ J_K
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hK)
      · by_cases hZB : i ∈ J_ZB
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hZB)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hi, hK⟩, hZB⟩)
    · intro hi
      rcases Finset.mem_union.mp hi with h12 | hg
      · rcases Finset.mem_union.mp h12 with hK | hZB
        · exact h1 hK
        · exact (Finset.mem_sdiff.mp (h2 hZB)).1
      · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hg).1).1
  have hrem_card : J_rem.card = J_K.card + J_ZB.card + J_good.card := by
    rw [hpart_rem, Finset.card_union_of_disjoint hd_KZB_g, Finset.card_union_of_disjoint hd_K_ZB]
  have hJgood_edge : ∀ i ∈ J_good, w.b[i] = 1 ∧
      ∀ l : Fin w.b[i], s(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩) ∈ E_int \ S_int := by
    intro i hi
    have hi_rem := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).1
    have hnotJK := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).2
    have hnotJZB := (Finset.mem_sdiff.mp hi).2
    have hc_notK : cB ⟨i, 0⟩ ∉ w.K_star := fun h => hnotJK (Finset.mem_filter.mpr ⟨hi_rem, Or.inl h⟩)
    have hnotZB : ∀ l : Fin (w.b[i] + 1), cB ⟨i, l⟩ ∉ Z_B := fun l hl =>
      hnotJZB (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hi_rem, hnotJK⟩, l, hl⟩)
    have hl_notK : ∀ l : Fin w.b[i], cB ⟨i, l.succ⟩ ∉ w.K_star := fun l hl =>
      hnotJK (Finset.mem_filter.mpr ⟨hi_rem, Or.inr ⟨hnotZB 0, l, hl⟩⟩)
    have hedge : ∀ l : Fin w.b[i], s(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩) ∈ E_int \ S_int := by
      intro l
      obtain ⟨hH, h0nR, hlnR, hnSe⟩ := hedge_H_of_not_inK i hi_rem l (fun h => hc_notK h.1)
      have h0nZ : cB ⟨i, 0⟩ ∉ Z := fun h => hnotZB 0 (Finset.mem_sdiff.mpr ⟨h, h0nR⟩)
      have hlnZ : cB ⟨i, l.succ⟩ ∉ Z := fun h => hnotZB l.succ (Finset.mem_sdiff.mpr ⟨h, hlnR⟩)
      have hH0 : H₀.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := ⟨hH, h0nZ, hlnZ⟩
      have hnotHits : ¬ ∃ x ∈ w.K_star, x ∈ s(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩) := by
        rintro ⟨x, hxK, hxe⟩
        rcases Sym2.mem_iff.mp hxe with rfl | rfl
        · exact hc_notK hxK
        · exact hl_notK l hxK
      have hmem_Eint : s(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩) ∈ E_int :=
        Finset.mem_sdiff.mpr ⟨mem_edgeFinset.mpr hH0, fun hm => hnotHits (Finset.mem_filter.mp hm).2⟩
      exact Finset.mem_sdiff.mpr ⟨hmem_Eint, fun hm => hnSe (Finset.mem_union_left _ hm)⟩
    have hb1 : w.b[i] = 1 := by
      have hpos : 0 < w.b[i] := w.hb.2.1 _ (List.getElem_mem _)
      have hdeg1 : w.b[i] ≤ H₀.degree (cB ⟨i, 0⟩) := by
        rw [← H₀.card_neighborFinset_eq_degree]
        have hinj : Function.Injective (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩) :=
          fun _ _ heq => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2)
        calc w.b[i] = ((Finset.univ : Finset (Fin w.b[i])).image (fun l => cB ⟨i, l.succ⟩)).card := by
                rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
          _ ≤ (H₀.neighborFinset (cB ⟨i, 0⟩)).card := Finset.card_le_card (fun x hx => by
                rcases Finset.mem_image.mp hx with ⟨l, _, rfl⟩
                exact (mem_neighborFinset ..).mpr (mem_edgeFinset.mp
                  (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hedge l)).1).1))
      have := hH₀_deg (cB ⟨i, 0⟩); omega
    exact ⟨hb1, hedge⟩
  have hJgood_card : J_good.card ≤ E_int.card - S_int.card := by
    let l0 : ∀ i : Fin w.b.length, Fin w.b[i] := fun i => ⟨0, w.hb.2.1 _ (List.getElem_mem _)⟩
    let f : Fin w.b.length → Sym2 (Fin w.N) := fun i => s(cB ⟨i, 0⟩, cB ⟨i, (l0 i).succ⟩)
    have hle : J_good.card ≤ (E_int \ S_int).card := by
      refine Finset.card_le_card_of_injOn f (fun i hi => (hJgood_edge i hi).2 (l0 i))
        (fun i₁ _ i₂ _ heq => ?_)
      have hmem : cB ⟨i₁, 0⟩ ∈ f i₂ := by rw [← heq]; exact Sym2.mem_mk_left ..
      rcases Sym2.mem_iff.mp hmem with h | h <;> exact congrArg Sigma.fst (cB.injective h)
    have hs := Finset.card_sdiff_add_card_eq_card hSint_sub
    omega
  set J_KZ := J_K.filter (fun i => cB ⟨i, 0⟩ ∈ w.K_star ∧ cB ⟨i, 0⟩ ∈ Z_B)
  set J_K0 := J_K \ J_KZ
  let L_out : ∀ i : Fin w.b.length, Finset (Fin w.b[i]) := fun i =>
    Finset.univ.filter (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩ ∉ w.K_star)
  let L_in : ∀ i : Fin w.b.length, Finset (Fin w.b[i]) := fun i =>
    Finset.univ.filter (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩ ∈ w.K_star)
  have hL_part : ∀ i : Fin w.b.length, (L_in i).card + (L_out i).card = w.b[i] := fun i => by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (L_in i))
    have heq : (Finset.univ : Finset (Fin w.b[i])) \ L_in i = L_out i := by
      ext l; simp [L_in, L_out]
    rw [heq, Finset.card_univ, Fintype.card_fin] at h
    omega
  have hJZB_KZ_layer : ∀ h ∈ Finset.Icc 2 w.D,
      (J_ZB.filter (fun i => h ≤ w.b[i])).card + (J_KZ.filter (fun i => h ≤ (L_out i).card)).card ≤ z h :=
    fitBdryL3_hit_ZB_KZ_le_z cB w.K_star Z Z_B z Finset.sdiff_subset J_ZB J_KZ
      (Finset.disjoint_of_subset_right (Finset.filter_subset ..) hd_K_ZB.symm)
      (fun i hi l => by
        have hi1 := (Finset.mem_filter.mp hi).1
        have hi_rem := (Finset.mem_sdiff.mp hi1).1
        have hc_notK : cB ⟨i, 0⟩ ∉ w.K_star := fun hK =>
          (Finset.mem_sdiff.mp hi1).2 (Finset.mem_filter.mpr ⟨hi_rem, Or.inl hK⟩)
        exact (hedge_H_of_not_inK i hi_rem l (fun h' => hc_notK h'.1)).1)
      (fun i hi => (Finset.mem_filter.mp hi).2)
      (fun i hi l hnotK =>
        (hedge_H_of_not_inK i (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1 l (fun h' => hnotK h'.2)).1)
      (fun i hi => (Finset.mem_filter.mp hi).2.2)
      hhit_le_z
  have hST_le_JK : ∑ h ∈ T_fb, (countGe w.b' h - z h) ≤ ∑ i ∈ J_K, effExcessL3 w cB Z_B i := by
    have hper : ∀ h ∈ T_fb, countGe w.b' h - z h ≤
        (J_K0.filter (fun i => h ≤ w.b[i])).card +
        (J_KZ.filter (fun i => (L_out i).card < h ∧ h ≤ w.b[i])).card := fun h hh => by
      have hh2 := (Finset.mem_Icc.mp (hT_sub hh)).1
      have hcg : countGe w.b' h ≤ (J_rem.filter (fun i => h ≤ w.b[i])).card := by
        dsimp only [FitBdryL3.b']
        exact countGe_drop_le_filter_card (w.W₂ + w.X.card) h J_rem
          (by have hblen : w.b'.length = w.b.length - (w.W₂ + w.X.card) := List.length_drop ..; omega)
          w.hb.2.2
      have hsub : J_rem.filter (fun i => h ≤ w.b[i]) ⊆
          (J_K0.filter (fun i => h ≤ w.b[i])) ∪
          (J_KZ.filter (fun i => (L_out i).card < h ∧ h ≤ w.b[i])) ∪
          (J_KZ.filter (fun i => h ≤ (L_out i).card)) ∪
          (J_ZB.filter (fun i => h ≤ w.b[i])) := by
        intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hi_rem, hbi⟩
        rw [hpart_rem] at hi_rem
        rcases Finset.mem_union.mp hi_rem with h1 | hg
        · rcases Finset.mem_union.mp h1 with hK | hZB
          · by_cases hKZ : i ∈ J_KZ
            · by_cases hlt : (L_out i).card < h
              · exact Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hKZ, hlt, hbi⟩)))
              · exact Finset.mem_union_left _
                  (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hKZ, by omega⟩))
            · exact Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hK, hKZ⟩, hbi⟩)))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hZB, hbi⟩)
        · have := (hJgood_edge i hg).1; omega
      have hle_u := le_trans (Finset.card_le_card hsub)
        (le_trans (Finset.card_union_le ..)
          (Nat.add_le_add_right (le_trans (Finset.card_union_le ..)
            (Nat.add_le_add_right (Finset.card_union_le ..) _)) _))
      have hzb := hJZB_KZ_layer h (hT_sub hh)
      omega
    have hsum1 : ∑ h ∈ T_fb, (J_K0.filter (fun i => h ≤ w.b[i])).card ≤ ∑ i ∈ J_K0, (w.b[i] - 1) :=
      sum_filter_le_sum_sub_one w.hb w.D J_K0 T_fb hT_sub
    have hsum2 : ∑ h ∈ T_fb, (J_KZ.filter (fun i => (L_out i).card < h ∧ h ≤ w.b[i])).card ≤
        ∑ i ∈ J_KZ, (L_in i).card := by
      calc ∑ h ∈ T_fb, (J_KZ.filter (fun i => (L_out i).card < h ∧ h ≤ w.b[i])).card
          = ∑ h ∈ T_fb, ∑ i ∈ J_KZ, if (L_out i).card < h ∧ h ≤ w.b[i] then 1 else 0 :=
              Finset.sum_congr rfl fun h _ => Finset.card_filter ..
        _ = ∑ i ∈ J_KZ, ∑ h ∈ T_fb, if (L_out i).card < h ∧ h ≤ w.b[i] then 1 else 0 :=
              Finset.sum_comm
        _ = ∑ i ∈ J_KZ, (T_fb.filter (fun h => (L_out i).card < h ∧ h ≤ w.b[i])).card :=
              Finset.sum_congr rfl fun i _ => (Finset.card_filter ..).symm
        _ ≤ ∑ i ∈ J_KZ, (L_in i).card := Finset.sum_le_sum fun i _ => by
              have hsub : T_fb.filter (fun h => (L_out i).card < h ∧ h ≤ w.b[i]) ⊆
                  Finset.Icc ((L_out i).card + 1) w.b[i] := fun h hh => by
                have := (Finset.mem_filter.mp hh).2; exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
              have hc := Finset.card_le_card hsub
              rw [Nat.card_Icc] at hc
              have hp := hL_part i; omega
    have hJK_split : ∑ i ∈ J_K, effExcessL3 w cB Z_B i =
        (∑ i ∈ J_K0, (w.b[i] - 1)) + ∑ i ∈ J_KZ, (L_in i).card := by
      have hsub_KZ : J_KZ ⊆ J_K := Finset.filter_subset ..
      rw [← Finset.sum_sdiff hsub_KZ]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hnotKZ := (Finset.mem_sdiff.mp hi).2
        have hnot : ¬ (cB ⟨i, 0⟩ ∈ w.K_star ∧ cB ⟨i, 0⟩ ∈ Z_B) := fun h =>
          hnotKZ (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, h⟩)
        dsimp only [effExcessL3]; rw [if_neg hnot]
      · refine Finset.sum_congr rfl fun i hi => ?_
        dsimp only [effExcessL3, L_in]; rw [if_pos (Finset.mem_filter.mp hi).2]
    have htot := Finset.sum_le_sum hper
    rw [Finset.sum_add_distrib] at htot
    omega
  have hstar_bd := fitBdryL3_blue_star_bound w Z Z_R Z_B S_e S_b E_bdry hH₀_deg rfl rfl
    Finset.subset_union_right hSb_sub cB J_rem J_K J_ZB rfl rfl hedge_H_of_not_inK
  clear hJZB_KZ_layer hJgood_edge hedge_H_of_not_inK hH₀_deg hhit_le_z
  omega
lemma fitBdryL3_U_bound (w : FitBdryL3)
    (hs_pos : 1 ≤ w.a'.length)
    (hfit : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    {h : ℕ} (hh2 : 2 ≤ h) :
    countGe w.b' h ≤ (2 * (w.w_star + 1 - w.a'.length) - excessSum w.a') + tauAB w.H 0 (h - 1) := by
  have bound : countGe w.b' h ≤ (w.K_star.card + 1 - (excessSum w.a' + 2 * w.a'.length)) +
      tauAB w.H 0 (h - 1) :=
    iso_tau_bound w.ha w.hb w.hArr w.hK w.hKs₁ (X := w.X) hh2 hs_pos hfit
  have card := w.hK_card
  omega
theorem fitBdryL3_master_of_le_ZH0 (w : FitBdryL3)
    (F : Finset (List ℕ × List ℕ)) (Δ W e_min : ℕ)
    (hD4 : 4 ≤ w.D)
    (he_tot : w.D * Δ + e_min + w.H.edgeSet.ncard ≤ w.G.edgeSet.ncard)
    (hs_pos : 1 ≤ w.a'.length)
    (hfit : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hW1 : layerW F 1 + w.w_star ≤ Δ + w.a'.length + w.b'.length - 1)
    (T_fb : Finset ℕ) (hT_sub : T_fb ⊆ Finset.Icc 2 w.D)
    (hT_fb : ∀ h ∈ T_fb, layerW F h ≤ Δ + (countGe w.b' h - (w.w_star + 1 - w.a'.length)))
    (extra : ℕ → ℕ)
    (hW_extra : W + ∑ h ∈ Finset.Icc 2 w.D \ T_fb, extra h ≤ e_min)
    (hU_fb : ∀ h ∈ Finset.Icc 2 w.D \ T_fb,
      ∃ α β : ℕ, α + β = h - 1 ∧ (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) ∧
        layerW F h ≤ Δ + tauAB w.H α β + extra h)
    (Z : Finset (Fin w.N)) (z : ℕ → ℕ)
    (hH₀_deg : ∀ v : Fin w.N, (deleteVertsEdges w.H Z).degree v ≤ 1)
    (he_peel : (∑ h ∈ Finset.Icc 2 w.D, z h) + Z.card + (deleteVertsEdges w.H Z).edgeSet.ncard ≤
      w.H.edgeSet.ncard)
    (htau_le_z : ∀ h ∈ Finset.Icc 2 w.D, ∀ α β : ℕ,
      α + β = h - 1 → (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) → tauAB w.H α β ≤ z h)
    (hhit_le_z : ∀ (l : List ℕ) (G' : SimpleGraph (Fin w.N)) (c : (starForestL l).Copy G')
      (J : Finset (Fin l.length)),
      (∀ i ∈ J, ∀ j : Fin l[i], w.H.Adj (c ⟨i, 0⟩) (c ⟨i, j.succ⟩)) →
      (∀ i ∈ J, ∃ j : Fin (l[i] + 1), c ⟨i, j⟩ ∈ Z) →
      ∀ h ∈ Finset.Icc 2 w.D, (J.filter (fun i => h ≤ l[i])).card ≤ z h)
    (hs_le_ZH₀ : w.a'.length - 1 ≤ Z.card + (deleteVertsEdges w.H Z).edgeSet.ncard) :
    (∑ h ∈ Finset.Icc 1 w.D, layerW F h) + W ≤ w.G.edgeSet.ncard := by
  have hmain_peel :=
    fitBdryL3_blue_accounting w T_fb hT_sub Z z hH₀_deg hhit_le_z hs_pos hs_le_ZH₀
  set S_T := ∑ h ∈ T_fb, (countGe w.b' h - z h)
  have hT_per : ∀ h ∈ T_fb, 2 * layerW F h ≤ 2 * Δ + 2 * z h + (countGe w.b' h - z h) := fun h hh => by
    have hWh := hT_fb h hh
    have hU := fitBdryL3_U_bound w hs_pos hfit (Finset.mem_Icc.mp (hT_sub hh)).1
    have htau := htau_le_z h (hT_sub hh) 0 (h - 1) (by omega) (Or.inl rfl)
    omega
  have hU_per : ∀ h ∈ Finset.Icc 2 w.D \ T_fb, 2 * layerW F h ≤ 2 * Δ + 2 * z h + 2 * extra h := fun h hh => by
    rcases hU_fb h hh with ⟨α, β, hsum, hzo, hle⟩
    have htau := htau_le_z h (Finset.mem_sdiff.mp hh).1 α β hsum hzo
    omega
  have hsum_Icc2 : ∑ h ∈ Finset.Icc 2 w.D, 2 * layerW F h =
      (∑ h ∈ T_fb, 2 * layerW F h) + (∑ h ∈ Finset.Icc 2 w.D \ T_fb, 2 * layerW F h) := by
    have h1 := Finset.sum_sdiff (f := fun h => 2 * layerW F h) hT_sub; omega
  have hsum_z2 : ∑ h ∈ Finset.Icc 2 w.D, 2 * z h =
      (∑ h ∈ T_fb, 2 * z h) + (∑ h ∈ Finset.Icc 2 w.D \ T_fb, 2 * z h) := by
    have h1 := Finset.sum_sdiff (f := fun h => 2 * z h) hT_sub; omega
  have hsum_2T : ∑ h ∈ T_fb, 2 * layerW F h ≤
      2 * T_fb.card * Δ + (∑ h ∈ T_fb, 2 * z h) + S_T := by
    calc ∑ h ∈ T_fb, 2 * layerW F h
        ≤ ∑ h ∈ T_fb, (2 * Δ + 2 * z h + (countGe w.b' h - z h)) := Finset.sum_le_sum hT_per
      _ = (∑ _ ∈ T_fb, 2 * Δ) + (∑ h ∈ T_fb, 2 * z h) + S_T := by
          simp only [Finset.sum_add_distrib, S_T]
      _ = 2 * T_fb.card * Δ + (∑ h ∈ T_fb, 2 * z h) + S_T := by rw [Finset.sum_const, smul_eq_mul]; ring
  have hsum_2U : ∑ h ∈ Finset.Icc 2 w.D \ T_fb, 2 * layerW F h ≤
      2 * (Finset.Icc 2 w.D \ T_fb).card * Δ + (∑ h ∈ Finset.Icc 2 w.D \ T_fb, 2 * z h) +
      2 * ∑ h ∈ Finset.Icc 2 w.D \ T_fb, extra h := by
    calc ∑ h ∈ Finset.Icc 2 w.D \ T_fb, 2 * layerW F h
        ≤ ∑ h ∈ Finset.Icc 2 w.D \ T_fb, (2 * Δ + 2 * z h + 2 * extra h) := Finset.sum_le_sum hU_per
      _ = (∑ _ ∈ Finset.Icc 2 w.D \ T_fb, 2 * Δ) + (∑ h ∈ Finset.Icc 2 w.D \ T_fb, 2 * z h) +
          ∑ h ∈ Finset.Icc 2 w.D \ T_fb, 2 * extra h := by simp only [Finset.sum_add_distrib]
      _ = 2 * (Finset.Icc 2 w.D \ T_fb).card * Δ + (∑ h ∈ Finset.Icc 2 w.D \ T_fb, 2 * z h) +
          2 * ∑ h ∈ Finset.Icc 2 w.D \ T_fb, extra h := by
          rw [Finset.sum_const, smul_eq_mul, Finset.mul_sum]; ring
  have hcard_TU : T_fb.card + (Finset.Icc 2 w.D \ T_fb).card = w.D - 1 := by
    have := Finset.card_sdiff_add_card_eq_card hT_sub; rw [Nat.card_Icc] at this; omega
  have hsum_1D : ∑ h ∈ Finset.Icc 1 w.D, 2 * layerW F h =
      2 * layerW F 1 + ∑ h ∈ Finset.Icc 2 w.D, 2 * layerW F h := by
    have h1 : Finset.Icc 1 w.D = insert 1 (Finset.Icc 2 w.D) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp)]
  have h2sum_eq : ∑ h ∈ Finset.Icc 1 w.D, 2 * layerW F h = 2 * ∑ h ∈ Finset.Icc 1 w.D, layerW F h :=
    (Finset.mul_sum ..).symm
  have h2z_eq : ∑ h ∈ Finset.Icc 2 w.D, 2 * z h = 2 * ∑ h ∈ Finset.Icc 2 w.D, z h :=
    (Finset.mul_sum ..).symm
  have hD_Δ : 2 * Δ + 2 * T_fb.card * Δ + 2 * (Finset.Icc 2 w.D \ T_fb).card * Δ =
      2 * (w.D * Δ) := by
    have : 1 + T_fb.card + (Finset.Icc 2 w.D \ T_fb).card = w.D := by omega
    calc 2 * Δ + 2 * T_fb.card * Δ + 2 * (Finset.Icc 2 w.D \ T_fb).card * Δ
        = 2 * ((1 + T_fb.card + (Finset.Icc 2 w.D \ T_fb).card) * Δ) := by ring
      _ = 2 * (w.D * Δ) := by rw [this]
  clear hT_per hU_per hH₀_deg htau_le_z hhit_le_z hT_fb hU_fb
  omega
theorem fitBdryL3_master_oneFit_close (w : FitBdryL3)
    (F : Finset (List ℕ × List ℕ)) (Δ W e_min : ℕ)
    (hD4 : 4 ≤ w.D) (hW_le : W ≤ e_min)
    (he_tot : w.D * Δ + e_min + w.H.edgeSet.ncard ≤ w.G.edgeSet.ncard)
    (hdegH : ∀ v : Fin w.N, w.H.degree v ≤ w.D - 1)
    (hs_pos : 1 ≤ w.a'.length)
    (hfit : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hb_notfit : w.K_star.card < 2 * w.b'.length + excessSum w.b')
    (hW1 : layerW F 1 + w.w_star ≤ Δ + w.a'.length + w.b'.length - 1)
    (T_fb : Finset ℕ) (hT_sub : T_fb ⊆ Finset.Icc 2 w.D)
    (hT_fb : ∀ h ∈ T_fb, layerW F h ≤ Δ + (countGe w.b' h - (w.w_star + 1 - w.a'.length)))
    (hU_fb : ∀ h ∈ Finset.Icc 2 w.D \ T_fb,
      ∃ α β : ℕ, α + β = h - 1 ∧ (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) ∧
        layerW F h ≤ Δ + tauAB w.H α β) :
    (∑ h ∈ Finset.Icc 1 w.D, layerW F h) + W ≤ w.G.edgeSet.ncard := by
  obtain ⟨Z, z, hH₀_deg, _hZ_ge2, he_peel, htau_le_z, hhit_le_z⟩ :=
    peel_deg_gt_1_layers (by omega : 2 ≤ w.D) w.H hdegH
  exact fitBdryL3_master_of_le_ZH0 w F Δ W e_min hD4 he_tot hs_pos hfit hW1
    T_fb hT_sub hT_fb (fun _ => 0) (by simpa using hW_le)
    (fun h hh => by rcases hU_fb h hh with ⟨α, β, h1, h2, h3⟩; exact ⟨α, β, h1, h2, by omega⟩)
    Z z hH₀_deg (by omega) htau_le_z hhit_le_z
    (fitBdryL3_notfit_implies_s_le_ZH₀ w hs_pos hb_notfit Z)
lemma fitBdryL3_bothFit_edge_bound (w : FitBdryL3)
    (_hs_pos : 1 ≤ w.a'.length) (hs_le : w.a'.length ≤ w.w_star)
    (Z : Finset (Fin w.N))
    (hlt : Z.card + (deleteVertsEdges w.H Z).edgeSet.ncard < w.a'.length - 1) :
    2 * w.b'.length + excessSum w.b' + w.a'.length ≤
      w.K_star.card + 1 + Z.card + (deleteVertsEdges w.H Z).edgeSet.ncard := by
  have bound := matchingNum_le_card_add_residual_edges w.H Z
  by_cases pos : 1 ≤ w.b'.length
  · have nu : matchingNum w.H < w.a'.length := by omega
    have fit : excessSum w.b' + 2 * w.b'.length + w.a'.length ≤
        w.K_star.card + 1 + matchingNum w.H :=
      (nu_vertex_isolation_symm w.ha w.hb w.hArr w.hK w.hKs₁ (X := w.X) pos nu).1
    omega
  · have nil : w.b' = [] := List.length_eq_zero_iff.mp (by omega)
    have card := w.hK_card
    have zero : excessSum [] = 0 := Finset.sum_eq_zero fun i _ => Fin.elim0 i
    simp only [nil, List.length_nil, Nat.mul_zero, zero, Nat.zero_add]
    omega
theorem fitBdryL3_maxcut_bound (w : FitBdryL3) (hD : 3 ≤ w.D)
    (hs_pos : 1 ≤ w.a'.length) (hs_le : w.a'.length ≤ w.w_star)
    {h : ℕ} (hh2 : 2 ≤ h) (h2h : w.D < 2 * h)
    (hGdeg : ∀ v ∈ w.K_star, w.G.degree v ≤ w.D) :
    countGe w.b' h ≤
      (w.w_star + 1 - w.a'.length) + w.b_star / (2 * h - w.D) + tauAB w.H 0 (h - 1) := by
  have hKcard : w.K_star.card = 2 * w.w_star + 1 := by
    have := oddDegDComp_card_eq (w.hcomp w.K_star w.hK); dsimp only [FitBdryL3.w_star]; omega
  obtain ⟨B, hB_sub, hB_le_w, hdeg⟩ := exists_maxCut_half_both w.G w.K_star
  rw [hKcard] at hB_le_w
  let A := w.K_star \ B
  have hdegA_le (v : Fin w.N) (hv : v ∈ A) : 2 * degIn w.G A v ≤ degIn w.G w.K_star v := by
    have ⟨hvK, hvB⟩ := Finset.mem_sdiff.mp hv
    simpa only [if_neg hvB] using hdeg v hvK
  have hdegB_le (v : Fin w.N) (hv : v ∈ B) : 2 * degIn w.G B v ≤ degIn w.G w.K_star v := by
    simpa only [if_pos hv] using hdeg v (hB_sub hv)
  set k_U := B.card - min B.card (w.a'.length - 1)
  obtain ⟨U, hUB, hUcard⟩ := Finset.exists_subset_card_eq (show k_U ≤ B.card by omega)
  set B' := B \ U
  have hB'_card : B'.card ≤ w.a'.length - 1 := by
    have := Finset.card_sdiff_add_card_eq_card hUB; dsimp only [B', k_U] at *; omega
  let R : SimpleGraph (Fin w.N) := {
    Adj := fun u v =>
      (w.G.Adj u v ∧ ∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K) ∨
      (w.G.Adj u v ∧ ((u ∈ A ∧ v ∈ B') ∨ (u ∈ B' ∧ v ∈ A)))
    symm := ⟨fun u v h => by
      rcases h with ⟨h1, K, hK, hu, hv⟩ | ⟨h1, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
      · exact Or.inl ⟨h1.symm, K, hK, hv, hu⟩
      · exact Or.inr ⟨h1.symm, Or.inr ⟨hv, hu⟩⟩
      · exact Or.inr ⟨h1.symm, Or.inl ⟨hv, hu⟩⟩⟩
    loopless := ⟨fun x h => by
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact w.G.loopless.irrefl x h1
      · exact w.G.loopless.irrefl x h1⟩
  }
  have hR_le : R ≤ w.G := fun _ _ h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1
  have hnoR : ¬ Nonempty ((starForestL w.a).Copy R) := by
    intro ⟨cR⟩
    let J_K1 := Finset.univ.filter (fun i : Fin w.a.length =>
      ∃ K ∈ w.Ks₁, ∃ l : Fin w.a[i], cR ⟨i, 0⟩ ∈ K ∧ cR ⟨i, l.succ⟩ ∈ K)
    let J_B' := Finset.univ.filter (fun i : Fin w.a.length =>
      ∃ l : Fin (w.a[i] + 1), cR ⟨i, l⟩ ∈ B')
    have hcov : (Finset.univ : Finset (Fin w.a.length)) ⊆ J_K1 ∪ J_B' := by
      intro i _
      let l0 : Fin w.a[i] := ⟨0, w.ha.2.1 _ (List.getElem_mem _)⟩
      rcases cR.toHom.map_rel (starForest_adj_center_leaf (s := w.a.length) (n := fun r => w.a[r]) i l0) with
        ⟨_, K, hK, h0, hl⟩ | ⟨_, ⟨_, hl⟩ | ⟨h0, _⟩⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, l0, h0, hl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l0.succ, hl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h0⟩)
    have hJK1 : J_K1.card ≤ w.W₁ := by
      let subR : SimpleGraph (Fin w.N) := {
        Adj := fun u v => w.G.Adj u v ∧ ∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K
        symm := ⟨fun _ _ ⟨h1, K, hK, hu, hv⟩ => ⟨h1.symm, K, hK, hv, hu⟩⟩
        loopless := ⟨fun x h => w.G.loopless.irrefl x h.1⟩
      }
      have hle := star_absorb_le_half_sum (R_K := subR) cR (fun _ _ h => h.2)
      refine le_trans (Finset.card_le_card (fun i hi => ?_)) hle
      simp only [J_K1, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rcases hi with ⟨K, hK, l, h0, hl⟩
      exact ⟨l, hR_le (cR.toHom.map_rel (starForest_adj_center_leaf (s := w.a.length) (n := fun r => w.a[r]) i l)),
        K, hK, h0, hl⟩
    have hJB' : J_B'.card ≤ B'.card := stars_touching_le_card cR B'
    have h1 := Finset.card_le_card hcov
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    have h2 := Finset.card_union_le J_K1 J_B'
    have hslen : w.a'.length = w.a.length - w.W₁ := List.length_drop ..
    omega
  obtain ⟨cB⟩ := (w.hArr R hR_le).resolve_left hnoR
  let J_X := Finset.univ.filter (fun i : Fin w.b.length => ∃ l : Fin (w.b[i] + 1), cB ⟨i, l⟩ ∈ w.X)
  let J_K2 := Finset.univ.filter (fun i : Fin w.b.length =>
    ∃ K ∈ w.Ks₂, ∃ l : Fin w.b[i], cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, l.succ⟩ ∈ K)
  set J_rem := Finset.univ \ (J_X ∪ J_K2)
  have hJX : J_X.card ≤ w.X.card := stars_touching_le_card cB w.X
  have hJK2 : J_K2.card ≤ w.W₂ := by
    let subB : SimpleGraph (Fin w.N) := {
      Adj := fun u v => w.G.Adj u v ∧ ∃ K ∈ w.Ks₂, u ∈ K ∧ v ∈ K
      symm := ⟨fun _ _ ⟨h1, K, hK, hu, hv⟩ => ⟨h1.symm, K, hK, hv, hu⟩⟩
      loopless := ⟨fun x h => w.G.loopless.irrefl x h.1⟩
    }
    have hle := star_absorb_le_half_sum (R_K := subB) cB (fun _ _ h => h.2)
    refine le_trans (Finset.card_le_card (fun i hi => ?_)) hle
    simp only [J_K2, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rcases hi with ⟨K, hK, l, h0, hl⟩
    exact ⟨l, (cB.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l)).1,
      K, hK, h0, hl⟩
  have hJrem_ge : w.b'.length ≤ J_rem.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (J_X ∪ J_K2))
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    have h2 := Finset.card_union_le J_X J_K2
    have hbl : w.b'.length = w.b.length - (w.W₂ + w.X.card) := List.length_drop ..
    dsimp only [J_rem]; omega
  have hcg : countGe w.b' h ≤ (J_rem.filter (fun i => h ≤ w.b[i])).card := by
    dsimp only [FitBdryL3.b']
    exact countGe_drop_le_filter_card (w.W₂ + w.X.card) h J_rem
      (by have hbl : w.b'.length = w.b.length - (w.W₂ + w.X.card) := List.length_drop ..; omega)
      w.hb.2.2
  set J_all := J_rem.filter (fun i => h ≤ w.b[i])
  set J_U := J_all.filter (fun i => ∃ l : Fin (w.b[i] + 1), cB ⟨i, l⟩ ∈ U)
  set J_noU := J_all \ J_U
  set J_mix := J_noU.filter (fun i => cB ⟨i, 0⟩ ∈ w.K_star)
  set J_H := J_noU \ J_mix
  have hJU_le : J_U.card ≤ w.w_star + 1 - w.a'.length := by
    have h1 : J_U.card ≤ U.card := by
      refine le_trans (Finset.card_le_card (fun i hi => ?_)) (stars_touching_le_card cB U)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    omega
  have hJmix_le : J_mix.card ≤ w.b_star / (2 * h - w.D) := by
    have hper : ∀ i ∈ J_mix, 2 * h - w.D ≤ (delIntEdgesList w.G w.Ks).degree (cB ⟨i, 0⟩) := by
      intro i hi
      have hi_noU := (Finset.mem_filter.mp hi).1
      have hi_K := (Finset.mem_filter.mp hi).2
      have hi_all := (Finset.mem_sdiff.mp hi_noU).1
      have hi_rem := (Finset.mem_filter.mp hi_all).1
      have hbi : h ≤ w.b[i] := (Finset.mem_filter.mp hi_all).2
      have hnotU : ∀ l : Fin (w.b[i] + 1), cB ⟨i, l⟩ ∉ U := fun l hm =>
        (Finset.mem_sdiff.mp hi_noU).2 (Finset.mem_filter.mpr ⟨hi_all, l, hm⟩)
      have hnotu := (Finset.mem_sdiff.mp hi_rem).2
      have hnotX : ∀ l : Fin (w.b[i] + 1), cB ⟨i, l⟩ ∉ w.X := fun l hm =>
        hnotu (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hm⟩))
      have hnotK2 : ∀ K ∈ w.Ks₂, ∀ l : Fin w.b[i], ¬ (cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, l.succ⟩ ∈ K) :=
        fun K hK l h' => hnotu (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, l, h'⟩))
      set v := cB ⟨i, 0⟩
      let L_in := (Finset.univ : Finset (Fin w.b[i])).filter (fun l => cB ⟨i, l.succ⟩ ∈ w.K_star)
      let L_out := (Finset.univ : Finset (Fin w.b[i])) \ L_in
      have hinj_l : Function.Injective (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩) := fun _ _ heq =>
        Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2)
      have hLout_le : L_out.card ≤ (delIntEdgesList w.G w.Ks).degree v := by
        rw [← (delIntEdgesList w.G w.Ks).card_neighborFinset_eq_degree]
        calc L_out.card = (L_out.image (fun l => cB ⟨i, l.succ⟩)).card :=
              (Finset.card_image_of_injective _ hinj_l).symm
          _ ≤ ((delIntEdgesList w.G w.Ks).neighborFinset v).card := Finset.card_le_card fun y hy => by
              rcases Finset.mem_image.mp hy with ⟨l, hl, rfl⟩
              rw [mem_neighborFinset]
              have hnotK : cB ⟨i, l.succ⟩ ∉ w.K_star := fun hK =>
                (Finset.mem_sdiff.mp hl).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK⟩)
              have hBadj := cB.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l)
              rcases gapSplit_edge_cover w.hK w.hKs₁ (X := w.X) hBadj.1 with
                ⟨K, hK1, h0, hl'⟩ | ⟨_, hl'⟩ | ⟨K, hK2, h0, hl'⟩ | hX | hH
              · exact absurd (Or.inl ⟨hBadj.1, K, hK1, h0, hl'⟩) hBadj.2
              · exact absurd hl' hnotK
              · exact absurd ⟨h0, hl'⟩ (hnotK2 K hK2 l)
              · rcases hX with h0 | hl'
                · exact absurd h0 (hnotX 0)
                · exact absurd hl' (hnotX l.succ)
              · exact hH.1
      have h2Lin_le : 2 * L_in.card ≤ (w.K_star.filter (fun u => w.G.Adj v u)).card := by
        by_cases hvA : v ∈ A
        · refine le_trans (Nat.mul_le_mul_left 2 ?_) (hdegA_le v hvA)
          calc L_in.card = (L_in.image (fun l => cB ⟨i, l.succ⟩)).card :=
                (Finset.card_image_of_injective _ hinj_l).symm
            _ ≤ (A.filter (fun u => w.G.Adj v u)).card := Finset.card_le_card fun y hy => by
                rcases Finset.mem_image.mp hy with ⟨l, hl, rfl⟩
                have hBadj := cB.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l)
                have hyK : cB ⟨i, l.succ⟩ ∈ w.K_star := (Finset.mem_filter.mp hl).2
                refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hyK, fun hyB => ?_⟩, hBadj.1⟩
                have hyB' : cB ⟨i, l.succ⟩ ∈ B' := Finset.mem_sdiff.mpr ⟨hyB, hnotU l.succ⟩
                exact hBadj.2 (Or.inr ⟨hBadj.1, Or.inl ⟨hvA, hyB'⟩⟩)
        · have hvB : v ∈ B := by
            by_contra hnotB; exact hvA (Finset.mem_sdiff.mpr ⟨hi_K, hnotB⟩)
          have hvB' : v ∈ B' := Finset.mem_sdiff.mpr ⟨hvB, hnotU 0⟩
          refine le_trans (Nat.mul_le_mul_left 2 ?_) (hdegB_le v hvB)
          calc L_in.card = (L_in.image (fun l => cB ⟨i, l.succ⟩)).card :=
                (Finset.card_image_of_injective _ hinj_l).symm
            _ ≤ (B.filter (fun u => w.G.Adj v u)).card := Finset.card_le_card fun y hy => by
                rcases Finset.mem_image.mp hy with ⟨l, hl, rfl⟩
                have hBadj := cB.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l)
                have hyK : cB ⟨i, l.succ⟩ ∈ w.K_star := (Finset.mem_filter.mp hl).2
                refine Finset.mem_filter.mpr ⟨?_, hBadj.1⟩
                by_contra hnotB
                have hyA : cB ⟨i, l.succ⟩ ∈ A := Finset.mem_sdiff.mpr ⟨hyK, hnotB⟩
                exact hBadj.2 (Or.inr ⟨hBadj.1, Or.inr ⟨hvB', hyA⟩⟩)
      have hdeg_split : (w.K_star.filter (fun u => w.G.Adj v u)).card +
          (delIntEdgesList w.G w.Ks).degree v ≤ w.D := by
        have hdisj : Disjoint (w.K_star.filter (fun u => w.G.Adj v u))
            ((delIntEdgesList w.G w.Ks).neighborFinset v) := by
          rw [Finset.disjoint_left]; intro u hu1 hu2
          have huK := (Finset.mem_filter.mp hu1).1
          have hadj := (mem_neighborFinset ..).mp hu2
          exact ((delIntEdgesList_adj_iff w.G w.Ks v u).mp hadj).2 w.K_star w.hK ⟨hi_K, huK⟩
        have hsub : w.K_star.filter (fun u => w.G.Adj v u) ∪
            (delIntEdgesList w.G w.Ks).neighborFinset v ⊆ w.G.neighborFinset v := by
          intro u hu; rw [mem_neighborFinset]
          rcases Finset.mem_union.mp hu with h1 | h2
          · exact (Finset.mem_filter.mp h1).2
          · exact ((delIntEdgesList_adj_iff w.G w.Ks v u).mp ((mem_neighborFinset ..).mp h2)).1
        have hc := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj, (delIntEdgesList w.G w.Ks).card_neighborFinset_eq_degree,
          w.G.card_neighborFinset_eq_degree] at hc
        have := hGdeg v hi_K; omega
      have hLpart := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset
        (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩ ∈ w.K_star) Finset.univ)
      simp only [Finset.card_univ, Fintype.card_fin] at hLpart
      dsimp only [L_out, L_in] at hLout_le h2Lin_le hLpart
      omega
    have hmul : (2 * h - w.D) * J_mix.card ≤ w.b_star := by
      have hinj_c : Function.Injective (fun i : Fin w.b.length => cB ⟨i, 0⟩) :=
        fun _ _ heq => (Sigma.ext_iff.mp (cB.injective heq)).1
      calc (2 * h - w.D) * J_mix.card
          = ∑ _i ∈ J_mix, (2 * h - w.D) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ i ∈ J_mix, (delIntEdgesList w.G w.Ks).degree (cB ⟨i, 0⟩) := Finset.sum_le_sum hper
        _ = ∑ v ∈ J_mix.image (fun i => cB ⟨i, 0⟩), (delIntEdgesList w.G w.Ks).degree v := by
              rw [Finset.sum_image (fun _ _ _ _ heq => hinj_c heq)]
        _ ≤ ∑ v ∈ w.K_star, (delIntEdgesList w.G w.Ks).degree v :=
              Finset.sum_le_sum_of_subset fun v hv => by
                rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
                exact (Finset.mem_filter.mp hi).2
        _ ≤ w.b_star :=
              sum_degree_delIntEdgesList_le_bdryDef w.hK ((w.hcomp w.K_star w.hK).toSmallBdryComp_one (by omega))
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hmul)
  have hJH_le : J_H.card ≤ tauAB w.H 0 (h - 1) := by
    have hsub_H : ∀ i ∈ J_H, ∀ l : Fin w.b[i], w.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := by
      intro i hi l
      have hi_noU := (Finset.mem_sdiff.mp hi).1
      have hi_notK : cB ⟨i, 0⟩ ∉ w.K_star := fun hK =>
        (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨hi_noU, hK⟩)
      have hi_all := (Finset.mem_sdiff.mp hi_noU).1
      have hi_rem := (Finset.mem_filter.mp hi_all).1
      have hnotu := (Finset.mem_sdiff.mp hi_rem).2
      have hnotX : ∀ l' : Fin (w.b[i] + 1), cB ⟨i, l'⟩ ∉ w.X := fun l' hm =>
        hnotu (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l', hm⟩))
      have hnotK2 : ∀ K ∈ w.Ks₂, ∀ l' : Fin w.b[i], ¬ (cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, l'.succ⟩ ∈ K) :=
        fun K hK l' h' => hnotu (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, l', h'⟩))
      have hBadj := cB.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l)
      rcases gapSplit_edge_cover w.hK w.hKs₁ (X := w.X) hBadj.1 with
        ⟨K, hK1, h0, hl'⟩ | ⟨h0, _⟩ | ⟨K, hK2, h0, hl'⟩ | hX | hH
      · exact absurd (Or.inl ⟨hBadj.1, K, hK1, h0, hl'⟩) hBadj.2
      · exact absurd h0 hi_notK
      · exact absurd ⟨h0, hl'⟩ (hnotK2 K hK2 l)
      · rcases hX with h0 | hl'
        · exact absurd h0 (hnotX 0)
        · exact absurd hl' (hnotX l.succ)
      · exact hH
    have hdeg_ge : ∀ i ∈ J_H, h ≤ w.b[i] := fun i hi =>
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).1).2
    obtain ⟨U_tau, ⟨R_tau, _, hR_deg, hB_deg⟩, hU_tau_card⟩ := exists_min_tauAB w.H 0 (h - 1)
    have hhit : ∀ i ∈ J_H, ∃ j : Fin (w.b[i] + 1), cB ⟨i, j⟩ ∈ U_tau := fun i hi => by
      by_contra hall; push Not at hall
      have hsub : (Finset.univ : Finset (Fin w.b[i])).image (fun j => cB ⟨i, j.succ⟩) ⊆
          (deleteVertsEdges w.H U_tau \ R_tau).neighborFinset (cB ⟨i, 0⟩) := by
        intro y hy; rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
        rw [mem_neighborFinset]
        refine ⟨⟨hsub_H i hi j, hall 0, hall j.succ⟩, fun hR => ?_⟩
        have hdeg0 := hR_deg (cB ⟨i, 0⟩)
        have hpos : 0 < R_tau.degree (cB ⟨i, 0⟩) := by
          rw [← R_tau.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨_, (mem_neighborFinset ..).mpr hR⟩
        omega
      have hc := Finset.card_le_card hsub
      have hinj_l : Function.Injective (fun j : Fin w.b[i] => cB ⟨i, j.succ⟩) := fun _ _ heq =>
        Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2)
      rw [Finset.card_image_of_injective _ hinj_l,
        Finset.card_univ, Fintype.card_fin, (deleteVertsEdges w.H U_tau \ R_tau).card_neighborFinset_eq_degree] at hc
      have hdegB := hB_deg (cB ⟨i, 0⟩); have hbi := hdeg_ge i hi; omega
    have hle_U : J_H.card ≤ U_tau.card := by
      refine le_trans (Finset.card_le_card (fun i hi => ?_)) (stars_touching_le_card cB U_tau)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhit i hi⟩
    omega
  have hpart1 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset
    (fun i => ∃ l : Fin (w.b[i] + 1), cB ⟨i, l⟩ ∈ U) J_all)
  have hpart2 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset
    (fun i => cB ⟨i, 0⟩ ∈ w.K_star) J_noU)
  dsimp only [J_all, J_U, J_noU, J_mix, J_H] at hcg hJU_le hJmix_le hJH_le hpart1 hpart2 ⊢
  omega
theorem fitBdryL3_bothFit_thm33_close (w : FitBdryL3)
    (F : Finset (List ℕ × List ℕ)) (Δ e : ℕ)
    (hs_pos : 1 ≤ w.a'.length) (ht_pos : 1 ≤ w.b'.length)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hfitB : excessSum w.b' + 2 * w.b'.length ≤ w.K_star.card)
    (hst : w.w_star + 2 ≤ w.a'.length + w.b'.length)
    (hSa_e : w.a'.sum + w.a'.length + w.b'.length ≤ w.K_star.card + 1 + e)
    (hSb_e : w.b'.sum + w.a'.length + w.b'.length ≤ w.K_star.card + 1 + e)
    (u v : ℕ → ℕ)
    (huv : ∀ h ∈ Finset.Icc 1 w.D, 1 ≤ u h ∧ 1 ≤ v h ∧ u h + v h = h + 1 ∧
      layerW F h + w.w_star + 1 ≤ Δ + countGe w.a' (u h) + countGe w.b' (v h))
    (hu_ne1 : ∃ h ∈ Finset.Icc 1 w.D, 2 ≤ u h)
    (hv_ne1 : ∃ h ∈ Finset.Icc 1 w.D, 2 ≤ v h) :
    ∑ h ∈ Finset.Icc 1 w.D, layerW F h ≤ w.D * Δ + e := by
  have validA := isValidSeq_drop w.ha w.W₁ (by
    have : w.a'.length = w.a.length - w.W₁ := List.length_drop ..; omega)
  have validB := isValidSeq_drop w.hb (w.W₂ + w.X.card) (by
    have : w.b'.length = w.b.length - (w.W₂ + w.X.card) := List.length_drop ..; omega)
  have sumA := list_sum_eq_len_add_excessSum validA
  have sumB := list_sum_eq_len_add_excessSum validB
  change w.a'.sum = w.a'.length + excessSum w.a' at sumA
  change w.b'.sum = w.b'.length + excessSum w.b' at sumB
  have card := w.hK_card
  obtain ⟨r, hr, hur⟩ := hu_ne1
  obtain ⟨s, hs, hvs⟩ := hv_ne1
  have bound := fitBdry_sum_chosen_rows w.hD Subset.rfl huv
    ⟨r, hr, fun _ => by omega⟩ ⟨s, hs, fun _ => by omega⟩
    (by omega) (by omega) hst (by omega) (by omega) (e := e) (by omega) (by omega)
  have large : ¬ w.D ≤ 2 := by have := w.hD; omega
  simp [Nat.card_Icc, large] at bound
  omega
end Erdos561
end Mod350
section Mod351
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma shiftFam_btop2_interior_bounds {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    {a_top b_top : List ℕ} (htop : (a_top, b_top) ∈ shiftFam n m d S 0)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ htop).2) = 2)
    {a b : List ℕ} (hmem : (a, b) ∈ shiftFam n m d S 0)
    {u v : ℕ} (ha_pos : 1 ≤ countGe a u) (hb_pos : 1 ≤ countGe b v) :
    (v = 2 → countGe b 2 ≤ countGe b_top 2 ∨
      countGe a u + countGe b 2 - 1 ≤ countGe a_top u + countGe b_top 2 - 1) ∧
    (3 ≤ v → countGe a u + countGe b v - 1 ≤ countGe a_top u - 1) := by
  have hval_top := isValidFam_shiftFam hn hm d S 0 (a_top, b_top) htop
  rcases mem_shiftFam_iff.mp htop with ⟨_, x₀, hx₀S, c₀, hc₀, ha_top_eq, hb_top_eq⟩
  have hc₀' : c₀ = 0 := Nat.le_zero.mp hc₀; subst hc₀'
  simp only [Nat.sub_zero] at ha_top_eq hb_top_eq
  rw [dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))] at ha_top_eq
  rw [dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))] at hb_top_eq
  rcases mem_shiftFam_iff.mp hmem with ⟨_, x, hxS, c, hc0, ha_eq, hb_eq⟩
  have hc' : c = 0 := Nat.le_zero.mp hc0; subst hc'
  simp only [Nat.sub_zero] at ha_eq hb_eq
  rw [dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))] at ha_eq
  rw [dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))] at hb_eq
  have hx₀d : x₀ ≤ d := hS x₀ hx₀S
  have hxd : x ≤ d := hS x hxS
  have hcg_a : countGe a u = countGe n u - x := by
    rw [ha_eq]; exact ns_countGe_drop_antitone hn.2.2 x u
  have hcg_atop : countGe a_top u = countGe n u - x₀ := by
    rw [ha_top_eq]; exact ns_countGe_drop_antitone hn.2.2 x₀ u
  have hcg_b : countGe b v = countGe m v - (d - x) := by
    rw [hb_eq]; exact ns_countGe_drop_antitone hm.2.2 (d - x) v
  have hcg_btop2 : countGe b_top 2 = countGe m 2 - (d - x₀) := by
    rw [hb_top_eq]; exact ns_countGe_drop_antitone hm.2.2 (d - x₀) 2
  have hcg_btop3 : ∀ v' : ℕ, 3 ≤ v' → countGe b_top v' = 0 := fun v' hv' => by
    by_contra hne
    have hpos : 0 < countGe b_top v' := Nat.pos_of_ne_zero hne
    have h0 := (getElem_ge_iff_lt_countGe hval_top.2.2.2 (isValidSeq_length_pos hval_top.2) v').mpr hpos
    dsimp only at h0; omega
  constructor
  · intro hv2; subst hv2
    by_cases hle : x ≤ x₀
    · left; omega
    · right; omega
  · intro hv3
    have h0 : countGe b_top v = 0 := hcg_btop3 v hv3
    have hcg_btopv : countGe b_top v = countGe m v - (d - x₀) := by
      rw [hb_top_eq]; exact ns_countGe_drop_antitone hm.2.2 (d - x₀) v
    omega
theorem fitBdryL3_master_oneFit_red_close {N D : ℕ} (hD4 : 4 ≤ D)
    {G : SimpleGraph (Fin N)}
    (Ks : List (Finset (Fin N)))
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (X : Finset (Fin N))
    (K_star : Finset (Fin N)) (hK : K_star ∈ Ks)
    (Ks₁ : Finset (Finset (Fin N))) (hKs₁_sub : Ks₁ ⊆ Ks.toFinset.erase K_star)
    (a b : List ℕ) (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    (F : Finset (List ℕ × List ℕ)) (Δ W e_min : ℕ)
    (hW_le : W ≤ e_min)
    (he_tot : D * Δ + e_min + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤ G.edgeSet.ncard)
    (hdegH : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    (ht_pos : 1 ≤ (b.drop (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2)).length)
    (hfitB : excessSum (b.drop (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2)) +
      2 * (b.drop (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2)).length ≤ K_star.card)
    (ha_notfit : K_star.card <
      2 * (a.drop ((∑ K ∈ Ks₁, K.card / 2) + X.card)).length +
      excessSum (a.drop ((∑ K ∈ Ks₁, K.card / 2) + X.card)))
    (hW1 : layerW F 1 + K_star.card / 2 ≤ Δ +
      (b.drop (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2)).length +
      (a.drop ((∑ K ∈ Ks₁, K.card / 2) + X.card)).length - 1)
    (T_fb : Finset ℕ) (hT_sub : T_fb ⊆ Finset.Icc 2 D)
    (hT_fb : ∀ h ∈ T_fb, layerW F h ≤ Δ +
      (countGe (a.drop ((∑ K ∈ Ks₁, K.card / 2) + X.card)) h -
        (K_star.card / 2 + 1 - (b.drop (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2)).length)))
    (hU_fb : ∀ h ∈ Finset.Icc 2 D \ T_fb,
      ∃ α β : ℕ, α + β = h - 1 ∧ (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) ∧
        layerW F h ≤ Δ + tauAB (deleteVertsEdges (delIntEdgesList G Ks) X) α β) :
    (∑ h ∈ Finset.Icc 1 D, layerW F h) + W ≤ G.edgeSet.ncard := by
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  have hKs₂_sub : Ks₂ ⊆ Ks.toFinset.erase K_star := Finset.sdiff_subset
  have hKs₁_eq : (Ks.toFinset.erase K_star) \ Ks₂ = Ks₁ := Finset.sdiff_sdiff_eq_self hKs₁_sub
  let w_sw : FitBdryL3 := {
    N := N, D := D, hD := by omega, G := G, Ks := Ks, hcomp := hcomp,
    X := X, K_star := K_star, hK := hK, Ks₁ := Ks₂, hKs₁ := hKs₂_sub,
    a := b, b := a, ha := hb, hb := ha, hArr := arrows_swap hArr
  }
  have hW₂_sw : w_sw.W₂ = ∑ K ∈ Ks₁, K.card / 2 := by
    dsimp only [w_sw, FitBdryL3.W₂, FitBdryL3.Ks₂]; rw [hKs₁_eq]
  have ha'_sw : w_sw.a' = b.drop (∑ K ∈ Ks₂, K.card / 2) := rfl
  have hb'_sw : w_sw.b' = a.drop ((∑ K ∈ Ks₁, K.card / 2) + X.card) := by
    dsimp only [w_sw, FitBdryL3.b']; rw [hW₂_sw]
  refine fitBdryL3_master_oneFit_close w_sw F Δ W e_min hD4 hW_le he_tot hdegH
    (ha'_sw ▸ ht_pos) (ha'_sw ▸ hfitB) (hb'_sw ▸ ha_notfit) (ha'_sw ▸ hb'_sw ▸ hW1)
    T_fb hT_sub (fun h hh => ha'_sw ▸ hb'_sw ▸ hT_fb h hh) hU_fb
lemma shiftFam_uv_le_of_mem {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    {a b a₁ b₁ : List ℕ}
    (hmem : (a, b) ∈ shiftFam n m d S 0) (hmem₁ : (a₁, b₁) ∈ shiftFam n m d S 0)
    {u v : ℕ} (ha₁ : 1 ≤ countGe a₁ u) (hb₁ : 1 ≤ countGe b₁ v) :
    countGe a₁ u + countGe b₁ v - 1 ≤ countGe a u + countGe b v - 1 := by
  rcases mem_shiftFam_iff.mp hmem with ⟨_, x, hxS, c, hc, ha_eq, hb_eq⟩
  have hc0 : c = 0 := Nat.le_zero.mp hc; subst hc0
  simp only [Nat.sub_zero] at ha_eq hb_eq
  rw [dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))] at ha_eq
  rw [dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))] at hb_eq
  rcases mem_shiftFam_iff.mp hmem₁ with ⟨_, x₁, hx₁S, c₁, hc₁, ha₁_eq, hb₁_eq⟩
  have hc₁0 : c₁ = 0 := Nat.le_zero.mp hc₁; subst hc₁0
  simp only [Nat.sub_zero] at ha₁_eq hb₁_eq
  rw [dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))] at ha₁_eq
  rw [dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))] at hb₁_eq
  have hxd := hS x hxS; have hx₁d := hS x₁ hx₁S
  have h1 : countGe a u = countGe n u - x := by rw [ha_eq]; exact ns_countGe_drop_antitone hn.2.2 x u
  have h2 : countGe b v = countGe m v - (d - x) := by rw [hb_eq]; exact ns_countGe_drop_antitone hm.2.2 (d - x) v
  have h3 : countGe a₁ u = countGe n u - x₁ := by rw [ha₁_eq]; exact ns_countGe_drop_antitone hn.2.2 x₁ u
  have h4 : countGe b₁ v = countGe m v - (d - x₁) := by rw [hb₁_eq]; exact ns_countGe_drop_antitone hm.2.2 (d - x₁) v
  omega
lemma btop2_v2_trapped_le_add_W {N D h : ℕ} (hh2 : 2 ≤ h)
    {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    {a_top b_top : List ℕ} (htop : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ htop).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ htop).2) = 2)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)}
    (htrap : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) 0) h < layerW (shiftFam n m d S 0) h)
    {a b : List ℕ} (hmem : (a, b) ∈ shiftFam n m d S 0)
    (ha_pos : 1 ≤ countGe a (h - 1)) (hb_pos : 1 ≤ countGe b 2)
    (ha_le : countGe a (h - 1) ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (hWh_eq : layerW (shiftFam n m d S 0) h = countGe a (h - 1) + countGe b 2 - 1) :
    layerW (shiftFam n m d S 0) h ≤
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m d S 0) (D + 1) - 1 := by
  set F := shiftFam n m d S 0
  set w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
  set Δ := w_tot + X.card
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0
  have hval_top := isValidFam_shiftFam hn hm d S 0 (a_top, b_top) htop
  have haD_pos : 1 ≤ countGe a_top D := by
    have h0 := (getElem_ge_iff_lt_countGe hval_top.1.2.2 (isValidSeq_length_pos hval_top.1) D).mp
    dsimp only at h0; have := h0 (by omega); omega
  have hb2_pos : 1 ≤ countGe b_top 2 := by
    have h0 := (getElem_ge_iff_lt_countGe hval_top.2.2.2 (isValidSeq_length_pos hval_top.2) 2).mp
    dsimp only at h0; have := h0 (by omega); omega
  have hcb_le_W : countGe b_top 2 ≤ layerW F (D + 1) := by
    have hmem_UV : countGe a_top D + countGe b_top 2 - 1 ≤ layerW F (D + 1) := by
      rcases mem_shiftFam_iff.mp htop with ⟨_, x₀, hx₀S, c₀, hc₀, ha_eq, hb_eq⟩
      have hc₀0 : c₀ = 0 := Nat.le_zero.mp hc₀; subst hc₀0
      simp only [Nat.sub_zero] at ha_eq hb_eq
      rw [dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))] at ha_eq
      rw [dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))] at hb_eq
      have h1 : countGe a_top D = countGe n D - x₀ := by rw [ha_eq]; exact ns_countGe_drop_antitone hn.2.2 x₀ D
      have h2 : countGe b_top 2 = countGe m 2 - (d - x₀) := by rw [hb_eq]; exact ns_countGe_drop_antitone hm.2.2 (d - x₀) 2
      have hD1 : 1 ≤ D := by
        have := hval_top.1.2.1 _ (List.getElem_mem (isValidSeq_length_pos hval_top.1))
        dsimp only at this; omega
      have hge := layerW_shiftFam_ge_of_UV (k := 0) hn hm hS hx₀S (h := D + 1) (U := D) (V := 2)
        (by omega) hD1 (by omega) (by omega) (by omega) (by omega)
      change countGe n D + countGe m 2 - d - 1 ≤ layerW F (D + 1) at hge
      have hx₀d := hS x₀ hx₀S
      omega
    omega
  have hbd := (shiftFam_btop2_interior_bounds hn hm hS htop hb2 hmem ha_pos hb_pos).1 rfl
  rcases hbd with hcb_le | hsum_le
  · omega
  · by_cases hca_le : countGe a_top (h - 1) ≤ Δ
    · omega
    · push Not at hca_le
      have hw_eq : (Ks.map (fun K => K.card / 2)).sum = w_tot := by
        congr 1; exact List.map_congr_left fun K hK => by
          have := oddDegDComp_card_eq (hcomp K hK); omega
      have hDelta_ach : Δ ∈ achievableSet Ks X := mem_achievableSet_iff.mpr
        ⟨Ks.toFinset, Finset.Subset.rfl, X.card, le_rfl, by rw [List.sum_toFinset _ hnd, hw_eq]⟩
      have hdrop := layerW_drop_of_achievable_k0 hn hm hS htop hnd
        (fun K hK => (hcomp K hK).hodd) hDelta_ach (h := h) (u := h - 1) (v := 2)
        (by omega) (by omega) hca_le (by omega)
      change countGe a_top (h - 1) + countGe b_top 2 - 1 ≤ Δ + layerW F' h at hdrop
      omega
theorem leaf3_skip_one_close {N D M s : ℕ} (hD : 3 ≤ D) (hM1 : 1 ≤ M) (hMs : M + 1 ≤ s) (hsD : s ≤ D - 1)
    {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)}
    (hΔ_pos : 1 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (_hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hpre : ∀ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d S 0) h ≤
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) 0) h)
    (hmid : ∀ h ∈ Finset.Icc (M + 1) (s - 1),
      IsZOCoveredL3 (deleteVertsEdges (delIntEdgesList G Ks) X)
        ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) (shiftFam n m d S 0) h)
    (hhi : ∀ h ∈ Finset.Icc (s + 1) (D - 1),
      ∃ α β : ℕ, α + β = h - 1 ∧
        layerW (shiftFam n m d S 0) h ≤
          ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
          tauAB (deleteVertsEdges (delIntEdgesList G Ks) X) α β)
    (hWD_le : layerW (shiftFam n m d S 0) D ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (hskip_le : layerW (shiftFam n m d S 0) s + layerW (shiftFam n m d S 0) (D + 1) ≤
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
  set Δ := w_tot + X.card
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  have hw_eq : (Ks.map (fun K => K.card / 2)).sum = w_tot := by
    congr 1; exact List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega
  have hS' : ∀ z ∈ finsetAdd S (achievableSet Ks X), z ≤ d + Δ := fun z hz => by
    rcases mem_finsetAdd_iff.mp hz with ⟨x, hx, w, hw, rfl⟩
    have := hS x hx; have := achievableSet_le_delta hnd hw
    dsimp only [Δ]; rw [← hw_eq]; omega
  have hH_arr : ArrowsFam H F' := by
    have h1 := arrowsFam_shiftFam_of_oddDegD_extract hn hm hS hG Ks hnd hdisj X
    dsimp only at h1; rw [hw_eq] at h1; exact h1
  have hFp_lt : targetLFam F' < targetLFam F :=
    targetLFam_shiftFam_extract_lt hD hn hm hS hell hnd hcomp hΔ_pos
  let αf : ℕ → ℕ := fun h =>
    if hm1 : h ∈ Finset.Icc (M + 1) (s - 1) then (hmid h hm1).choose
    else if hm2 : h ∈ Finset.Icc (s + 1) (D - 1) then (hhi h hm2).choose
    else 0
  let βf : ℕ → ℕ := fun h =>
    if hm1 : h ∈ Finset.Icc (M + 1) (s - 1) then (hmid h hm1).choose_spec.choose
    else if hm2 : h ∈ Finset.Icc (s + 1) (D - 1) then (hhi h hm2).choose_spec.choose
    else h - 1
  have hzo : ∀ h ∈ Finset.Icc (M + 1) (s - 1),
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h))) := fun h hh => by
    dsimp only [αf, βf]; rw [dif_pos hh, dif_pos hh]
    exact ⟨(hmid h hh).choose_spec.choose_spec.1, (hmid h hh).choose_spec.choose_spec.2.1⟩
  have hhi_sum : ∀ h ∈ Finset.Icc (s + 1) D, αf h + βf h = h - 1 := fun h hh => by
    have h1 : h ∉ Finset.Icc (M + 1) (s - 1) := by
      simp only [Finset.mem_Icc] at hh ⊢; omega
    dsimp only [αf, βf]; rw [dif_neg h1, dif_neg h1]
    by_cases h2 : h ∈ Finset.Icc (s + 1) (D - 1)
    · rw [dif_pos h2, dif_pos h2]; exact (hhi h h2).choose_spec.choose_spec.1
    · rw [dif_neg h2, dif_neg h2]; omega
  have hdp := degree_peel_sum_skip_one hM1 hMs (by omega : s ≤ D) hn hm hS' hH_arr hIH hFp_lt αf βf hzo hhi_sum
  have hmid_le : ∀ h ∈ Finset.Icc (M + 1) (s - 1), layerW F h ≤ Δ + tauAB H (αf h) (βf h) := fun h hh => by
    dsimp only [αf, βf]; rw [dif_pos hh, dif_pos hh]
    exact (hmid h hh).choose_spec.choose_spec.2.2
  have hhi_le : ∀ h ∈ Finset.Icc (s + 1) (D - 1), layerW F h ≤ Δ + tauAB H (αf h) (βf h) := fun h hh => by
    have h1 : h ∉ Finset.Icc (M + 1) (s - 1) := by
      simp only [Finset.mem_Icc] at hh ⊢; omega
    dsimp only [αf, βf]; rw [dif_neg h1, dif_neg h1, dif_pos hh, dif_pos hh]
    exact (hhi h hh).choose_spec.choose_spec.2
  have hhi_all : ∀ h ∈ Finset.Icc (s + 1) D, layerW F h ≤ Δ + tauAB H (αf h) (βf h) := fun h hh => by
    by_cases hD_eq : h = D
    · subst hD_eq; omega
    · exact hhi_le h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩)
  have htL : targetLFam F = (∑ h ∈ Finset.Icc 1 D, layerW F h) + layerW F (D + 1) := by
    have h1 := targetLFam_eq_sum_layerW (isValidFam_shiftFam hn hm d S 0)
    rw [hell] at h1
    have hIcc : Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), add_comm] at h1
    exact h1
  have hsplit : ∑ h ∈ Finset.Icc 1 D, layerW F h =
      (∑ h ∈ Finset.Icc 1 M, layerW F h) + (∑ h ∈ Finset.Icc (M + 1) (s - 1), layerW F h) +
      layerW F s + (∑ h ∈ Finset.Icc (s + 1) D, layerW F h) := by
    have h1 : Finset.Icc 1 D = (Finset.Icc 1 M ∪ Finset.Icc (M + 1) (s - 1)) ∪
        insert s (Finset.Icc (s + 1) D) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert]; omega
    rw [h1, Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_insert] at hx1 hx2; omega),
      Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    omega
  have hsum1 : ∑ h ∈ Finset.Icc 1 M, layerW F h ≤ M * Δ + ∑ h ∈ Finset.Icc 1 M, layerW F' h := by
    calc ∑ h ∈ Finset.Icc 1 M, layerW F h
        ≤ ∑ h ∈ Finset.Icc 1 M, (Δ + layerW F' h) := Finset.sum_le_sum hpre
      _ = M * Δ + ∑ h ∈ Finset.Icc 1 M, layerW F' h := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  have hsum2 : ∑ h ∈ Finset.Icc (M + 1) (s - 1), layerW F h ≤
      (s - 1 - M) * Δ + ∑ h ∈ Finset.Icc (M + 1) (s - 1), tauAB H (αf h) (βf h) := by
    calc ∑ h ∈ Finset.Icc (M + 1) (s - 1), layerW F h
        ≤ ∑ h ∈ Finset.Icc (M + 1) (s - 1), (Δ + tauAB H (αf h) (βf h)) := Finset.sum_le_sum hmid_le
      _ = (s - 1 - M) * Δ + ∑ h ∈ Finset.Icc (M + 1) (s - 1), tauAB H (αf h) (βf h) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
            have : s - 1 + 1 - (M + 1) = s - 1 - M := by omega
            rw [this]
  have hsum3 : ∑ h ∈ Finset.Icc (s + 1) D, layerW F h ≤
      (D - s) * Δ + ∑ h ∈ Finset.Icc (s + 1) D, tauAB H (αf h) (βf h) := by
    calc ∑ h ∈ Finset.Icc (s + 1) D, layerW F h
        ≤ ∑ h ∈ Finset.Icc (s + 1) D, (Δ + tauAB H (αf h) (βf h)) := Finset.sum_le_sum hhi_all
      _ = (D - s) * Δ + ∑ h ∈ Finset.Icc (s + 1) D, tauAB H (αf h) (βf h) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
            have : D + 1 - (s + 1) = D - s := Nat.succ_sub_succ D s
            rw [this]
  have hD_Δ : M * Δ + (s - 1 - M) * Δ + Δ + (D - s) * Δ = D * Δ := by
    have hcoeff : M + (s - 1 - M) + 1 + (D - s) = D := by omega
    calc M * Δ + (s - 1 - M) * Δ + Δ + (D - s) * Δ
        = (M + (s - 1 - M) + 1 + (D - s)) * Δ := by ring
      _ = D * Δ := by rw [hcoeff]
  have he_tot : D * Δ + (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + H.edgeSet.ncard ≤ G.edgeSet.ncard := by
    dsimp only [Δ]; rw [Nat.mul_add]; omega
  rw [htL]
  change (∑ h ∈ Finset.Icc 1 M, layerW F' h) + (∑ h ∈ Finset.Icc (M + 1) (s - 1), tauAB H (αf h) (βf h)) +
    (∑ h ∈ Finset.Icc (s + 1) D, tauAB H (αf h) (βf h)) ≤ H.edgeSet.ncard at hdp
  linarith only [hsplit, hsum1, hsum2, hsum3, hD_Δ, hskip_le, hdp, he_tot]
end Erdos561
end Mod351
section Mod352
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
theorem fitBdryL3_master_of_le_ZH0_red {N D : ℕ} (hD4 : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {Ks : List (Finset (Fin N))} (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    (a b : List ℕ) (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    (F : Finset (List ℕ × List ℕ)) (Δ W e_min : ℕ)
    (he_tot : D * Δ + e_min + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤ G.edgeSet.ncard)
    (ht_pos : 1 ≤ (b.drop (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2)).length)
    (hfitB : excessSum (b.drop (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2)) +
      2 * (b.drop (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2)).length ≤ K_star.card)
    (hW1 : layerW F 1 + K_star.card / 2 ≤ Δ +
      (b.drop (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2)).length +
      (a.drop ((∑ K ∈ Ks₁, K.card / 2) + X.card)).length - 1)
    (T_fb : Finset ℕ) (hT_sub : T_fb ⊆ Finset.Icc 2 D)
    (hT_fb : ∀ h ∈ T_fb, layerW F h ≤ Δ +
      (countGe (a.drop ((∑ K ∈ Ks₁, K.card / 2) + X.card)) h -
        (K_star.card / 2 + 1 - (b.drop (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2)).length)))
    (extra : ℕ → ℕ)
    (hW_extra : W + ∑ h ∈ Finset.Icc 2 D \ T_fb, extra h ≤ e_min)
    (hU_fb : ∀ h ∈ Finset.Icc 2 D \ T_fb,
      ∃ α β : ℕ, α + β = h - 1 ∧ (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) ∧
        layerW F h ≤ Δ + tauAB (deleteVertsEdges (delIntEdgesList G Ks) X) α β + extra h)
    (Z : Finset (Fin N)) (z : ℕ → ℕ)
    (hH₀_deg : ∀ v : Fin N, (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) Z).degree v ≤ 1)
    (he_peel : (∑ h ∈ Finset.Icc 2 D, z h) + Z.card +
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) Z).edgeSet.ncard ≤
      (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard)
    (htau_le_z : ∀ h ∈ Finset.Icc 2 D, ∀ α β : ℕ,
      α + β = h - 1 → (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) →
      tauAB (deleteVertsEdges (delIntEdgesList G Ks) X) α β ≤ z h)
    (hhit_le_z : ∀ (l : List ℕ) (G' : SimpleGraph (Fin N)) (c : (starForestL l).Copy G')
      (J : Finset (Fin l.length)),
      (∀ i ∈ J, ∀ j : Fin l[i], (deleteVertsEdges (delIntEdgesList G Ks) X).Adj (c ⟨i, 0⟩) (c ⟨i, j.succ⟩)) →
      (∀ i ∈ J, ∃ j : Fin (l[i] + 1), c ⟨i, j⟩ ∈ Z) →
      ∀ h ∈ Finset.Icc 2 D, (J.filter (fun i => h ≤ l[i])).card ≤ z h)
    (ht_le_ZH₀ : (b.drop (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2)).length - 1 ≤
      Z.card + (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) Z).edgeSet.ncard) :
    (∑ h ∈ Finset.Icc 1 D, layerW F h) + W ≤ G.edgeSet.ncard := by
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  have hKs₂_sub : Ks₂ ⊆ Ks.toFinset.erase K_star := Finset.sdiff_subset
  have hKs₁_eq : (Ks.toFinset.erase K_star) \ Ks₂ = Ks₁ := Finset.sdiff_sdiff_eq_self hKs₁
  let w_sw : FitBdryL3 := {
    N := N, D := D, hD := hD4, G := G, Ks := Ks, hcomp := hcomp,
    X := X, K_star := K_star, hK := hK, Ks₁ := Ks₂, hKs₁ := hKs₂_sub,
    a := b, b := a, ha := hb, hb := ha, hArr := arrows_swap hArr
  }
  have hW₂_sw : w_sw.W₂ = ∑ K ∈ Ks₁, K.card / 2 := by
    dsimp only [w_sw, FitBdryL3.W₂, FitBdryL3.Ks₂]; rw [hKs₁_eq]
  have ha'_sw : w_sw.a' = b.drop (∑ K ∈ Ks₂, K.card / 2) := rfl
  have hb'_sw : w_sw.b' = a.drop ((∑ K ∈ Ks₁, K.card / 2) + X.card) := by
    dsimp only [w_sw, FitBdryL3.b']; rw [hW₂_sw]
  exact fitBdryL3_master_of_le_ZH0 w_sw F Δ W e_min hD4 he_tot
    (ha'_sw ▸ ht_pos) (ha'_sw ▸ hfitB) (ha'_sw ▸ hb'_sw ▸ hW1)
    T_fb hT_sub (fun h hh => ha'_sw ▸ hb'_sw ▸ hT_fb h hh) extra hW_extra hU_fb
    Z z hH₀_deg he_peel htau_le_z hhit_le_z (ha'_sw ▸ ht_le_ZH₀)
lemma fitBdryL3_bothFit_edge_bound_left (w : FitBdryL3)
    (hs_pos : 1 ≤ w.a'.length)
    (Z : Finset (Fin w.N))
    (hlt : Z.card + (deleteVertsEdges w.H Z).edgeSet.ncard < w.b'.length) :
    w.a'.sum + w.a'.length + w.b'.length ≤
      w.K_star.card + 1 + Z.card + (deleteVertsEdges w.H Z).edgeSet.ncard := by
  have hnu_le := matchingNum_le_card_add_residual_edges w.H Z
  have hnu := (nu_vertex_isolation w.ha w.hb w.hArr w.hK w.hKs₁ (X := w.X) hs_pos (by
    dsimp only [FitBdryL3.b', FitBdryL3.W₂, FitBdryL3.Ks₂, FitBdryL3.H] at hnu_le hlt; omega)).1
  have ha'_v : IsValidSeq w.a' := isValidSeq_drop w.ha w.W₁ (by
    have : w.a'.length = w.a.length - w.W₁ := List.length_drop ..; omega)
  have hsum := list_sum_eq_len_add_excessSum ha'_v
  dsimp only [FitBdryL3.a', FitBdryL3.b', FitBdryL3.W₁, FitBdryL3.W₂, FitBdryL3.Ks₂, FitBdryL3.H] at hsum hnu_le ⊢
  omega
lemma chit_witness_v_ge3 {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    {a_top b_top : List ℕ} (htop : (a_top, b_top) ∈ shiftFam n m d S 0)
    {h : ℕ} (hh3 : 3 ≤ h)
    (hChit_h : max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) <
      layerW (shiftFam n m d S 0) h)
    {a b : List ℕ} (hmem : (a, b) ∈ shiftFam n m d S 0)
    {u v : ℕ} (hv1 : 1 ≤ v) (huv : u + v = h + 1)
    (ha_pos : 1 ≤ countGe a u) (hb_pos : 1 ≤ countGe b v)
    (hEq : layerW (shiftFam n m d S 0) h = countGe a u + countGe b v - 1) :
    3 ≤ v := by
  have hval_top := isValidFam_shiftFam hn hm d S 0 (a_top, b_top) htop
  by_contra hlt; push Not at hlt
  have hv_cases : v = 1 ∨ v = 2 := by omega
  rcases hv_cases with rfl | rfl
  · have hu_eq : u = h := by omega
    rw [hu_eq] at ha_pos hEq
    have h1 := shiftFam_uv_le_of_mem hn hm hS htop hmem ha_pos hb_pos
    have hcg1 : countGe b_top 1 = b_top.length := ns_countGe_one_eq_length hval_top.2
    omega
  · have hu_eq : u = h - 1 := by omega
    rw [hu_eq] at ha_pos hEq
    have h1 := shiftFam_uv_le_of_mem hn hm hS htop hmem ha_pos hb_pos
    omega
lemma layerW_shiftFam_uv_on_witness {N D : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    {a_top b_top : List ℕ} (htop : (a_top, b_top) ∈ shiftFam n m d S 0)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {a b : List ℕ} (hmem : (a, b) ∈ shiftFam n m d S 0)
    (hs_pos : 1 ≤ (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    {h : ℕ} (hh1 : 1 ≤ h) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
    ∃ u v : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ u + v = h + 1 ∧
      layerW (shiftFam n m d S 0) h + K_star.card / 2 + 1 ≤
        Δ + countGe (a.drop W₁) u + countGe (b.drop (W₂ + X.card)) v ∧
      (3 ≤ h → max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) <
        layerW (shiftFam n m d S 0) h → 3 ≤ v) := by
  intro W₁ W₂ Δ
  change 1 ≤ (a.drop W₁).length at hs_pos
  set F := shiftFam n m d S 0
  have hval := isValidFam_shiftFam hn hm d S 0 (a, b) hmem
  have hw_eq : (Ks.map (fun K => K.card / 2)).sum = (Ks.map (fun K => (K.card - 1) / 2)).sum := by
    congr 1; exact List.map_congr_left fun K hKm => by have := oddDegDComp_card_eq (hcomp K hKm); omega
  have hΔ_eq : Δ = W₁ + W₂ + X.card + K_star.card / 2 := by
    have hsum_all : ∑ K ∈ Ks.toFinset, K.card / 2 = (Ks.map (fun K => (K.card - 1) / 2)).sum := by
      rw [List.sum_toFinset _ hnd, hw_eq]
    have herase : K_star.card / 2 + ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 =
        (Ks.map (fun K => (K.card - 1) / 2)).sum := by
      rw [← hsum_all]; exact Finset.add_sum_erase Ks.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hK)
    have hpart : W₂ + W₁ = ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 := Finset.sum_sdiff hKs₁
    dsimp only [Δ]; omega
  by_cases hW0 : layerW F h = 0
  · refine ⟨1, h, le_rfl, hh1, by omega, ?_, fun _ hlt => by omega⟩
    have ha'_v : IsValidSeq (a.drop W₁) := isValidSeq_drop hval.1 W₁ (by
      change W₁ < a.length
      have : (a.drop W₁).length = a.length - W₁ := List.length_drop ..; omega)
    have hcg1 : countGe (a.drop W₁) 1 = (a.drop W₁).length := ns_countGe_one_eq_length ha'_v
    omega
  · have hpos : 1 ≤ layerW F h := Nat.pos_of_ne_zero hW0
    obtain ⟨x₁, hx₁S, u, v, hu1, hv1, huv, hAn, hBm, hEq⟩ :=
      layerW_shiftFam_achieved_UV hn hm hS hh1 hpos
    set a₁ := n.drop x₁
    set b₁ := m.drop (d - x₁)
    have hca₁ : countGe a₁ u = countGe n u - x₁ := ns_countGe_drop_antitone hn.2.2 x₁ u
    have hcb₁ : countGe b₁ v = countGe m v - (d - x₁) := ns_countGe_drop_antitone hm.2.2 (d - x₁) v
    have hmem₁ : (a₁, b₁) ∈ F := by
      rw [mem_shiftFam_iff]
      refine ⟨?_, x₁, hx₁S, 0, le_rfl, ?_, ?_⟩
      · constructor
        · exact List.ne_nil_of_length_pos (by
            have : countGe a₁ u ≤ a₁.length := List.length_filter_le ..; dsimp only; omega)
        · exact List.ne_nil_of_length_pos (by
            have : countGe b₁ v ≤ b₁.length := List.length_filter_le ..; dsimp only; omega)
      · exact (dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))).symm
      · rw [Nat.sub_zero]; exact (dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))).symm
    have hx₁_le : x₁ ≤ d := hS x₁ hx₁S
    have htr := shiftFam_uv_le_of_mem hn hm hS hmem hmem₁ (u := u) (v := v) (by omega) (by omega)
    have hca' : countGe (a.drop W₁) u = countGe a u - W₁ := ns_countGe_drop_antitone hval.1.2.2 W₁ u
    have hcb' : countGe (b.drop (W₂ + X.card)) v = countGe b v - (W₂ + X.card) :=
      ns_countGe_drop_antitone hval.2.2.2 (W₂ + X.card) v
    refine ⟨u, v, hu1, hv1, by omega, ?_, fun hh3 hChit_h =>
      chit_witness_v_ge3 hn hm hS htop hh3 hChit_h hmem₁ hv1 (by omega) (by omega) (by omega)
        (by omega)⟩
    change layerW F h = _ at hEq; omega
theorem leaf3_bothFit_close_of_not_pure_u1 {N D : ℕ} (hD4 : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    {a_top b_top : List ℕ} (htop : (a_top, b_top) ∈ shiftFam n m d S 0)
    (hca_top2 : 1 ≤ countGe a_top 2)
    {h_C : ℕ} (hh_C_mem : h_C ∈ Finset.Icc 3 D)
    (hChit_hC : max (countGe a_top h_C + b_top.length - 1) (countGe a_top (h_C - 1) + countGe b_top 2 - 1) <
      layerW (shiftFam n m d S 0) h_C)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)}
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hW_le : layerW (shiftFam n m d S 0) (D + 1) ≤ (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {a b : List ℕ} (hmem : (a, b) ∈ shiftFam n m d S 0)
    (hs_pos : 1 ≤ (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (ht_pos : 1 ≤ (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hfitA : excessSum (a.drop (∑ K ∈ Ks₁, K.card / 2)) +
      2 * (a.drop (∑ K ∈ Ks₁, K.card / 2)).length ≤ K_star.card)
    (hfitB : excessSum (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) +
      2 * (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length ≤ K_star.card)
    (hst : K_star.card / 2 + 2 ≤ (a.drop (∑ K ∈ Ks₁, K.card / 2)).length +
      (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (Z : Finset (Fin N))
    (hZe_le : Z.card + (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) Z).edgeSet.ncard ≤
      (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard)
    (hnot_u1 : a_top.length + countGe b_top 2 - 1 ≤ countGe a_top 2 + b_top.length - 1 ∨
      ∃ h ∈ Finset.Icc 2 D, ∃ u₀ v₀ : ℕ, 2 ≤ u₀ ∧ 1 ≤ v₀ ∧ u₀ + v₀ = h + 1 ∧
        (h ≠ h_C ∨ 2 ≤ v₀) ∧
        layerW (shiftFam n m d S 0) h + K_star.card / 2 + 1 ≤
          ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
          countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) u₀ +
          countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) v₀) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
  set Δ := w_tot + X.card
  set W₁ := ∑ K ∈ Ks₁, K.card / 2
  set W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  have hval := isValidFam_shiftFam hn hm d S 0 (a, b) hmem
  have hval_top := isValidFam_shiftFam hn hm d S 0 (a_top, b_top) htop
  let w : FitBdryL3 := {
    N := N, D := D, hD := hD4, G := G, Ks := Ks, hcomp := hcomp,
    X := X, K_star := K_star, hK := hK, Ks₁ := Ks₁, hKs₁ := hKs₁,
    a := a, b := b, ha := hval.1, hb := hval.2, hArr := hG (a, b) hmem
  }
  have hKcard : w.K_star.card = 2 * w.w_star + 1 := by
    have := oddDegDComp_card_eq (hcomp K_star hK); dsimp only [w, FitBdryL3.w_star]; omega
  have hs_le : w.a'.length ≤ w.w_star := by
    change (a.drop W₁).length ≤ K_star.card / 2; omega
  have ha'_v : IsValidSeq w.a' := isValidSeq_drop w.ha w.W₁ (by
    change W₁ < a.length
    have : (a.drop W₁).length = a.length - W₁ := List.length_drop ..
    omega)
  have hSa_e : w.a'.sum + w.a'.length + w.b'.length ≤
      w.K_star.card + 1 + Z.card + (deleteVertsEdges w.H Z).edgeSet.ncard := by
    by_cases hlt_t : Z.card + (deleteVertsEdges w.H Z).edgeSet.ncard < w.b'.length
    · exact fitBdryL3_bothFit_edge_bound_left w hs_pos Z hlt_t
    · have hsum := list_sum_eq_len_add_excessSum ha'_v
      change excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card at hfitA
      omega
  have hb'_len : 1 ≤ w.b'.length := ht_pos
  have hb'_v : IsValidSeq w.b' := isValidSeq_drop w.hb (w.W₂ + w.X.card) (by
    change W₂ + X.card < b.length
    have : (b.drop (W₂ + X.card)).length = b.length - (W₂ + X.card) := List.length_drop ..
    omega)
  have hSb_e : w.b'.sum + w.a'.length + w.b'.length ≤
      w.K_star.card + 1 + Z.card + (deleteVertsEdges w.H Z).edgeSet.ncard := by
    by_cases hlt_s : Z.card + (deleteVertsEdges w.H Z).edgeSet.ncard < w.a'.length - 1
    · have h1 := fitBdryL3_bothFit_edge_bound w hs_pos hs_le Z hlt_s
      have hsum := list_sum_eq_len_add_excessSum hb'_v
      omega
    · have hsum := list_sum_eq_len_add_excessSum hb'_v
      change excessSum w.b' + 2 * w.b'.length ≤ w.K_star.card at hfitB
      omega
  have hgen : ∀ h ∈ Finset.Icc 1 D, ∃ u v : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ u + v = h + 1 ∧
      layerW F h + w.w_star + 1 ≤ Δ + countGe w.a' u + countGe w.b' v ∧
      (3 ≤ h → max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) <
        layerW F h → 3 ≤ v) := fun h hh =>
    layerW_shiftFam_uv_on_witness hn hm hS htop hnd hcomp hK hKs₁ hmem hs_pos (Finset.mem_Icc.mp hh).1
  have hex_u2 : ∃ h_u ∈ Finset.Icc 2 D, ∃ u₀ v₀ : ℕ, 2 ≤ u₀ ∧ 1 ≤ v₀ ∧ u₀ + v₀ = h_u + 1 ∧
      (h_u ≠ h_C ∨ 2 ≤ v₀) ∧
      layerW F h_u + w.w_star + 1 ≤ Δ + countGe w.a' u₀ + countGe w.b' v₀ := by
    rcases hnot_u1 with hbrA | hex
    · refine ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, 2, 1, le_rfl, le_rfl, rfl,
        Or.inl (by have := (Finset.mem_Icc.mp hh_C_mem).1; omega), ?_⟩
      by_cases hW2_0 : layerW F 2 = 0
      · have hΔ_ge : w.w_star ≤ Δ := by
          have hw_eq : (Ks.map (fun K => K.card / 2)).sum = w_tot := by
            congr 1; exact List.map_congr_left fun K hKm => by have := oddDegDComp_card_eq (hcomp K hKm); omega
          have hsum_all : ∑ K ∈ Ks.toFinset, K.card / 2 = w_tot := by rw [List.sum_toFinset _ hnd, hw_eq]
          have := Finset.single_le_sum (f := fun K => K.card / 2) (fun _ _ => Nat.zero_le _) (List.mem_toFinset.mpr hK)
          dsimp only [Δ, w, FitBdryL3.w_star]; omega
        have hcg1 : countGe w.b' 1 = w.b'.length := ns_countGe_one_eq_length hb'_v
        omega
      · have hpos2 : 1 ≤ layerW F 2 := Nat.pos_of_ne_zero hW2_0
        obtain ⟨x₁, hx₁S, u₁, v₁, hu₁, hv₁, huv₁, hAn, hBm, hEq⟩ :=
          layerW_shiftFam_achieved_UV hn hm hS (by omega : 1 ≤ 2) hpos2
        set a₁ := n.drop x₁
        set b₁ := m.drop (d - x₁)
        have hca₁ : countGe a₁ u₁ = countGe n u₁ - x₁ := ns_countGe_drop_antitone hn.2.2 x₁ u₁
        have hcb₁ : countGe b₁ v₁ = countGe m v₁ - (d - x₁) := ns_countGe_drop_antitone hm.2.2 (d - x₁) v₁
        have hmem₁ : (a₁, b₁) ∈ F := by
          rw [mem_shiftFam_iff]
          refine ⟨?_, x₁, hx₁S, 0, le_rfl, ?_, ?_⟩
          · constructor
            · exact List.ne_nil_of_length_pos (by
                have : countGe a₁ u₁ ≤ a₁.length := List.length_filter_le ..; dsimp only; omega)
            · exact List.ne_nil_of_length_pos (by
                have : countGe b₁ v₁ ≤ b₁.length := List.length_filter_le ..; dsimp only; omega)
          · exact (dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))).symm
          · rw [Nat.sub_zero]; exact (dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))).symm
        have hW2_le_top : layerW F 2 ≤ countGe a_top 2 + b_top.length - 1 := by
          have hx₁_le : x₁ ≤ d := hS x₁ hx₁S
          have hcases : (u₁ = 1 ∧ v₁ = 2) ∨ (u₁ = 2 ∧ v₁ = 1) := by omega
          rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have h1 := shiftFam_uv_le_of_mem hn hm hS htop hmem₁ (u := 1) (v := 2) (by omega) (by omega)
            have hcg1 : countGe a_top 1 = a_top.length := ns_countGe_one_eq_length hval_top.1
            change layerW F 2 = _ at hEq; omega
          · have h1 := shiftFam_uv_le_of_mem hn hm hS htop hmem₁ (u := 2) (v := 1) (by omega) (by omega)
            have hcg1 : countGe b_top 1 = b_top.length := ns_countGe_one_eq_length hval_top.2
            change layerW F 2 = _ at hEq; omega
        have htop_le_ab : countGe a_top 2 + b_top.length - 1 ≤ countGe a 2 + b.length - 1 := by
          have h1 := shiftFam_uv_le_of_mem hn hm hS hmem htop (u := 2) (v := 1) hca_top2
            (by rw [ns_countGe_one_eq_length hval_top.2]; exact isValidSeq_length_pos hval_top.2)
          have hcg1_b : countGe b_top 1 = b_top.length := ns_countGe_one_eq_length hval_top.2
          have hcg1_b' : countGe b 1 = b.length := ns_countGe_one_eq_length hval.2
          omega
        have hw_eq : (Ks.map (fun K => K.card / 2)).sum = w_tot := by
          congr 1; exact List.map_congr_left fun K hKm => by have := oddDegDComp_card_eq (hcomp K hKm); omega
        have hΔ_eq : Δ = W₁ + W₂ + X.card + w.w_star := by
          have hsum_all : ∑ K ∈ Ks.toFinset, K.card / 2 = w_tot := by rw [List.sum_toFinset _ hnd, hw_eq]
          have herase : w.w_star + ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 = w_tot := by
            rw [← hsum_all]; exact Finset.add_sum_erase Ks.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hK)
          have hpart : W₂ + W₁ = ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 := Finset.sum_sdiff hKs₁
          dsimp only [Δ]; omega
        have hca2 : countGe w.a' 2 = countGe a 2 - W₁ := ns_countGe_drop_antitone hval.1.2.2 W₁ 2
        have hcb1 : countGe w.b' 1 = b.length - (W₂ + X.card) := by
          have hb'_v : IsValidSeq w.b' := isValidSeq_drop w.hb (w.W₂ + w.X.card) (by
            change W₂ + X.card < b.length
            have h1 : 1 ≤ b.length - (W₂ + X.card) := by
              rw [← List.length_drop]; exact ht_pos
            omega)
          rw [ns_countGe_one_eq_length hb'_v]; exact List.length_drop ..
        rw [hca2, hcb1]; dsimp only [Δ, w_tot, w, FitBdryL3.w_star] at hΔ_eq ⊢; omega
    · exact hex
  obtain ⟨h_u, hh_u_mem, u₀, v₀, hu₀2, hv₀1, huv₀, hne_or_v2, hWh_u⟩ := hex_u2
  let uf : ℕ → ℕ := fun h =>
    if heq : h = h_u then u₀
    else if hh : h ∈ Finset.Icc 1 D then (hgen h hh).choose else 1
  let vf : ℕ → ℕ := fun h =>
    if heq : h = h_u then v₀
    else if hh : h ∈ Finset.Icc 1 D then (hgen h hh).choose_spec.choose else 1
  have hsum_le : ∑ h ∈ Finset.Icc 1 D, layerW F h ≤ D * Δ + H.edgeSet.ncard := by
    refine le_trans (fitBdryL3_bothFit_thm33_close w F Δ (Z.card + (deleteVertsEdges w.H Z).edgeSet.ncard)
      hs_pos ht_pos hfitA hfitB hst (by omega) (by omega) uf vf ?_ ?_ ?_) (by
        change D * Δ + (Z.card + (deleteVertsEdges H Z).edgeSet.ncard) ≤ D * Δ + H.edgeSet.ncard; omega)
    · intro h hh
      by_cases heq : h = h_u
      · subst heq; dsimp only [uf, vf]; rw [dif_pos rfl, dif_pos rfl]; exact ⟨by omega, hv₀1, huv₀, hWh_u⟩
      · dsimp only [uf, vf]; rw [dif_neg heq, dif_neg heq, dif_pos hh, dif_pos hh]
        have hsp := (hgen h hh).choose_spec.choose_spec
        exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1⟩
    · refine ⟨h_u, Finset.Icc_subset_Icc_left (by omega) hh_u_mem, ?_⟩
      dsimp only [uf]; rw [dif_pos rfl]; exact hu₀2
    · refine ⟨h_C, Finset.Icc_subset_Icc_left (by omega) hh_C_mem, ?_⟩
      by_cases heq : h_C = h_u
      · dsimp only [vf]; rw [dif_pos heq]
        rcases hne_or_v2 with hne | hv2
        · exact absurd heq.symm hne
        · exact hv2
      · have hhC1 : h_C ∈ Finset.Icc 1 D := Finset.Icc_subset_Icc_left (by omega) hh_C_mem
        dsimp only [vf]; rw [dif_neg heq, dif_pos hhC1]
        have := (hgen h_C hhC1).choose_spec.choose_spec.2.2.2.2 (Finset.mem_Icc.mp hh_C_mem).1 hChit_hC
        omega
  have htL : targetLFam F = (∑ h ∈ Finset.Icc 1 D, layerW F h) + layerW F (D + 1) := by
    rw [targetLFam_eq_sum_layerW_D (isValidFam_shiftFam hn hm d S 0) hell,
      Finset.sum_Icc_succ_top (by omega)]
  have he_tot : D * Δ + (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + H.edgeSet.ncard ≤ G.edgeSet.ncard := by
    have hmul : D * Δ = D * w_tot + D * X.card := Nat.mul_add D w_tot X.card
    omega
  rw [htL]; omega
lemma countGe_atop_two_le_of_2inT_brA {N D : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    {a_top b_top : List ℕ} (htop : (a_top, b_top) ∈ shiftFam n m d S 0)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)}
    (htrap2 : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) 0) 2 < layerW (shiftFam n m d S 0) 2)
    (hbrA : a_top.length + countGe b_top 2 - 1 ≤ countGe a_top 2 + b_top.length - 1) :
    countGe a_top 2 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card := by
  set F := shiftFam n m d S 0
  set Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0
  have hval_top := isValidFam_shiftFam hn hm d S 0 (a_top, b_top) htop
  by_contra hgt; push Not at hgt
  have hΔ_ach : Δ ∈ achievableSet Ks X := by
    rw [mem_achievableSet_iff]
    refine ⟨Ks.toFinset, Subset.rfl, X.card, le_rfl, ?_⟩
    have hw_eq : (Ks.map (fun K => K.card / 2)).sum = (Ks.map (fun K => (K.card - 1) / 2)).sum := by
      congr 1; exact List.map_congr_left fun K hKm => by have := oddDegDComp_card_eq (hcomp K hKm); omega
    rw [List.sum_toFinset _ hnd, hw_eq]
  have htop_copy := htop
  rw [mem_shiftFam_iff] at htop_copy
  obtain ⟨_, x_top, hx_top_S, k_top, hk0, ha_eq, hb_eq⟩ := htop_copy
  have hk_top : k_top = 0 := Nat.le_zero.mp hk0
  subst hk_top
  dsimp only at ha_eq hb_eq
  have ha_top_eq : a_top = n.drop x_top := by
    rw [ha_eq]; exact dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))
  have hb_top_eq : b_top = m.drop (d - x_top) := by
    rw [hb_eq, Nat.sub_zero]; exact dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))
  have hx_top_le : x_top ≤ d := hS x_top hx_top_S
  have hca_top : countGe a_top 2 = countGe n 2 - x_top := by
    rw [ha_top_eq]; exact ns_countGe_drop_antitone hn.2.2 x_top 2
  have hcb_top : b_top.length = countGe m 1 - (d - x_top) := by
    rw [← ns_countGe_one_eq_length hval_top.2, hb_top_eq]; exact ns_countGe_drop_antitone hm.2.2 (d - x_top) 1
  have hxΔ_mem : x_top + Δ ∈ finsetAdd S (achievableSet Ks X) :=
    Finset.mem_biUnion.mpr ⟨x_top, hx_top_S, Finset.mem_image.mpr ⟨Δ, hΔ_ach, rfl⟩⟩
  have hS'_le : ∀ z ∈ finsetAdd S (achievableSet Ks X), z ≤ d + Δ := fun z hz => by
    rw [finsetAdd, Finset.mem_biUnion] at hz
    obtain ⟨x', hx', hz'⟩ := hz
    rw [Finset.mem_image] at hz'
    obtain ⟨y', hy', rfl⟩ := hz'
    have hx'le := hS x' hx'
    have hy'le := achievableSet_le_delta hnd hy'
    have hw_eq : (Ks.map (fun K => K.card / 2)).sum = (Ks.map (fun K => (K.card - 1) / 2)).sum := by
      congr 1; exact List.map_congr_left fun K hKm => by have := oddDegDComp_card_eq (hcomp K hKm); omega
    dsimp only [Δ]; omega
  have hW'_ge : countGe a_top 2 - Δ + b_top.length - 1 ≤ layerW F' 2 := by
    have hb_pos : 1 ≤ b_top.length := isValidSeq_length_pos hval_top.2
    have h1 := layerW_shiftFam_ge_of_UV (k := 0) (h := 2) (U := 2) (V := 1)
      hn hm hS'_le hxΔ_mem (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    change countGe n 2 + countGe m 1 - (d + Δ) - 1 ≤ layerW F' 2 at h1
    omega
  have hW2_pos : 1 ≤ layerW F 2 := by omega
  obtain ⟨x₁, hx₁S, u₁, v₁, hu₁, hv₁, huv₁, hAn, hBm, hEq⟩ :=
    layerW_shiftFam_achieved_UV hn hm hS (by omega : 1 ≤ 2) hW2_pos
  have hx₁_le : x₁ ≤ d := hS x₁ hx₁S
  set a₁ := n.drop x₁
  set b₁ := m.drop (d - x₁)
  have hca₁ : countGe a₁ u₁ = countGe n u₁ - x₁ := ns_countGe_drop_antitone hn.2.2 x₁ u₁
  have hcb₁ : countGe b₁ v₁ = countGe m v₁ - (d - x₁) := ns_countGe_drop_antitone hm.2.2 (d - x₁) v₁
  have hmem₁ : (a₁, b₁) ∈ F := by
    rw [mem_shiftFam_iff]
    refine ⟨⟨List.ne_nil_of_length_pos (by
        have : countGe a₁ u₁ ≤ a₁.length := List.length_filter_le ..; dsimp only; omega),
      List.ne_nil_of_length_pos (by
        have : countGe b₁ v₁ ≤ b₁.length := List.length_filter_le ..; dsimp only; omega)⟩,
      x₁, hx₁S, 0, le_rfl,
      (dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))).symm,
      by rw [Nat.sub_zero]; exact (dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))).symm⟩
  have hcases : (u₁ = 1 ∧ v₁ = 2) ∨ (u₁ = 2 ∧ v₁ = 1) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h1 := shiftFam_uv_le_of_mem hn hm hS htop hmem₁ (u := 1) (v := 2) (by omega) (by omega)
    have hcg1 : countGe a_top 1 = a_top.length := ns_countGe_one_eq_length hval_top.1
    change layerW F 2 = _ at hEq; omega
  · have h1 := shiftFam_uv_le_of_mem hn hm hS htop hmem₁ (u := 2) (v := 1) (by omega) (by omega)
    have hcg1 : countGe b_top 1 = b_top.length := ns_countGe_one_eq_length hval_top.2
    change layerW F 2 = _ at hEq; omega
theorem leaf3_dpZ_extra_close {N D h_min : ℕ} (hD : 4 ≤ D) (hh2 : 2 ≤ h_min) (hhD : h_min ≤ D)
    {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {Ks : List (Finset (Fin N))} {X : Finset (Fin N)}
    (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hΔ_pos : 1 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hlo : ∀ h ∈ Finset.Icc 1 (h_min - 1),
      layerW (shiftFam n m d S 0) h ≤
        ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S (achievableSet Ks X)) 0) h)
    (extra : ℕ → ℕ)
    (hW_extra : layerW (shiftFam n m d S 0) (D + 1) + ∑ h ∈ Finset.Icc h_min D, extra h ≤
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (hzo : ∀ h ∈ Finset.Icc h_min D,
      ∃ α β : ℕ, α + β = h - 1 ∧ (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) ∧
        layerW (shiftFam n m d S 0) h ≤
          ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
          tauAB (deleteVertsEdges (delIntEdgesList G Ks) X) α β + extra h) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set M := h_min - 1
  have hM1 : 1 ≤ M := by omega
  have hMD : M ≤ D := by omega
  have hMp1 : M + 1 = h_min := by omega
  let αf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc (M + 1) D then (hzo h (hMp1 ▸ hh)).choose else 0
  let βf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc (M + 1) D then (hzo h (hMp1 ▸ hh)).choose_spec.choose else 0
  have hspec : ∀ h ∈ Finset.Icc (M + 1) D,
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h))) := by
    intro h hh; simp only [αf, βf, dif_pos hh]
    have hs := (hzo h (hMp1 ▸ hh)).choose_spec.choose_spec; exact ⟨hs.1, hs.2.1⟩
  have hhi : ∀ h ∈ Finset.Icc (M + 1) D, layerW F h ≤ Δ + tauAB H (αf h) (βf h) + extra h := by
    intro h hh; simp only [αf, βf, dif_pos hh]
    exact (hzo h (hMp1 ▸ hh)).choose_spec.choose_spec.2.2
  have hsplit : Finset.Icc 1 D = Finset.Icc 1 M ∪ Finset.Icc (M + 1) D := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj_I : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) D) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega
  have hsum_lo : ∑ h ∈ Finset.Icc 1 M, layerW F h ≤ M * Δ + ∑ h ∈ Finset.Icc 1 M, layerW F' h := by
    calc ∑ h ∈ Finset.Icc 1 M, layerW F h
        ≤ ∑ h ∈ Finset.Icc 1 M, (Δ + layerW F' h) := Finset.sum_le_sum hlo
      _ = (∑ _h ∈ Finset.Icc 1 M, Δ) + ∑ h ∈ Finset.Icc 1 M, layerW F' h := Finset.sum_add_distrib
      _ = M * Δ + ∑ h ∈ Finset.Icc 1 M, layerW F' h := by rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; simp
  have hsum_hi : ∑ h ∈ Finset.Icc (M + 1) D, layerW F h ≤
      (D - M) * Δ + (∑ h ∈ Finset.Icc (M + 1) D, tauAB H (αf h) (βf h)) +
      ∑ h ∈ Finset.Icc (M + 1) D, extra h := by
    calc ∑ h ∈ Finset.Icc (M + 1) D, layerW F h
        ≤ ∑ h ∈ Finset.Icc (M + 1) D, (Δ + tauAB H (αf h) (βf h) + extra h) := Finset.sum_le_sum hhi
      _ = (∑ h ∈ Finset.Icc (M + 1) D, (Δ + tauAB H (αf h) (βf h))) +
            ∑ h ∈ Finset.Icc (M + 1) D, extra h := Finset.sum_add_distrib
      _ = ((∑ _h ∈ Finset.Icc (M + 1) D, Δ) + ∑ h ∈ Finset.Icc (M + 1) D, tauAB H (αf h) (βf h)) +
            ∑ h ∈ Finset.Icc (M + 1) D, extra h := by rw [Finset.sum_add_distrib]
      _ = (D - M) * Δ + (∑ h ∈ Finset.Icc (M + 1) D, tauAB H (αf h) (βf h)) +
            ∑ h ∈ Finset.Icc (M + 1) D, extra h := by
          rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; congr 3; omega
  have hDΔ : M * Δ + (D - M) * Δ = D * Δ := by rw [← Nat.add_mul, Nat.add_sub_of_le hMD]
  have hgoal : (∑ h ∈ Finset.Icc 1 D, layerW F h) + layerW F (D + 1) ≤
      D * Δ + (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum +
      (∑ h ∈ Finset.Icc 1 M, layerW F' h) +
      ∑ h ∈ Finset.Icc (M + 1) D, tauAB H (αf h) (βf h) := by
    rw [hsplit, Finset.sum_union hdisj_I]
    have heq_ex : ∑ h ∈ Finset.Icc (M + 1) D, extra h = ∑ h ∈ Finset.Icc h_min D, extra h := by rw [hMp1]
    omega
  exact leaf3_close_by_dpZ (by omega) hM1 hMD hn hm hS hG hell hIH hnd hdisj hcomp hΔ_pos he_del he_X
    αf βf hspec hgoal
lemma layerW_one_untrapped_of_h1_hit {N D : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    {a_top b_top : List ℕ} (htop : (a_top, b_top) ∈ shiftFam n m d S 0)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)}
    (h1_hit : ∃ y ∈ achievableSet Ks X, y < a_top.length ∧
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) - y < b_top.length) :
    layerW (shiftFam n m d S 0) 1 ≤
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) 0) 1 := by
  set F := shiftFam n m d S 0
  set Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0
  have hval_top := isValidFam_shiftFam hn hm d S 0 (a_top, b_top) htop
  obtain ⟨y, hy_ach, hya, hyb⟩ := h1_hit
  have hw_eq : (Ks.map (fun K => K.card / 2)).sum = (Ks.map (fun K => (K.card - 1) / 2)).sum := by
    congr 1; exact List.map_congr_left fun K hKm => by have := oddDegDComp_card_eq (hcomp K hKm); omega
  have hy_le : y ≤ Δ := by have := achievableSet_le_delta hnd hy_ach; dsimp only [Δ]; omega
  have hS'_le : ∀ z ∈ finsetAdd S (achievableSet Ks X), z ≤ d + Δ := fun z hz => by
    rw [finsetAdd, Finset.mem_biUnion] at hz; obtain ⟨x', hx', hz'⟩ := hz
    rw [Finset.mem_image] at hz'; obtain ⟨y', hy', rfl⟩ := hz'
    have := hS x' hx'; have := achievableSet_le_delta hnd hy'; dsimp only [Δ]; omega
  have htop_copy := htop
  rw [mem_shiftFam_iff] at htop_copy
  obtain ⟨_, x_top, hx_top_S, k_top, hk0, ha_eq, hb_eq⟩ := htop_copy
  have hk_top : k_top = 0 := Nat.le_zero.mp hk0; subst hk_top
  dsimp only at ha_eq hb_eq
  have ha_top_eq : a_top = n.drop x_top := by
    rw [ha_eq]; exact dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))
  have hb_top_eq : b_top = m.drop (d - x_top) := by
    rw [hb_eq, Nat.sub_zero]; exact dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))
  have hx_top_le : x_top ≤ d := hS x_top hx_top_S
  have hca_top : a_top.length = countGe n 1 - x_top := by
    rw [← ns_countGe_one_eq_length hval_top.1, ha_top_eq]; exact ns_countGe_drop_antitone hn.2.2 x_top 1
  have hcb_top : b_top.length = countGe m 1 - (d - x_top) := by
    rw [← ns_countGe_one_eq_length hval_top.2, hb_top_eq]; exact ns_countGe_drop_antitone hm.2.2 (d - x_top) 1
  have hxy_mem : x_top + y ∈ finsetAdd S (achievableSet Ks X) :=
    Finset.mem_biUnion.mpr ⟨x_top, hx_top_S, Finset.mem_image.mpr ⟨y, hy_ach, rfl⟩⟩
  have hW'_ge : countGe n 1 + countGe m 1 - (d + Δ) - 1 ≤ layerW F' 1 :=
    layerW_shiftFam_ge_of_UV (k := 0) (h := 1) (U := 1) (V := 1)
      hn hm hS'_le hxy_mem le_rfl le_rfl (by omega) (by omega) (by omega) (by omega)
  by_cases hW1_0 : layerW F 1 = 0
  · omega
  · obtain ⟨x₁, hx₁S, u₁, v₁, hu₁, hv₁, huv₁, hAn, hBm, hEq⟩ :=
      layerW_shiftFam_achieved_UV hn hm hS le_rfl (Nat.pos_of_ne_zero hW1_0)
    have : u₁ = 1 := by omega
    have : v₁ = 1 := by omega
    subst_vars
    change layerW F 1 = _ at hEq; omega
lemma not_trapped_two_isZO {N D : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K) {X : Finset (Fin N)}
    (h2_untrap : layerW (shiftFam n m d S 0) 2 ≤
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) 0) 2) :
    IsZOCoveredL3 (deleteVertsEdges (delIntEdgesList G Ks) X)
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) (shiftFam n m d S 0) 2 := by
  set F := shiftFam n m d S 0
  set Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  by_cases h0 : layerW F' 2 = 0
  · exact ⟨0, 1, rfl, Or.inl rfl, by omega⟩
  · have hArr' : ArrowsFam H F' := by
      have h1 := arrowsFam_shiftFam_of_oddDegD_extract hn hm hS hG Ks hnd hdisj X
      have hw_eq : (Ks.map (fun K => K.card / 2)).sum = (Ks.map (fun K => (K.card - 1) / 2)).sum := by
        congr 1; exact List.map_congr_left fun K hKm => by have := oddDegDComp_card_eq (hcomp K hKm); omega
      simpa only [hw_eq, Δ, F', H] using h1
    obtain ⟨α, β, hαβ, hle⟩ :=
      layerW_le_tauAB_of_arrowsFam (isValidFam_shiftFam hn hm _ _ 0) hArr' le_rfl (Nat.pos_of_ne_zero h0)
    change layerW F' 2 ≤ tauAB H α β at hle
    exact ⟨α, β, hαβ, by omega, by omega⟩
theorem leaf3_bothFit_red_close_of_not_pure_u1 {N D : ℕ} (hD4 : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    {a_top b_top : List ℕ} (htop : (a_top, b_top) ∈ shiftFam n m d S 0)
    (hca_top2 : 1 ≤ countGe a_top 2)
    {h_C : ℕ} (hh_C_mem : h_C ∈ Finset.Icc 3 D)
    (hChit_hC : max (countGe a_top h_C + b_top.length - 1) (countGe a_top (h_C - 1) + countGe b_top 2 - 1) <
      layerW (shiftFam n m d S 0) h_C)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)}
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hW_le : layerW (shiftFam n m d S 0) (D + 1) ≤ (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {a b : List ℕ} (hmem : (a, b) ∈ shiftFam n m d S 0)
    (hs_pos : 1 ≤ (a.drop ((∑ K ∈ Ks₁, K.card / 2) + X.card)).length)
    (ht_pos : 1 ≤ (b.drop (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2)).length)
    (hfitA : excessSum (a.drop ((∑ K ∈ Ks₁, K.card / 2) + X.card)) +
      2 * (a.drop ((∑ K ∈ Ks₁, K.card / 2) + X.card)).length ≤ K_star.card)
    (hfitB : excessSum (b.drop (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2)) +
      2 * (b.drop (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2)).length ≤ K_star.card)
    (hst : K_star.card / 2 + 2 ≤ (a.drop ((∑ K ∈ Ks₁, K.card / 2) + X.card)).length +
      (b.drop (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2)).length)
    (Z : Finset (Fin N))
    (hZe_le : Z.card + (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) Z).edgeSet.ncard ≤
      (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard)
    (hnot_u1 : a_top.length + countGe b_top 2 - 1 ≤ countGe a_top 2 + b_top.length - 1 ∨
      ∃ h ∈ Finset.Icc 2 D, ∃ u₀ v₀ : ℕ, 2 ≤ u₀ ∧ 1 ≤ v₀ ∧ u₀ + v₀ = h + 1 ∧
        (h ≠ h_C ∨ 2 ≤ v₀) ∧
        layerW (shiftFam n m d S 0) h + K_star.card / 2 + 1 ≤
          ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
          countGe (a.drop ((∑ K ∈ Ks₁, K.card / 2) + X.card)) u₀ +
          countGe (b.drop (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2)) v₀) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
  set Δ := w_tot + X.card
  set W₁ := ∑ K ∈ Ks₁, K.card / 2
  set W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  have hval := isValidFam_shiftFam hn hm d S 0 (a, b) hmem
  have hval_top := isValidFam_shiftFam hn hm d S 0 (a_top, b_top) htop
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  have hKs₂_sub : Ks₂ ⊆ Ks.toFinset.erase K_star := Finset.sdiff_subset
  have hsdiff_eq : (Ks.toFinset.erase K_star) \ Ks₂ = Ks₁ := Finset.sdiff_sdiff_eq_self hKs₁
  let w : FitBdryL3 := {
    N := N, D := D, hD := hD4, G := G, Ks := Ks, hcomp := hcomp,
    X := X, K_star := K_star, hK := hK, Ks₁ := Ks₂, hKs₁ := hKs₂_sub,
    a := b, b := a, ha := hval.2, hb := hval.1, hArr := arrows_swap (hG (a, b) hmem)
  }
  have hw_a'_eq : w.a' = b.drop W₂ := rfl
  have hw_b'_eq : w.b' = a.drop (W₁ + X.card) := by
    change a.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₂, K.card / 2) + X.card) = a.drop (W₁ + X.card)
    rw [hsdiff_eq]
  have hKcard : w.K_star.card = 2 * w.w_star + 1 := by
    have := oddDegDComp_card_eq (hcomp K_star hK); dsimp only [w, FitBdryL3.w_star]; omega
  have ht_pos_w : 1 ≤ w.a'.length := by rw [hw_a'_eq]; exact ht_pos
  have hs_pos_w : 1 ≤ w.b'.length := by rw [hw_b'_eq]; exact hs_pos
  have hfitA_w : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card := by rw [hw_a'_eq]; exact hfitB
  have hfitB_w : excessSum w.b' + 2 * w.b'.length ≤ w.K_star.card := by rw [hw_b'_eq]; exact hfitA
  have hst_w : w.w_star + 2 ≤ w.a'.length + w.b'.length := by rw [hw_a'_eq, hw_b'_eq]; change K_star.card / 2 + 2 ≤ _; omega
  have hs_le : w.a'.length ≤ w.w_star := by omega
  have ha'_v : IsValidSeq w.a' := isValidSeq_drop w.ha w.W₁ (by
    change W₂ < b.length; have : (b.drop W₂).length = b.length - W₂ := List.length_drop ..; omega)
  have hb'_v : IsValidSeq w.b' := isValidSeq_drop w.hb (w.W₂ + w.X.card) (by
    change (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₂, K.card / 2) + X.card < a.length
    rw [hsdiff_eq]; have : (a.drop (W₁ + X.card)).length = a.length - (W₁ + X.card) := List.length_drop ..; omega)
  have hSa_e : w.a'.sum + w.a'.length + w.b'.length ≤
      w.K_star.card + 1 + Z.card + (deleteVertsEdges w.H Z).edgeSet.ncard := by
    by_cases hlt_t : Z.card + (deleteVertsEdges w.H Z).edgeSet.ncard < w.b'.length
    · exact fitBdryL3_bothFit_edge_bound_left w ht_pos_w Z hlt_t
    · have hsum := list_sum_eq_len_add_excessSum ha'_v; omega
  have hSb_e : w.b'.sum + w.a'.length + w.b'.length ≤
      w.K_star.card + 1 + Z.card + (deleteVertsEdges w.H Z).edgeSet.ncard := by
    by_cases hlt_s : Z.card + (deleteVertsEdges w.H Z).edgeSet.ncard < w.a'.length - 1
    · have h1 := fitBdryL3_bothFit_edge_bound w ht_pos_w hs_le Z hlt_s
      have hsum := list_sum_eq_len_add_excessSum hb'_v; omega
    · have hsum := list_sum_eq_len_add_excessSum hb'_v; omega
  have hw_eq : (Ks.map (fun K => K.card / 2)).sum = w_tot := by
    congr 1; exact List.map_congr_left fun K hKm => by have := oddDegDComp_card_eq (hcomp K hKm); omega
  have hΔ_eq : Δ = W₁ + W₂ + X.card + w.w_star := by
    have hsum_all : ∑ K ∈ Ks.toFinset, K.card / 2 = w_tot := by rw [List.sum_toFinset _ hnd, hw_eq]
    have herase : w.w_star + ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 = w_tot := by
      rw [← hsum_all]; exact Finset.add_sum_erase Ks.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hK)
    have hpart : W₂ + W₁ = ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 := Finset.sum_sdiff hKs₁
    dsimp only [Δ]; omega
  have hgen : ∀ h ∈ Finset.Icc 1 D, ∃ u v : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ u + v = h + 1 ∧
      layerW F h + w.w_star + 1 ≤ Δ + countGe w.b' u + countGe w.a' v ∧
      (3 ≤ h → max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) <
        layerW F h → 3 ≤ v) := by
    intro h hh
    have hh1 := (Finset.mem_Icc.mp hh).1
    by_cases hW0 : layerW F h = 0
    · refine ⟨1, h, le_rfl, hh1, by omega, ?_, fun _ hlt => by omega⟩
      have hcg1 : countGe w.b' 1 = w.b'.length := ns_countGe_one_eq_length hb'_v
      have : w.w_star ≤ Δ := by omega
      omega
    · obtain ⟨x₁, hx₁S, u₁, v₁, hu₁, hv₁, huv₁, hAn, hBm, hEq⟩ :=
        layerW_shiftFam_achieved_UV hn hm hS hh1 (Nat.pos_of_ne_zero hW0)
      have hx₁_le : x₁ ≤ d := hS x₁ hx₁S
      set a₁ := n.drop x₁; set b₁ := m.drop (d - x₁)
      have hca₁ : countGe a₁ u₁ = countGe n u₁ - x₁ := ns_countGe_drop_antitone hn.2.2 x₁ u₁
      have hcb₁ : countGe b₁ v₁ = countGe m v₁ - (d - x₁) := ns_countGe_drop_antitone hm.2.2 (d - x₁) v₁
      have hmem₁ : (a₁, b₁) ∈ F := by
        rw [mem_shiftFam_iff]
        refine ⟨⟨List.ne_nil_of_length_pos (by have : countGe a₁ u₁ ≤ a₁.length := List.length_filter_le ..; dsimp only; omega),
          List.ne_nil_of_length_pos (by have : countGe b₁ v₁ ≤ b₁.length := List.length_filter_le ..; dsimp only; omega)⟩,
          x₁, hx₁S, 0, le_rfl,
          (dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))).symm,
          by rw [Nat.sub_zero]; exact (dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))).symm⟩
      have hca₁_pos : 1 ≤ countGe a₁ u₁ := by omega
      have hcb₁_pos : 1 ≤ countGe b₁ v₁ := by omega
      have hEq_ab : layerW (shiftFam n m d S 0) h = countGe a₁ u₁ + countGe b₁ v₁ - 1 := by omega
      have htr := shiftFam_uv_le_of_mem hn hm hS hmem hmem₁ (u := u₁) (v := v₁) hca₁_pos hcb₁_pos
      have hca' : countGe w.b' u₁ = countGe a u₁ - (W₁ + X.card) := by
        rw [hw_b'_eq]; exact ns_countGe_drop_antitone hval.1.2.2 (W₁ + X.card) u₁
      have hcb' : countGe w.a' v₁ = countGe b v₁ - W₂ := by
        rw [hw_a'_eq]; exact ns_countGe_drop_antitone hval.2.2.2 W₂ v₁
      refine ⟨u₁, v₁, hu₁, hv₁, huv₁, ?_, fun hh3 hChit_h =>
        chit_witness_v_ge3 hn hm hS htop hh3 hChit_h hmem₁ hv₁ huv₁ hca₁_pos hcb₁_pos hEq_ab⟩
      change layerW F h = _ at hEq_ab; omega
  have hex_u2 : ∃ h_u ∈ Finset.Icc 2 D, ∃ u₀ v₀ : ℕ, 2 ≤ u₀ ∧ 1 ≤ v₀ ∧ u₀ + v₀ = h_u + 1 ∧
      (h_u ≠ h_C ∨ 2 ≤ v₀) ∧
      layerW F h_u + w.w_star + 1 ≤ Δ + countGe w.b' u₀ + countGe w.a' v₀ := by
    rcases hnot_u1 with hbrA | hex
    · refine ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, 2, 1, le_rfl, le_rfl, rfl,
        Or.inl (by have := (Finset.mem_Icc.mp hh_C_mem).1; omega), ?_⟩
      by_cases hW2_0 : layerW F 2 = 0
      · have hcg1 : countGe w.a' 1 = w.a'.length := ns_countGe_one_eq_length ha'_v
        omega
      · obtain ⟨x₁, hx₁S, u₁, v₁, hu₁, hv₁, huv₁, hAn, hBm, hEq⟩ :=
          layerW_shiftFam_achieved_UV hn hm hS (by omega : 1 ≤ 2) (Nat.pos_of_ne_zero hW2_0)
        have hx₁_le : x₁ ≤ d := hS x₁ hx₁S
        set a₁ := n.drop x₁; set b₁ := m.drop (d - x₁)
        have hca₁ : countGe a₁ u₁ = countGe n u₁ - x₁ := ns_countGe_drop_antitone hn.2.2 x₁ u₁
        have hcb₁ : countGe b₁ v₁ = countGe m v₁ - (d - x₁) := ns_countGe_drop_antitone hm.2.2 (d - x₁) v₁
        have hmem₁ : (a₁, b₁) ∈ F := by
          rw [mem_shiftFam_iff]
          refine ⟨⟨List.ne_nil_of_length_pos (by have : countGe a₁ u₁ ≤ a₁.length := List.length_filter_le ..; dsimp only; omega),
            List.ne_nil_of_length_pos (by have : countGe b₁ v₁ ≤ b₁.length := List.length_filter_le ..; dsimp only; omega)⟩,
            x₁, hx₁S, 0, le_rfl,
            (dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))).symm,
            by rw [Nat.sub_zero]; exact (dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))).symm⟩
        have hW2_le_top : layerW F 2 ≤ countGe a_top 2 + b_top.length - 1 := by
          have hcases : (u₁ = 1 ∧ v₁ = 2) ∨ (u₁ = 2 ∧ v₁ = 1) := by omega
          rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have h1 := shiftFam_uv_le_of_mem hn hm hS htop hmem₁ (u := 1) (v := 2) (by omega) (by omega)
            have hcg1 : countGe a_top 1 = a_top.length := ns_countGe_one_eq_length hval_top.1
            change layerW F 2 = _ at hEq; omega
          · have h1 := shiftFam_uv_le_of_mem hn hm hS htop hmem₁ (u := 2) (v := 1) (by omega) (by omega)
            have hcg1 : countGe b_top 1 = b_top.length := ns_countGe_one_eq_length hval_top.2
            change layerW F 2 = _ at hEq; omega
        have htop_le_ab : countGe a_top 2 + b_top.length - 1 ≤ countGe a 2 + b.length - 1 := by
          have h1 := shiftFam_uv_le_of_mem hn hm hS hmem htop (u := 2) (v := 1) hca_top2
            (by rw [ns_countGe_one_eq_length hval_top.2]; exact isValidSeq_length_pos hval_top.2)
          have hcg1_b : countGe b_top 1 = b_top.length := ns_countGe_one_eq_length hval_top.2
          have hcg1_b' : countGe b 1 = b.length := ns_countGe_one_eq_length hval.2
          omega
        have hca2 : countGe w.b' 2 = countGe a 2 - (W₁ + X.card) := by
          rw [hw_b'_eq]; exact ns_countGe_drop_antitone hval.1.2.2 (W₁ + X.card) 2
        have hcb1 : countGe w.a' 1 = b.length - W₂ := by
          rw [ns_countGe_one_eq_length ha'_v, hw_a'_eq]; exact List.length_drop ..
        omega
    · rcases hex with ⟨h_u, hh_u, u₀, v₀, hu₀, hv₀, huv₀, hne, hle⟩
      exact ⟨h_u, hh_u, u₀, v₀, hu₀, hv₀, huv₀, hne, by rw [hw_b'_eq, hw_a'_eq]; exact hle⟩
  obtain ⟨h_u, hh_u_mem, u₀, v₀, hu₀2, hv₀1, huv₀, hne_or_v2, hWh_u⟩ := hex_u2
  let uf_w : ℕ → ℕ := fun h =>
    if heq : h = h_u then v₀
    else if hh : h ∈ Finset.Icc 1 D then (hgen h hh).choose_spec.choose else 1
  let vf_w : ℕ → ℕ := fun h =>
    if heq : h = h_u then u₀
    else if hh : h ∈ Finset.Icc 1 D then (hgen h hh).choose else 1
  have hsum_le : ∑ h ∈ Finset.Icc 1 D, layerW F h ≤ D * Δ + H.edgeSet.ncard := by
    refine le_trans (fitBdryL3_bothFit_thm33_close w F Δ (Z.card + (deleteVertsEdges w.H Z).edgeSet.ncard)
      ht_pos_w hs_pos_w hfitA_w hfitB_w hst_w (by omega) (by omega) uf_w vf_w ?_ ?_ ?_) (by
        change D * Δ + (Z.card + (deleteVertsEdges H Z).edgeSet.ncard) ≤ D * Δ + H.edgeSet.ncard; omega)
    · intro h hh
      by_cases heq : h = h_u
      · subst heq; dsimp only [uf_w, vf_w]; rw [dif_pos rfl, dif_pos rfl]; exact ⟨hv₀1, by omega, by omega, by omega⟩
      · dsimp only [uf_w, vf_w]; rw [dif_neg heq, dif_neg heq, dif_pos hh, dif_pos hh]
        have hsp := (hgen h hh).choose_spec.choose_spec
        exact ⟨hsp.2.1, hsp.1, by omega, by omega⟩
    · refine ⟨h_C, Finset.Icc_subset_Icc_left (by omega) hh_C_mem, ?_⟩
      by_cases heq : h_C = h_u
      · dsimp only [uf_w]; rw [dif_pos heq]
        rcases hne_or_v2 with hne | hv2
        · exact absurd heq.symm hne
        · exact hv2
      · have hhC1 : h_C ∈ Finset.Icc 1 D := Finset.Icc_subset_Icc_left (by omega) hh_C_mem
        dsimp only [uf_w]; rw [dif_neg heq, dif_pos hhC1]
        have := (hgen h_C hhC1).choose_spec.choose_spec.2.2.2.2 (Finset.mem_Icc.mp hh_C_mem).1 hChit_hC
        omega
    · refine ⟨h_u, Finset.Icc_subset_Icc_left (by omega) hh_u_mem, ?_⟩
      dsimp only [vf_w]; rw [dif_pos rfl]; exact hu₀2
  have htL : targetLFam F = (∑ h ∈ Finset.Icc 1 D, layerW F h) + layerW F (D + 1) := by
    rw [targetLFam_eq_sum_layerW_D (isValidFam_shiftFam hn hm d S 0) hell,
      Finset.sum_Icc_succ_top (by omega)]
  have he_tot : D * Δ + (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + H.edgeSet.ncard ≤ G.edgeSet.ncard := by
    have hmul : D * Δ = D * w_tot + D * X.card := Nat.mul_add D w_tot X.card
    omega
  rw [htL]; omega
end Erdos561
end Mod352
