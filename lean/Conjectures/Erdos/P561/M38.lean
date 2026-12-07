import Mathlib.Order.Lattice.Nat
import Conjectures.Erdos.P561.M10
import Conjectures.Erdos.P561.M13
import Conjectures.Erdos.P561.M30
import Conjectures.Erdos.P561.M34
import Conjectures.Erdos.P561.M37
/- Adapted from github.com/rleshner/erdos-561 (1abd4cd12c3782d22916dbf41f4dfaf26c8f4cbc), MIT License, Copyright (c) 2026 Robert Leshner. -/
section Mod251
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
noncomputable section
theorem trig_close_topTau_zero_allM_exp_def (ctx : CaseIICtx) {M α₀ β₀ : ℕ}
    (hM2 : 2 ≤ M) (hMD : M + 1 ≤ ctx.D)
    (hα1 : 1 ≤ α₀) (hβ1 : 1 ≤ β₀) (hsum0 : α₀ + β₀ = M)
    (defLo : ℕ → ℕ)
    (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h + defLo h)
    (hzo : ∀ h ∈ Finset.Icc (M + 2) ctx.D, IsZOCovered ctx h)
    (hpay : layerW ctx.F (M + 1) + (∑ h ∈ Finset.Icc 1 M, defLo h) +
        (Nat.log 2 M + 1 + if 3 ≤ M ∧ (α₀ = 1 ∨ β₀ = 1) then 0 else 1) ≤
      ctx.Δ + tauAB ctx.H α₀ β₀ + ctx.Bonus) :
    ctx.Goal := by
  let αf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc (M + 2) ctx.D then (hzo h hh).choose else 0
  let βf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc (M + 2) ctx.D then (hzo h hh).choose_spec.choose else 0
  have hpeel := degree_peel_sum_topTau_skip_allM_exp (D := ctx.D) (s := ctx.D + 1)
    hM2 (by omega) hα1 hβ1 hsum0 ctx.hn ctx.hm ctx.hS' ctx.hH_arr ctx.hIH ctx.hF'_lt αf βf
    (fun h hh => by
      have hh' : h ∈ Finset.Icc (M + 2) ctx.D := by simpa only [Nat.add_sub_cancel] using hh
      simp only [αf, βf, dif_pos hh']
      have r := (hzo h hh').choose_spec.choose_spec; exact ⟨r.1, r.2.1⟩)
    (fun h hh => by simp only [Finset.mem_Icc] at hh; omega)
  have hhi_emp : Finset.Icc (ctx.D + 1 + 1) ctx.D = ∅ := Finset.Icc_eq_empty (by omega)
  rw [Nat.add_sub_cancel, hhi_emp, Finset.sum_empty, add_zero] at hpeel
  change (∑ h ∈ Finset.Icc 1 M, layerW ctx.F' h) + tauAB ctx.H α₀ β₀ +
    (∑ h ∈ Finset.Icc (M + 2) ctx.D, tauAB ctx.H (αf h) (βf h)) ≤ _ at hpeel
  have hlow_sum : ∑ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤
      M * ctx.Δ + (∑ h ∈ Finset.Icc 1 M, layerW ctx.F' h) + ∑ h ∈ Finset.Icc 1 M, defLo h := by
    calc ∑ h ∈ Finset.Icc 1 M, layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc 1 M, (ctx.Δ + layerW ctx.F' h + defLo h) := Finset.sum_le_sum hlow
      _ = M * ctx.Δ + (∑ h ∈ Finset.Icc 1 M, layerW ctx.F' h) + ∑ h ∈ Finset.Icc 1 M, defLo h := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]; simp
  have hhi_sum : ∑ h ∈ Finset.Icc (M + 2) ctx.D, layerW ctx.F h ≤
      (ctx.D - (M + 1)) * ctx.Δ + ∑ h ∈ Finset.Icc (M + 2) ctx.D, tauAB ctx.H (αf h) (βf h) := by
    calc ∑ h ∈ Finset.Icc (M + 2) ctx.D, layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc (M + 2) ctx.D, (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => by simp only [αf, βf, dif_pos hh]; exact (hzo h hh).choose_spec.choose_spec.2.2)
      _ = (ctx.D - (M + 1)) * ctx.Δ + ∑ h ∈ Finset.Icc (M + 2) ctx.D, tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : ctx.D + 1 - (M + 2) = ctx.D - (M + 1) := by omega
          rw [this]
  have hsplit : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
      (∑ h ∈ Finset.Icc 1 M, layerW ctx.F h) + layerW ctx.F (M + 1) +
      ∑ h ∈ Finset.Icc (M + 2) ctx.D, layerW ctx.F h := by
    have h1 : Finset.Icc 1 ctx.D = Finset.Icc 1 (M + 1) ∪ Finset.Icc (M + 2) ctx.D := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (M + 1)) (Finset.Icc (M + 2) ctx.D) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    have h2 : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_union hdisj, h2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; omega
  have hΔ_sum : M * ctx.Δ + ctx.Δ + (ctx.D - (M + 1)) * ctx.Δ = ctx.D * ctx.Δ := by
    have h1 : M + 1 + (ctx.D - (M + 1)) = ctx.D := by omega
    calc M * ctx.Δ + ctx.Δ + (ctx.D - (M + 1)) * ctx.Δ = (M + 1 + (ctx.D - (M + 1))) * ctx.Δ := by ring
      _ = ctx.D * ctx.Δ := by rw [h1]
  have he : ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard := ctx.he_tot
  have hbon : ctx.need + ctx.Bonus = ctx.E_const := by
    have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
  change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
  linarith only [hlow_sum, hhi_sum, hsplit, hΔ_sum, hpeel, hpay, he, hbon]
lemma s_rest_mem_S' {ctx : CaseIICtx} {K_max : Finset (Fin ctx.N)} {z₀ : ℕ}
    (hz0 : z₀ ∈ ctx.S_rest K_max) : z₀ ∈ ctx.S' := by
  unfold CaseIICtx.S_rest at hz0
  unfold CaseIICtx.S'
  rcases mem_finsetAdd_iff.mp hz0 with ⟨a, ha, t, ht, rfl⟩
  rcases mem_achievableSet_iff.mp ht with ⟨Ks_r, hsub, r₁, hr₁, rfl⟩
  refine mem_finsetAdd_iff.mpr ⟨a, ha, _, mem_achievableSet_iff.mpr ⟨Ks_r, ?_, r₁, hr₁, rfl⟩, rfl⟩
  intro K hK; exact List.mem_toFinset.mpr ((ctx.hnd.mem_erase_iff.mp (List.mem_toFinset.mp (hsub hK))).2)
lemma not_both_ge_of_trapped {ctx : CaseIICtx} (hk0 : ctx.k = 0) {h_t : ℕ}
    (w_t : TrappedWitness ctx h_t) {z : ℕ} (hzS' : z ∈ ctx.S')
    (hAn : z < countGe ctx.n w_t.u) (hBm : ctx.d + ctx.Δ - z < countGe ctx.m w_t.v) : False := by
  obtain ⟨x,hx,j,hj,ha,hb,_,_,_,_⟩ := trappedWitness_to_UV w_t
  exact untrapped_no_dom w_t hx hj ha hb hzS' hAn hBm ⟨by omega,by omega⟩
lemma stage1_bad_mem_T {ctx : CaseIICtx} (hk0 : ctx.k = 0)
    (w_trig : TrappedWitness ctx 3) (hu2 : w_trig.u = 2) (hv2 : w_trig.v = 2)
    {s : ℕ} (hs4 : 4 ≤ s) (hsD : s ≤ ctx.D) (hnotZO : ¬ IsZOCovered ctx s) :
    s ∈ ctx.T := by
  exact u_le2_v_le2_all_bad_trapped hk0 w_trig hu2.le hv2.le (mem_Icc.mpr ⟨by omega,hsD⟩) hnotZO
lemma bdry_x_gt_q_zo_surp {ctx : CaseIICtx} {h : ℕ}
    (w : TrappedWitness ctx h) (hv1 : w.v = 1)
    (hx_gt : (2 * w.w_star + 1 + w.b_star) / (h + 1) < w.x_u) :
    layerW ctx.F h + (w.w_star - (2 * w.w_star + 1 + w.b_star) / (h + 1)) ≤
      ctx.Δ + tauAB ctx.H (h - 1) 0 := by
  have ⟨hh2, _⟩ := w.hh_bounds
  have ⟨hsub, _⟩ := w.hWh_sub_Δ
  have hKcard := w.hK_card
  have hu_eq : w.u = h := by have := w.huv; omega
  have hcap_eq : noTrigBCap w.b_star w.u w.v = w.b_star := by
    unfold noTrigBCap; rw [if_neg (by omega)]
  have hy_pos : 0 < countGe (w.b.drop ((∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁, K.card / 2) + ctx.X.card)) w.v := by
    have := w.hyv_lo; dsimp only [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂] at *; omega
  have hcap_le : starPackCapGe w.a' w.u (w.K_star.card - 0 + (noTrigBCap w.b_star w.u w.v - 0)) ≤
      (2 * w.w_star + 1 + w.b_star) / (h + 1) := by
    rw [Nat.sub_zero, Nat.sub_zero, hKcard, hcap_eq, hu_eq]
    exact starPackCapGe_le_div w.a' h (2 * w.w_star + 1 + w.b_star)
  have hobs := lemma43_split_pack_obstruction_smart w.ha w.hb w.hArr w.hK w.hKs₁
    w.hbstar_deg (by omega : 2 ≤ w.u) (by omega : 1 ≤ w.v) (Nat.zero_le _)
    (lt_of_le_of_lt hcap_le (by simpa [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁] using hx_gt))
    hy_pos
  change w.x_u + w.y_v ≤ starPackCapGe w.a' w.u (w.K_star.card - 0 + (noTrigBCap w.b_star w.u w.v - 0)) +
    0 + 1 + tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
  have hKb := ctx.hK_bounds w.hK
  have hq_le : (2 * w.w_star + 1 + w.b_star) / (h + 1) ≤ w.w_star := by
    have hlt := gap2Q_lt_w (w := w.w_star) (bstar := w.b_star) hKb.2.2.1
      (by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega) hh2
    unfold gap2Q at hlt; omega
  have htau_eq : tauAB ctx.H (w.u - 1) (w.v - 1) = tauAB ctx.H (h - 1) 0 := by rw [hu_eq, hv1]
  rw [htau_eq] at hobs
  omega
lemma fred_notT_U1_zo_surp {ctx : CaseIICtx} (hk0 : ctx.k = 0)
    {K_max : Finset (Fin ctx.N)} (hK_max : K_max ∈ ctx.Ks)
    {h z₀ : ℕ} (hh4 : 4 ≤ h) (hz0 : z₀ ∈ ctx.S_rest K_max)
    (hAn : z₀ < countGe ctx.n 1) (hBm : ctx.d + ctx.Δ - z₀ < countGe ctx.m h)
    (hWh_le : layerW ctx.F h - ctx.Δ ≤ countGe ctx.n 1 + countGe ctx.m h - (ctx.d + ctx.Δ) - 1) :
    layerW ctx.F h + (K_max.card / 2 - (2 * (K_max.card / 2) + 1 + bdryDef ctx.G ctx.D K_max) / (h + 1)) ≤
      ctx.Δ + tauAB ctx.H 0 (h - 1) := by
  have hKcard := ctx.hodd K_max hK_max
  have hKb := ctx.hK_bounds hK_max
  rcases mem_finsetAdd_iff.mp hz0 with ⟨x', hx'S, w', hw'A, rfl⟩
  rcases mem_achievableSet_iff.mp hw'A with ⟨Ks₁, hKs₁_er, r', hr'X, rfl⟩
  have hKs₁_sub : Ks₁ ⊆ ctx.Ks.toFinset.erase K_max := by
    intro K hKm
    have hm := List.mem_toFinset.mp (hKs₁_er hKm)
    have ⟨hne, hmem⟩ := (ctx.hnd.mem_erase_iff).mp hm
    exact Finset.mem_erase.mpr ⟨hne, List.mem_toFinset.mpr hmem⟩
  obtain ⟨X_R, hXR_sub, hXR_card⟩ := Finset.exists_subset_card_eq hr'X
  set X_B := ctx.X \ X_R
  have hXB_card : X_B.card = ctx.X.card - r' := by
    rw [Finset.card_sdiff_of_subset hXR_sub, hXR_card]
  set G₁ := deleteVertsEdges ctx.G X_R
  let a0 := ctx.n.drop x'
  let b0 := ctx.m.drop (ctx.d - x')
  have hx'd := ctx.hS x' hx'S
  have hsum_all : ∑ K ∈ ctx.Ks.toFinset, K.card / 2 = (ctx.Ks.map (fun K => K.card / 2)).sum :=
    List.sum_toFinset _ ctx.hnd
  have hΔ_def : ctx.Δ = (ctx.Ks.map (fun K => K.card / 2)).sum + ctx.X.card := rfl
  set Ks₂ := (ctx.Ks.toFinset.erase K_max) \ Ks₁
  have hW_sum : (∑ K ∈ Ks₁, K.card / 2) + K_max.card / 2 + (∑ K ∈ Ks₂, K.card / 2) =
      (ctx.Ks.map (fun K => K.card / 2)).sum := by
    have h1 := Finset.sum_sdiff (f := fun K : Finset (Fin ctx.N) => K.card / 2) hKs₁_sub
    have h2 := Finset.add_sum_erase ctx.Ks.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hK_max)
    dsimp only [Ks₂]; omega
  have hca0 : countGe a0 1 = countGe ctx.n 1 - x' := ns_countGe_drop_antitone ctx.hn.2.2 x' 1
  have hcb0 : countGe b0 h = countGe ctx.m h - (ctx.d - x') := ns_countGe_drop_antitone ctx.hm.2.2 _ h
  have ha0_ne : a0 ≠ [] := fun ha0 => by
    rw [ha0] at hca0; rw [show countGe [] 1 = 0 from rfl] at hca0; omega
  have hb0_ne : b0 ≠ [] := fun hb0 => by
    rw [hb0] at hcb0; rw [show countGe [] h = 0 from rfl] at hcb0; omega
  have hmemF : (a0, b0) ∈ ctx.F := by
    rw [CaseIICtx.F, mem_shiftFam_iff]
    refine ⟨⟨ha0_ne, hb0_ne⟩, x', hx'S, 0, Nat.zero_le _, ?_, ?_⟩
    · exact (dropSeqIter_zero (fun y hy => ctx.hn.2.1 y (List.mem_of_mem_drop hy))).symm
    · rw [hk0]; exact (dropSeqIter_zero (fun y hy => ctx.hm.2.1 y (List.mem_of_mem_drop hy))).symm
  have ha0_val := (ctx.hF_val _ hmemF).1
  have hb0_val := (ctx.hF_val _ hmemF).2
  have hxr'_lt : x' + r' < countGe ctx.n 1 := by omega
  have hr'_lt : r' < a0.length := by
    have hlen : countGe a0 1 = a0.length := ns_countGe_one_eq_length ha0_val
    omega
  have hG1_arr : Arrows G₁ (starForestL (a0.drop r')) (starForestL b0) := by
    have h := arrows_symm (arrows_deleteVertsEdges_right hb0_val ha0_val (arrows_symm (ctx.hG _ hmemF)) X_R (by rw [hXR_card]; exact hr'_lt))
    rwa [hXR_card] at h
  have ha1_val : IsValidSeq (a0.drop r') := isValidSeq_drop ha0_val r' hr'_lt
  have hH_eq : deleteVertsEdges (delIntEdgesList G₁ ctx.Ks) X_B = ctx.H := by
    ext p q
    simp only [CaseIICtx.H, G₁, X_B, deleteVertsEdges, delIntEdgesList_adj_iff, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨⟨hG, hpR, hqR⟩, hnotK⟩, hpB, hqB⟩
      exact ⟨⟨hG, hnotK⟩, fun hpX => hpB ⟨hpX, hpR⟩, fun hqX => hqB ⟨hqX, hqR⟩⟩
    · rintro ⟨⟨hG, hnotK⟩, hpX, hqX⟩
      exact ⟨⟨⟨hG, fun h => hpX (hXR_sub h), fun h => hqX (hXR_sub h)⟩, hnotK⟩,
        fun h => hpX h.1, fun h => hqX h.1⟩
  have hbf1 : ∀ K ∈ ctx.Ks, ∑ x ∈ K, (delIntEdgesList G₁ ctx.Ks).degree x ≤ bdryDef ctx.G ctx.D K := by
    intro K hKm
    refine le_trans (Finset.sum_le_sum (fun x _ => ?_)) (sum_degree_delIntEdgesList_le_bdryDef hKm (ctx.hcomp K hKm))
    rw [← (delIntEdgesList G₁ ctx.Ks).card_neighborFinset_eq_degree,
        ← (delIntEdgesList ctx.G ctx.Ks).card_neighborFinset_eq_degree]
    refine Finset.card_le_card (fun w hw => ?_)
    rw [mem_neighborFinset, delIntEdgesList_adj_iff] at hw ⊢
    exact ⟨(deleteVertsEdges_le ctx.G X_R) hw.1, hw.2⟩
  have hca1 : countGe ((a0.drop r').drop (∑ K ∈ Ks₁, K.card / 2)) 1 =
      countGe ctx.n 1 - (x' + ((∑ K ∈ Ks₁, K.card / 2) + r')) := by
    rw [ns_countGe_drop_antitone ha1_val.2.2, ns_countGe_drop_antitone ha0_val.2.2, hca0]; omega
  have hcb1 : countGe (b0.drop ((∑ K ∈ Ks₂, K.card / 2) + X_B.card)) h =
      (countGe ctx.m h - (ctx.d + ctx.Δ - (x' + ((∑ K ∈ Ks₁, K.card / 2) + r')))) + K_max.card / 2 := by
    rw [ns_countGe_drop_antitone hb0_val.2.2, hcb0]; omega
  have hcap_eq : noTrigBCap (bdryDef ctx.G ctx.D K_max) 1 h = bdryDef ctx.G ctx.D K_max := by
    unfold noTrigBCap; rw [if_neg (by omega)]
  have hq_lt : (2 * (K_max.card / 2) + 1 + bdryDef ctx.G ctx.D K_max) / (h + 1) < K_max.card / 2 := by
    have h3b := (hK_bounds_3b_add2_le ctx hK_max).1
    have hlt := gap2Q_lt_w (w := K_max.card / 2) (bstar := bdryDef ctx.G ctx.D K_max) (u := h) hKb.2.2.1
      (by omega) (by omega)
    unfold gap2Q at hlt; omega
  have hcap := starPackCapGe_le_div (b0.drop ((∑ K ∈ Ks₂, K.card / 2) + X_B.card)) h
    (2 * (K_max.card / 2) + 1 + bdryDef ctx.G ctx.D K_max)
  have hobs := lemma43_split_pack_obstruction_smart_symm (t := 0) ha1_val hb0_val hG1_arr
    hK_max hKs₁_sub (X := X_B) (hbf1 K_max hK_max) le_rfl (by omega : 2 ≤ h) (Nat.zero_le _)
    (by
      rw [Nat.sub_zero, Nat.sub_zero, hKcard, hcap_eq]
      change starPackCapGe (b0.drop ((∑ K ∈ Ks₂, K.card / 2) + X_B.card)) h _ <
        countGe (b0.drop ((∑ K ∈ Ks₂, K.card / 2) + X_B.card)) h
      omega)
    (by rw [hca1]; omega)
  change countGe ((a0.drop r').drop (∑ K ∈ Ks₁, K.card / 2)) 1 +
      countGe (b0.drop ((∑ K ∈ Ks₂, K.card / 2) + X_B.card)) h ≤
    starPackCapGe (b0.drop ((∑ K ∈ Ks₂, K.card / 2) + X_B.card)) h
      (K_max.card - 0 + (noTrigBCap (bdryDef ctx.G ctx.D K_max) 1 h - 0)) + 0 + 1 +
      tauAB (deleteVertsEdges (delIntEdgesList G₁ ctx.Ks) X_B) (1 - 1) (h - 1) at hobs
  rw [hH_eq, Nat.sub_zero, Nat.sub_zero, Nat.sub_self, hKcard, hcap_eq, hca1, hcb1] at hobs
  have hsum_add : countGe ctx.n 1 - (x' + ((∑ K ∈ Ks₁, K.card / 2) + r')) +
      (countGe ctx.m h - (ctx.d + ctx.Δ - (x' + ((∑ K ∈ Ks₁, K.card / 2) + r')))) =
      countGe ctx.n 1 + countGe ctx.m h - (ctx.d + ctx.Δ) := by omega
  omega
lemma apply_bRB_choice {ctx : CaseIICtx} {h G_R G_B b_R b_B tgt : ℕ}
    (w : TrappedWitness ctx h)
    (hRed : ∀ t, t ≤ 2 * w.w_star + 1 → t < w.y_v + G_B →
      (2 * w.w_star + 1 - t + (b_R - t)) / (w.u + 1) < w.x_u + G_R →
      layerW ctx.F h + (w.w_star + G_R + G_B - (2 * w.w_star + 1 - t + (b_R - t)) / (w.u + 1) - t) ≤
        ctx.Δ + tauAB ctx.H (w.u - 1) (w.v - 1))
    (hBlue : ∀ t, t ≤ 2 * w.w_star + 1 → t < w.x_u + G_R →
      (2 * w.w_star + 1 - t + (b_B - t)) / (w.v + 1) < w.y_v + G_B →
      layerW ctx.F h + (w.w_star + G_R + G_B - (2 * w.w_star + 1 - t + (b_B - t)) / (w.v + 1) - t) ≤
        ctx.Δ + tauAB ctx.H (w.u - 1) (w.v - 1))
    (hch : (∃ t, t ≤ 2 * w.w_star + 1 ∧ t < w.y_v + G_B ∧
        (2 * w.w_star + 1 - t + (b_R - t)) / (w.u + 1) < w.x_u + G_R ∧
        tgt ≤ w.w_star + G_R + G_B - (2 * w.w_star + 1 - t + (b_R - t)) / (w.u + 1) - t) ∨
      (∃ t, t ≤ 2 * w.w_star + 1 ∧ t < w.x_u + G_R ∧
        (2 * w.w_star + 1 - t + (b_B - t)) / (w.v + 1) < w.y_v + G_B ∧
        tgt ≤ w.w_star + G_R + G_B - (2 * w.w_star + 1 - t + (b_B - t)) / (w.v + 1) - t)) :
    layerW ctx.F h + tgt ≤ ctx.Δ + tauAB ctx.H (w.u - 1) (w.v - 1) := by
  rcases hch with ⟨t, h1, h2, h3, h4⟩ | ⟨t, h1, h2, h3, h4⟩
  · have := hRed t h1 h2 h3; omega
  · have := hBlue t h1 h2 h3; omega
lemma apply_bRB_choice_symm {ctx : CaseIICtx} {h G_R G_B b_R b_B tgt : ℕ}
    (w : TrappedWitness ctx h)
    (hRed : ∀ t, t ≤ 2 * w.w_star + 1 → t < w.y_v + G_B →
      (2 * w.w_star + 1 - t + (b_R - t)) / (w.u + 1) < w.x_u + G_R →
      layerW ctx.F h + (w.w_star + G_R + G_B - (2 * w.w_star + 1 - t + (b_R - t)) / (w.u + 1) - t) ≤
        ctx.Δ + tauAB ctx.H (w.u - 1) (w.v - 1))
    (hBlue : ∀ t, t ≤ 2 * w.w_star + 1 → t < w.x_u + G_R →
      (2 * w.w_star + 1 - t + (b_B - t)) / (w.v + 1) < w.y_v + G_B →
      layerW ctx.F h + (w.w_star + G_R + G_B - (2 * w.w_star + 1 - t + (b_B - t)) / (w.v + 1) - t) ≤
        ctx.Δ + tauAB ctx.H (w.u - 1) (w.v - 1))
    (hch : (∃ t, t ≤ 2 * w.w_star + 1 ∧ t < w.x_u + G_R ∧
        (2 * w.w_star + 1 - t + (b_B - t)) / (w.v + 1) < w.y_v + G_B ∧
        tgt ≤ w.w_star + G_B + G_R - (2 * w.w_star + 1 - t + (b_B - t)) / (w.v + 1) - t) ∨
      (∃ t, t ≤ 2 * w.w_star + 1 ∧ t < w.y_v + G_B ∧
        (2 * w.w_star + 1 - t + (b_R - t)) / (w.u + 1) < w.x_u + G_R ∧
        tgt ≤ w.w_star + G_B + G_R - (2 * w.w_star + 1 - t + (b_R - t)) / (w.u + 1) - t)) :
    layerW ctx.F h + tgt ≤ ctx.Δ + tauAB ctx.H (w.u - 1) (w.v - 1) := by
  rcases hch with ⟨t, h1, h2, h3, h4⟩ | ⟨t, h1, h2, h3, h4⟩
  · have := hBlue t h1 h2 h3; omega
  · have := hRed t h1 h2 h3; omega
lemma stage1_s0_has_two {w b Gt u v x y bonus : ℕ}
    (h3b2 : 3 * b + 2 ≤ 2 * w) (hbGt : b = 0 ∨ b ≤ 6 * Gt + 1)
    (hbon1 : 1 ≤ bonus) (hbon2 : 1 ≤ b → 2 ≤ bonus)
    (hu2 : 2 ≤ u) (hv2 : 2 ≤ v) (hs5 : 6 ≤ u + v) (hnotEE : ¬ (Even (u - 1) ∧ Even (v - 1)))
    (hx : x ≤ (2 * w + 1 + b) / (u + 1)) (hy : y ≤ (2 * w + 1 + b) / (v + 1))
    (hE_gt : (w + Gt - (2 * w + 1 + b) / 3) + bonus < (x + y - 1 - w) + 1) :
    u = 2 ∨ v = 2 := by
  by_contra hno; push Not at hno
  have h3q : 3 * ((2 * w + 1 + b) / 3) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have h4q : 4 * ((2 * w + 1 + b) / 4) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 4
  have h5q : 5 * ((2 * w + 1 + b) / 5) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 5
  have h4 : 4 ≤ u ∨ 4 ≤ v := by
    by_contra hlt; push Not at hlt
    exact hnotEE ⟨by rw [show u = 3 by omega]; decide, by rw [show v = 3 by omega]; decide⟩
  have hxy : 20 * (x + y) ≤ 9 * (2 * w + 1 + b) := by
    rcases h4 with hu4 | hv4
    · have h1 := le_trans hx (Nat.div_le_div_left (by omega : 5 ≤ u + 1) (by omega))
      have h2 := le_trans hy (Nat.div_le_div_left (by omega : 4 ≤ v + 1) (by omega)); omega
    · have h1 := le_trans hx (Nat.div_le_div_left (by omega : 4 ≤ u + 1) (by omega))
      have h2 := le_trans hy (Nat.div_le_div_left (by omega : 5 ≤ v + 1) (by omega)); omega
  rcases hbGt with rfl | hG
  · omega
  · by_cases hb0 : b = 0
    · subst hb0; omega
    · have := hbon2 (by omega); omega
lemma stage1_s1_ge6_surp {c : CaseIICtx} (htop : CaseIITopData c)
    {K_max : Finset (Fin c.N)} (hK_max : K_max ∈ c.Ks) (hb1 : 1 ≤ bdryDef c.G c.D K_max)
    {s₁ : ℕ} (hs₁6 : 6 ≤ s₁) (_hs₁D : s₁ ≤ c.D)
    (w₁ : TrappedWitness c s₁) (hK₁ : w₁.K_star = K_max) (hNT₁ : IsNoTrigBounded w₁)
    (hnotZO₁ : ¬ IsZOCovered c s₁) :
    layerW c.F s₁ + (K_max.card / 2 + (bdryDef c.G c.D K_max + 4) / 6 -
        (2 * (K_max.card / 2) + 1 + bdryDef c.G c.D K_max) / 3) ≤
      c.Δ + tauAB c.H (w₁.u - 1) (w₁.v - 1) := by
  have hKb := c.hK_bounds hK_max
  have h3b2 := (hK_bounds_3b_add2_le c hK_max).1
  have hw₁_eq : w₁.w_star = K_max.card / 2 := by simp [TrappedWitness.w_star, hK₁]
  have hb₁_eq : w₁.b_star = bdryDef c.G c.D K_max := by simp [TrappedWitness.b_star, hK₁]
  have ⟨hW1_sub, _⟩ := w₁.hWh_sub_Δ
  have hx₁_lo : 2 ≤ w₁.x_u := by
    have := w₁.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁]; omega
  have hy₁_lo : 2 ≤ w₁.y_v := w₁.hyv_lo
  have hW1_pos : 1 ≤ layerW c.F s₁ - c.Δ := by
    by_contra h0; push Not at h0
    exact hnotZO₁ ⟨0, s₁ - 1, by omega, Or.inl rfl, by omega⟩
  obtain ⟨G1R, G1B, b1R, b1B, hb1RB, hb1G, _, h1Red, h1Blue⟩ :=
    witness_multi_smart_bRB_full htop w₁ hNT₁.1 hNT₁.2.1
  rw [hb₁_eq] at hb1RB hb1G
  exact apply_bRB_choice w₁ h1Red h1Blue (by
    simpa only [hw₁_eq] using trig_s1_s1_ge6_surp_arith hKb.2.2.1 h3b2 hb1 hb1RB
      (dR := w₁.u + 1) (dB := w₁.v + 1) (by have := hNT₁.1; omega) (by have := hNT₁.2.1; omega)
      (by have := w₁.huv; omega) (hb1G.resolve_left (by omega)) hx₁_lo hy₁_lo
      (by simpa [hw₁_eq, hb₁_eq] using hNT₁.2.2.1) (by simpa [hw₁_eq, hb₁_eq] using hNT₁.2.2.2) (by omega))
lemma stage1_gap_Kmax_of_witness {c : CaseIICtx} (htop : CaseIITopData c)
    {K_max : Finset (Fin c.N)} (hK_max : K_max ∈ c.Ks) {h' G'R G'B : ℕ}
    (w' : TrappedWitness c h')
    (hK2gap : ∀ K₃ ∈ c.Ks, K₃ ≠ w'.K_star →
      K₃.card / 2 - (2 * (K₃.card / 2) + 1 + bdryDef c.G c.D K₃) / 3 ≤ G'R + G'B) :
    bdryDef c.G c.D K_max = 0 ∨ bdryDef c.G c.D K_max ≤ 6 * (G'R + G'B) + 1 := by
  have hKb := c.hK_bounds hK_max
  by_cases hKs2 : 2 ≤ c.Ks.length
  · right
    have hcard_er : 1 ≤ (c.Ks.toFinset.erase w'.K_star).card := by
      rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr w'.hK), List.toFinset_card_of_nodup c.hnd]; omega
    obtain ⟨K₃, hK₃e⟩ := Finset.card_pos.mp (by omega : 0 < (c.Ks.toFinset.erase w'.K_star).card)
    have hK₃m := List.mem_toFinset.mp (Finset.mem_of_mem_erase hK₃e)
    have hne := (Finset.mem_erase.mp hK₃e).1
    have hKb3 := c.hK_bounds hK₃m
    have hwb := (w_sub_q2_of_b c.hD5 hKb.1 hKb3.2.2.2 hKb3.1).2
    have hgap := hK2gap K₃ hK₃m hne
    omega
  · left
    by_contra hne
    have h1 : 1 ≤ (c.Ks.map (bdryDef c.G c.D)).sum :=
      le_trans (by omega : 1 ≤ bdryDef c.G c.D K_max) (List.le_sum_of_mem (List.mem_map_of_mem hK_max))
    exact hKs2 (htop.hb_pos_Ks2 h1)
lemma stage1_close_skip_small_h' (c : CaseIICtx) (htop : CaseIITopData c) (hnoFB : ¬ HasFitBdry c)
    {K_max : Finset (Fin c.N)} (hK_max : K_max ∈ c.Ks)
    {s₀ h' Gt : ℕ} (hh'4 : 4 ≤ h') (hh'lt : h' < s₀) (hs₀D : s₀ ≤ c.D)
    (hzo_mid : ∀ h ∈ Finset.Icc 4 (s₀ - 1), IsZOCovered c h)
    (hbGt : bdryDef c.G c.D K_max = 0 ∨ bdryDef c.G c.D K_max ≤ 6 * Gt + 1)
    (hS3 : layerW c.F 3 + (K_max.card / 2 + Gt - (2 * (K_max.card / 2) + 1 + bdryDef c.G c.D K_max) / 3) ≤
      c.Δ + tauAB c.H 1 1)
    (w₀ : TrappedWitness c s₀) (hK₀ : w₀.K_star = K_max) (hNT₀ : IsNoTrigBounded w₀)
    (hnotZO₀ : ¬ IsZOCovered c s₀)
    (hE₀_gt : c.Δ + (K_max.card / 2 + Gt - (2 * (K_max.card / 2) + 1 + bdryDef c.G c.D K_max) / 3) + c.Bonus <
      layerW c.F s₀ + 1)
    (hEh'_le : (h' = 4 ∧ layerW c.F 4 - c.Δ + 1 ≤ (7 * (K_max.card / 2) + 3) / 12) ∨
               (5 ≤ h' ∧ layerW c.F h' - c.Δ + 1 ≤ (8 * (K_max.card / 2) + 3) / 12)) :
    c.Goal := by
  set w := K_max.card / 2
  set b := bdryDef c.G c.D K_max
  have hw_eq : w₀.w_star = w := by simp [TrappedWitness.w_star, hK₀, w]
  have hb_eq : w₀.b_star = b := by simp [TrappedWitness.b_star, hK₀, b]
  have hKb := c.hK_bounds hK_max
  have h3b2 := (hK_bounds_3b_add2_le c hK_max).1
  have hu₀ := hNT₀.1; have hv₀ := hNT₀.2.1; have huv₀ := w₀.huv
  have ⟨hW0_sub, _⟩ := w₀.hWh_sub_Δ
  have hnotEE₀ : ¬ (Even (w₀.u - 1) ∧ Even (w₀.v - 1)) := fun hEE =>
    hnotZO₀ ⟨w₀.u - 1, w₀.v - 1, by omega, Or.inr (Or.inr hEE), noTrig_layerW_le_add_tauAB c w₀.hhT w₀ hu₀ hv₀⟩
  have hbon1 := c.hBonus_pos
  have hbon2 : 1 ≤ b → 2 ≤ c.Bonus := fun hb => bonus_ge2_of_bdry_pos c htop hK_max hb
  have hx₀_lo : 2 ≤ w₀.x_u := by have := w₀.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁]; omega
  have hy₀_lo : 2 ≤ w₀.y_v := w₀.hyv_lo
  have hx₀_hi : w₀.x_u ≤ (2 * w + 1 + b) / (w₀.u + 1) := by simpa only [hw_eq, hb_eq] using hNT₀.2.2.1
  have hy₀_hi : w₀.y_v ≤ (2 * w + 1 + b) / (w₀.v + 1) := by simpa only [hw_eq, hb_eq] using hNT₀.2.2.2
  have hE₀_gt' : (w + Gt - (2 * w + 1 + b) / 3) + c.Bonus < (w₀.x_u + w₀.y_v - 1 - w) + 1 := by omega
  obtain ⟨GR, GB, bR, bB, hbRB, hbG, _, hRed, hBlue⟩ := witness_multi_smart_bRB_full htop w₀ hu₀ hv₀
  rw [hb_eq] at hbRB hbG
  have htau_hi : ∀ h ∈ Finset.Icc (h' + 1) c.D, HasTauBound c h := fun h hh =>
    trig_all_hasTauBound c hnoFB (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
  have hzo2 := isZOCovered_two_of_noFB c hnoFB
  rcases hEh'_le with ⟨rfl, hE4_le⟩ | ⟨hh'5, hEh'_le⟩
  · set tgt := (7 * w + 3) / 12 - (w + Gt - (2 * w + 1 + b) / 3) - c.Bonus
    have h2 : w₀.u = 2 ∨ w₀.v = 2 :=
      stage1_s0_has_two h3b2 hbGt hbon1 hbon2 hu₀ hv₀ (by omega) hnotEE₀ hx₀_hi hy₀_hi hE₀_gt'
    have hS0 : layerW c.F s₀ + tgt ≤ c.Δ + tauAB c.H (w₀.u - 1) (w₀.v - 1) := by
      rcases h2 with hu2eq | hv2eq
      · have har := trig_s1_E_le_7w12_arith hKb.2.2.1 h3b2 hbRB (dB := w₀.v + 1) (by omega)
          hbGt hbG hbon1 hbon2 hx₀_lo hy₀_lo (by simpa [hu2eq] using hx₀_hi) hy₀_hi hE₀_gt'
        rcases har with ht0 | hch
        · dsimp only [tgt]; rw [ht0, add_zero]; exact noTrig_layerW_le_add_tauAB c w₀.hhT w₀ hu₀ hv₀
        · exact apply_bRB_choice w₀ hRed hBlue (by dsimp only [tgt]; simpa only [hw_eq, hu2eq] using hch)
      · have har := trig_s1_E_le_7w12_arith hKb.2.2.1 h3b2 (bR := bB) (bB := bR) (by omega)
          (dB := w₀.u + 1) (by omega) hbGt (GR := GB) (GB := GR) (by rcases hbG with h | h; exact Or.inl h; exact Or.inr (by omega))
          hbon1 hbon2 hy₀_lo hx₀_lo (by simpa [hv2eq] using hy₀_hi) hx₀_hi (by omega)
        rcases har with ht0 | hch
        · dsimp only [tgt]; rw [ht0, add_zero]; exact noTrig_layerW_le_add_tauAB c w₀.hhT w₀ hu₀ hv₀
        · exact apply_bRB_choice_symm w₀ hRed hBlue (by dsimp only [tgt]; simpa only [hw_eq, hv2eq] using hch)
    refine trig_close_M1_tau11_skip c (s := 4) le_rfl (by omega) hzo2
      (fun h hh => by simp only [Finset.mem_Icc] at hh; omega)
      (fun h => if h = s₀ then tgt else 0)
      (fun h hh => by
        by_cases hs : h = s₀
        · subst hs; simp only [↓reduceIte]; exact ⟨w₀.u - 1, w₀.v - 1, by omega, hS0⟩
        · simp only [hs, ↓reduceIte, add_zero]; exact htau_hi h hh) ?_
    have hs₀_mem : s₀ ∈ Finset.Icc (4 + 1) c.D := Finset.mem_Icc.mpr ⟨by omega, hs₀D⟩
    simp only [Finset.sum_ite_eq', hs₀_mem, ↓reduceIte]
    omega
  · set tgt := (8 * w + 3) / 12 - (w + Gt - (2 * w + 1 + b) / 3) - c.Bonus
    have har := trig_s1_E_le_8w12_arith hKb.2.2.1 h3b2 hbRB (dR := w₀.u + 1) (dB := w₀.v + 1)
      (by omega) (by omega) (by omega) hbGt hbG hbon1 hbon2 hx₀_lo hy₀_lo hx₀_hi hy₀_hi hE₀_gt'
    have hS0 : layerW c.F s₀ + tgt ≤ c.Δ + tauAB c.H (w₀.u - 1) (w₀.v - 1) := by
      rcases har with ht0 | hch
      · dsimp only [tgt]; rw [ht0, add_zero]; exact noTrig_layerW_le_add_tauAB c w₀.hhT w₀ hu₀ hv₀
      · exact apply_bRB_choice w₀ hRed hBlue (by dsimp only [tgt]; simpa only [hw_eq] using hch)
    refine trig_close_M1_tau11_skip c (s := h') hh'4 (by omega) hzo2
      (fun h hh => hzo_mid h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
      (fun h => if h = s₀ then tgt else 0)
      (fun h hh => by
        by_cases hs : h = s₀
        · subst hs; simp only [↓reduceIte]; exact ⟨w₀.u - 1, w₀.v - 1, by omega, hS0⟩
        · simp only [hs, ↓reduceIte, add_zero]; exact htau_hi h hh) ?_
    have hs₀_mem : s₀ ∈ Finset.Icc (h' + 1) c.D := Finset.mem_Icc.mpr ⟨by omega, hs₀D⟩
    simp only [Finset.sum_ite_eq', hs₀_mem, ↓reduceIte]
    have hS3' : layerW c.F 3 + (w + Gt - (2 * w + 1 + b) / 3) ≤ c.Δ + tauAB c.H 1 1 := hS3
    have hEh' : layerW c.F h' - c.Δ + 1 ≤ (8 * w + 3) / 12 := hEh'_le
    clear hS3 hEh'_le hE₀_gt hKb h3b2 hbon1 hbon2 hRed hBlue har hS0 htau_hi hzo2 hzo_mid hbGt hNT₀ hnotZO₀
    omega
lemma stage1_close_skip_s0_with_mid (c : CaseIICtx) (hnoFB : ¬ HasFitBdry c)
    {s₀ h' S₃ Sh' : ℕ} (hs₀5 : 5 ≤ s₀) (hs₀D : s₀ ≤ c.D)
    (hh'4 : 4 ≤ h') (hh'lt : h' < s₀)
    (hzo_mid : ∀ h ∈ Finset.Icc 4 (s₀ - 1), IsZOCovered c h)
    (hS3 : layerW c.F 3 + S₃ ≤ c.Δ + tauAB c.H 1 1)
    (hSh' : ∃ α β, α + β = h' - 1 ∧ (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) ∧
      layerW c.F h' + Sh' ≤ c.Δ + tauAB c.H α β)
    (hpay : layerW c.F s₀ + 1 ≤ c.Δ + S₃ + Sh' + c.Bonus) : c.Goal := by
  have htau_hi : ∀ h ∈ Finset.Icc (s₀ + 1) c.D, HasTauBound c h := fun h hh =>
    trig_all_hasTauBound c hnoFB (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
  refine trig_close_M1_tau11_skip_mid c (s := s₀) (by omega) hs₀D (isZOCovered_two_of_noFB c hnoFB)
    (fun h => if h = h' then Sh' else 0) (fun _ => 0)
    (fun h hh => by
      by_cases heq : h = h'
      · subst heq; simp only [↓reduceIte]; exact hSh'
      · simp only [heq, ↓reduceIte, add_zero]; exact hzo_mid h hh)
    (fun h hh => by simp only [add_zero]; exact htau_hi h hh) ?_
  have hh'_mem : h' ∈ Finset.Icc 4 (s₀ - 1) := Finset.mem_Icc.mpr ⟨hh'4, by omega⟩
  simp only [Finset.sum_ite_eq', hh'_mem, ↓reduceIte, Finset.sum_const_zero, add_zero]
  omega
end
end Erdos561
end Mod251
section Mod252
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
noncomputable section
structure NoTrigSummary (c : CaseIICtx) (K_max : Finset (Fin c.N)) (s : ℕ) where
  u : ℕ
  v : ℕ
  hu2 : 2 ≤ u
  hv2 : 2 ≤ v
  huv : u + v = s + 1
  x : ℕ
  y : ℕ
  hx_lo : 2 ≤ x
  hy_lo : 2 ≤ y
  hx_hi : x ≤ (2 * (K_max.card / 2) + 1 + bdryDef c.G c.D K_max) / (u + 1)
  hy_hi : y ≤ (2 * (K_max.card / 2) + 1 + bdryDef c.G c.D K_max) / (v + 1)
  hE_eq : layerW c.F s - c.Δ = x + y - 1 - K_max.card / 2
  hE_pos : 1 ≤ layerW c.F s - c.Δ
  hbase : layerW c.F s ≤ c.Δ + tauAB c.H (u - 1) (v - 1)
  hself : 5 ≤ s → layerW c.F s + (layerW c.F s - c.Δ) ≤ c.Δ + tauAB c.H (u - 1) (v - 1)
  hE_halfb : 6 ≤ s →
    layerW c.F s - c.Δ ≤ (bdryDef c.G c.D K_max - 1) / 2 ∧
    (bdryDef c.G c.D K_max = 0 → layerW c.F s - c.Δ = 0)
  hbRB : ∃ G_R G_B b_R b_B : ℕ, b_R + b_B ≤ bdryDef c.G c.D K_max ∧
    (bdryDef c.G c.D K_max = 0 ∨ bdryDef c.G c.D K_max ≤ 6 * (G_R + G_B) + 1) ∧
    (∀ t, t ≤ 2 * (K_max.card / 2) + 1 → t < y + G_B →
      (2 * (K_max.card / 2) + 1 - t + (b_R - t)) / (u + 1) < x + G_R →
      layerW c.F s + (K_max.card / 2 + G_R + G_B - (2 * (K_max.card / 2) + 1 - t + (b_R - t)) / (u + 1) - t) ≤
        c.Δ + tauAB c.H (u - 1) (v - 1)) ∧
    (∀ t, t ≤ 2 * (K_max.card / 2) + 1 → t < x + G_R →
      (2 * (K_max.card / 2) + 1 - t + (b_B - t)) / (v + 1) < y + G_B →
      layerW c.F s + (K_max.card / 2 + G_R + G_B - (2 * (K_max.card / 2) + 1 - t + (b_B - t)) / (v + 1) - t) ≤
        c.Δ + tauAB c.H (u - 1) (v - 1))
def NoTrigSummary.of_witness {c : CaseIICtx} (htop : CaseIITopData c)
    {K_max : Finset (Fin c.N)} {s : ℕ} (w : TrappedWitness c s)
    (hK : w.K_star = K_max) (hNT : IsNoTrigBounded w) : NoTrigSummary c K_max s :=
  have hw_eq : w.w_star = K_max.card / 2 := by simp [TrappedWitness.w_star, hK]
  have hb_eq : w.b_star = bdryDef c.G c.D K_max := by simp [TrappedWitness.b_star, hK]
  have ⟨hsub, hpos⟩ := w.hWh_sub_Δ
  have hx_lo : 2 ≤ w.x_u := by
    have := w.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁]; omega
  { u := w.u, v := w.v, hu2 := hNT.1, hv2 := hNT.2.1, huv := w.huv
    x := w.x_u, y := w.y_v, hx_lo := hx_lo, hy_lo := w.hyv_lo
    hx_hi := by have := hNT.2.2.1; rw [hw_eq, hb_eq] at this; exact this
    hy_hi := by have := hNT.2.2.2; rw [hw_eq, hb_eq] at this; exact this
    hE_eq := by rw [hw_eq] at hsub; exact hsub
    hE_pos := by omega
    hbase := noTrig_layerW_le_add_tauAB c w.hhT w hNT.1 hNT.2.1
    hself := fun hs5 => noTrig_ge5_surp_ge_E htop hs5 w hNT
    hE_halfb := fun hs6 => by
      have h := stage1_noTrig_ge6_E_le_halfb hs6 w hK hNT
      exact ⟨h.1, fun h0 => by have := h.2 h0; omega⟩
    hbRB := by
      obtain ⟨G_R, G_B, b_R, b_B, hbRB, hbG, _, hR, hB⟩ := witness_multi_smart_bRB_full htop w hNT.1 hNT.2.1
      rw [hb_eq] at hbRB hbG; rw [hw_eq] at hR hB
      exact ⟨G_R, G_B, b_R, b_B, hbRB, hbG, hR, hB⟩ }
def NoTrigSummary.swap {c : CaseIICtx} {K_max : Finset (Fin c.N)} {s : ℕ}
    (h : NoTrigSummary c K_max s) : NoTrigSummary c.swap K_max s :=
  have hW : layerW c.swap.F s = layerW c.F s := swap_layerW_F c s
  have hτ : tauAB c.swap.H (h.u - 1) (h.v - 1) = tauAB c.H (h.u - 1) (h.v - 1) := rfl
  { u := h.u, v := h.v, hu2 := h.hu2, hv2 := h.hv2, huv := h.huv
    x := h.x, y := h.y, hx_lo := h.hx_lo, hy_lo := h.hy_lo
    hx_hi := h.hx_hi, hy_hi := h.hy_hi
    hE_eq := by rw [hW]; exact h.hE_eq
    hE_pos := by rw [hW]; exact h.hE_pos
    hbase := by rw [hW, hτ]; exact h.hbase
    hself := fun hs5 => by rw [hW, hτ]; exact h.hself hs5
    hE_halfb := fun hs6 => by rw [hW]; exact h.hE_halfb hs6
    hbRB := by
      obtain ⟨G_R, G_B, b_R, b_B, hbRB, hbG, hR, hB⟩ := h.hbRB
      refine ⟨G_R, G_B, b_R, b_B, hbRB, hbG, ?_, ?_⟩
      · intro t ht1 ht2 ht3; rw [hW, hτ]; exact hR t ht1 ht2 ht3
      · intro t ht1 ht2 ht3; rw [hW, hτ]; exact hB t ht1 ht2 ht3 }
abbrev EarlyRedRemainderClose (c : CaseIICtx) (K : Finset (Fin c.N)) (t : ℕ) : Prop :=
  ∀ (w : TrappedWitness c t) {r : ℕ}, w.K_star = K → 2 ≤ w.u → 2 ≤ w.v →
    gap2Q w.w_star w.b_star w.u < w.x_u →
    min w.u w.v + 1 ≤ r → r < t →
    c.Δ + layerW (c.F_red K) r < layerW c.F r →
    (∀ h ∈ Finset.Icc 1 (r - 1), layerW c.F h ≤ c.Δ + layerW (c.F_red K) h) →
    c.Δ + (w.w_star - (2 * w.w_star + 1 + noTrigBCap w.b_star w.u w.v) / (w.u + 1)) +
      c.Bonus < layerW c.F r → c.Goal
abbrev EarlyRedCaseAt (c : CaseIICtx) : Prop :=
  ∀ (K : Finset (Fin c.N)) (t : ℕ),
      CaseIITopData c → ¬ HasFitBdry c → K ∈ c.Ks →
      (∀ L ∈ c.Ks, L.card ≤ K.card) → ¬ IsZOCovered c t →
      (∀ h ∈ c.T, t < h → IsZOCovered c h ∨ Nonempty (NoTrigSummary c K h)) →
      EarlyRedRemainderClose c K t
end
end Erdos561
end Mod252
section Mod253
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
noncomputable section
lemma tauAB_ge_of_UV_F' (c : CaseIICtx) (hk0 : c.k = 0)
    {z U V : ℕ} (hzS' : z ∈ c.S') (hU1 : 1 ≤ U) (hV1 : 1 ≤ V)
    (hAn : z < countGe c.n U) (hBm : c.d + c.Δ - z < countGe c.m V) :
    countGe c.n U + countGe c.m V - (c.d + c.Δ) - 1 ≤ tauAB c.H (U - 1) (V - 1) := by
  let a0 := c.n.drop z; let b0 := c.m.drop (c.d + c.Δ - z)
  have hca : countGe a0 U = countGe c.n U - z := ns_countGe_drop_antitone c.hn.2.2 z U
  have hcb : countGe b0 V = countGe c.m V - (c.d + c.Δ - z) := ns_countGe_drop_antitone c.hm.2.2 _ V
  have ha0_ne : a0 ≠ [] := fun ha => by rw [ha] at hca; rw [show countGe [] U = 0 from rfl] at hca; omega
  have hb0_ne : b0 ≠ [] := fun hb => by rw [hb] at hcb; rw [show countGe [] V = 0 from rfl] at hcb; omega
  have hmem : (a0, b0) ∈ c.F' := by
    rw [CaseIICtx.F', mem_shiftFam_iff]
    refine ⟨⟨ha0_ne, hb0_ne⟩, z, hzS', 0, Nat.zero_le _,
      (dropSeqIter_zero (fun y hy => c.hn.2.1 y (List.mem_of_mem_drop hy))).symm, ?_⟩
    rw [hk0]; exact (dropSeqIter_zero (fun y hy => c.hm.2.1 y (List.mem_of_mem_drop hy))).symm
  have hz_le : z ≤ c.d + c.Δ := c.hS' z hzS'
  have htau := tauAB_ge_of_arrows (a := a0) (b := b0) (c.hH_arr _ hmem) hU1 hV1 (by rw [hca]; omega) (by rw [hcb]; omega)
  rw [hca, hcb] at htau; omega
lemma le_headD_of_countGe_pos {s : List ℕ} (hs : IsValidSeq s) {u : ℕ} (h : 0 < countGe s u) :
    u ≤ s.headD 0 := by
  by_contra hgt; push Not at hgt
  cases hs_eq : s with
  | nil => exact hs.1 hs_eq
  | cons x xs =>
    rw [hs_eq, List.headD_cons] at hgt
    have h0 : countGe (x :: xs) u = 0 := by
      unfold countGe
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro y hy
      simp only [decide_eq_true_eq]
      rcases List.mem_cons.mp hy with rfl | hy'
      · omega
      · have hle : y ≤ x := by
          have ha := hs.2.2; rw [hs_eq, List.pairwise_cons] at ha; exact ha.1 y hy'
        omega
    rw [hs_eq] at h; omega
end
end Erdos561
end Mod253
section Mod254
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private lemma drop_count_le_rem {a : List ℕ} (ha : IsValidSeq a) (v c D u : ℕ) :
    countGe (a.drop c) u ≤ remCountAt a v c D 0 u := by
  rw [ns_countGe_drop_antitone ha.2.2]
  by_cases hp : 0 < countGe a u
  · exact remCountAt_ge_sub_c a v c D u (le_headD_of_countGe_pos ha hp)
  · rw [Nat.eq_zero_of_not_pos hp,Nat.zero_sub]
    exact Nat.zero_le _
private lemma split_certificate {ctx : CaseIICtx} {K : Finset (Fin ctx.N)} (hK : K ∈ ctx.Ks) :
    LovaszComp ctx.G ctx.D ctx.α ctx.D K := by
  have hc := ctx.hcomp K hK
  have hi : inducedOn ctx.G K ≤ ctx.G := fun _ _ h => h.2.2
  have hcol : HasABColoring (inducedOn ctx.G K) ctx.α ctx.D := by
    refine ⟨⊥,bot_le,fun _ => by simp only [IsIsolated.bot, IsIsolated.degree_eq_zero, zero_le],fun v => ?_⟩
    exact le_trans (degree_le_of_le (le_trans sdiff_le hi)) (ctx.hdegG v)
  exact { hconn := hc.hconn, hodd := hc.hodd, hge := hc.hge, hge_odd := hc.hge_odd,
          hdeg_G := hc.hdeg_G, hb_le := hc.hb_le, hb_par := hc.hb_par, hab_lt := hc.hab_lt,
          hcol_b0 := fun _ _ _ => hasABColoring_mono (deleteVertsEdges_le _ _) hcol,
          hcol_bpos := fun _ => hcol }
theorem fitBdry_open_wide_red_remnant {ctx : CaseIICtx} {j : ℕ} (w : TrappedWitness ctx j) :
    ∃ (G : SimpleGraph (Fin ctx.N)) (A : List ℕ), IsValidSeq A ∧
      Arrows G (starForestL A) (starForestL w.b') ∧ delIntEdges G w.K_star = ctx.H ∧
      w.a'.length ≤ A.length ∧ ∀ u, 1 ≤ u →
        countGe w.a u - (∑ K ∈ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K)) / (u+1) ≤ countGe A u := by
  let P := ctx.Ks.filter (fun L => decide (L ≠ w.K_star))
  let R := ∑ K ∈ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K)
  let B := ∑ K ∈ P.toFinset \ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K)
  let G₀ := delIntEdgesList ctx.G P
  let A := exactRemSeq w.a R w.W₁ ctx.D 0
  let E := exactRemSeq w.b B w.W₂ ctx.D 0
  let b := w.b.drop w.W₂
  have hP (L) : L ∈ P ↔ L ∈ ctx.Ks ∧ L ≠ w.K_star := by
    change L ∈ ctx.Ks.filter (fun L => decide (L ≠ w.K_star)) ↔ _
    rw [List.mem_filter,decide_eq_true_eq]
  have hPm : P.toFinset = ctx.Ks.toFinset.erase w.K_star := by
    ext L
    simp only [List.mem_toFinset,hP,Finset.mem_erase,and_comm]
  have hsub : w.Ks₁ ⊆ P.toFinset := hPm.symm ▸ w.hKs₁
  have hsum : (∑ K ∈ P.toFinset \ w.Ks₁, K.card/2) = w.W₂ := by rw [hPm]; rfl
  have hbeq : b.drop ctx.X.card = w.b' := by
    change (w.b.drop w.W₂).drop ctx.X.card = w.b.drop (w.W₂+ctx.X.card)
    rw [List.drop_drop]
  have hXb : ctx.X.card < b.length := by
    have hp := isValidSeq_length_pos w.hb'
    rw [← hbeq,List.length_drop] at hp
    exact Nat.lt_of_sub_pos hp
  have hbpos : 1 ≤ b.length := le_trans (Nat.succ_le_succ (Nat.zero_le _)) hXb
  have hb : IsValidSeq b := isValidSeq_drop w.hb w.W₂ (by
    change 0 < (w.b.drop w.W₂).length at hbpos
    rw [List.length_drop] at hbpos
    exact Nat.lt_of_sub_pos hbpos)
  have hA1 := drop_count_le_rem w.ha R w.W₁ ctx.D 1
  change countGe w.a' 1 ≤ _ at hA1
  rw [countGe_one_eq_length w.ha'] at hA1
  have hE1 := drop_count_le_rem w.hb B w.W₂ ctx.D 1
  change countGe b 1 ≤ _ at hE1
  rw [countGe_one_eq_length hb] at hE1
  have hApos := le_trans (isValidSeq_length_pos w.ha') hA1
  have hEpos := le_trans hbpos hE1
  have hAv : IsValidSeq A := isValidSeq_exactRemSeq _ _ _ _ _ hApos
  have hEv : IsValidSeq E := isValidSeq_exactRemSeq _ _ _ _ _ hEpos
  have hsplit := arrows_comp_split_exact w.ha w.hb w.hArr P (ctx.hdisj.filter _)
    (fun K hK => split_certificate ((hP K).mp hK).1) w.Ks₁ hsub hApos (by rw [hsum]; exact hEpos)
  rw [hsum] at hsplit
  change Arrows G₀ (starForestL A) (starForestL E) at hsplit
  have harr : Arrows G₀ (starForestL A) (starForestL b) := by
    intro S hS
    refine (hsplit S hS).imp_right (starForestL_isContained_of_countGe_le hb hEv (fun u hu => ?_))
    rw [show countGe E u = _ from countGe_exactRemSeq w.b B w.W₂ ctx.D 0 hu]
    exact drop_count_le_rem w.hb B w.W₂ ctx.D u
  have hAX := arrows_deleteVertsEdges_right hAv hb harr ctx.X hXb
  rw [hbeq] at hAX
  refine ⟨_,A,hAv,hAX,?_,?_,?_⟩
  · ext x y
    simp only [delIntEdges_adj,deleteVertsEdges,CaseIICtx.H,G₀,delIntEdgesList_adj_iff,hP]
    constructor
    · rintro ⟨⟨⟨hG,hP'⟩,hx',hy'⟩,hK'⟩
      refine ⟨⟨hG,fun L hLm => ?_⟩,hx',hy'⟩
      by_cases heq : L=w.K_star
      · simpa only [heq] using hK'
      · exact hP' L ⟨hLm,heq⟩
    · rintro ⟨⟨hG,hh⟩,hx',hy'⟩
      exact ⟨⟨⟨hG,fun L hLm => hh L hLm.1⟩,hx',hy'⟩,hh _ w.hK⟩
  · rw [← countGe_one_eq_length hAv]
    exact le_trans hA1 (Nat.le_of_eq (countGe_exactRemSeq w.a R w.W₁ ctx.D 0 le_rfl).symm)
  · intro u hu
    rw [show countGe A u = _ from countGe_exactRemSeq w.a R w.W₁ ctx.D 0 hu]
    by_cases hp : 0 < countGe w.a u
    · exact remCountAt_ge_sub_div w.a R w.W₁ ctx.D u (le_headD_of_countGe_pos w.ha hp)
    · rw [Nat.eq_zero_of_not_pos hp,Nat.zero_sub]
      exact Nat.zero_le _
theorem fitBdry_open_wide_red_extraction {ctx : CaseIICtx} (_top : CaseIITopData ctx)
    {j : ℕ} (w : TrappedWitness ctx j) (hx : 1 ≤ countGe w.a' 3) :
    ∃ (G : SimpleGraph (Fin ctx.N)) (A : List ℕ), IsValidSeq A ∧
      Arrows G (starForestL A) (starForestL w.b') ∧ delIntEdges G w.K_star = ctx.H ∧
      w.a'.length ≤ A.length ∧ w.W₁ + 4*countGe w.a' 3 ≤ 4*countGe A 3 := by
  obtain ⟨G,A,hA,hArr,hG,hlen,hall⟩ := fitBdry_open_wide_red_remnant w
  refine ⟨G,A,hA,hArr,hG,hlen,?_⟩
  let R := ∑ K ∈ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K)
  have hR : R ≤ 3*w.W₁ := by
    change _ ≤ 3 * ∑ K ∈ w.Ks₁, K.card/2
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro K hK
    have hm := List.mem_toFinset.mp (Finset.mem_of_mem_erase (w.hKs₁ hK))
    obtain ⟨hb,_,hz,hD⟩ := ctx.hK_bounds hm
    have ho := ctx.hodd K hm
    linarith only [hb,hz,hD,ho]
  have hd := ns_countGe_drop_antitone w.ha.2.2 w.W₁ 3
  change countGe w.a' 3 = countGe w.a 3-w.W₁ at hd
  have hw : w.W₁ ≤ countGe w.a 3 := by
    by_contra hn
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge hn)] at hd
    linarith only [hx,hd]
  have h := hall 3 (by decide)
  change countGe w.a 3 - R/4 ≤ countGe A 3 at h
  have hmul := Nat.div_mul_le_self R 4
  have hr : R/4 ≤ countGe w.a 3 := by linarith only [hR,hmul,hw]
  linarith only [h,hd,Nat.sub_add_cancel hw,Nat.sub_add_cancel hr,hR,hmul]
end Erdos561
end Mod254
section Mod255
namespace Erdos561
theorem fitBdry_open_red_three_mass {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (x : 1 ≤ countGe w.a' 3) :
    w.W₁+4*countGe w.a' 3+2 ≤ 2*(w.w_star+1-w.a'.length) := by
  obtain ⟨G,A,ha,arr,del,len,retained⟩ := fitBdry_open_wide_red_extraction top w x
  have excess := fitBdry_open_retained_excess w o ha arr del len
  have tall : 2*countGe A 3 ≤ excessSum A := mul_countGe_le_excessSum ha (by decide : 2 ≤ 3)
  linarith only [retained,tall,excess]
theorem fitBdry_open_moderate_close {c : CaseIICtx} (top : CaseIITopData c) {j : ℕ}
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (big : 2*w.w_star+4 < 3*countGe w.b' 2) (hit : gap2Q w.w_star w.b_star 2 < countGe w.b' 2)
    (hw : countGe w.b' 2 ≤ w.w_star+1) (dom : w.w_star+2 ≤ countGe w.a' 3+countGe w.b' 2)
    (wide : FitBdryMixedWide w) : c.Goal := by
  obtain done | residual := fitBdry_open_wide_endpoint_or top w o hno big hit hw dom wide
  · exact done
  let r := Classical.choice residual
  have x : 1 ≤ countGe w.a' 3 := by linarith only [dom,hw]
  have mass := fitBdry_open_red_three_mass top w o x
  have short := fitBdry_open_mass_shortfall top w o big
    (by linarith only [mass,Nat.zero_le (countGe w.a' 3)])
  have large := r.only.components r.blueHigh
  exfalso
  linarith only [short,large,Nat.zero_le (w.W₂+c.X.card)]
end Erdos561
end Mod255
section Mod256
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
noncomputable def familyPeelBound (c : CaseIICtx) (F : Finset (List ℕ × List ℕ)) (s : ℕ) : ℕ :=
  (∑ j ∈ Finset.Icc 1 (s - 1), max (layerW F j) (layerT c.H (s - 1))) +
    ∑ j ∈ Finset.Icc (s + 1) c.D, layerT c.H (j - 1)
lemma familyPeelBound_le_edges {c : CaseIICtx} {n m : List ℕ} {d : ℕ} {S : Finset ℕ}
    (hn : IsValidSeq n) (hm : IsValidSeq m) (hs : ∀ x ∈ S, x ≤ d)
    (arrow : ArrowsFam c.H (shiftFam n m d S c.k))
    (smaller : targetLFam (shiftFam n m d S c.k) < c.L_bound) {s : ℕ} (hs2 : 2 ≤ s) (hsD : s ≤ c.D) :
    familyPeelBound c (shiftFam n m d S c.k) s ≤ c.H.edgeSet.ncard := by
  classical
  choose a b hab hτ using exists_tauAB_eq_layerT c.H
  let P := Finset.Icc 1 (s - 1)
  let W := layerW (shiftFam n m d S c.k)
  let τ := layerT c.H (s - 1)
  let A := P.filter (fun j => τ ≤ W j)
  have hP : P.card = s - 1 := by simp only [P, Nat.card_Icc, Nat.add_sub_cancel]
  have hA : A ⊆ P := Finset.filter_subset _ _
  have hAD : A ⊆ Finset.Icc 1 c.D := fun j hj => Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp (hA hj)).1,
      le_trans (Finset.mem_Icc.mp (hA hj)).2 (le_trans (Nat.sub_le _ _) hsD)⟩
  have hAcard : A.card ≤ s - 1 := hP ▸ Finset.card_le_card hA
  have hcard := @Finset.card_filter_add_card_filter_not _ P (fun j => τ ≤ W j) _ _
  change A.card + _ = P.card at hcard
  rw [hP] at hcard
  have hlow : (∑ j ∈ P, max (W j) τ) = (∑ j ∈ A, W j) + (s - 1 - A.card) * τ := by
    simp_rw [max_comm (W _) τ, max_def]
    rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
    rw [← hcard, Nat.add_sub_cancel_left]
    rfl
  have h := golden_peel_tauAB_tail
    hn hm hs arrow c.hIH smaller A hAD hs2 hAcard (hab (s - 1))
    (fun j => a (j - 1)) (fun j => b (j - 1)) (fun j _ => hab (j - 1))
  change (∑ j ∈ A, W j) + (s - 1 - A.card) * _ + _ ≤ _ at h
  simp only [hτ] at h
  change (∑ j ∈ P, max (W j) τ) + _ ≤ _
  rwa [hlow]
noncomputable def residualEdgeBound (c : CaseIICtx) (F : Finset (List ℕ × List ℕ)) : ℕ :=
  max (targetLFam F) ((Icc 2 c.D).sup (familyPeelBound c F))
theorem residualEdgeBound_le_edges {c : CaseIICtx} {n m : List ℕ} {d : ℕ} {S : Finset ℕ}
    (hn : IsValidSeq n) (hm : IsValidSeq m) (hs : ∀ x ∈ S, x ≤ d)
    (arr : ArrowsFam c.H (shiftFam n m d S c.k))
    (lt : targetLFam (shiftFam n m d S c.k) < c.L_bound) :
    residualEdgeBound c (shiftFam n m d S c.k) ≤ c.H.edgeSet.ncard :=
  max_le (c.hIH le_rfl hn hm hs arr lt) (Finset.sup_le fun _ hj =>
    familyPeelBound_le_edges hn hm hs arr lt (mem_Icc.mp hj).1 (mem_Icc.mp hj).2)
private lemma arrows_of_smaller_counts {N : Nat} {H : SimpleGraph (Fin N)} {a b r s : List Nat}
    (ha : IsValidSeq a) (hb : IsValidSeq b) (hr : IsValidSeq r) (hs : IsValidSeq s)
    (hR : ∀ j, 1 ≤ j → countGe r j ≤ countGe a j)
    (hB : ∀ j, 1 ≤ j → countGe s j ≤ countGe b j)
    (arr : Arrows H (starForestL a) (starForestL b)) : Arrows H (starForestL r) (starForestL s) := by
  intro C hC
  rcases arr C hC with red | blue
  · exact Or.inl (starForestL_isContained_of_countGe_le hr ha hR red)
  · exact Or.inr (starForestL_isContained_of_countGe_le hs hb hB blue)
private theorem arrows_from_residual_shift {N d e x y : Nat} {H : SimpleGraph (Fin N)} {S : Finset Nat}
    {n m a b : List Nat} (hn : IsValidSeq n) (hm : IsValidSeq m) (ha : IsValidSeq a) (hb : IsValidSeq b)
    (arr : ArrowsFam H (shiftFam a b d S 0)) (hx : x ∈ S) (hx' : x ≤ d) (hy : y ≤ e)
    (ca : ∀ j, 1 ≤ j → countGe n j ≤ countGe a j + y)
    (cb : ∀ j, 1 ≤ j → countGe m j ≤ countGe b j + (e-y))
    {l r : List Nat} (hl : IsValidSeq l) (hr : IsValidSeq r)
    (el : l = n.drop (x+y)) (er : r = m.drop ((d+e)-(x+y))) :
    Arrows H (starForestL l) (starForestL r) := by
  have lc (j) (hj : 1 ≤ j) : countGe l j ≤ countGe (a.drop x) j := by
    rw [el, ns_countGe_drop_antitone hn.2.2, ns_countGe_drop_antitone ha.2.2]
    have := ca j hj; omega
  have rc (j) (hj : 1 ≤ j) : countGe r j ≤ countGe (b.drop (d-x)) j := by
    rw [er, ns_countGe_drop_antitone hm.2.2, ns_countGe_drop_antitone hb.2.2]
    have := cb j hj; omega
  have length_bound {i : Nat} {base slim : List Nat} (v : IsValidSeq slim) (w : IsValidSeq base)
      (hc : countGe slim 1 ≤ countGe (base.drop i) 1) : i < base.length := by
    rw [countGe_one_eq_length v, ns_countGe_drop_antitone w.2.2, countGe_one_eq_length w] at hc
    have := isValidSeq_length_pos v; omega
  have ra := isValidSeq_drop ha x (length_bound hl ha (lc 1 le_rfl))
  have rb := isValidSeq_drop hb (d-x) (length_bound hr hb (rc 1 le_rfl))
  have mem : (a.drop x,b.drop (d-x)) ∈ shiftFam a b d S 0 := mem_shiftFam_iff.mpr
    ⟨⟨ra.1,rb.1⟩, x,hx,0,le_rfl,(dropSeqIter_zero ra.2.1).symm,(dropSeqIter_zero rb.2.1).symm⟩
  exact arrows_of_smaller_counts ra rb hl hr lc rc (arr _ mem)
def cappedRemQ (n : List ℕ) (w b p : ℕ) : List ℕ :=
  seqOfCounts (n.headD 0) (fun u => min (countGe n u) (exactRemQKCount n w b 0 u + p))
theorem cappedRemQ_spec {n : List ℕ} (hn : IsValidSeq n) (w b p : ℕ) (hp : 1 ≤ p) :
    IsValidSeq (cappedRemQ n w b p) ∧ ∀ u, 1 ≤ u → countGe (cappedRemQ n w b p) u =
      min (countGe n u) (exactRemQKCount n w b 0 u + p) := by
  let f := fun u => min (countGe n u) (exactRemQKCount n w b 0 u + p)
  have anti (x y : ℕ) (_ : 1≤x) (h : x≤y) : f y ≤ f x :=
    min_le_min (countGe_antitone_val n h) (Nat.add_le_add_right (exactRemQKCount_antitone n w b 0 h) p)
  have zero (x : ℕ) (h : n.headD 0 < x) : f x = 0 := by
    have off : countGe n x = 0 := by
      by_contra! nz
      exact Nat.not_le_of_lt h (le_headD_of_countGe_pos hn (Nat.pos_of_ne_zero nz))
    simp [f,off]
  have active : 1 ≤ f 1 := by
    dsimp only [f]
    rw [countGe_one_eq_length hn]
    exact le_min (isValidSeq_length_pos hn) (by omega)
  exact ⟨isValidSeq_seqOfCounts anti zero active,countGe_seqOfCounts anti zero⟩
theorem arrows_mixed_endpoints {N : ℕ} {H : SimpleGraph (Fin N)}
    {n₀ m₀ : List ℕ} (validN : IsValidSeq n₀) (validM : IsValidSeq m₀)
    {w b d p : ℕ} {I : Finset ℕ} (bounded : ∀ x ∈ I, x ≤ d) (hp : 1 ≤ p)
    (redArrow : ArrowsFam H (shiftFam (exactRemQK n₀ w b 0) m₀ d I 0))
    (blueArrow : ArrowsFam H (shiftFam n₀ (exactRemQK m₀ w b 0) d I 0)) :
    ArrowsFam H (shiftFam (cappedRemQ n₀ w b p) (cappedRemQ m₀ w b p)
      (d+p) (finsetAdd I {0,p}) 0) := by
  let A := cappedRemQ n₀ w b p
  let B := cappedRemQ m₀ w b p
  let S := finsetAdd I {0,p}
  change ArrowsFam H (shiftFam A B (d+p) S 0)
  obtain ⟨ha,ca⟩ := cappedRemQ_spec validN w b p hp
  obtain ⟨hb,cb⟩ := cappedRemQ_spec validM w b p hp
  have red (u) (hu : 1≤u) : countGe A u ≤ countGe n₀ u := (ca u hu).le.trans (min_le_left ..)
  have blue (v) (hv : 1≤v) : countGe B v ≤ countGe m₀ v := (cb v hv).le.trans (min_le_left ..)
  intro pair mem
  obtain ⟨hl,hr⟩ := isValidFam_shiftFam ha hb (d+p) S 0 pair mem
  obtain ⟨_,x,hx,j,hj,el,er⟩ := mem_shiftFam_iff.mp mem
  have zero : j = 0 := Nat.eq_zero_of_le_zero hj
  subst j
  have pa : IsValidSeq A := ha
  have pb : IsValidSeq B := hb
  rw [dropSeqIter_zero (fun u hu => pa.2.1 _ (List.mem_of_mem_drop hu))] at el
  rw [Nat.sub_zero, dropSeqIter_zero (fun v hv => pb.2.1 _ (List.mem_of_mem_drop hv))] at er
  obtain ⟨z,hz,i,hi,rfl⟩ := mem_finsetAdd_iff.mp hx
  have nz := bounded z hz
  change z ≤ d at nz
  rcases (by simpa only [mem_insert,mem_singleton] using hi : i = 0 ∨ i = p) with start | finish
  · subst i
    let m := exactRemQK m₀ w b 0
    have one := (cb 1 le_rfl).le.trans (min_le_right ..)
    rw [countGe_one_eq_length hb] at one
    have len := isValidSeq_length_pos hr
    rw [er,List.length_drop] at len
    change B.length ≤ exactRemQKCount m₀ w b 0 1 + p at one
    have hm : IsValidSeq m := isValidSeq_exactRemQK _ _ _ _ (by omega)
    have src : ArrowsFam H (shiftFam n₀ m d I 0) := blueArrow
    apply arrows_from_residual_shift ha hb validN hm src hz nz (Nat.zero_le p) _ _ hl hr el er
    · simpa only [Nat.add_zero] using red
    · intro v hv
      simp only [Nat.sub_zero,m,countGe_exactRemQK _ _ _ _ hv]
      exact (cb v hv).le.trans (min_le_right ..)
  · subst i
    let n := exactRemQK n₀ w b 0
    have one := (ca 1 le_rfl).le.trans (min_le_right ..)
    rw [countGe_one_eq_length ha] at one
    have len := isValidSeq_length_pos hl
    rw [el,List.length_drop] at len
    change A.length ≤ exactRemQKCount n₀ w b 0 1 + p at one
    have hn : IsValidSeq n := isValidSeq_exactRemQK _ _ _ _ (by omega)
    have src : ArrowsFam H (shiftFam n m₀ d I 0) := redArrow
    apply arrows_from_residual_shift ha hb hn validM src hz nz (le_refl p) _ _ hl hr el er
    · intro u hu
      simp only [n,countGe_exactRemQK _ _ _ _ hu]
      exact (ca u hu).le.trans (min_le_right ..)
    · simpa only [Nat.sub_self,Nat.add_zero] using blue
noncomputable def CaseIICtx.F_mixed (c : CaseIICtx) (K : Finset (Fin c.N)) (p : ℕ) :=
  let w := K.card/2
  let b := bdryDef c.G c.D K
  shiftFam (cappedRemQ c.n w b p) (cappedRemQ c.m w b p) (c.d+c.Δ_rest K+p)
    (finsetAdd (c.S_rest K) {0,p}) 0
theorem mixed_residual_induction (c : CaseIICtx) (hk : c.k = 0)
    {K : Finset (Fin c.N)} (hK : K ∈ c.Ks) {p : ℕ} (hp : 1 ≤ p) :
    IsValidSeq (cappedRemQ c.n (K.card/2) (bdryDef c.G c.D K) p) ∧
    IsValidSeq (cappedRemQ c.m (K.card/2) (bdryDef c.G c.D K) p) ∧
    (∀ z∈finsetAdd (c.S_rest K) {0,p}, z≤c.d+c.Δ_rest K+p) ∧
    ArrowsFam c.H (c.F_mixed K p) ∧ targetLFam (c.F_mixed K p) < c.L_bound := by
  let w := K.card/2
  let b := bdryDef c.G c.D K
  let d := c.d+c.Δ_rest K
  let S := finsetAdd (c.S_rest K) {0,p}
  let A := cappedRemQ c.n w b p
  let B := cappedRemQ c.m w b p
  let F := shiftFam A B (d+p) S 0
  obtain ⟨ha,ca⟩ := cappedRemQ_spec c.hn w b p hp
  obtain ⟨hb,cb⟩ := cappedRemQ_spec c.hm w b p hp
  have red (u) (hu : 1≤u) : countGe A u ≤ countGe c.n u := (ca u hu).le.trans (min_le_left ..)
  have blue (v) (hv : 1≤v) : countGe B v ≤ countGe c.m v := (cb v hv).le.trans (min_le_left ..)
  have bound (x) (hx : x ∈ S) : x ≤ d+p := by
    obtain ⟨z,hz,i,hi,rfl⟩ := mem_finsetAdd_iff.mp hx
    exact Nat.add_le_add (c.hS_rest K z hz) (by simp only [mem_insert,mem_singleton] at hi; omega)
  have arr : ArrowsFam c.H F := by
    apply arrows_mixed_endpoints c.hn c.hm (c.hS_rest K) hp
    · simpa only [CaseIICtx.F_red,hk,w,b,d] using c.arrows_F_red hK
    · simpa only [CaseIICtx.F_blue,hk,w,b,d] using c.arrows_F_blue hK
  have sub (h) (hh : 1≤h) : layerW F h ≤ layerW c.F h := by
    by_cases zero : layerW F h = 0
    · omega
    obtain ⟨x,hx,u,v,hu,hv,sum,na,mb,eq⟩ := layerW_shiftFam_achieved_UV ha hb bound hh
      (show 1 ≤ layerW F h by omega)
    obtain ⟨z,hz,i,hi,rfl⟩ := mem_finsetAdd_iff.mp hx
    obtain ⟨y,hy,s,hs,rfl⟩ := mem_finsetAdd_iff.mp hz
    have rest := achievableSet_le_delta (c.hnd.erase K) hs
    change s ≤ c.Δ_rest K at rest
    have := c.hS y hy
    have hiP : i ≤ p := by simp only [mem_insert,mem_singleton] at hi; omega
    have redLe := red u hu
    have blueLe := blue v hv
    dsimp only [A] at redLe
    dsimp only [B] at blueLe
    dsimp only [d] at mb eq
    have l := layerW_shiftFam_ge_of_UV c.hn c.hm c.hS hy hh hu hv
      (by omega : u+v=h+c.k+1) (by omega) (by omega)
    change _ ≤ layerW c.F h at l
    change layerW F h = _ at eq
    omega
  have lt := c.hFsub_lt F (isValidFam_shiftFam ha hb _ _ _) sub arr
  exact ⟨ha,hb,bound,arr,lt⟩
theorem mixed_residual_bound (c : CaseIICtx) (hk : c.k = 0)
    {K : Finset (Fin c.N)} (hK : K ∈ c.Ks) {p : ℕ} (hp : 1 ≤ p) :
    residualEdgeBound c (c.F_mixed K p) ≤ c.H.edgeSet.ncard := by
  obtain ⟨ha,hb,bound,arr,lt⟩ := mixed_residual_induction c hk hK hp
  let a := cappedRemQ c.n (K.card/2) (bdryDef c.G c.D K) p
  let b := cappedRemQ c.m (K.card/2) (bdryDef c.G c.D K) p
  let S := finsetAdd (c.S_rest K) {0,p}
  have eq : shiftFam a b (c.d+c.Δ_rest K+p) S c.k = c.F_mixed K p := by rw [hk];rfl
  rw [← eq] at arr lt ⊢
  exact residualEdgeBound_le_edges ha hb bound arr lt
theorem caseII_close_matching_surplus {c : CaseIICtx} (gain : ℕ → ℕ)
    (high : ∀ h ∈ Icc 2 c.D, ∃ a b, a+b=h-1 ∧ layerW c.F h + gain h ≤ c.Δ + tauAB c.H a b)
    (first : layerW c.F 1 ≤ c.Δ + matchingNum c.H + c.Bonus + ∑ h ∈ Icc 2 c.D, gain h) : c.Goal := by
  let P := Icc 2 c.D
  let a h := if hh : h ∈ P then (high h hh).choose else 0
  let b h := if hh : h ∈ P then (high h hh).choose_spec.choose else 0
  have specs (h : ℕ) (hh : h ∈ P) :
      a h+b h=h-1 ∧ layerW c.F h+gain h ≤ c.Δ + tauAB c.H (a h) (b h) := by
    simpa only [a,b,dif_pos hh] using (high h hh).choose_spec.choose_spec
  have edge := simultaneous_nu_tauAB_peel c.H c.D a b (fun h hh => (specs h hh).1)
  have highSum := sum_le_sum (s := P) (fun h hh => (specs h hh).2)
  simp only [P,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.cast_id] at highSum
  have one : Icc 1 c.D = insert 1 (Icc 2 c.D) := by
    ext h; simp only [mem_insert,mem_Icc]; have := c.hD5; omega
  have d1 : (c.D+1-2)*c.Δ+c.Δ=c.D*c.Δ := by
    rw [← Nat.succ_mul, show (c.D+1-2).succ=c.D by have := c.hD5; omega]
  have hbon : c.Bonus + c.need = c.E_const := Nat.sub_add_cancel ((Nat.le_add_right _ _).trans c.hneed)
  have he : c.D*c.Δ+c.E_const+c.H.edgeSet.ncard ≤ c.G.edgeSet.ncard := c.he_tot
  unfold CaseIICtx.Goal
  rw [one,sum_insert (by simp)]
  omega
lemma first_width_matching {c : CaseIICtx} (top : CaseIITopData c)
    {z : ℕ} (hz : z ∈ c.S') (red : z < c.n.length) (blue : c.d+c.Δ-z < c.m.length) :
    layerW c.F 1 + 1 ≤ c.Δ + matchingNum c.H + min (c.n.length-z) (c.m.length-(c.d+c.Δ-z)) := by
  let A := c.n.drop z
  let B := c.m.drop (c.d+c.Δ-z)
  have a : A ≠ [] := List.length_pos_iff.mp (by simp only [A,List.length_drop]; omega)
  have b : B ≠ [] := List.length_pos_iff.mp (by simp only [B,List.length_drop]; omega)
  have mem : (A,B) ∈ c.F' := by
    rw [CaseIICtx.F',mem_shiftFam_iff]
    exact ⟨⟨a,b⟩,z,hz,0,Nat.zero_le _,(dropSeqIter_zero (fun i hi => c.hn.2.1 _ (List.mem_of_mem_drop hi))).symm,
      by rw [top.hk0,Nat.sub_zero,dropSeqIter_zero (fun i hi => c.hm.2.1 _ (List.mem_of_mem_drop hi))]⟩
  have val := c.hF'_val _ mem
  have side {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
      (arr : Arrows c.H (starForestL a) (starForestL b)) : b.length ≤ matchingNum c.H := by
    rcases arr ⊥ bot_le with ⟨⟨copy⟩⟩ | ⟨⟨copy⟩⟩
    · have az := isValidSeq_length_pos ha
      have ap := isValidSeq_pos ha ⟨0,az⟩
      exact False.elim (copy.toHom.map_rel (starForest_adj_center_leaf (s:=a.length) (n:=fun i => a[i])
        ⟨0,az⟩ ⟨0,ap⟩))
    · have sub : c.H \ ⊥ = c.H := by ext p q; simp
      rw [sub] at copy
      exact length_le_matchingNum_of_copy hb copy
  have blueM := side val.1 val.2 (c.hH_arr _ mem)
  have redM := side val.2 val.1 (arrows_symm (c.hH_arr _ mem))
  simp only [A,List.length_drop] at redM
  simp only [B,List.length_drop] at blueM
  have hz' := c.hS' z hz
  by_cases pos : 1 ≤ layerW c.F 1
  · obtain ⟨x,_,U,V,hu,hv,split,_,_,eq⟩ := layerW_shiftFam_achieved_UV c.hn c.hm c.hS le_rfl pos
    have u1 : U = 1 := by rw [top.hk0] at split; omega
    have v1 : V = 1 := by rw [top.hk0] at split; omega
    rw [u1,v1,countGe_one_eq_length c.hn,countGe_one_eq_length c.hm] at eq
    change layerW c.F 1 = _ at eq
    omega
  · omega
lemma unit_matching_deficit {c : CaseIICtx} (top : CaseIITopData c) {m : ℕ}
    (w : TrappedWitness c m) (one : w.u=1) :
    layerW c.F 1 + w.x_u ≤ c.Δ + matchingNum c.H + w.w_star + 1 := by
  have first := fitBdry_k0_W1_le w top.hk0
  have limit : w.a'.length ≤ w.w_star := bdry_a'_len_le_wstar top.hk0 w one
  rw [TrappedWitness.x_u,one,countGe_one_eq_length w.ha']
  by_cases le : w.b'.length ≤ matchingNum c.H
  · omega
  have vol := (nu_vertex_isolation w.ha w.hb w.hArr w.hK w.hKs₁ (X := c.X)
    (isValidSeq_length_pos w.ha') (Nat.lt_of_not_ge le)).1
  change excessSum w.a' + 2*w.a'.length + w.b'.length ≤ w.K_star.card + 1 + matchingNum c.H at vol
  rw [w.hK_card] at vol
  omega
end Erdos561
end Mod256
section Mod257
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private lemma untrapped_unit_left {c : CaseIICtx} (top : CaseIITopData c) {m s : ℕ}
    (w : TrappedWitness c m) (one : w.u=1) (ms : m<s) (sd : s≤c.D)
    (low : ∀ h ∈ Icc 1 (m-1), layerW c.F h ≤ c.Δ+layerW c.F' h)
    (allTau : ∀ h ∈ Icc 2 c.D, HasTauBound c h)
    (out : s ∉ c.T) (bad : ¬ IsZOCovered c s) : c.Goal := by
  have hm := w.hh_bounds.1
  let P := 2*w.w_star+1+w.b_star
  let L := w.w_star-P/3
  obtain ⟨u,v,hu,hv,uv,_,raw⟩ := untrapped_bad_pack_obstruction c
    (mem_Icc.mpr ⟨by omega,sd⟩) out bad w.hK
  have cap {i : ℕ} (hi : 2 ≤ i) : gap2Q w.w_star w.b_star i ≤ P/3 :=
    Nat.div_le_div_left (by omega) (by decide)
  have hu' := cap hu
  have hv' := cap hv
  change (layerW c.F s-c.Δ)+(w.w_star-gap2Q w.w_star w.b_star u) ≤ _ ∨
    (layerW c.F s-c.Δ)+(w.w_star-gap2Q w.w_star w.b_star v) ≤ _ at raw
  have sr : layerW c.F s+L ≤ c.Δ+tauAB c.H (u-1) (v-1) := by
    dsimp only [L]
    rcases raw with h|h <;> omega
  have suv : (u-1)+(v-1)=s-1 := by omega
  by_cases paid : layerW c.F m ≤ c.Δ+L+c.Bonus
  · refine trig_close_skip_M1_surp c (M:=m-1) (by omega) (by omega) low
      (fun h => if h=s then L else 0) ?_ ?_
    · intro h hh
      by_cases heq : h=s
      · subst h; exact ⟨u-1,v-1,suv,by simpa only [ite_true] using sr⟩
      obtain ⟨a,b,sum,le⟩ := allTau h (mem_Icc.mpr ⟨by have := (mem_Icc.mp hh).1; omega,(mem_Icc.mp hh).2⟩)
      exact ⟨a,b,sum,by simpa only [if_neg heq,add_zero] using le⟩
    · simpa only [sum_ite_eq',if_pos (show s∈Icc (m-1+2) c.D by simp only [mem_Icc]; omega),
        Nat.sub_add_cancel (by omega : 1≤m)] using paid
  have sm : m∈Icc 2 c.D := mem_Icc.mpr w.hh_bounds
  have ss : s∈Icc 2 c.D := mem_Icc.mpr ⟨by omega,sd⟩
  have finish {a b R : ℕ} (total : a+b=m-1)
      (early : layerW c.F m+R ≤ c.Δ+tauAB c.H a b)
      (cash : layerW c.F 1 ≤ c.Δ+matchingNum c.H + c.Bonus + (R+L)) : c.Goal := by
    apply caseII_close_matching_surplus (fun h => (if h=m then R else 0)+(if h=s then L else 0))
    · intro h hh
      by_cases same : h=m
      · subst h
        exact ⟨a,b,total,by simpa only [ite_true,if_neg (Nat.ne_of_lt ms),add_zero] using early⟩
      by_cases other : h=s
      · subst h
        exact ⟨u-1,v-1,suv,by simpa only [if_neg same,ite_true,zero_add] using sr⟩
      simpa only [HasTauBound,if_neg same,if_neg other,add_zero] using allTau h hh
    · simpa only [sum_add_distrib,sum_ite_eq',if_pos sm,if_pos ss] using cash
  have match1 := unit_matching_deficit top w one
  have B : w.b_star ≤ c.Bonus := top.hbdry_bonus _ w.hK
  have bp := c.hBonus_pos
  have wsub := w.hWh_sub_Δ.1
  have wy : w.y_v ≤ w.w_star-c.X.card := w.hyv_hi
  have q : P/(m+1) ≤ P/3 := Nat.div_le_div_left (by omega) (by decide)
  by_cases trigger : P/(m+1)<w.y_v
  · have hit := bdry_y_gt_q_zo_surp w one trigger
    apply finish (a:=0) (b:=m-1) (R:=L) (Nat.zero_add _)
    · dsimp only [L]
      change layerW c.F m+(w.w_star-P/(m+1)) ≤ _ at hit
      omega
    · dsimp only [L,P] at *
      omega
  · obtain ⟨a,b,ab,le⟩ := allTau m sm
    apply finish ab (R:=0) (by simpa only [add_zero] using le)
    dsimp only [L,P] at *
    omega
theorem noTrig_untrapped_unit_close {c : CaseIICtx} (top : CaseIITopData c) {m s : ℕ}
    (w : TrappedWitness c m) (unit : w.u=1 ∨ w.v=1) (ms : m<s) (sd : s≤c.D)
    (low : ∀ h ∈ Icc 1 (m-1), layerW c.F h ≤ c.Δ+layerW c.F' h)
    (allTau : ∀ h ∈ Icc 2 c.D, HasTauBound c h)
    (out : s ∉ c.T) (bad : ¬ IsZOCovered c s) : c.Goal := by
  rcases unit with hu|hv
  · exact untrapped_unit_left top w hu ms sd low allTau out bad
  obtain ⟨z,_,zu,_,_,_,_,_⟩ := trappedWitness_swap w
  apply (CaseIICtx.swap_goal_iff c).mp
  apply untrapped_unit_left top.swap z (zu.trans hv) ms sd
  · intro h hh
    rw [swap_layerW_F,swap_layerW_F']; exact low h hh
  · intro h hh
    obtain ⟨a,b,sum,le⟩ := allTau h hh
    exact ⟨a,b,sum,by rw [swap_layerW_F]; exact le⟩
  · simpa only [swap_T_eq] using out
  · exact fun h => bad ((isZOCovered_swap_iff c s).mp h)
private theorem unitMatching {c : CaseIICtx}
    (allTau : ∀ h ∈ Icc 2 c.D, HasTauBound c h) {s u v gain : ℕ}
    (hs : s ∈ Icc 2 c.D) (uv : u+v=s-1)
    (atS : layerW c.F s + gain ≤ c.Δ+tauAB c.H u v)
    (first : layerW c.F 1 ≤ c.Δ+matchingNum c.H + c.Bonus+gain) : c.Goal := by
  apply caseII_close_matching_surplus (fun h => if h=s then gain else 0)
  · intro h hh
    by_cases eq : h=s
    · subst h; exact ⟨u,v,uv,by simpa only [if_pos rfl,↓reduceIte] using atS⟩
    · obtain ⟨a,b,ab,pay⟩ := allTau h hh
      exact ⟨a,b,ab,by simpa only [if_neg eq, add_zero] using pay⟩
  · simpa only [sum_ite_eq',if_pos hs] using first
private def fiveTarget (Y B : ℕ) := Y/2-B
private lemma smartFive {W b E B Y x y g h : ℕ} (geom : 3*b+2 ≤ 2*W) (w3 : 3≤W) (Bpos : 1≤B)
    (cap : b≤B) (cost : B<E) (lim : 3*Y ≤ 2*W+1+b) (xs : 2 ≤ x) (ys : 2 ≤ y)
    (eq : x+y=W+1+E) (gain : b ≤ 6*(g+h)+1) :
    (∃ t, t≤2*W+1 ∧ t<y+h ∧ (2*W+1-t+(b-t))/3<x+g ∧
      fiveTarget Y B ≤ W+g+h-(2*W+1-t+(b-t))/3-t) ∨
    (∃ t, t≤2*W+1 ∧ t<x+g ∧ (2*W+1-t+(b-t))/5<y+h ∧
      fiveTarget Y B ≤ W+h+g-(2*W+1-t+(b-t))/5-t) := by
  let S := fiveTarget Y B
  have small : S=0 ∨ 2*S+2*B≤Y := by dsimp only [S,fiveTarget]; omega
  have cap3 : S+(2*W+1+b)/3 ≤ W := by rcases small with h|h <;> omega
  have dir : W+b+1+S≤2*x ∨ W+b+1+S≤4*y := by rcases small with h|h <;> omega
  rcases dir with ha|ha
  · left
    apply smart_div_target (by decide) (by omega) (by omega) (by omega)
    · intro h; change S+_≤_; omega
    · intro i j; change 2*S+_+_+_≤_ ∧ _; constructor <;> omega
    · intro i; change S+_+_+_≤_ ∧ _; constructor <;> omega
  · right
    apply smart_div_target (by decide) (by omega) (by omega) (by omega)
    · intro h; change S+_≤_; omega
    · intro i j; change 2*S+_+_+_≤_ ∧ _; constructor <;> omega
    · intro i; change S+_+_+_≤_ ∧ _; constructor <;> omega
private theorem fiveGain {c : CaseIICtx} (top : CaseIITopData c) (v : TrappedWitness c 5)
    (shape : (v.u=2 ∧ v.v=4) ∨ (v.u=4 ∧ v.v=2)) {Y : ℕ} (lim : 3*Y ≤ 2*v.w_star+1+v.b_star)
    (expensive : c.Δ+c.Bonus < layerW c.F 5) :
    layerW c.F 5 + fiveTarget Y c.Bonus ≤ c.Δ+tauAB c.H (v.u-1) (v.v-1) := by
  have kb := c.hK_bounds v.hK
  have geom : 3*v.b_star+2 ≤ 2*v.w_star := by
    dsimp only [TrappedWitness.b_star, TrappedWitness.w_star]; omega
  have b := top.hbdry_bonus _ v.hK
  change v.b_star ≤ c.Bonus at b
  have eq := v.hWh_sub_Δ
  have relation : v.x_u+v.y_v=v.w_star+1+(layerW c.F 5-c.Δ) := by omega
  have xs : 2 ≤ v.x_u := (by have l : c.X.card+2 ≤ v.x_u := v.hxu_lo;omega)
  have ys : 2 ≤ v.y_v := v.hyv_lo
  obtain ⟨r,g,gb,_,red,blue,_,_⟩ := witness_multi_smart_full top v
    (by rcases shape with h|h <;> omega) (by rcases shape with h|h <;> omega)
  have gain : v.b_star ≤ 6*(r+g)+1 := by rcases gb with z|z <;> omega
  rcases shape with ⟨u,t⟩|⟨u,t⟩
  · rcases smartFive geom kb.2.2.1 c.hBonus_pos b (by omega) lim xs ys relation gain with
      ⟨k,a,f,j,paid⟩|⟨k,a,f,j,paid⟩
    · have z := red k a f
      simp only [u,t,noTrigBCap,Nat.reduceEqDiff,↓reduceIte,Nat.reduceAdd] at z
      have q := z j
      rw [u,t]; omega
    · have z := blue k a f
      simp only [u,t,noTrigBCap,Nat.reduceEqDiff,↓reduceIte,Nat.reduceAdd] at z
      have q := z j
      rw [u,t]; omega
  · have g' : v.b_star ≤ 6*(g+r)+1 := by omega
    rcases smartFive (E:=layerW c.F 5 - c.Δ) geom kb.2.2.1 c.hBonus_pos b (by omega) lim ys xs (by omega) g' with
      ⟨k,a,f,j,paid⟩|⟨k,a,f,j,paid⟩
    · have z := blue k a f
      simp only [u,t,noTrigBCap,Nat.reduceEqDiff,↓reduceIte,Nat.reduceAdd] at z
      have q := z j
      rw [u,t]; omega
    · have z := red k a f
      simp only [u,t,noTrigBCap,Nat.reduceEqDiff,↓reduceIte,Nat.reduceAdd] at z
      have q := z j
      rw [u,t]; omega
private lemma four_arith {W b E B g i j Y : ℕ} (geom : b≤W) (bB : b≤B) (cap : i+j≤b)
    (pos : B<E) (lim : 4*Y ≤ 2*W+1+b)
    (f : PairFail23 W b i j E g ((Y+2-2*B)/3)) : False := by
  rcases f with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩ <;> omega
private theorem fourGain {c : CaseIICtx} (top : CaseIITopData c)
    (v : TrappedWitness c 4) {Y : ℕ} (u : 2≤v.u) (v' : 2≤v.v)
    (lim : 4*Y≤2*v.w_star+1+v.b_star) (expensive : c.Δ+c.Bonus<layerW c.F 4) :
    layerW c.F 4 + ((Y+2-2*c.Bonus)/3) ≤ c.Δ+tauAB c.H (v.u-1) (v.v-1) := by
  have b : v.b_star ≤ c.Bonus := top.hbdry_bonus _ v.hK
  let S := (Y+2-2*c.Bonus)/3
  by_cases nv : IsNoTrigBounded v
  · obtain ⟨g,i,j,ij,_,_,_,row|bad⟩ := w4_smart_bRB_or_fail top v nv S
    · exact row
    · change PairFail23 v.w_star v.b_star i j _ _ S at bad
      exact False.elim (four_arith (by have h := c.hK_bounds v.hK; change bdryDef c.G c.D v.K_star ≤ v.K_star.card/2; omega) b ij (by omega) (by omega) bad)
  obtain ⟨r,g,_,_,red,blue,_,_⟩ := witness_multi_smart_full top v u v'
  have bound (a) (ha : 2≤a) : (2*v.w_star+1+noTrigBCap v.b_star v.u v.v)/(a+1) ≤
      (2*v.w_star+1+v.b_star)/3 := by
    apply le_trans (Nat.div_le_div_right ?_) (Nat.div_le_div_left (by omega) (by decide))
    unfold noTrigBCap; split <;> omega
  have xr : 2 ≤ v.x_u := (by have h : c.X.card+2≤v.x_u := v.hxu_lo;omega)
  have yr : 2 ≤ v.y_v := v.hyv_lo
  have hits : (2*v.w_star+1+v.b_star)/(v.u+1) < v.x_u ∨ (2*v.w_star+1+v.b_star)/(v.v+1) < v.y_v := by
    by_contra! hn
    exact nv ⟨u,v',hn⟩
  rcases hits with hit|hit
  · have hq := bound v.u u
    have lim : (2*v.w_star+1+noTrigBCap v.b_star v.u v.v)/(v.u+1) ≤ (2*v.w_star+1+v.b_star)/(v.u+1) := by
      apply Nat.div_le_div_right; unfold noTrigBCap; split <;> omega
    have pay := red 0 (Nat.zero_le _) (by omega) (by simp only [Nat.sub_zero];omega)
    simp only [Nat.sub_zero] at pay
    omega
  · have hq := bound v.v v'
    have lim : (2*v.w_star+1+noTrigBCap v.b_star v.u v.v)/(v.v+1) ≤ (2*v.w_star+1+v.b_star)/(v.v+1) := by
      apply Nat.div_le_div_right; unfold noTrigBCap; split <;> omega
    have pay := blue 0 (Nat.zero_le _) (by omega) (by simp only [Nat.sub_zero];omega)
    simp only [Nat.sub_zero] at pay
    omega
private theorem unitFourDouble {c : CaseIICtx} {Y : ℕ} (v : TrappedWitness c 4)
    (u : 2≤v.u) (v' : 2≤v.v)
    (gain : layerW c.F 4 + ((Y+2-2*c.Bonus)/3) ≤ c.Δ+tauAB c.H (v.u-1) (v.v-1))
    (cost : layerW c.F 3 ≤ c.Δ+2*((Y+2-2*c.Bonus)/3)+c.Bonus)
    (low : ∀ h ∈ Icc 1 2, layerW c.F h ≤ c.Δ+layerW c.F' h)
    (allTau : ∀ h ∈ Icc 2 c.D, HasTauBound c h) : c.Goal := by
  have suv : (v.u-1)+(v.v-1)=3 := by have := v.huv; omega
  have := v.hWh_sub_Δ.2
  by_cases above : ∀ h ∈ Icc 5 c.D, IsZOCovered c h
  · exact trig_close_double_tau_M2_zero_clean c suv low above (by omega)
  obtain ⟨s,hs,_,before⟩ := first_not_isZOCovered (by decide) above
  have ⟨lo,hi⟩ := mem_Icc.mp hs
  have a : layerW c.F s ≤ layerW c.F 4 := layerW_shiftFam_antitone c.hn c.hm c.hS (by decide) (by omega)
  apply trig_close_double_tau_M2_skip_clean c lo hi suv low before (fun _ => 0)
  · intro h hh
    simpa only [HasTauBound,add_zero] using allTau h
      (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega,(Finset.mem_Icc.mp hh).2⟩)
  · simp only [sum_const_zero,add_zero]; omega
private theorem unitSkip {c : CaseIICtx} {m s u v L : ℕ} (hm : 2≤m) (ms : m<s) (sd : s≤c.D)
    (low : ∀ h ∈ Icc 1 (m-1), layerW c.F h ≤ c.Δ+layerW c.F' h)
    (allTau : ∀ h ∈ Icc 2 c.D, HasTauBound c h)
    (suv : u+v=s-1) (sr : layerW c.F s+L≤c.Δ+tauAB c.H u v)
    (paid : layerW c.F m ≤ c.Δ+L+c.Bonus) : c.Goal := by
  refine trig_close_skip_M1_surp c (M:=m-1) (by omega) (by omega) low
    (fun h => if h=s then L else 0) ?_ ?_
  · intro h hh
    by_cases heq : h=s
    · subst h; exact ⟨u,v,suv,by simpa only [ite_true] using sr⟩
    obtain ⟨a,b,sum,le⟩ := allTau h (mem_Icc.mpr ⟨by have := (mem_Icc.mp hh).1; omega,(mem_Icc.mp hh).2⟩)
    exact ⟨a,b,sum,by simpa only [if_neg heq,add_zero] using le⟩
  · simpa only [sum_ite_eq',if_pos (show s∈Icc (m-1+2) c.D by simp only [mem_Icc]; omega),
      Nat.sub_add_cancel (by omega : 1≤m)] using paid
private theorem unitCheap {c : CaseIICtx} {m s : ℕ} (w : TrappedWitness c m) (one : w.u=1)
    (ms : m<s) (sd : s≤c.D) (low : ∀ h ∈ Icc 1 (m-1), layerW c.F h ≤ c.Δ+layerW c.F' h)
    (mid : ∀ h ∈ Icc m (s-1), IsZOCovered c h) (allTau : ∀ h ∈ Icc 2 c.D, HasTauBound c h)
    (strong : (2*w.w_star+1+w.b_star)/(m+1)<w.y_v)
    (small : 3*(layerW c.F s-c.Δ)+1≤w.w_star+2*c.Bonus)
    (expensive : c.Δ+c.Bonus<layerW c.F s) (bd : w.b_star≤c.Bonus) : c.Goal := by
  have hm := w.hh_bounds.1
  let R := w.w_star-(2*w.w_star+1+w.b_star)/(m+1)
  have surp := bdry_y_gt_q_zo_surp w one strong
  have lim : (2*w.w_star+1+w.b_star)/(m+1) ≤ (2*w.w_star+1+w.b_star)/3 :=
    Nat.div_le_div_left (by omega) (by decide)
  have eq : m-1+1=m := by omega
  apply trig_close_skip_one_prefix_surplus c (M:=m-1) (s:=s) (by omega) (by omega) sd low
    (fun h => if h=m then R else 0) (fun _ => 0)
  · rw [eq]
    intro h hh
    by_cases e : h=m
    · subst h; exact ⟨0,m-1,Nat.zero_add _,Or.inl rfl,by simpa using surp⟩
    · simpa only [if_neg e,add_zero,IsZOCovered] using mid h hh
  · intro h hh
    simpa only [HasTauBound,add_zero] using allTau h
      (mem_Icc.mpr ⟨by have := (mem_Icc.mp hh).1;omega,(mem_Icc.mp hh).2⟩)
  · rw [eq]
    simp only [sum_ite_eq',if_pos (show m∈Icc m (s-1) by simp only [mem_Icc];omega),sum_const_zero,add_zero]
    dsimp only [R]; omega
private theorem unitTrappedOriented {c : CaseIICtx} (top : CaseIITopData c)
    {m s : ℕ} (w : TrappedWitness c m) (one : w.u=1) (ms : m<s) (s4 : 4≤s) (s5 : s≤5)
    (low : ∀ h ∈ Icc 1 (m-1), layerW c.F h ≤ c.Δ+layerW c.F' h)
    (mid : ∀ h ∈ Icc m (s-1), IsZOCovered c h)
    (allTau : ∀ h ∈ Icc 2 c.D, HasTauBound c h)
    (z : TrappedWitness c s) (same : z.K_star=w.K_star) (zu : 2≤z.u) (zv : 2≤z.v)
    (small : 3*(layerW c.F s-c.Δ)+1 ≤ w.w_star+2*c.Bonus)
    (notzo : ¬ IsZOCovered c s) (expensive : c.Δ+c.Bonus<layerW c.F s) : c.Goal := by
  have W : z.w_star=w.w_star := congrArg (fun K : Finset (Fin c.N) => K.card/2) same
  have bd : z.b_star=w.b_star := congrArg (bdryDef c.G c.D) same
  have hm := w.hh_bounds.1
  have hs := z.hh_bounds
  have f := fitBdry_k0_W1_le w top.hk0
  have x : w.x_u=w.a'.length := by simp only [TrappedWitness.x_u,one,countGe_one_eq_length w.ha']
  have xmax := bdry_a'_len_le_wstar top.hk0 w one
  have b : w.b_star ≤ c.Bonus := top.hbdry_bonus _ w.hK
  have base := noTrig_layerW_le_add_tauAB c z.hhT z zu zv
  have suv : (z.u-1)+(z.v-1)=s-1 := by have := z.huv; omega
  have matchPaid {g} (pay : layerW c.F s+g ≤ c.Δ+tauAB c.H (z.u-1) (z.v-1))
      (first : layerW c.F 1 ≤ c.Δ+matchingNum c.H+c.Bonus+g) : c.Goal :=
    unitMatching allTau (mem_Icc.mpr hs) suv pay first
  by_cases easy : layerW c.F 1 ≤ c.Δ+matchingNum c.H+c.Bonus
  · exact matchPaid (g:=0) (by simpa only [add_zero] using base) (by simpa only [add_zero] using easy)
  have short : matchingNum c.H < w.b'.length := by omega
  have vol := (nu_vertex_isolation w.ha w.hb w.hArr w.hK w.hKs₁ (X:=c.X)
    (isValidSeq_length_pos w.ha') short).1
  change excessSum w.a'+2*w.a'.length+w.b'.length ≤ w.K_star.card+1+matchingNum c.H at vol
  rw [w.hK_card] at vol
  by_cases trigger : (2*w.w_star+1+w.b_star)/(m+1) < w.y_v
  · exact unitCheap w one ms hs.2 low mid allTau trigger small expensive b
  have qm : (2*w.w_star+1+w.b_star)/(m+1) ≤ (2*w.w_star+1+w.b_star)/3 :=
    Nat.div_le_div_left (by omega) (by decide)
  have wm := w.hWh_sub_Δ
  have finish (g : ℕ) (cash : w.y_v/2-c.Bonus ≤ g)
      (gain : layerW c.F s+g≤c.Δ+tauAB c.H (z.u-1) (z.v-1)) : c.Goal := by
    by_cases pay : layerW c.F m≤c.Δ+g+c.Bonus
    · exact unitSkip hm ms hs.2 low allTau suv gain pay
    · exact matchPaid gain (by omega)
  by_cases five : s=5
  · subst s
    have shape : (z.u=2 ∧ z.v=4) ∨ (z.u=4 ∧ z.v=2) := by
      have not33 : ¬(z.u=3 ∧ z.v=3) := by
        rintro ⟨a,t⟩; apply notzo
        exact ⟨_,_,suv,Or.inr (Or.inr ⟨by rw [a]; decide,by rw [t]; decide⟩),base⟩
      have := z.huv; omega
    apply finish (fiveTarget w.y_v c.Bonus) le_rfl
    exact fiveGain top z shape (by omega) expensive
  have four : s=4 := by omega
  subst s
  by_cases three : m=3
  · subst m
    have gain := fourGain top z (Y:=w.y_v) zu zv (by omega) expensive
    by_cases pay : layerW c.F 1 ≤ c.Δ+matchingNum c.H+c.Bonus+(w.y_v+2-2*c.Bonus)/3
    · exact matchPaid gain pay
    · exact unitFourDouble z zu zv gain (by omega) low allTau
  have m2 : m=2 := by omega
  subst m
  let R := countGe w.a' z.u
  let Y := countGe w.b' z.v
  have den : w.v=2 := by have := w.huv; omega
  have ym : Y≤w.y_v := by change Y≤countGe w.b' w.v; rw [den]; exact countGe_antitone_val _ zv
  have hi : w.y_v ≤ w.w_star := (trappedWitness_xy_le_wstar top.hk0 w).2
  have Rlen : R ≤ w.a'.length := (countGe_antitone_val _ (by omega : 1≤z.u)).trans_eq (countGe_one_eq_length w.ha')
  have mul := mul_countGe_le_excessSum w.ha' zu
  have weak : R ≤ excessSum w.a' :=
    (Nat.le_mul_of_pos_left _ (by omega : 0 < z.u-1)).trans mul
  have strong (three : 3≤z.u) : 2*R ≤ excessSum w.a' :=
    (Nat.mul_le_mul_right R (by omega : 2 ≤ z.u-1)).trans mul
  have width := z.hWh_sub_Δ
  have cross := witness_cross_countGe_sum_ge top.hk0 w z
  have cs : layerW c.F 4-c.Δ+w.w_star+1 ≤ R+Y := by dsimp only [R,Y]; omega
  let Q := (2*w.w_star+1+w.b_star)/(z.v+1)
  have q3 : Q ≤ (2*w.w_star+1+w.b_star)/3 := Nat.div_le_div_left (by omega) (by decide)
  have hit : Q < Y := by
    by_cases v3 : 3 ≤ z.v
    · have q4 : Q ≤ (2*w.w_star+1+w.b_star)/4 := Nat.div_le_div_left (by omega) (by decide)
      omega
    · have r := strong (by have := z.huv; omega)
      omega
  have rpos : 1≤R := by omega
  obtain ⟨gr,gb,_,_,blue⟩ := witness_cross_multi_smart_at top w zu zv cs base rpos (by change 1≤Y;omega)
  have gain := blue 0 (Nat.zero_le _) (by change 0<R+gr;omega)
    (by simpa only [Nat.sub_zero] using hit.trans_le (Nat.le_add_right Y gb))
  simp only [Nat.sub_zero] at gain
  change layerW c.F 4 + (w.w_star+gr+gb-Q) ≤ _ at gain
  exact finish _ (by omega) gain
theorem noTrig_trapped_unit_close {c : CaseIICtx} (top : CaseIITopData c)
    {m s : ℕ} (w : TrappedWitness c m) (unit : w.u=1 ∨ w.v=1) (ms : m<s) (s4 : 4≤s) (s5 : s≤5)
    (low : ∀ h ∈ Icc 1 (m-1), layerW c.F h ≤ c.Δ+layerW c.F' h)
    (mid : ∀ h ∈ Icc m (s-1), IsZOCovered c h)
    (allTau : ∀ h ∈ Icc 2 c.D, HasTauBound c h)
    (z : TrappedWitness c s) (nz : IsNoTrigBounded z) (size : z.K_star.card≤w.K_star.card)
    (notzo : ¬ IsZOCovered c s) (expensive : c.Δ+c.Bonus<layerW c.F s) : c.Goal := by
  have W : z.w_star ≤ w.w_star := Nat.div_le_div_right size
  have b : z.b_star≤c.Bonus := top.hbdry_bonus _ z.hK
  have q (i : ℕ) (h : 2 ≤ i) : (2*z.w_star+1+z.b_star)/(i+1) ≤ (2*z.w_star+1+z.b_star)/3 :=
    Nat.div_le_div_left (by omega) (by decide)
  have x := nz.2.2.1.trans (q _ nz.1)
  have y := nz.2.2.2.trans (q _ nz.2.1)
  have eq := z.hWh_sub_Δ
  have small : 3*(layerW c.F s-c.Δ)+1≤w.w_star+2*c.Bonus := by omega
  obtain ⟨v,same,_,_,ur,vr,_⟩ := trappedWitness_transfer_to_larger_K z w.hK size
  have u : 2≤v.u := ur ▸ nz.1
  have t : 2≤v.v := vr ▸ nz.2.1
  rcases unit with left|right
  · exact unitTrappedOriented top w left ms s4 s5 low mid allTau v same u t small notzo expensive
  obtain ⟨w',wk,wu,_,_,_,_,_⟩ := trappedWitness_swap w
  obtain ⟨v',vk,vu,vv,_,_,_,_⟩ := trappedWitness_swap v
  apply (CaseIICtx.swap_goal_iff c).mp
  refine unitTrappedOriented top.swap w' (wu.trans right) ms s4 s5 ?_ ?_ ?_ v'
      (vk.trans (same.trans wk.symm)) (vu ▸ t) (vv ▸ u) ?_ ?_ ?_
  · intro h hh
    rw [swap_layerW_F,swap_layerW_F']; exact low h hh
  · exact fun h hh => (isZOCovered_swap_iff c h).mpr (mid h hh)
  · intro h hh
    obtain ⟨a,b,ab,le⟩ := allTau h hh
    exact ⟨a,b,ab,by rw [swap_layerW_F]; exact le⟩
  · rw [swap_layerW_F]; change _ ≤ w'.K_star.card/2+2*c.Bonus
    rw [wk]; exact small
  · exact fun h => notzo ((isZOCovered_swap_iff c s).mp h)
  · rw [swap_layerW_F]; exact expensive
end Erdos561
end Mod257
section Mod258
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private theorem noTrig_capped_counts {n : List ℕ} (hn : IsValidSeq n) {W b p : ℕ}
    (pdef : p=(2*W+1+b)/3) (hp : 1≤p) {i : ℕ} (hi : 1 ≤ i) :
    countGe n i ≤ countGe (cappedRemQ n W b p) i + (if i=1 then W-p else 0) := by
  rw [(cappedRemQ_spec hn W b p hp).2 i hi]
  by_cases inside : i ≤ n.headD 0
  · have lo := exactRemQKCount_ge_sub n W b 0 (v:=i) le_rfl inside
    simp only [if_neg (by omega : ¬i≤0),Nat.sub_zero] at lo
    by_cases one : i=1
    · rw [if_pos one]
      have := min_le_left W (gap2Q W b i)
      omega
    · rw [if_neg one]
      have q : gap2Q W b i ≤ p := pdef ▸ Nat.div_le_div_left (by omega) (by decide)
      have := min_le_right W (gap2Q W b i)
      omega
  · have zero : countGe n i = 0 := by
      by_contra! pos
      exact inside (le_headD_of_countGe_pos hn (by omega))
    omega
private theorem noTrig_mixed_row {c : CaseIICtx} (K : Finset (Fin c.N)) {p z d0 U V h : ℕ}
    (hp : 1≤p) (hz : z ∈ c.S_rest K) (dend : d0=0 ∨ d0=p) (hU : 1≤U) (hV : 1≤V)
    (sum : U+V=h+1)
    (red : z+d0 < countGe (cappedRemQ c.n (K.card/2) (bdryDef c.G c.D K) p) U)
    (blue : c.d+c.Δ_rest K+p-(z+d0) < countGe (cappedRemQ c.m (K.card/2) (bdryDef c.G c.D K) p) V) :
    countGe (cappedRemQ c.n (K.card/2) (bdryDef c.G c.D K) p) U +
      countGe (cappedRemQ c.m (K.card/2) (bdryDef c.G c.D K) p) V -
      (c.d+c.Δ_rest K+p)-1 ≤ layerW (c.F_mixed K p) h := by
  have hz' : z+d0 ∈ finsetAdd (c.S_rest K) {0,p} :=
    mem_finsetAdd_iff.mpr ⟨z,hz,d0,by simpa only [mem_insert,mem_singleton] using dend,rfl⟩
  apply layerW_shiftFam_ge_of_UV (cappedRemQ_spec c.hn _ _ _ hp).1
    (cappedRemQ_spec c.hm _ _ _ hp).1 _ hz' (by omega) hU hV (by omega) red blue
  intro x hx
  obtain ⟨z,hz,j,hj,rfl⟩ := mem_finsetAdd_iff.mp hx
  exact Nat.add_le_add (c.hS_rest _ _ hz) (by simp only [mem_insert,mem_singleton] at hj; omega)
private lemma mixed_untrapped_count_row {c : CaseIICtx} {K : Finset (Fin c.N)} (hk : K∈c.Ks)
    {p z u v h : ℕ} (hp : 1≤p) (hw : p≤K.card/2)
    (pdef : p=(2*(K.card/2)+1+bdryDef c.G c.D K)/3)
    (hz : z∈c.S') (hu : 1≤u) (hv : 1≤v) (sm : u+v=h+1)
    (red : z < countGe c.n u) (blue : c.d+c.Δ-z < countGe c.m v)
    (long : K.card/2-p < c.n.length-z ∧ K.card/2-p < c.m.length-(c.d+c.Δ-z)) :
    countGe c.n u + countGe c.m v - (c.d+c.Δ) - 1 + (K.card/2-p) ≤ layerW (c.F_mixed K p) h +
      (if u=1 then K.card/2-p else 0) + (if v=1 then K.card/2-p else 0) := by
  let A := cappedRemQ c.n (K.card/2) (bdryDef c.G c.D K) p
  let B := cappedRemQ c.m (K.card/2) (bdryDef c.G c.D K) p
  have ca := noTrig_capped_counts c.hn pdef hp hu
  have cb := noTrig_capped_counts c.hm pdef hp hv
  change countGe c.n u ≤ countGe A u + _ at ca
  change countGe c.m v ≤ countGe B v + _ at cb
  have ar : z < countGe A u := by
    by_cases one : u=1
    · subst u
      rw [countGe_one_eq_length c.hn,if_pos rfl] at ca
      omega
    · simp only [if_neg one,add_zero] at ca
      omega
  have br : c.d+c.Δ-z < countGe B v := by
    by_cases one : v=1
    · subst v
      rw [countGe_one_eq_length c.hm,if_pos rfl] at cb
      omega
    · simp only [if_neg one,add_zero] at cb
      omega
  have dim := c.Δ_eq_Δ_rest_add hk
  have zbd := c.hS' z hz
  rcases (c.mem_S'_iff_S_rest hk z).mp hz with zmem | ⟨j,jmem,rfl⟩
  · have jb := c.hS_rest K _ zmem
    have data := noTrig_mixed_row K hp zmem (d0:=0) (Or.inl rfl) hu hv sm
      (by simpa only [Nat.add_zero] using ar) (by change _ < countGe B v; omega)
    change countGe A u+countGe B v-(c.d+c.Δ_rest K+p)-1 ≤ _ at data
    omega
  · have jb := c.hS_rest K _ jmem
    have data := noTrig_mixed_row K hp jmem (d0:=p) (Or.inr rfl) hu hv sm
      (by change _ < countGe A u; omega) (by change _ < countGe B v; omega)
    change countGe A u+countGe B v-(c.d+c.Δ_rest K+p)-1 ≤ _ at data
    omega
theorem noTrig_mixed_untrapped {c : CaseIICtx} (top : CaseIITopData c)
    {K : Finset (Fin c.N)} (hk : K∈c.Ks) {p : ℕ}
    (pdef : p=(2*(K.card/2)+1+bdryDef c.G c.D K)/3) (hp : 1≤p) (hw : p≤K.card/2)
    (long : ∀ z∈c.S', z<c.n.length → c.d+c.Δ-z<c.m.length →
      K.card/2-p < c.n.length-z ∧ K.card/2-p < c.m.length-(c.d+c.Δ-z))
    {h : ℕ} (hh : 1≤h) (low : layerW c.F h ≤ c.Δ+layerW c.F' h) :
    layerW c.F h + (if ¬IsZOCovered c h ∧ 2≤h then K.card/2-p else 0) ≤
      c.Δ+layerW (c.F_mixed K p) h+(if h=1 then K.card/2-p else 0) := by
  classical
  by_cases positive : 1≤layerW c.F' h
  · obtain ⟨z,hz,u,v,hu,hv,sum,za,zb,count⟩ := layerW_shiftFam_achieved_UV c.hn c.hm c.hS' hh positive
    rw [top.hk0,Nat.add_zero] at sum
    change layerW c.F' h = _ at count
    have lr := long z hz (za.trans_le (List.length_filter_le ..)) (zb.trans_le (List.length_filter_le ..))
    have cost := mixed_untrapped_count_row hk hp hw pdef hz hu hv sum za zb lr
    have tau := tauAB_ge_of_UV_F' c top.hk0 hz hu hv za zb
    rw [← count] at tau cost
    have one (eq : u=1 ∨ v=1) : IsZOCovered c h := by
      refine ⟨u-1,v-1,by omega,?_,by omega⟩
      rcases eq with e|e
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
    by_cases u1 : u=1 <;> by_cases v1 : v=1
    all_goals simp only [u1,v1,↓reduceIte,add_zero] at cost
    all_goals split_ifs with bad eq <;> first | omega | exact False.elim (bad.1 (one (by omega)))
  · have good : IsZOCovered c h :=
      ⟨0,h-1,Nat.zero_add _,Or.inl rfl,by omega⟩
    simp only [good,not_true_eq_false,false_and,ite_false,add_zero]
    omega
private lemma trapped_mixed_endpoints {W p z d x y R B wt Δ M : ℕ}
    (pw : p≤W) (zle : z≤d) (xp : 1≤x) (yp : 1≤y) (large : p<max x y)
    (econ : wt+W+1=Δ+x+y) (red : z+x≤R) (blue : d-z+y≤B)
    (endpoint : ∀ i, i=0 ∨ i=p → z+i<R → d+p-(z+i)<B → R+B-(d+p)-1≤M) :
    wt+(W-p)≤Δ+M := by
  rcases max_cases x y with ⟨eq,_⟩|⟨eq,_⟩
  · have := endpoint p (Or.inr rfl) (by omega) (by omega)
    omega
  · have := endpoint 0 (Or.inl rfl) (by omega) (by omega)
    omega
private lemma noTrig_mixed_trapped_counts {c : CaseIICtx} {h : ℕ} (w : TrappedWitness c h)
    (hk : c.k=0) : ∃ z ∈ c.S_rest w.K_star, z+w.x_u=countGe c.n w.u ∧
      c.d+c.Δ_rest w.K_star-z+w.y_v=countGe c.m w.v := by
  obtain ⟨x,hx,j,hj,_,_,_,_,red,blue⟩ := trappedWitness_to_UV w
  have j0 : j=0 := by omega
  have d0 : c.k-j=0 := by omega
  refine ⟨x+w.W₁,fitBdry_shift_mem_S_rest w hx,by simpa only [j0,Nat.add_zero] using red,?_⟩
  rw [d0,Nat.add_zero] at blue
  have dx := c.hS x hx
  have dif : w.W₁+w.w_star+w.W₂+c.X.card=c.Δ := w.hsumΔ
  have dl : c.Δ=c.Δ_rest w.K_star+w.w_star := c.Δ_eq_Δ_rest_add w.hK
  omega
private theorem noTrig_mixed_trapped {c : CaseIICtx} {h : ℕ}
    (w : TrappedWitness c h) (hk : c.k=0) (hu : 2≤w.u) (hv : 2≤w.v) :
    let p := gap2Q w.w_star w.b_star 2
    p<max w.x_u w.y_v → layerW c.F h+(w.w_star-p) ≤ c.Δ+layerW (c.F_mixed w.K_star p) h := by
  intro p large
  obtain ⟨z,hz,zx,zy⟩ := noTrig_mixed_trapped_counts w hk
  have geo := c.hK_bounds w.hK
  have w3 : 3≤w.w_star := geo.2.2.1
  have B : 3*w.b_star<2*w.w_star := by
    change 3*bdryDef c.G c.D w.K_star < 2*(w.K_star.card/2)
    omega
  have pW : p≤w.w_star := by
    have h := gap2Q_lt_w w3 B (by decide : 2≤2)
    change gap2Q w.w_star w.b_star 2 ≤ w.w_star
    omega
  have peq : p=(2*w.w_star+1+w.b_star)/3 := rfl
  have hp : 1≤p := by omega
  have ax : c.X.card+2 ≤ w.x_u := w.hxu_lo
  have byy : 2≤w.y_v := w.hyv_lo
  have wt := w.hWh_sub_Δ
  have eq : layerW c.F h+w.w_star+1 = c.Δ+w.x_u+w.y_v := by omega
  have red := noTrig_capped_counts c.hn peq hp w.hu1
  have blue := noTrig_capped_counts c.hm peq hp w.hv1
  rw [←zx,if_neg (by omega : w.u≠1),add_zero] at red
  rw [←zy,if_neg (by omega : w.v≠1),add_zero] at blue
  apply trapped_mixed_endpoints pW (c.hS_rest _ _ hz) (by omega) (by omega) large eq red blue
  intro i hi l r
  exact noTrig_mixed_row w.K_star hp hz hi w.hu1 w.hv1 w.huv l r
theorem noTrig_mixed_trapped_pay {c : CaseIICtx} {h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c h) :
    let p := gap2Q w.w_star w.b_star 2
    let L := w.w_star-p
    c.Δ+matchingNum c.H+c.Bonus+2*L < layerW c.F 1 →
    c.Δ+layerW (c.F_mixed w.K_star p) h < layerW c.F h →
    layerW c.F h ≤ c.Δ+L+c.Bonus := by
  intro p L lost miss
  have defect : w.b_star ≤ c.Bonus := top.hbdry_bonus _ w.hK
  have peq : p=(2*w.w_star+1+w.b_star)/3 := rfl
  have wt := w.hWh_sub_Δ
  have xw : w.x_u ≤ w.w_star := w.hxu_hi
  have yw : w.y_v ≤ w.w_star-c.X.card := w.hyv_hi
  by_cases u : w.u=1
  · have first := unit_matching_deficit top w u
    dsimp only [L] at lost ⊢
    omega
  by_cases v : w.v=1
  · obtain ⟨z,K,zu,_,zx,_,_,_⟩ := trappedWitness_swap w
    have first := unit_matching_deficit top.swap z (zu.trans v)
    rw [swap_layerW_F,zx] at first
    have equal : z.w_star=w.w_star := congrArg (fun A : Finset (Fin c.N) => A.card/2) K
    change layerW c.F 1 + (w.y_v+c.X.card) ≤ c.Δ + matchingNum c.H + z.w_star + 1 at first
    dsimp only [L] at lost ⊢
    omega
  have small : max w.x_u w.y_v ≤ p := by
    by_contra! big
    have hh := noTrig_mixed_trapped w top.hk0
      (by have := w.hu1; omega) (by have := w.hv1; omega) big
    change layerW c.F h+(w.w_star-p) ≤ c.Δ+layerW (c.F_mixed w.K_star p) h at hh
    omega
  dsimp only [L]
  omega
theorem noTrig_mixed_trapped_credits {c : CaseIICtx} {h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c h) (hu : 2≤w.u) (hv : 2≤w.v) :
    let p := gap2Q w.w_star w.b_star 2
    let L := w.w_star-p
    c.Δ+L+c.Bonus < layerW c.F h →
      (layerW c.F h+L ≤ c.Δ+layerW (c.F_mixed w.K_star p) h) ∧
      (layerW c.F h+L ≤ c.Δ+tauAB c.H (w.u-1) (w.v-1)) := by
  intro p L costly
  have defB : w.b_star ≤ c.Bonus := top.hbdry_bonus _ w.hK
  have peq : p=(2*w.w_star+1+w.b_star)/3 := rfl
  have econ := w.hWh_sub_Δ
  have big : p<max w.x_u w.y_v := by dsimp only [L] at costly; omega
  refine ⟨noTrig_mixed_trapped w top.hk0 hu hv big,?_⟩
  have bound (j : ℕ) (hj : 2≤j) :
      (2*w.w_star+1+noTrigBCap w.b_star w.u w.v)/(j+1) ≤ p := by
    have raw : (2*w.w_star+1+w.b_star)/(j+1) ≤ p :=
      peq ▸ Nat.div_le_div_left (by omega) (by decide)
    apply le_trans _ raw
    apply Nat.div_le_div_right
    apply Nat.add_le_add_left
    unfold noTrigBCap; split <;> omega
  rcases max_cases w.x_u w.y_v with ⟨eq,_⟩|⟨eq,_⟩
  · have ar := bound w.u hu
    have hit := (witness_multi_triggered_red w hu hv (by omega)).1
    dsimp only [L]
    omega
  · have ar := bound w.v hv
    have hit := (witness_multi_triggered_blue w hu hv (by omega)).1
    dsimp only [L]
    omega
end Erdos561
end Mod258
section Mod259
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private lemma noTrig_tau_le_layerT {c : CaseIICtx} {a b k : ℕ} (sum : a+b=k) :
    tauAB c.H a b ≤ layerT c.H k := by
  have hi : a ∈ Icc 0 k := mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
  simpa only [layerT, show k-a=b by omega] using
    (Finset.le_sup (f := fun i => tauAB c.H i (k-i)) hi)
private theorem noTrig_row_sum {c : CaseIICtx} {F : Finset (List ℕ × List ℕ)}
    (valid : IsValidFam F) {r : ℕ} (hr : 2 ≤ r) :
    (∑ h ∈ Icc 1 c.D, if h<r then layerW F h else if h=r then 0 else layerT c.H (h-1)) ≤
      residualEdgeBound c F := by
  by_cases inside : r ≤ c.D
  · let f (h : ℕ) := if h<r then layerW F h else if h=r then 0 else layerT c.H (h-1)
    change (∑ h ∈ Icc 1 c.D, f h) ≤ _
    have eq := sum_Icc_split_skip f (M := r-1) (by omega) (by omega) inside
    rw [Nat.sub_add_cancel (by omega : 1≤r)] at eq
    rw [Finset.Icc_eq_empty_of_lt (by omega : r-1<r), sum_empty, add_zero,
      show f r = 0 by simp only [f,lt_irrefl,if_false,ite_true], add_zero] at eq
    rw [eq]
    have lo (h : ℕ) (hh : h ∈ Icc 1 (r-1)) :
        f h ≤ max (layerW F h) (layerT c.H (r-1)) := by
      simp only [f,if_pos (show h<r by have := (mem_Icc.mp hh).2; omega)]
      exact le_max_left _ _
    have high (h : ℕ) (hh : h ∈ Icc (r+1) c.D) : f h ≤ layerT c.H (h-1) := by
      have hgt := (mem_Icc.mp hh).1
      simp only [f,if_neg (show ¬ h<r by omega),if_neg (show h≠r by omega),le_refl]
    exact (Nat.add_le_add (sum_le_sum lo) (sum_le_sum high)).trans
      ((Finset.le_sup (f:=familyPeelBound c F) (mem_Icc.mpr ⟨hr,inside⟩)).trans (le_max_right ..))
  · have eq : (∑ h ∈ Icc 1 c.D, if h<r then layerW F h else if h=r then 0 else layerT c.H (h-1)) =
        ∑ h ∈ Icc 1 c.D, layerW F h := by
      exact sum_congr rfl (fun h hh => if_pos (by have := (mem_Icc.mp hh).2; omega))
    rw [eq]
    exact (sum_layerW_Icc_le_targetLFam valid _).trans (le_max_left ..)
private theorem noTrig_mixed_accounting {c : CaseIICtx} {F : Finset (List ℕ × List ℕ)}
    (valid : IsValidFam F) (edge : residualEdgeBound c F ≤ c.H.edgeSet.ncard)
    {m s L : ℕ} (hm : 2≤m) (ms : m<s) (sd : s≤c.D)
    (first : layerW c.F 1 ≤ c.Δ+layerW F 1+L)
    (gainM : layerW c.F m+L ≤ c.Δ+layerW F m)
    (gainS : layerW c.F s+L ≤ c.Δ+layerW F s)
    (tauM : layerW c.F m+L ≤ c.Δ+layerT c.H (m-1))
    (tauS : layerW c.F s+L ≤ c.Δ+layerT c.H (s-1))
    (tau : ∀ h ∈ Icc 2 c.D, layerW c.F h ≤ c.Δ+layerT c.H (h-1))
    (cheap : ∀ h ∈ Icc 2 c.D, c.Δ+layerW F h < layerW c.F h →
      layerW c.F h ≤ c.Δ+L+c.Bonus) : c.Goal := by
  classical
  let bad := (Icc 2 c.D).filter (fun h => c.Δ+layerW F h < layerW c.F h)
  let r := if ne : bad.Nonempty then bad.min' ne else c.D+1
  have rInfo : (r ∈ bad ∧ ∀ j ∈ bad, r≤j) ∨ (r=c.D+1 ∧ bad=∅) := by
    dsimp only [r]
    split
    · exact Or.inl ⟨min'_mem ..,fun j hj => min'_le bad _ hj⟩
    · exact Or.inr ⟨rfl,not_nonempty_iff_eq_empty.mp (by assumption)⟩
  have hr : 2 ≤ r := by
    rcases rInfo with ⟨hb,_⟩|⟨eq,_⟩
    · exact (mem_Icc.mp (mem_filter.mp hb).1).1
    · omega
  have regular {h} (range : h ∈ Icc 2 c.D) (before : h<r) :
      layerW c.F h ≤ c.Δ+layerW F h := by
    by_contra! fail
    have hb : h ∈ bad := mem_filter.mpr ⟨range,fail⟩
    rcases rInfo with ⟨_,min⟩|⟨_,empty⟩
    · exact (Nat.not_le_of_lt before) (min _ hb)
    · exact (Finset.notMem_empty _ (empty ▸ hb)).elim
  have cost (inside : r ≤ c.D) : layerW c.F r ≤ c.Δ+L+c.Bonus := by
    rcases rInfo with ⟨hb,_⟩|⟨eq,_⟩
    · exact cheap _ (mem_filter.mp hb).1 (mem_filter.mp hb).2
    · omega
  let f (h : ℕ) := if h<r then layerW F h else if h=r then 0 else layerT c.H (h-1)
  have donation {h} (eq : h=m ∨ h=s) : layerW c.F h+L ≤ c.Δ+f h := by
    have range : h ∈ Icc 2 c.D := mem_Icc.mpr ⟨by omega,by omega⟩
    have fam : layerW c.F h+L ≤ c.Δ+layerW F h := eq.elim (fun e => e ▸ gainM) (fun e => e ▸ gainS)
    have hit : layerW c.F h+L ≤ c.Δ+layerT c.H (h-1) := eq.elim (fun e => e ▸ tauM) (fun e => e ▸ tauS)
    by_cases before : h<r
    · simpa only [f,if_pos before] using fam
    have ne : h≠r := by
      rintro rfl
      rcases rInfo with ⟨hb,_⟩|⟨e,_⟩
      · have unpaid := (mem_filter.mp hb).2; omega
      · have := (mem_Icc.mp range).2; omega
    simpa only [f,if_neg before,if_neg ne] using hit
  have each (h : ℕ) (hh : h ∈ Icc 1 c.D) :
      layerW c.F h + (if h=m then L else 0) + (if h=s then L else 0) ≤
        c.Δ + f h + (if h=1 then L else 0) + (if h=r then L+c.Bonus else 0) := by
    obtain ⟨start,stop⟩ := mem_Icc.mp hh
    by_cases em : h=m
    · have := donation (Or.inl em)
      simp only [if_pos em,if_neg (show h≠s by omega),add_zero]
      omega
    by_cases es : h=s
    · have := donation (Or.inr es)
      simp only [if_neg em,if_pos es,add_zero]; omega
    simp only [if_neg em,if_neg es, add_zero]
    by_cases one : h=1
    · subst h
      simpa only [f,if_pos (by omega : 1<r),ite_true,if_neg (by omega : 1≠r),add_zero] using first
    rw [if_neg one,add_zero]
    by_cases atR : h=r
    · subst h
      simpa only [f,if_neg (Nat.lt_irrefl _),ite_true,add_zero,Nat.add_assoc] using cost stop
    rw [if_neg atR,add_zero]
    by_cases before : h<r
    · simpa only [f,if_pos before] using regular (mem_Icc.mpr ⟨by omega,stop⟩) before
    · simpa only [f,if_neg before,if_neg atR] using tau h (mem_Icc.mpr ⟨by omega,stop⟩)
  have total := sum_le_sum each
  have missing : (if r ∈ Icc 1 c.D then L+c.Bonus else 0) ≤ L+c.Bonus := by split <;> omega
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,Nat.card_Icc,
    Nat.add_sub_cancel,sum_ite_eq',if_pos (show m∈Icc 1 c.D from mem_Icc.mpr ⟨by omega,by omega⟩),
    if_pos (show s∈Icc 1 c.D from mem_Icc.mpr ⟨by omega,sd⟩),
    if_pos (show 1∈Icc 1 c.D from mem_Icc.mpr ⟨le_rfl,by omega⟩)] at total
  have bound := (noTrig_row_sum valid hr).trans edge
  change (∑ h ∈ Icc 1 c.D, f h) ≤ c.H.edgeSet.ncard at bound
  have tot : c.D*c.Δ+c.E_const+c.H.edgeSet.ncard ≤ c.G.edgeSet.ncard := c.he_tot
  have B : c.Bonus+c.need=c.E_const := Nat.sub_add_cancel ((Nat.le_add_right _ _).trans c.hneed)
  unfold CaseIICtx.Goal
  omega
theorem noTrig_untrapped_interior_close {c : CaseIICtx} (top : CaseIITopData c) {m s : ℕ}
    (w : TrappedWitness c m) (hu : 2≤w.u) (hv : 2≤w.v)
    (maximal : ∀ K ∈ c.Ks, K.card ≤ w.K_star.card)
    (ms : m<s) (sd : s≤c.D)
    (low : ∀ h ∈ Icc 1 (m-1), layerW c.F h ≤ c.Δ+layerW c.F' h)
    (allTau : ∀ h ∈ Icc 2 c.D, HasTauBound c h)
    (out : s ∉ c.T) (bad : ¬ IsZOCovered c s) : c.Goal := by
  classical
  let p := gap2Q w.w_star w.b_star 2
  let L := w.w_star-p
  have hm := w.hh_bounds.1
  have sm : m∈Icc 2 c.D := mem_Icc.mpr w.hh_bounds
  have ss : s∈Icc 2 c.D := mem_Icc.mpr ⟨by omega,sd⟩
  obtain ⟨u,v,hu',hv',uv,_,raw⟩ := untrapped_bad_pack_obstruction c ss out bad w.hK
  have cap {i : ℕ} (hi : 2 ≤ i) : gap2Q w.w_star w.b_star i ≤ p :=
    Nat.div_le_div_left (by omega) (by decide)
  have cu := cap hu'
  have cv := cap hv'
  change (layerW c.F s-c.Δ)+(w.w_star-gap2Q w.w_star w.b_star u) ≤ _ ∨
    (layerW c.F s-c.Δ)+(w.w_star-gap2Q w.w_star w.b_star v) ≤ _ at raw
  have sr : layerW c.F s+L ≤ c.Δ+tauAB c.H (u-1) (v-1) := by
    dsimp only [L]
    rcases raw with h|h <;> omega
  have suv : (u-1)+(v-1)=s-1 := by omega
  by_cases paid : layerW c.F m ≤ c.Δ+L+c.Bonus
  · refine trig_close_skip_M1_surp c (M:=m-1) (by omega) (by omega) low
      (fun h => if h=s then L else 0) ?_ ?_
    · intro h hh
      by_cases heq : h=s
      · subst h; exact ⟨u-1,v-1,suv,by simpa only [ite_true] using sr⟩
      obtain ⟨a,b,sum,le⟩ := allTau h (mem_Icc.mpr ⟨by have := (mem_Icc.mp hh).1; omega,(mem_Icc.mp hh).2⟩)
      exact ⟨a,b,sum,by simpa only [if_neg heq,add_zero] using le⟩
    · simpa only [sum_ite_eq',if_pos (show s∈Icc (m-1+2) c.D by simp only [mem_Icc]; omega),
        Nat.sub_add_cancel (by omega : 1≤m)] using paid
  obtain ⟨mr,mt⟩ := noTrig_mixed_trapped_credits top w hu hv (Nat.lt_of_not_ge paid)
  change layerW c.F m+L ≤ c.Δ+layerW (c.F_mixed w.K_star p) m at mr
  change layerW c.F m+L ≤ c.Δ+tauAB c.H (w.u-1) (w.v-1) at mt
  have muv : w.u-1+(w.v-1)=m-1 := by have := w.huv; omega
  by_cases cash : layerW c.F 1 ≤ c.Δ+matchingNum c.H+c.Bonus+2*L
  · apply caseII_close_matching_surplus (fun h => (if h=m then L else 0)+(if h=s then L else 0))
    · intro h hh
      by_cases same : h=m
      · subst h
        exact ⟨_,_,muv,by simpa only [ite_true,if_neg (Nat.ne_of_lt ms),add_zero] using mt⟩
      by_cases other : h=s
      · subst h
        exact ⟨_,_,suv,by simpa only [if_neg same,ite_true,zero_add] using sr⟩
      simpa only [HasTauBound,if_neg same,if_neg other,add_zero] using allTau h hh
    · simpa only [sum_add_distrib,sum_ite_eq',if_pos sm,if_pos ss,two_mul] using cash
  have lost := Nat.lt_of_not_ge cash
  have long : ∀ z∈c.S', z<c.n.length → c.d+c.Δ-z<c.m.length →
      L<c.n.length-z ∧ L<c.m.length-(c.d+c.Δ-z) := by
    intro z hz nz mz
    have length := first_width_matching top hz nz mz
    omega
  have peq : p=(2*w.w_star+1+w.b_star)/3 := rfl
  have W3 : 3≤w.w_star := (c.hK_bounds w.hK).2.2.1
  have deflt : 3*w.b_star<2*w.w_star := by
    have geo := c.hK_bounds w.hK
    change 3*bdryDef c.G c.D w.K_star < 2*(w.K_star.card/2)
    omega
  have hp : 1≤p := by omega
  have pW : p≤w.w_star := by
    have := gap2Q_lt_w W3 deflt (by decide : 2≤2)
    change gap2Q w.w_star w.b_star 2≤w.w_star
    omega
  have source {h} (range : h∈Icc 2 c.D) (nt : h∉c.T) : layerW c.F h ≤ c.Δ+layerW c.F' h := by
    by_contra! short
    exact nt (mem_trappedLayers_iff.mpr ⟨range,short⟩)
  have rows {h} (hh : 1≤h) (low : layerW c.F h ≤ c.Δ+layerW c.F' h) :
      layerW c.F h + (if ¬IsZOCovered c h ∧ 2≤h then L else 0) ≤
        c.Δ+layerW (c.F_mixed w.K_star p) h+(if h=1 then L else 0) :=
    noTrig_mixed_untrapped top w.hK peq hp pW long hh low
  have valid : IsValidFam (c.F_mixed w.K_star p) := isValidFam_shiftFam
    (cappedRemQ_spec c.hn _ _ _ hp).1 (cappedRemQ_spec c.hm _ _ _ hp).1 _ _ _
  apply noTrig_mixed_accounting (L:=L) valid (mixed_residual_bound c top.hk0 w.hK hp) hm ms sd
  · simpa only [show ¬(¬IsZOCovered c 1 ∧ 2≤1) by omega,if_false,if_pos rfl,ite_true,add_zero] using
      rows le_rfl c.h1_untrapped
  · exact mr
  · simpa only [if_pos (And.intro bad ((mem_Icc.mp ss).1)),if_neg (show s≠1 by omega),add_zero] using
      rows (by omega) (source ss out)
  · exact mt.trans (Nat.add_le_add_left (noTrig_tau_le_layerT muv) _)
  · exact sr.trans (Nat.add_le_add_left (noTrig_tau_le_layerT suv) _)
  · intro h hh
    obtain ⟨a,b,eq,le⟩ := allTau h hh
    exact le.trans (Nat.add_le_add_left (noTrig_tau_le_layerT eq) _)
  · intro h hh missed
    by_cases tr : h∈c.T
    · let orig := c.witness_of_mem_T tr
      obtain ⟨z,ks,_,_,_,_,_⟩ := trappedWitness_transfer_to_larger_K orig w.hK (maximal _ orig.hK)
      have eqW : z.w_star=w.w_star := congrArg (fun K : Finset (Fin c.N) => K.card/2) ks
      have eqB : z.b_star=w.b_star := congrArg (bdryDef c.G c.D) ks
      have pay := noTrig_mixed_trapped_pay top z
      dsimp only at pay
      rw [eqW,eqB,ks] at pay
      exact pay lost missed
    · have h2 := (mem_Icc.mp hh).1
      have bound := rows (by omega : 1≤h) (source hh tr)
      rw [if_neg (show h≠1 by omega),add_zero] at bound
      omega
end Erdos561
end Mod259
section Mod260
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
noncomputable section
private lemma w4_23_t0_arith {w w2 b2 bR bB x y : ℕ}
    (hw2_3 : 3 ≤ w2) (hw2_le : w2 ≤ w) (h3b2 : 3 * b2 + 2 ≤ 2 * w2) (hbRB : bR + bB ≤ b2)
    (hx_le : x ≤ w2) (_hy_le : y ≤ w2) (hE4 : (7 * w + 3) / 12 ≤ x + y - 1 - w2) :
    ((2 * w2 + 1 + bB) / 4 < y ∧ (2 * w2 + 1 + bB) / 4 ≤ (2 * w2 + 1 + b2 / 2) / 3) ∨
    ((2 * w2 + 1 + bR) / 3 < x ∧ (2 * w2 + 1 + bR) / 3 ≤ (2 * w2 + 1 + b2 / 2) / 3) := by
  have hq4B : 4 * ((2 * w2 + 1 + bB) / 4) ≤ 2 * w2 + 1 + bB := Nat.mul_div_le _ 4
  have hq3h : 3 * ((2 * w2 + 1 + b2 / 2) / 3) + 2 ≥ 2 * w2 + 1 + b2 / 2 := by omega
  by_cases hy : (2 * w2 + 1 + bB) / 4 < y
  · exact Or.inl ⟨hy, by omega⟩
  · right
    have hbR_le : bR ≤ b2 / 2 := by omega
    have hq3R : 3 * ((2 * w2 + 1 + bR) / 3) ≤ 2 * w2 + 1 + bR := Nat.mul_div_le _ 3
    exact ⟨by omega, Nat.div_le_div_right (by omega)⟩
private lemma stage1_close_mid_h4_interior (c : CaseIICtx) (htop : CaseIITopData c) (hnoFB : ¬ HasFitBdry c)
    {K_max : Finset (Fin c.N)} (hK_max : K_max ∈ c.Ks) (hK_max_ge : ∀ K ∈ c.Ks, K.card ≤ K_max.card)
    (hnt : 1 ≤ exactRemQKCount c.n (K_max.card / 2) (bdryDef c.G c.D K_max) c.k 1)
    (hrem_surp : layerW c.F 3 + (K_max.card / 2 - (2 * (K_max.card / 2) + 1 + bdryDef c.G c.D K_max) / 3) ≤
      c.Δ + layerW (c.F_red K_max) 3)
    {h_rem s₀ Gt : ℕ} (hhrem4 : 4 ≤ h_rem)
    (hlow_rem : ∀ h ∈ Finset.Icc 1 (h_rem - 1), layerW c.F h ≤ c.Δ + layerW (c.F_red K_max) h)
    (hs₀5 : 5 ≤ s₀) (hs₀D : s₀ ≤ c.D)
    (hzo_mid : ∀ h ∈ Finset.Icc 4 (s₀ - 1), IsZOCovered c h)
    (hbGt : bdryDef c.G c.D K_max = 0 ∨ bdryDef c.G c.D K_max ≤ 6 * Gt + 1)
    (hS3 : layerW c.F 3 + (K_max.card / 2 + Gt - (2 * (K_max.card / 2) + 1 + bdryDef c.G c.D K_max) / 3) ≤
      c.Δ + tauAB c.H 1 1)
    (w₀ : TrappedWitness c s₀) (hK₀ : w₀.K_star = K_max) (hNT₀ : IsNoTrigBounded w₀) (hnotZO₀ : ¬ IsZOCovered c s₀)
    (hE₀_gt : c.Δ + (K_max.card / 2 + Gt - (2 * (K_max.card / 2) + 1 + bdryDef c.G c.D K_max) / 3) + c.Bonus <
      layerW c.F s₀ + 1)
    (w' : TrappedWitness c 4) (hu'2 : 2 ≤ w'.u) (hv'2 : 2 ≤ w'.v) : c.Goal := by
  have hk0 := htop.hk0
  set w := K_max.card / 2
  set b := bdryDef c.G c.D K_max
  have hKb := c.hK_bounds hK_max
  have h3b2 : 3 * b + 2 ≤ 2 * w := (hK_bounds_3b_add2_le c hK_max).1
  have hbon1 := c.hBonus_pos
  have hbon2 : 1 ≤ b → 2 ≤ c.Bonus := fun hb => bonus_ge2_of_bdry_pos c htop hK_max hb
  by_cases hE4_sm : layerW c.F 4 - c.Δ + 1 ≤ (7 * w + 3) / 12
  · exact stage1_close_skip_small_h' c htop hnoFB hK_max le_rfl (by omega) hs₀D hzo_mid hbGt hS3 w₀ hK₀ hNT₀ hnotZO₀ hE₀_gt
      (Or.inl ⟨rfl, hE4_sm⟩)
  · have hKb2 := c.hK_bounds w'.hK
    have hw2_3 : 3 ≤ w'.w_star := hKb2.2.2.1
    have h3b2' : 3 * w'.b_star + 2 ≤ 2 * w'.w_star := (hK_bounds_3b_add2_le c w'.hK).1
    have hw2_le : w'.w_star ≤ w := Nat.div_le_div_right (hK_max_ge w'.K_star w'.hK)
    have hw2_lo : 3 * b < 2 * w'.w_star := by
      change 3 * bdryDef c.G c.D K_max < 2 * (w'.K_star.card / 2); omega
    have ⟨hW'_sub, _⟩ := w'.hWh_sub_Δ
    have ⟨hx'_w2, hy'_w2⟩ := trappedWitness_xy_le_wstar hk0 w'
    have hx'_lo : 2 ≤ w'.x_u := by have := w'.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁]; omega
    obtain ⟨G4R, G4B, b4R, b4B, hb4RB, _, hK2gap, h4Red, h4Blue⟩ := witness_multi_smart_bRB_full htop w' hu'2 hv'2
    have hG4_b := stage1_gap_Kmax_of_witness htop hK_max w' hK2gap
    have huv' : w'.u + w'.v = 5 := by have := w'.huv; omega
    have hE4_ge : (7 * w + 3) / 12 ≤ w'.x_u + w'.y_v - 1 - w'.w_star := by omega
    have hS4 : layerW c.F 4 + (w'.w_star + (G4R + G4B) - (2 * w'.w_star + 1 + w'.b_star / 2) / 3) ≤
        c.Δ + tauAB c.H (w'.u - 1) (w'.v - 1) := by
      rcases (show (w'.u = 2 ∧ w'.v = 3) ∨ (w'.u = 3 ∧ w'.v = 2) by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases w4_23_t0_arith hw2_3 hw2_le h3b2' hb4RB hx'_w2 hy'_w2 hE4_ge with ⟨hy, hle⟩ | ⟨hx, hle⟩
        · have hB := h4Blue 0 (by omega) (by omega) (by rw [h2]; simp only [Nat.sub_zero]; norm_num; omega)
          rw [h2] at hB ⊢; simp only [Nat.sub_zero] at hB; norm_num at hB ⊢; omega
        · have hR := h4Red 0 (by omega) (by have := w'.hyv_lo; omega) (by rw [h1]; simp only [Nat.sub_zero]; norm_num; omega)
          rw [h1] at hR ⊢; simp only [Nat.sub_zero] at hR; norm_num at hR ⊢; omega
      · rcases w4_23_t0_arith hw2_3 hw2_le h3b2' (bR := b4B) (bB := b4R) (by omega) hy'_w2 hx'_w2 (by omega) with ⟨hx, hle⟩ | ⟨hy, hle⟩
        · have hR := h4Red 0 (by omega) (by have := w'.hyv_lo; omega) (by rw [h1]; simp only [Nat.sub_zero]; norm_num; omega)
          rw [h1] at hR ⊢; simp only [Nat.sub_zero] at hR; norm_num at hR ⊢; omega
        · have hB := h4Blue 0 (by omega) (by omega) (by rw [h2]; simp only [Nat.sub_zero]; norm_num; omega)
          rw [h2] at hB ⊢; simp only [Nat.sub_zero] at hB; norm_num at hB ⊢; omega
    have hw₀_eq : w₀.w_star = w := by simp [TrappedWitness.w_star, hK₀, w]
    have hb₀_eq : w₀.b_star = b := by simp [TrappedWitness.b_star, hK₀, b]
    have hu₀ := hNT₀.1; have hv₀ := hNT₀.2.1; have huv₀ := w₀.huv
    have ⟨hW0_sub, _⟩ := w₀.hWh_sub_Δ
    have hx₀_hi : w₀.x_u ≤ (2 * w + 1 + b) / (w₀.u + 1) := by simpa only [hw₀_eq, hb₀_eq] using hNT₀.2.2.1
    have hy₀_hi : w₀.y_v ≤ (2 * w + 1 + b) / (w₀.v + 1) := by simpa only [hw₀_eq, hb₀_eq] using hNT₀.2.2.2
    have hnotEE₀ : ¬ (Even (w₀.u - 1) ∧ Even (w₀.v - 1)) := fun hEE =>
      hnotZO₀ ⟨w₀.u - 1, w₀.v - 1, by omega, Or.inr (Or.inr hEE), noTrig_layerW_le_add_tauAB c w₀.hhT w₀ hu₀ hv₀⟩
    have hw3 : 3 ≤ w := hKb.2.2.1
    have har := trig_s1_w4_trig_M3_arith hw3 h3b2 hw2_lo h3b2' hG4_b hu₀ hv₀ (by omega) hnotEE₀ hbon1 hbon2
    have htau_hi : ∀ h ∈ Finset.Icc (s₀ + 1) c.D, HasTauBound c h := fun h hh =>
      trig_all_hasTauBound c hnoFB (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
    refine remRed_close_topTau_skip_alpha1 c hK_max hnt (M := 3) (s := s₀) (α₀ := w'.u - 1) (β₀ := w'.v - 1)
      (h_t := 3) (S_rem := w - (2 * w + 1 + b) / 3) le_rfl (by omega) hs₀D (by omega) (by omega) (by omega) le_rfl
      (fun h hh => hlow_rem h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
      hrem_surp
      (fun h hh => hzo_mid h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩))
      (fun _ => 0) (fun h hh => by simp only [add_zero]; exact htau_hi h hh) ?_
    simp only [Finset.sum_const_zero, add_zero, ↓reduceIte]
    change layerW c.F 4 + layerW c.F s₀ + 1 ≤ _
    have hE₀_ub : layerW c.F s₀ - c.Δ ≤ (2 * w + 1 + b) / (w₀.u + 1) + (2 * w + 1 + b) / (w₀.v + 1) - 1 - w := by omega
    have hS4' := hS4
    clear hrem_surp hS3 hE₀_gt h4Red h4Blue hK2gap htau_hi hzo_mid hlow_rem hKb hKb2 hNT₀ hnotZO₀ hnotEE₀ hbon1 hbon2 hbGt hG4_b hS4
    linarith only [hS4', hE₀_ub, har, (le_tsub_add (a := c.Δ) (b := layerW c.F s₀)).trans_eq (add_comm _ _)]
private lemma mid_hrem_bRB_arith {w b w2 b2 bRt bBt Gt G' : ℕ}
    (_hw3 : 3 ≤ w) (hw2_3 : 3 ≤ w2) (h3b2 : 3 * b + 2 ≤ 2 * w)
    (hw2_lo : 3 * b < 2 * w2) (h3b2' : 3 * b2 + 2 ≤ 2 * w2)
    (_hb1 : 1 ≤ b) (hbRtBt : bRt + bBt ≤ b) (hGt : b ≤ 6 * Gt + 1) (_hG' : b ≤ 6 * G' + 1) :
    (2 * w + 1 + bBt) / 3 ≤
      (w + Gt - (2 * w + 1 + bRt) / 3) + (w2 + G' - (2 * w2 + 1 + b2 / 2) / 4) +
        (w + (b + 4) / 6 - (2 * w + 1 + b) / 3) + 2 := by
  have h3q := Nat.mul_div_le (2 * w + 1 + b) 3
  have h3qR := Nat.mul_div_le (2 * w + 1 + bRt) 3
  have h3qB := Nat.mul_div_le (2 * w + 1 + bBt) 3
  have h4q2 := Nat.mul_div_le (2 * w2 + 1 + b2 / 2) 4
  have h6b : b + 4 ≤ 6 * ((b + 4) / 6) + 5 := by omega
  have h2b2 : 2 * (b2 / 2) ≤ b2 := Nat.mul_div_le b2 2
  have hq3_le : (2 * w + 1 + b) / 3 ≤ w + (b + 4) / 6 := by omega
  have hq3R_le : (2 * w + 1 + bRt) / 3 ≤ w + Gt := by omega
  have hq4_le : (2 * w2 + 1 + b2 / 2) / 4 ≤ w2 + G' := by omega
  zify [hq3_le, hq3R_le, hq4_le]
  linarith
private lemma stage1_close_mid_hrem_lt_h' (c : CaseIICtx) (htop : CaseIITopData c) (hnoFB : ¬ HasFitBdry c)
    {K_max : Finset (Fin c.N)} (hK_max : K_max ∈ c.Ks)
    (w_trig : TrappedWitness c 3) (hK_eq : w_trig.K_star = K_max) (hu_t : w_trig.u = 2) (hv_t : w_trig.v = 2)
    (hq3_lt_xt : (2 * (K_max.card / 2) + 1 + bdryDef c.G c.D K_max) / 3 < w_trig.x_u)
    {h_rem s₀ h' Gt G'R G'B : ℕ} (hhrem4 : 4 ≤ h_rem) (hhrem_lt_h' : h_rem < h') (hh'lt : h' < s₀) (hs₀D : s₀ ≤ c.D)
    (hhrem_notT : h_rem ∉ c.T) (hhrem_lt : c.Δ + layerW (c.F_red K_max) h_rem < layerW c.F h_rem)
    (hzo_mid : ∀ h ∈ Finset.Icc 4 (s₀ - 1), IsZOCovered c h)
    (hbGt : bdryDef c.G c.D K_max = 0 ∨ bdryDef c.G c.D K_max ≤ 6 * Gt + 1)
    (hS3 : layerW c.F 3 + (K_max.card / 2 + Gt - (2 * (K_max.card / 2) + 1 + bdryDef c.G c.D K_max) / 3) ≤
      c.Δ + tauAB c.H 1 1)
    (w' : TrappedWitness c h') (hG'_b : bdryDef c.G c.D K_max = 0 ∨ bdryDef c.G c.D K_max ≤ 6 * (G'R + G'B) + 1)
    (hSh' : layerW c.F h' + (w'.w_star + (G'R + G'B) - (2 * w'.w_star + 1 + w'.b_star / 2) / 4) ≤
      c.Δ + tauAB c.H (w'.u - 1) (w'.v - 1))
    (w₀ : TrappedWitness c s₀) (hK₀ : w₀.K_star = K_max) (hNT₀ : IsNoTrigBounded w₀) (hnotZO₀ : ¬ IsZOCovered c s₀)
    (hE₀_gt : c.Δ + (K_max.card / 2 + Gt - (2 * (K_max.card / 2) + 1 + bdryDef c.G c.D K_max) / 3) + c.Bonus <
      layerW c.F s₀ + 1) : c.Goal := by
  have hk0 := htop.hk0
  set w := K_max.card / 2
  set b := bdryDef c.G c.D K_max
  have hKb := c.hK_bounds hK_max
  have hw3 : 3 ≤ w := hKb.2.2.1
  have h3b2 : 3 * b + 2 ≤ 2 * w := (hK_bounds_3b_add2_le c hK_max).1
  have hbGt' : b = 0 ∨ b ≤ 6 * Gt + 1 := hbGt
  have h3b2' : 3 * w'.b_star + 2 ≤ 2 * w'.w_star := (hK_bounds_3b_add2_le c w'.hK).1
  have hKb2 := c.hK_bounds w'.hK
  have hw2_lo : 3 * b < 2 * w'.w_star := by
    change 3 * bdryDef c.G c.D K_max < 2 * (w'.K_star.card / 2); omega
  have hbon1 := c.hBonus_pos
  have hbon2 : 1 ≤ b → 2 ≤ c.Bonus := fun hb => bonus_ge2_of_bdry_pos c htop hK_max hb
  have hw₀_eq : w₀.w_star = w := by simp [TrappedWitness.w_star, hK₀, w]
  have hb₀_eq : w₀.b_star = b := by simp [TrappedWitness.b_star, hK₀, b]
  have hu₀ := hNT₀.1; have hv₀ := hNT₀.2.1; have huv₀ := w₀.huv
  have ⟨hW0_sub, _⟩ := w₀.hWh_sub_Δ
  have hx₀_hi : w₀.x_u ≤ (2 * w + 1 + b) / (w₀.u + 1) := by simpa only [hw₀_eq, hb₀_eq] using hNT₀.2.2.1
  have hy₀_hi : w₀.y_v ≤ (2 * w + 1 + b) / (w₀.v + 1) := by simpa only [hw₀_eq, hb₀_eq] using hNT₀.2.2.2
  have hE₀_ub : layerW c.F s₀ - c.Δ ≤ (2 * w + 1 + b) / (w₀.u + 1) + (2 * w + 1 + b) / (w₀.v + 1) - 1 - w := by omega
  obtain ⟨z₀, U, V, hz0, hU1, hV1, hUV, hAn, hBm, hWh_le, _, _, _⟩ :=
    fred_trapped_notT_blue_dom c hk0 hK_max (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hhrem_notT hhrem_lt
  have hz0_S' := s_rest_mem_S' hz0
  by_cases hUeq1 : U = 1
  · have hVeq : V = h_rem := by omega
    rw [hUeq1] at hAn hWh_le; rw [hVeq] at hBm hWh_le
    have hShr : layerW c.F h_rem + (w - (2 * w + 1 + b) / (h_rem + 1)) ≤ c.Δ + tauAB c.H 0 (h_rem - 1) :=
      fred_notT_U1_zo_surp hk0 hK_max hhrem4 hz0 hAn hBm hWh_le
    have hdiv : (2 * w + 1 + b) / (h_rem + 1) ≤ (2 * w + 1 + b) / 4 := Nat.div_le_div_left (by omega) (by omega)
    have hShr4 : layerW c.F h_rem + (w - (2 * w + 1 + b) / 4) ≤ c.Δ + tauAB c.H 0 (h_rem - 1) :=
      le_trans (Nat.add_le_add_left (Nat.sub_le_sub_left hdiv w) _) hShr
    have har := trig_s1_K2_bdry5_arith hw3 h3b2 (by omega) h3b2 hbGt' hu₀ hv₀ (by omega) hbon1 hbon2
    have hS3' : layerW c.F 3 + (w + Gt - (2 * w + 1 + b) / 3) ≤ c.Δ + tauAB c.H 1 1 := hS3
    exact stage1_close_skip_s0_with_mid c hnoFB (by omega) hs₀D hhrem4 (by omega) hzo_mid hS3'
      ⟨0, h_rem - 1, by omega, Or.inl rfl, hShr4⟩
      (by linarith only [hE₀_ub, har, (le_tsub_add (a := c.Δ) (b := layerW c.F s₀)).trans_eq (add_comm _ _)])
  · have hVeq1 : V = 1 := by
      by_contra hV2; push Not at hV2
      exact not_both_ge_of_trapped hk0 w_trig hz0_S'
        (by rw [hu_t]; exact lt_of_lt_of_le hAn (countGe_antitone_val c.n (by omega)))
        (by rw [hv_t]; exact lt_of_lt_of_le hBm (countGe_antitone_val c.m (by omega)))
    have hUeq : U = h_rem := by omega
    rw [hUeq] at hAn hWh_le; rw [hVeq1] at hBm hWh_le
    have hge3 := layerW_shiftFam_ge_of_UV (k := c.k) c.hn c.hm c.hS' hz0_S' (h := 3) (by omega) (U := 3) (V := 1)
      (by omega) le_rfl (by omega) (lt_of_lt_of_le hAn (countGe_antitone_val c.n (by omega))) hBm
    change _ ≤ layerW c.F' 3 at hge3
    have hlt3 := (mem_trappedLayers_iff.mp w_trig.hhT).2
    have ⟨hx_t, hy_t⟩ := trappedWitness_xy_le_wstar hk0 w_trig
    have ⟨hW3_sub, _⟩ := w_trig.hWh_sub_Δ
    have hwt_eq : w_trig.w_star = w := by simp [TrappedWitness.w_star, hK_eq, w]
    have hbt_eq : w_trig.b_star = b := by simp [TrappedWitness.b_star, hK_eq, b]
    have hEhr_lt_E3 : layerW c.F h_rem - c.Δ < layerW c.F 3 - c.Δ := by
      have : countGe c.n h_rem ≤ countGe c.n 3 := countGe_antitone_val c.n (by omega)
      omega
    have ⟨hEs₀_le, hEs₀_b0⟩ := stage1_noTrig_ge6_E_le_halfb (by omega : 6 ≤ s₀) w₀ hK₀ hNT₀
    have hb1 : 1 ≤ b := by
      by_contra h0; push Not at h0; have := hEs₀_b0 (by omega); omega
    have hbon := hbon2 hb1
    obtain ⟨GtR, GtB, bRt, bBt, hbRtBt, hbGt2, _, htRed, htBlue⟩ :=
      witness_multi_smart_bRB_full htop w_trig (by omega) (by omega)
    rw [hbt_eq] at hbRtBt hbGt2
    have hGt2 : b ≤ 6 * (GtR + GtB) + 1 := hbGt2.resolve_left (by omega)
    have hS3_bRt : layerW c.F 3 + (w + (GtR + GtB) - (2 * w + 1 + bRt) / 3) ≤ c.Δ + tauAB c.H 1 1 := by
      have hdiv := Nat.div_le_div_right (c := 3) (by omega : 2 * w + 1 + bRt ≤ 2 * w + 1 + b)
      have h1 := htRed 0 (by omega) (by have := w_trig.hyv_lo; omega)
        (by rw [hwt_eq, hu_t]; simp only [Nat.sub_zero]; norm_num; linarith only [hdiv, hq3_lt_xt])
      rw [hwt_eq, hu_t, hv_t, add_assoc] at h1; simp only [Nat.sub_zero] at h1; norm_num at h1; exact h1
    by_cases hhalf : bRt ≤ b / 2 ∨ (2 * w + 1 + bBt) / 3 < w_trig.y_v
    · have hS3_half : layerW c.F 3 + (w + (GtR + GtB) - (2 * w + 1 + b / 2) / 3) ≤ c.Δ + tauAB c.H 1 1 := by
        rcases hhalf with hbR_le | hy_gt
        · have hdiv := Nat.div_le_div_right (c := 3) (by omega : 2 * w + 1 + bRt ≤ 2 * w + 1 + b / 2)
          exact le_trans (Nat.add_le_add_left (Nat.sub_le_sub_left hdiv _) _) hS3_bRt
        · by_cases hbR_le : bRt ≤ b / 2
          · have hdiv := Nat.div_le_div_right (c := 3) (by omega : 2 * w + 1 + bRt ≤ 2 * w + 1 + b / 2)
            exact le_trans (Nat.add_le_add_left (Nat.sub_le_sub_left hdiv _) _) hS3_bRt
          · have h1 := htBlue 0 (by omega)
              (by have := w_trig.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁]; omega)
              (by rw [hwt_eq, hv_t]; simp only [Nat.sub_zero]; norm_num; linarith only [hy_gt])
            rw [hwt_eq, hu_t, hv_t, add_assoc] at h1; simp only [Nat.sub_zero] at h1; norm_num at h1
            have hdiv := Nat.div_le_div_right (c := 3) (by omega : 2 * w + 1 + bBt ≤ 2 * w + 1 + b / 2)
            exact le_trans (Nat.add_le_add_left (Nat.sub_le_sub_left hdiv _) _) h1
      refine trig_close_M1_tau11_skip c (s := s₀) (by omega) hs₀D (isZOCovered_two_of_noFB c hnoFB) hzo_mid
        (fun _ => 0) (fun h hh => by
          simp only [add_zero]
          exact trig_all_hasTauBound c hnoFB (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)) ?_
      simp only [Finset.sum_const_zero, add_zero]
      have h3qh : 3 * ((2 * w + 1 + b / 2) / 3) ≤ 2 * w + 1 + b / 2 := Nat.mul_div_le _ 3
      have h2b : 2 * ((b - 1) / 2) ≤ b - 1 := Nat.mul_div_le _ 2
      have h2b' : 2 * (b / 2) ≤ b := Nat.mul_div_le b 2
      have hq_le : (2 * w + 1 + b / 2) / 3 ≤ w + (GtR + GtB) := by linarith only [h3qh, h2b', h3b2, hw3]
      have hEs₀_le' : layerW c.F s₀ - c.Δ ≤ (b - 1) / 2 := hEs₀_le
      have hkey : (b - 1) / 2 + 1 ≤ (w + (GtR + GtB) - (2 * w + 1 + b / 2) / 3) + 2 := by
        zify [hq_le, hb1] at h2b ⊢; linarith only [h3qh, h2b, h2b', h3b2, hGt2, hb1, hw3]
      linarith only [hkey, hS3_half, hEs₀_le', hbon, (le_tsub_add (a := c.Δ) (b := layerW c.F s₀)).trans_eq (add_comm _ _)]
    push Not at hhalf
    have hE3_ub : layerW c.F 3 - c.Δ ≤ (2 * w + 1 + bBt) / 3 - 1 := by omega
    have hS₀_ge6 := stage1_s1_ge6_surp htop hK_max hb1 (by omega : 6 ≤ s₀) hs₀D w₀ hK₀ hNT₀ hnotZO₀
    have htau_hi : ∀ h ∈ Finset.Icc (h_rem + 1) c.D, HasTauBound c h := fun h hh =>
      trig_all_hasTauBound c hnoFB (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
    set Sh'v := w'.w_star + (G'R + G'B) - (2 * w'.w_star + 1 + w'.b_star / 2) / 4
    set S0v := w + (b + 4) / 6 - (2 * w + 1 + b) / 3
    refine trig_close_M1_tau11_skip c (s := h_rem) hhrem4 (by omega) (isZOCovered_two_of_noFB c hnoFB)
      (fun h hh => hzo_mid h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
      (fun h => if h = h' then Sh'v else if h = s₀ then S0v else 0)
      (fun h hh => by
        by_cases h1 : h = h'
        · subst h1; simp only [↓reduceIte]; exact ⟨w'.u - 1, w'.v - 1, by have := w'.hu1; have := w'.hv1; have := w'.huv; omega, hSh'⟩
        · by_cases h2 : h = s₀
          · subst h2; simp only [h1, ↓reduceIte]; exact ⟨w₀.u - 1, w₀.v - 1, by omega, hS₀_ge6⟩
          · simp only [h1, h2, ↓reduceIte, add_zero]; exact htau_hi h hh) ?_
    have hh'_m : h' ∈ Finset.Icc (h_rem + 1) c.D := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hs₀_m : s₀ ∈ (Finset.Icc (h_rem + 1) c.D).erase h' :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, hs₀D⟩⟩
    have hsum_ge : Sh'v + S0v ≤
        ∑ h ∈ Finset.Icc (h_rem + 1) c.D, (if h = h' then Sh'v else if h = s₀ then S0v else 0) := by
      rw [← Finset.add_sum_erase _ _ hh'_m, if_pos rfl]
      rw [← Finset.add_sum_erase _ _ hs₀_m, if_neg (by omega), if_pos rfl]; omega
    have hG' : b ≤ 6 * (G'R + G'B) + 1 := hG'_b.resolve_left (by omega)
    have hw2_3 : 3 ≤ w'.w_star := hKb2.2.2.1
    have hw3 : 3 ≤ w := hKb.2.2.1
    have har := mid_hrem_bRB_arith hw3 hw2_3 h3b2 hw2_lo h3b2' hb1 hbRtBt hGt2 hG'
    dsimp only [Sh'v, S0v] at hsum_ge
    have hEhr_ub : (layerW c.F h_rem - c.Δ) + 1 ≤ (2 * w + 1 + bBt) / 3 :=
      le_trans hEhr_lt_E3 (le_trans hE3_ub (Nat.sub_le _ 1))
    linarith only [hS3_bRt, hEhr_ub, hsum_ge, har, hbon,
      (le_tsub_add (a := c.Δ) (b := layerW c.F h_rem)).trans_eq (add_comm _ _)]
private lemma stage1_mid_ge5_surp {c : CaseIICtx} (htop : CaseIITopData c)
    {w h' G'R G'B b'R b'B : ℕ} (hh'5 : 5 ≤ h')
    (w' : TrappedWitness c h') (hu'2 : 2 ≤ w'.u) (hv'2 : 2 ≤ w'.v)
    (hw2_le : w'.w_star ≤ w) (h3b2' : 3 * w'.b_star + 2 ≤ 2 * w'.w_star)
    (hb'RB : b'R + b'B ≤ w'.b_star)
    (hEh'_gt : (8 * w + 3) / 12 < layerW c.F h' - c.Δ + 1)
    (h'Red : ∀ t, t ≤ 2 * w'.w_star + 1 → t < w'.y_v + G'B →
      (2 * w'.w_star + 1 - t + (b'R - t)) / (w'.u + 1) < w'.x_u + G'R →
      layerW c.F h' + (w'.w_star + G'R + G'B - (2 * w'.w_star + 1 - t + (b'R - t)) / (w'.u + 1) - t) ≤
        c.Δ + tauAB c.H (w'.u - 1) (w'.v - 1))
    (h'Blue : ∀ t, t ≤ 2 * w'.w_star + 1 → t < w'.x_u + G'R →
      (2 * w'.w_star + 1 - t + (b'B - t)) / (w'.v + 1) < w'.y_v + G'B →
      layerW c.F h' + (w'.w_star + G'R + G'B - (2 * w'.w_star + 1 - t + (b'B - t)) / (w'.v + 1) - t) ≤
        c.Δ + tauAB c.H (w'.u - 1) (w'.v - 1)) :
    layerW c.F h' + (w'.w_star + (G'R + G'B) - (2 * w'.w_star + 1 + w'.b_star / 2) / 4) ≤
      c.Δ + tauAB c.H (w'.u - 1) (w'.v - 1) := by
  have ⟨hW'_sub, _⟩ := w'.hWh_sub_Δ
  have ⟨hx'_w2, hy'_w2⟩ := trappedWitness_xy_le_wstar htop.hk0 w'
  have hx'_lo : 2 ≤ w'.x_u := by have := w'.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁]; omega
  have hy'_lo : 2 ≤ w'.y_v := w'.hyv_lo
  have huv' : w'.u + w'.v = h' + 1 := w'.huv
  have h12 : 8 * w + 3 ≤ 12 * ((8 * w + 3) / 12) + 11 := by omega
  have h4q2 : 4 * ((2 * w'.w_star + 1 + w'.b_star) / 4) ≤ 2 * w'.w_star + 1 + w'.b_star := Nat.mul_div_le _ 4
  have h5q2 : 5 * ((2 * w'.w_star + 1 + w'.b_star) / 5) ≤ 2 * w'.w_star + 1 + w'.b_star := Nat.mul_div_le _ 5
  have h4h : 2 * w'.w_star + 1 + w'.b_star / 2 ≤ 4 * ((2 * w'.w_star + 1 + w'.b_star / 2) / 4) + 3 := by omega
  have hx'_gt : (2 * w'.w_star + 1 + w'.b_star) / 4 < w'.x_u := by omega
  have hy'_gt : (2 * w'.w_star + 1 + w'.b_star) / 4 < w'.y_v := by omega
  have hq5_le : (2 * w'.w_star + 1 + w'.b_star) / 5 ≤ (2 * w'.w_star + 1 + w'.b_star / 2) / 4 := by omega
  have hq_mon : (2 * w'.w_star + 1 + w'.b_star / 2) / 4 ≤ (2 * w'.w_star + 1 + w'.b_star) / 4 :=
    Nat.div_le_div_right (by omega)
  by_cases hu'3 : 3 ≤ w'.u
  · by_cases hv'3 : 3 ≤ w'.v
    · by_cases hbR : b'R ≤ w'.b_star / 2
      · have hdiv : (2 * w'.w_star + 1 - 0 + (b'R - 0)) / (w'.u + 1) ≤ (2 * w'.w_star + 1 + w'.b_star / 2) / 4 :=
          le_trans (Nat.div_le_div_left (by omega : 4 ≤ w'.u + 1) (by omega)) (Nat.div_le_div_right (by omega))
        have h1 := h'Red 0 (by omega) (by omega) (by omega)
        simp only [Nat.sub_zero] at h1 hdiv; omega
      · have hbB : b'B ≤ w'.b_star / 2 := by omega
        have hdiv : (2 * w'.w_star + 1 - 0 + (b'B - 0)) / (w'.v + 1) ≤ (2 * w'.w_star + 1 + w'.b_star / 2) / 4 :=
          le_trans (Nat.div_le_div_left (by omega : 4 ≤ w'.v + 1) (by omega)) (Nat.div_le_div_right (by omega))
        have h1 := h'Blue 0 (by omega) (by omega) (by omega)
        simp only [Nat.sub_zero] at h1 hdiv; omega
    · have hdiv : (2 * w'.w_star + 1 - 0 + (b'R - 0)) / (w'.u + 1) ≤ (2 * w'.w_star + 1 + w'.b_star) / 5 :=
        le_trans (Nat.div_le_div_left (by omega : 5 ≤ w'.u + 1) (by omega)) (Nat.div_le_div_right (by omega))
      have h1 := h'Red 0 (by omega) (by omega) (by omega)
      simp only [Nat.sub_zero] at h1 hdiv; omega
  · have hdiv : (2 * w'.w_star + 1 - 0 + (b'B - 0)) / (w'.v + 1) ≤ (2 * w'.w_star + 1 + w'.b_star) / 5 :=
      le_trans (Nat.div_le_div_left (by omega : 5 ≤ w'.v + 1) (by omega)) (Nat.div_le_div_right (by omega))
    have h1 := h'Blue 0 (by omega) (by omega) (by omega)
    simp only [Nat.sub_zero] at h1 hdiv; omega
theorem stage1_close_mid_mem_T (c : CaseIICtx) (htop : CaseIITopData c) (hnoFB : ¬ HasFitBdry c)
    {K_max : Finset (Fin c.N)} (hK_max : K_max ∈ c.Ks)
    (hK_max_ge : ∀ K ∈ c.Ks, K.card ≤ K_max.card)
    (hnt : 1 ≤ exactRemQKCount c.n (K_max.card / 2) (bdryDef c.G c.D K_max) c.k 1)
    (w_trig : TrappedWitness c 3) (hK_eq : w_trig.K_star = K_max) (hu_t : w_trig.u = 2) (hv_t : w_trig.v = 2)
    (hq3_lt_xt : (2 * (K_max.card / 2) + 1 + bdryDef c.G c.D K_max) / 3 < w_trig.x_u)
    (hrem_surp : layerW c.F 3 + (K_max.card / 2 - (2 * (K_max.card / 2) + 1 + bdryDef c.G c.D K_max) / 3) ≤
      c.Δ + layerW (c.F_red K_max) 3)
    {h_rem s₀ h' Gt : ℕ} (hhrem4 : 4 ≤ h_rem) (hhrem_lt : c.Δ + layerW (c.F_red K_max) h_rem < layerW c.F h_rem)
    (hlow_rem : ∀ h ∈ Finset.Icc 1 (h_rem - 1), layerW c.F h ≤ c.Δ + layerW (c.F_red K_max) h)
    (hh'4 : 4 ≤ h') (hh'lt : h' < s₀) (hs₀D : s₀ ≤ c.D)
    (hh'T : h' ∈ c.T) (hnotT_below : ∀ h ∈ Finset.Icc 4 (h' - 1), h ∉ c.T)
    (hzo_mid : ∀ h ∈ Finset.Icc 4 (s₀ - 1), IsZOCovered c h)
    (hbGt : bdryDef c.G c.D K_max = 0 ∨ bdryDef c.G c.D K_max ≤ 6 * Gt + 1)
    (hS3 : layerW c.F 3 + (K_max.card / 2 + Gt - (2 * (K_max.card / 2) + 1 + bdryDef c.G c.D K_max) / 3) ≤
      c.Δ + tauAB c.H 1 1)
    (w₀ : TrappedWitness c s₀) (hK₀ : w₀.K_star = K_max) (hNT₀ : IsNoTrigBounded w₀) (hnotZO₀ : ¬ IsZOCovered c s₀)
    (hE₀_gt : c.Δ + (K_max.card / 2 + Gt - (2 * (K_max.card / 2) + 1 + bdryDef c.G c.D K_max) / 3) + c.Bonus <
      layerW c.F s₀ + 1) : c.Goal := by
  have hk0 := htop.hk0
  set w := K_max.card / 2
  set b := bdryDef c.G c.D K_max
  have hKb := c.hK_bounds hK_max
  have hw3 : 3 ≤ w := hKb.2.2.1
  have h3b2 : 3 * b + 2 ≤ 2 * w := (hK_bounds_3b_add2_le c hK_max).1
  have hbGt' : b = 0 ∨ b ≤ 6 * Gt + 1 := hbGt
  have hbon1 := c.hBonus_pos
  have hbon2 : 1 ≤ b → 2 ≤ c.Bonus := fun hb => bonus_ge2_of_bdry_pos c htop hK_max hb
  have hw₀_eq : w₀.w_star = w := by simp [TrappedWitness.w_star, hK₀, w]
  have hb₀_eq : w₀.b_star = b := by simp [TrappedWitness.b_star, hK₀, b]
  have hu₀ := hNT₀.1; have hv₀ := hNT₀.2.1; have huv₀ := w₀.huv
  have ⟨hW0_sub, _⟩ := w₀.hWh_sub_Δ
  have hnotEE₀ : ¬ (Even (w₀.u - 1) ∧ Even (w₀.v - 1)) := fun hEE =>
    hnotZO₀ ⟨w₀.u - 1, w₀.v - 1, by omega, Or.inr (Or.inr hEE), noTrig_layerW_le_add_tauAB c w₀.hhT w₀ hu₀ hv₀⟩
  have hx₀_hi : w₀.x_u ≤ (2 * w + 1 + b) / (w₀.u + 1) := by simpa only [hw₀_eq, hb₀_eq] using hNT₀.2.2.1
  have hy₀_hi : w₀.y_v ≤ (2 * w + 1 + b) / (w₀.v + 1) := by simpa only [hw₀_eq, hb₀_eq] using hNT₀.2.2.2
  have hE₀_ub : layerW c.F s₀ - c.Δ ≤ (2 * w + 1 + b) / (w₀.u + 1) + (2 * w + 1 + b) / (w₀.v + 1) - 1 - w := by omega
  by_cases hh4 : h' = 4
  · subst hh4
    let w' := c.witness_of_mem_T hh'T
    have hKb2 := c.hK_bounds w'.hK
    have h3b2' : 3 * w'.b_star + 2 ≤ 2 * w'.w_star := (hK_bounds_3b_add2_le c w'.hK).1
    have hw2_le : w'.w_star ≤ w := Nat.div_le_div_right (hK_max_ge w'.K_star w'.hK)
    have hw2_lo : 3 * b < 2 * w'.w_star := by
      change 3 * bdryDef c.G c.D K_max < 2 * (w'.K_star.card / 2); omega
    have ⟨hW'_sub, _⟩ := w'.hWh_sub_Δ
    have ⟨hx'_w2, hy'_w2⟩ := trappedWitness_xy_le_wstar hk0 w'
    by_cases hbdry : w'.u = 1 ∨ w'.v = 1
    · have hq_or_S : (layerW c.F 4 - c.Δ + 1 ≤ (2 * w'.w_star + 1 + w'.b_star) / 5) ∨
          (∃ α β, α + β = 3 ∧ (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) ∧
            layerW c.F 4 + (w'.w_star - (2 * w'.w_star + 1 + w'.b_star) / 5) ≤ c.Δ + tauAB c.H α β) := by
        rcases hbdry with hu1 | hv1
        · by_cases hgt : (2 * w'.w_star + 1 + w'.b_star) / 5 < w'.y_v
          · exact Or.inr ⟨0, 3, rfl, Or.inl rfl, bdry_y_gt_q_zo_surp w' hu1 hgt⟩
          · exact Or.inl (by omega)
        · by_cases hgt : (2 * w'.w_star + 1 + w'.b_star) / 5 < w'.x_u
          · exact Or.inr ⟨3, 0, rfl, Or.inr (Or.inl rfl), bdry_x_gt_q_zo_surp w' hv1 hgt⟩
          · exact Or.inl (by omega)
      rcases hq_or_S with hsmall | hS_zo
      · refine stage1_close_skip_small_h' c htop hnoFB hK_max le_rfl hh'lt hs₀D hzo_mid hbGt hS3 w₀ hK₀ hNT₀ hnotZO₀ hE₀_gt
          (Or.inl ⟨rfl, ?_⟩)
        have h12 : 12 * ((7 * w + 3) / 12) + 11 ≥ 7 * w + 3 := by omega
        omega
      · have har := trig_s1_K2_bdry4_arith hw3 h3b2 hw2_lo h3b2' hbGt' hu₀ hv₀ (by omega) hnotEE₀ hbon1 hbon2
        have hS3' : layerW c.F 3 + (w + Gt - (2 * w + 1 + b) / 3) ≤ c.Δ + tauAB c.H 1 1 := hS3
        exact stage1_close_skip_s0_with_mid c hnoFB (by omega) hs₀D le_rfl hh'lt hzo_mid hS3' hS_zo
          (by linarith only [hE₀_ub, har, (le_tsub_add (a := c.Δ) (b := layerW c.F s₀)).trans_eq (add_comm _ _)])
    · exact stage1_close_mid_h4_interior c htop hnoFB hK_max hK_max_ge hnt hrem_surp hhrem4 hlow_rem
        (by omega) hs₀D hzo_mid hbGt hS3 w₀ hK₀ hNT₀ hnotZO₀ hE₀_gt w' (by have := w'.hu1; omega) (by have := w'.hv1; omega)
  let w' := c.witness_of_mem_T hh'T
  have hKb2 := c.hK_bounds w'.hK
  have hw2_3 : 3 ≤ w'.w_star := hKb2.2.2.1
  have h3b2' : 3 * w'.b_star + 2 ≤ 2 * w'.w_star := (hK_bounds_3b_add2_le c w'.hK).1
  have hw2_le : w'.w_star ≤ w := Nat.div_le_div_right (hK_max_ge w'.K_star w'.hK)
  have hw2_lo : 3 * b < 2 * w'.w_star := by
    change 3 * bdryDef c.G c.D K_max < 2 * (w'.K_star.card / 2); omega
  have ⟨hW'_sub, _⟩ := w'.hWh_sub_Δ
  have ⟨hx'_w2, hy'_w2⟩ := trappedWitness_xy_le_wstar hk0 w'
  by_cases hbdry : w'.u = 1 ∨ w'.v = 1
  · have hq_or_S : (layerW c.F h' - c.Δ + 1 ≤ (2 * w'.w_star + 1 + w'.b_star) / (h' + 1)) ∨
        (∃ α β, α + β = h' - 1 ∧ (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) ∧
          layerW c.F h' + (w'.w_star - (2 * w'.w_star + 1 + w'.b_star) / 4) ≤ c.Δ + tauAB c.H α β) := by
      have hdiv : (2 * w'.w_star + 1 + w'.b_star) / (h' + 1) ≤ (2 * w'.w_star + 1 + w'.b_star) / 4 :=
        Nat.div_le_div_left (by omega) (by omega)
      rcases hbdry with hu1 | hv1
      · by_cases hgt : (2 * w'.w_star + 1 + w'.b_star) / (h' + 1) < w'.y_v
        · have h1 := bdry_y_gt_q_zo_surp w' hu1 hgt
          exact Or.inr ⟨0, h' - 1, by omega, Or.inl rfl, by omega⟩
        · exact Or.inl (by omega)
      · by_cases hgt : (2 * w'.w_star + 1 + w'.b_star) / (h' + 1) < w'.x_u
        · have h1 := bdry_x_gt_q_zo_surp w' hv1 hgt
          exact Or.inr ⟨h' - 1, 0, by omega, Or.inr (Or.inl rfl), by omega⟩
        · exact Or.inl (by omega)
    rcases hq_or_S with hsmall | hS_zo
    · refine stage1_close_skip_small_h' c htop hnoFB hK_max hh'4 hh'lt hs₀D hzo_mid hbGt hS3 w₀ hK₀ hNT₀ hnotZO₀ hE₀_gt
        (Or.inr ⟨by omega, ?_⟩)
      have hdiv := Nat.div_le_div_left (a := 2 * w'.w_star + 1 + w'.b_star) (by omega : 6 ≤ h' + 1) (by omega)
      have h6 : 6 * ((2 * w'.w_star + 1 + w'.b_star) / 6) ≤ 2 * w'.w_star + 1 + w'.b_star := Nat.mul_div_le _ 6
      have h12 : 12 * ((8 * w + 3) / 12) + 11 ≥ 8 * w + 3 := by omega
      omega
    · have har := trig_s1_K2_bdry5_arith hw3 h3b2 hw2_lo h3b2' hbGt' hu₀ hv₀ (by omega) hbon1 hbon2
      have hS3' : layerW c.F 3 + (w + Gt - (2 * w + 1 + b) / 3) ≤ c.Δ + tauAB c.H 1 1 := hS3
      exact stage1_close_skip_s0_with_mid c hnoFB (by omega) hs₀D hh'4 hh'lt hzo_mid hS3' hS_zo
        (by linarith only [hE₀_ub, har, (le_tsub_add (a := c.Δ) (b := layerW c.F s₀)).trans_eq (add_comm _ _)])
  have hu'2 : 2 ≤ w'.u := by have := w'.hu1; omega
  have hv'2 : 2 ≤ w'.v := by have := w'.hv1; omega
  have huv' := w'.huv
  by_cases hEh'_sm : layerW c.F h' - c.Δ + 1 ≤ (8 * w + 3) / 12
  · exact stage1_close_skip_small_h' c htop hnoFB hK_max hh'4 hh'lt hs₀D hzo_mid hbGt hS3 w₀ hK₀ hNT₀ hnotZO₀ hE₀_gt
      (Or.inr ⟨by omega, hEh'_sm⟩)
  push Not at hEh'_sm
  by_cases hEE' : Even (w'.u - 1) ∧ Even (w'.v - 1)
  · have hu'3 : 3 ≤ w'.u := by rcases hEE'.1 with ⟨k, hk⟩; omega
    have h12 : 12 * ((8 * w + 3) / 12) + 11 ≥ 8 * w + 3 := by omega
    have h4q2 : 4 * ((2 * w'.w_star + 1 + w'.b_star) / 4) ≤ 2 * w'.w_star + 1 + w'.b_star := Nat.mul_div_le _ 4
    have hcap_le : noTrigBCap w'.b_star w'.u w'.v ≤ w'.b_star := by unfold noTrigBCap; split_ifs <;> omega
    have hdU : (2 * w'.w_star + 1 + noTrigBCap w'.b_star w'.u w'.v) / (w'.u + 1) ≤ (2 * w'.w_star + 1 + w'.b_star) / 4 :=
      le_trans (Nat.div_le_div_left (by omega : 4 ≤ w'.u + 1) (by omega)) (Nat.div_le_div_right (by omega))
    have hSh' : layerW c.F h' + (w'.w_star - (2 * w'.w_star + 1 + w'.b_star) / 4) ≤ c.Δ + tauAB c.H (w'.u - 1) (w'.v - 1) := by
      have h1 := (witness_multi_triggered_red w' hu'2 hv'2 (by omega)).1; omega
    have har := trig_s1_K2_bdry5_arith hw3 h3b2 hw2_lo h3b2' hbGt' hu₀ hv₀ (by omega) hbon1 hbon2
    have hS3' : layerW c.F 3 + (w + Gt - (2 * w + 1 + b) / 3) ≤ c.Δ + tauAB c.H 1 1 := hS3
    exact stage1_close_skip_s0_with_mid c hnoFB (by omega) hs₀D hh'4 hh'lt hzo_mid hS3'
      ⟨w'.u - 1, w'.v - 1, by omega, Or.inr (Or.inr hEE'), hSh'⟩
      (by linarith only [hE₀_ub, har, (le_tsub_add (a := c.Δ) (b := layerW c.F s₀)).trans_eq (add_comm _ _)])
  obtain ⟨G'R, G'B, b'R, b'B, hb'RB, _, hK2gap, h'Red, h'Blue⟩ := witness_multi_smart_bRB_full htop w' hu'2 hv'2
  have hG'_b := stage1_gap_Kmax_of_witness htop hK_max w' hK2gap
  have hSh' := stage1_mid_ge5_surp htop (by omega) w' hu'2 hv'2 hw2_le h3b2' hb'RB hEh'_sm h'Red h'Blue
  by_cases hle_rem : h' ≤ h_rem
  · have ⟨hEs₀_le, _⟩ := stage1_noTrig_ge6_E_le_halfb (by omega : 6 ≤ s₀) w₀ hK₀ hNT₀
    have har := trig_s1_h5_trig_Mge4_arith hw3 hw2_3 h3b2 hw2_lo h3b2'
      (M := h' - 1) (by omega) (by omega) hG'_b hbon1 hbon2
    have htau_hi : ∀ h ∈ Finset.Icc (s₀ + 1) c.D, HasTauBound c h := fun h hh =>
      trig_all_hasTauBound c hnoFB (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
    refine remRed_close_topTau_skip_allM_exp c hK_max hnt (M := h' - 1) (s := s₀)
      (α₀ := w'.u - 1) (β₀ := w'.v - 1) (by omega) (by omega) hs₀D (by omega) (by omega) (by omega)
      (fun h => if h = 3 then w - (2 * w + 1 + b) / 3 else 0)
      (fun h hh => by
        by_cases h3 : h = 3
        · subst h3; simp only [↓reduceIte]; exact hrem_surp
        · simp only [h3, ↓reduceIte, add_zero]
          exact hlow_rem h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
      (fun h hh => hzo_mid h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩))
      (fun _ => 0) (fun h hh => by simp only [add_zero]; exact htau_hi h hh) ?_
    have h3_mem : 3 ∈ Finset.Icc 1 (h' - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    simp only [Finset.sum_ite_eq', h3_mem, ↓reduceIte, Finset.sum_const_zero, add_zero]
    rw [show h' - 1 + 1 = h' by omega]
    have hEs₀_le' : layerW c.F s₀ - c.Δ ≤ (b - 1) / 2 := hEs₀_le
    clear hrem_surp hS3 hE₀_gt hE₀_ub hW0_sub hW'_sub hx'_w2 hy'_w2 h'Red h'Blue hK2gap htau_hi hzo_mid hlow_rem hKb hKb2 hNT₀ hnotZO₀ hnotEE₀ hbon1 hbon2 hbGt hG'_b hEs₀_le
    split_ifs <;> omega
  · exact stage1_close_mid_hrem_lt_h' c htop hnoFB hK_max w_trig hK_eq hu_t hv_t hq3_lt_xt hhrem4 (by omega) hh'lt hs₀D
      (hnotT_below h_rem (Finset.mem_Icc.mpr ⟨hhrem4, by omega⟩)) hhrem_lt hzo_mid hbGt hS3 w' hG'_b hSh'
      w₀ hK₀ hNT₀ hnotZO₀ hE₀_gt
end
end Erdos561
end Mod260
