import Mathlib.Order.Lattice.Nat
import Conjectures.Erdos.P561.M08
import Conjectures.Erdos.P561.M13
import Conjectures.Erdos.P561.M15
import Conjectures.Erdos.P561.M16
/- Adapted from github.com/rleshner/erdos-561 (1abd4cd12c3782d22916dbf41f4dfaf26c8f4cbc), MIT License, Copyright (c) 2026 Robert Leshner. -/
section Mod91
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma sum_countGe_eq_excessSum_add_len {a : List ℕ} (ha : IsValidSeq a) {D : ℕ}
    (hD_ge : ∀ i : Fin a.length, a[i] ≤ D) :
    ∑ h ∈ Finset.Icc 1 D, countGe a h = excessSum a + a.length := by
  simp_rw [countGe_eq_card_fin, Finset.card_filter]; rw [Finset.sum_comm]
  have hinner : ∀ i : Fin a.length, ∑ h ∈ Finset.Icc 1 D, (if h ≤ a[i] then 1 else 0) = a[i] := fun i => by
    rw [← Finset.card_filter]
    have heq : (Finset.Icc 1 D).filter (fun h => h ≤ a[i]) = Finset.Icc 1 a[i] := by
      ext h; simp only [Finset.mem_filter, Finset.mem_Icc]
      have := hD_ge i; omega
    rw [heq, Nat.card_Icc]; have := isValidSeq_pos ha i; omega
  rw [Finset.sum_congr rfl (fun i _ => hinner i)]
  unfold excessSum
  calc ∑ i : Fin a.length, a[i] = ∑ i : Fin a.length, ((a[i] - 1) + 1) :=
        Finset.sum_congr rfl (fun i _ => by have := isValidSeq_pos ha i; omega)
    _ = (∑ i : Fin a.length, (a[i] - 1)) + ∑ _i : Fin a.length, 1 := Finset.sum_add_distrib
    _ = excessSum a + a.length := by simp [excessSum]
theorem shiftFam_layerW_upper_k0 {D : ℕ} (hD : 3 ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2) :
    let F := shiftFam n m d S 0
    layerW F 1 = a_top.length + b_top.length - 1 ∧
    layerW F 2 = max (countGe a_top 2 + b_top.length - 1) (a_top.length + countGe b_top 2 - 1) ∧
    (∀ h ∈ Finset.Icc 3 D,
      layerW F h ≤ max (max (countGe a_top h + b_top.length - 1)
                            (countGe a_top (h - 1) + countGe b_top 2 - 1))
                       (a_top.length - 1)) ∧
    countGe a_top D + countGe b_top 2 - 1 ≤ layerW F (D + 1) := by
  intro F
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_val : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_val : IsValidSeq b_top := (hF_val _ hmem).2
  obtain ⟨_, x0, hx0S, c0, hc0, hx0_a, hx0_b⟩ := mem_shiftFam_iff.mp hmem
  have hc0z : c0 = 0 := by omega
  subst hc0z; dsimp only at hx0_a hx0_b
  rw [dropSeqIter_zero (fun y hy => hn.2.1 y (List.mem_of_mem_drop hy))] at hx0_a
  rw [Nat.sub_zero, dropSeqIter_zero (fun y hy => hm.2.1 y (List.mem_of_mem_drop hy))] at hx0_b
  have hx0_le : x0 ≤ d := hS x0 hx0S
  have hx0_lt_n : x0 < n.length := by
    have := isValidSeq_length_pos ha_val; rw [hx0_a, List.length_drop] at this; omega
  have hdx0_lt_m : d - x0 < m.length := by
    have := isValidSeq_length_pos hb_val; rw [hx0_b, List.length_drop] at this; omega
  have ha_len : a_top.length = n.length - x0 := by rw [hx0_a, List.length_drop]
  have hb_len : b_top.length = m.length - (d - x0) := by rw [hx0_b, List.length_drop]
  have hcg_a_eq : ∀ u, countGe a_top u = countGe n u - x0 := fun u => by
    rw [hx0_a]; exact ns_countGe_drop_antitone hn.2.2 x0 u
  have hcg_b_eq : ∀ v, countGe b_top v = countGe m v - (d - x0) := fun v => by
    rw [hx0_b]; exact ns_countGe_drop_antitone hm.2.2 (d - x0) v
  have hcg_n_gt : ∀ u, u ≤ D → x0 < countGe n u := fun u hu => by
    have h1 : 0 < countGe a_top u := (getElem_ge_iff_lt_countGe ha_val.2.2
      (isValidSeq_length_pos ha_val) u).mp (by omega)
    have h2 := hcg_a_eq u; omega
  have hcg_m2_gt : d - x0 < countGe m 2 := by
    have h1 : 0 < countGe b_top 2 := (getElem_ge_iff_lt_countGe hb_val.2.2
      (isValidSeq_length_pos hb_val) 2).mp (by omega)
    have h2 := hcg_b_eq 2; omega
  have hcg_m3_le : countGe m 3 ≤ d - x0 := by
    have h0 : countGe b_top 3 = 0 := by
      by_contra hne
      have h3 := (getElem_ge_iff_lt_countGe hb_val.2.2
        (isValidSeq_length_pos hb_val) 3).mpr (by omega)
      omega
    have h2 := hcg_b_eq 3; omega
  have hlen_const : ∀ p ∈ F, p.1.length + p.2.length = a_top.length + b_top.length := fun p hp => by
    obtain ⟨_, x, hxS, c, hc, hxa, hxb⟩ := mem_shiftFam_iff.mp hp
    have hcz : c = 0 := by omega
    subst hcz
    rw [dropSeqIter_zero (fun y hy => hn.2.1 y (List.mem_of_mem_drop hy))] at hxa
    rw [Nat.sub_zero, dropSeqIter_zero (fun y hy => hm.2.1 y (List.mem_of_mem_drop hy))] at hxb
    have hx_le := hS x hxS
    have h1 := isValidSeq_length_pos (hF_val p hp).1
    have h2 := isValidSeq_length_pos (hF_val p hp).2
    have hl1 : p.1.length = n.length - x := by rw [hxa, List.length_drop]
    have hl2 : p.2.length = m.length - (d - x) := by rw [hxb, List.length_drop]
    omega
  have hlayer_char : ∀ h, 1 ≤ h →
      ∀ B : ℕ, (∀ p ∈ F, ∀ (i : Fin p.1.length) (j : Fin p.2.length),
        h + 1 ≤ p.1[i] + p.2[j] → i.val + j.val + 1 ≤ B) → layerW F h ≤ B := by
    intro h hh B hB
    unfold layerW
    have hsub : (Finset.Icc 2 (lenFam F + 1)).filter (fun k => h ≤ ellFam F k) ⊆ Finset.Icc 2 (B + 1) := by
      intro k hk; simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      refine ⟨hk.1.1, ?_⟩
      have hne : F.Nonempty := ⟨(a_top, b_top), hmem⟩
      obtain ⟨p, hpF, hp_eq⟩ := Finset.exists_mem_eq_sup F hne (fun q => ellPair q.1 q.2 k)
      have hell_p : h ≤ ellPair p.1 p.2 k := by
        have : ellFam F k = ellPair p.1 p.2 k := hp_eq
        omega
      unfold ellPair ell at hell_p; dsimp only at hell_p
      set S_k := (Finset.univ : Finset (Fin p.1.length × Fin p.2.length)).filter
        (fun q => q.1.val + 1 + (q.2.val + 1) = k)
      have hSk_ne : S_k.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have h0 : S_k.sup (fun q => p.1[q.1] + p.2[q.2] - 1) = 0 := by simp [hemp]
        change h ≤ S_k.sup (fun q => p.1[q.1] + p.2[q.2] - 1) at hell_p
        omega
      obtain ⟨⟨i, j⟩, hij, hij_eq⟩ := Finset.exists_mem_eq_sup S_k hSk_ne (fun q => p.1[q.1] + p.2[q.2] - 1)
      have hk_eq : i.val + 1 + (j.val + 1) = k := (Finset.mem_filter.mp hij).2
      have hval : h ≤ p.1[i] + p.2[j] - 1 := by
        change h ≤ S_k.sup (fun q => p.1[q.1] + p.2[q.2] - 1) at hell_p
        dsimp only at hij_eq; omega
      have hbd := hB p hpF i j (by omega)
      omega
    have hle := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hle; omega
  have hlayer_ge_of_pair : ∀ h, 1 ≤ h → ∀ (u v : ℕ), 1 ≤ u → 1 ≤ v → h + 1 ≤ u + v →
      1 ≤ countGe a_top u → 1 ≤ countGe b_top v →
      countGe a_top u + countGe b_top v - 1 ≤ layerW F h := by
    intro h hh u v hu hv huv hcu hcv
    unfold layerW
    have hsub : Finset.Icc 2 (countGe a_top u + countGe b_top v) ⊆
        (Finset.Icc 2 (lenFam F + 1)).filter (fun k => h ≤ ellFam F k) := by
      intro k hk; simp only [Finset.mem_Icc, Finset.mem_filter] at hk ⊢
      have hlen_le : a_top.length + b_top.length - 1 ≤ lenFam F :=
        Finset.le_sup (f := fun q : List ℕ × List ℕ => q.1.length + q.2.length - 1) hmem
      have hcu_le : countGe a_top u ≤ a_top.length := List.length_filter_le ..
      have hcv_le : countGe b_top v ≤ b_top.length := List.length_filter_le ..
      refine ⟨⟨hk.1, by omega⟩, ?_⟩
      have hle_ell : ellPair a_top b_top k ≤ ellFam F k :=
        Finset.le_sup (f := fun q : List ℕ × List ℕ => ellPair q.1 q.2 k) hmem
      let i_val := min (k - 2) (countGe a_top u - 1)
      let j_val := k - 2 - i_val
      have hi_lt : i_val < countGe a_top u := by omega
      have hj_lt : j_val < countGe b_top v := by omega
      have hi_a : i_val < a_top.length := by omega
      have hj_b : j_val < b_top.length := by omega
      have ha_i : u ≤ a_top[i_val]'hi_a :=
        (getElem_ge_iff_lt_countGe (hF_val _ hmem).1.2.2 hi_a u).mpr hi_lt
      have hb_j : v ≤ b_top[j_val]'hj_b :=
        (getElem_ge_iff_lt_countGe (hF_val _ hmem).2.2.2 hj_b v).mpr hj_lt
      have hmem_k : ((⟨i_val, hi_a⟩ : Fin a_top.length), (⟨j_val, hj_b⟩ : Fin b_top.length)) ∈
          (Finset.univ : Finset (Fin a_top.length × Fin b_top.length)).filter
            (fun q => q.1.val + 1 + (q.2.val + 1) = k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
      have hsup := Finset.le_sup (f := fun q : Fin a_top.length × Fin b_top.length =>
        a_top[q.1] + b_top[q.2] - 1) hmem_k
      change a_top[i_val]'hi_a + b_top[j_val]'hj_b - 1 ≤ ellPair a_top b_top k at hsup
      omega
    have hle := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hle; omega
  have hij_bound : ∀ p ∈ F, ∀ (i : Fin p.1.length) (j : Fin p.2.length) (u v : ℕ),
      u ≤ p.1[i] → v ≤ p.2[j] →
      i.val + j.val + 1 ≤ countGe n u + countGe m v - d - 1 ∧
      (3 ≤ v → i.val + j.val + 1 ≤ a_top.length - 1) := by
    intro p hp i j u v hu hv
    obtain ⟨_, x, hxS, c, hc, hxa, hxb⟩ := mem_shiftFam_iff.mp hp
    have hcz : c = 0 := by omega
    subst hcz
    rw [dropSeqIter_zero (fun y hy => hn.2.1 y (List.mem_of_mem_drop hy))] at hxa
    rw [Nat.sub_zero, dropSeqIter_zero (fun y hy => hm.2.1 y (List.mem_of_mem_drop hy))] at hxb
    have hx_le := hS x hxS
    have hlt_a : i.val < countGe p.1 u := (getElem_ge_iff_lt_countGe (hF_val p hp).1.2.2 i.isLt u).mp hu
    have hlt_b : j.val < countGe p.2 v := (getElem_ge_iff_lt_countGe (hF_val p hp).2.2.2 j.isLt v).mp hv
    have hca : countGe p.1 u = countGe n u - x := by rw [hxa]; exact ns_countGe_drop_antitone hn.2.2 x u
    have hcb : countGe p.2 v = countGe m v - (d - x) := by rw [hxb]; exact ns_countGe_drop_antitone hm.2.2 (d - x) v
    have hcn_le : countGe n u ≤ n.length := List.length_filter_le ..
    constructor
    · omega
    · intro hv3
      have hcm_le : countGe m v ≤ countGe m 3 := ns_countGe_antitone m hv3
      omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply le_antisymm
    · refine hlayer_char 1 le_rfl _ (fun p hp i j _ => ?_)
      have hlc := hlen_const p hp; have := i.isLt; have := j.isLt; omega
    · have hc1 : countGe a_top 1 = a_top.length := ns_countGe_one_eq_length (hF_val _ hmem).1
      have hc2 : countGe b_top 1 = b_top.length := ns_countGe_one_eq_length (hF_val _ hmem).2
      have hge := hlayer_ge_of_pair 1 le_rfl 1 1 le_rfl le_rfl (by omega) (by omega) (by omega)
      rw [hc1, hc2] at hge; exact hge
  · apply le_antisymm
    · refine hlayer_char 2 (by omega) _ (fun p hp i j hsum => ?_)
      by_cases hp1 : 2 ≤ p.1[i]
      · have hb1 := (hij_bound p hp i j 2 1 hp1 (isValidSeq_pos (hF_val p hp).2 j)).1
        have hcm1 : countGe m 1 = m.length := ns_countGe_one_eq_length hm
        have hcg2 := hcg_n_gt 2 (by omega)
        have hca2 := hcg_a_eq 2; omega
      · have hp2 : 2 ≤ p.2[j] := by omega
        have hb1 := (hij_bound p hp i j 1 2 (isValidSeq_pos (hF_val p hp).1 i) hp2).1
        have hcn1 : countGe n 1 = n.length := ns_countGe_one_eq_length hn
        have hcb2 := hcg_b_eq 2; omega
    · apply max_le
      · have hc1 : countGe b_top 1 = b_top.length := ns_countGe_one_eq_length (hF_val _ hmem).2
        have hge := hlayer_ge_of_pair 2 (by omega) 2 1 (by omega) le_rfl (by omega)
          (by rw [hcg_a_eq 2]; have := hcg_n_gt 2 (by omega); omega)
          (by rw [hc1]; exact isValidSeq_length_pos (hF_val _ hmem).2)
        rw [hc1] at hge; exact hge
      · have hc1 : countGe a_top 1 = a_top.length := ns_countGe_one_eq_length (hF_val _ hmem).1
        have hge := hlayer_ge_of_pair 2 (by omega) 1 2 le_rfl (by omega) (by omega)
          (by rw [hc1]; exact isValidSeq_length_pos (hF_val _ hmem).1)
          (by rw [hcg_b_eq 2]; omega)
        rw [hc1] at hge; exact hge
  · intro h hh; rcases Finset.mem_Icc.mp hh with ⟨hh3, hhD⟩
    refine hlayer_char h (by omega) _ (fun p hp i j hsum => ?_)
    by_cases hv3 : 3 ≤ p.2[j]
    · have hb := (hij_bound p hp i j 1 3 (isValidSeq_pos (hF_val p hp).1 i) hv3).2 le_rfl
      exact le_trans hb (le_max_right _ _)
    · by_cases hv2 : p.2[j] = 2
      · have hu : h - 1 ≤ p.1[i] := by omega
        have hb := (hij_bound p hp i j (h - 1) 2 hu (by omega)).1
        have hcg_u := hcg_n_gt (h - 1) (by omega)
        have hca := hcg_a_eq (h - 1); have hcb := hcg_b_eq 2
        exact le_trans (by omega) (le_trans (le_max_right _ _) (le_max_left _ _))
      · have hv1 : p.2[j] = 1 := by have := isValidSeq_pos (hF_val p hp).2 j; omega
        have hu : h ≤ p.1[i] := by omega
        have hb := (hij_bound p hp i j h 1 hu (by omega)).1
        have hcg_u := hcg_n_gt h hhD
        have hca := hcg_a_eq h; have hcm1 : countGe m 1 = m.length := ns_countGe_one_eq_length hm
        exact le_trans (by omega) (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact hlayer_ge_of_pair (D + 1) (by omega) D 2 (by omega) (by omega) (by omega)
      (by rw [hcg_a_eq D]; have := hcg_n_gt D le_rfl; omega)
      (by rw [hcg_b_eq 2]; omega)
theorem selective_drop_IH_close_of_target {N D : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S k))
    (hIH : IH_shift_le k (targetLFam (shiftFam n m d S k)))
    {Ks Ks_sub : List (Finset (Fin N))} (hnd_sub : Ks_sub.Nodup) (hdisj_sub : Ks_sub.Pairwise Disjoint)
    (hsub_mem : ∀ K ∈ Ks_sub, K ∈ Ks)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)}
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (area : targetLFam (shiftFam n m d S k) ≤
      D * ((Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      (Ks_sub.map (fun K => (D - bdryDef G D K) / 2)).sum +
      targetLFam (shiftFam n m (d + ((Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks_sub X)) k))
    (hL_lt : targetLFam (shiftFam n m (d + ((Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks_sub X)) k) < targetLFam (shiftFam n m d S k)) :
    targetLFam (shiftFam n m d S k) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S k
  set w_sub := (Ks_sub.map (fun K => (K.card - 1) / 2)).sum
  set e_sub := (Ks_sub.map (fun K => (D - bdryDef G D K) / 2)).sum
  set Δ_sub := w_sub + X.card
  set F_sub := shiftFam n m (d + Δ_sub) (finsetAdd S (achievableSet Ks_sub X)) k
  set G_sub := deleteVertsEdges (delIntEdgesList G Ks_sub) X
  have hw_eq : (Ks_sub.map (fun K => K.card / 2)).sum = w_sub := by
    congr 1; refine List.map_congr_left (fun K hK => by
      have := oddDegDComp_card_eq (hcomp K (hsub_mem K hK)); omega)
  have hArr_sub : ArrowsFam G_sub F_sub := by
    have h := arrowsFam_shiftFam_of_oddDegD_extract hn hm hS hG Ks_sub hnd_sub hdisj_sub X
    dsimp only at h; rw [hw_eq] at h; exact h
  have hS_sub : ∀ z ∈ finsetAdd S (achievableSet Ks_sub X), z ≤ d + Δ_sub := fun z hz => by
    rcases mem_finsetAdd_iff.mp hz with ⟨x, hx, w, hw, rfl⟩
    have := hS x hx; have := achievableSet_le_delta hnd_sub hw; rw [hw_eq] at this; omega
  have hIH_lb : targetLFam F_sub ≤ G_sub.edgeSet.ncard := hIH le_rfl hn hm hS_sub hArr_sub hL_lt
  have hGsub_edges : D * Δ_sub + e_sub + G_sub.edgeSet.ncard ≤ G.edgeSet.ncard := by
    have hdel_sub := delIntEdgesList_edges_sum G Ks_sub hdisj_sub
    have hsum_ind : (Ks_sub.map (fun K => (inducedOn G K).edgeSet.ncard)).sum = D * w_sub + e_sub := by
      have haux : ∀ L : List (Finset (Fin N)), (∀ K ∈ L, OddDegDComp G D K) →
          (L.map (fun K => (inducedOn G K).edgeSet.ncard)).sum =
            D * (L.map (fun K => (K.card - 1) / 2)).sum +
            (L.map (fun K => (D - bdryDef G D K) / 2)).sum := by
        intro L; induction L with
        | nil => intro _; simp
        | cons K L' ih =>
          intro hL; simp only [List.map_cons, List.sum_cons]
          have hK := oddDegDComp_edges (hL K (List.mem_cons_self ..))
          have hih := ih (fun C hC => hL C (List.mem_cons_of_mem _ hC))
          have hmul : D * ((K.card - 1) / 2 + (L'.map (fun C => (C.card - 1) / 2)).sum) =
              D * ((K.card - 1) / 2) + D * (L'.map (fun C => (C.card - 1) / 2)).sum := Nat.mul_add ..
          omega
      exact haux Ks_sub (fun K hK => hcomp K (hsub_mem K hK))
    have hX_sub : D * X.card + G_sub.edgeSet.ncard ≤ (delIntEdgesList G Ks_sub).edgeSet.ncard := by
      have hle_g : delIntEdgesList G Ks ≤ delIntEdgesList G Ks_sub := fun x y hxy => by
        by_contra hn
        obtain ⟨K, hK, hx, hy⟩ := (adj_sdiff_delIntEdgesList (Ks := Ks_sub) ⟨delIntEdgesList_le G Ks hxy, hn⟩).2
        exact ((delIntEdges_adj ..).mp (delIntEdgesList_le_delIntEdges_mem G Ks (hsub_mem K hK) hxy)).2 ⟨hx, hy⟩
      let E1 := (delIntEdgesList G Ks).edgeFinset \ (deleteVertsEdges (delIntEdgesList G Ks) X).edgeFinset
      let E2 := (delIntEdgesList G Ks_sub).edgeFinset \ G_sub.edgeFinset
      have hsub12 : E1 ⊆ E2 := fun e he => by
        rcases Finset.mem_sdiff.mp he with ⟨he1, hnot1⟩
        refine Finset.mem_sdiff.mpr ⟨mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono hle_g (mem_edgeFinset.mp he1)), fun h2 => hnot1 ?_⟩
        induction e using Sym2.ind with | _ x y =>
          rw [mem_edgeFinset] at he1 h2 ⊢; exact ⟨he1, h2.2.1, h2.2.2⟩
      have hcard_le := Finset.card_le_card hsub12
      have hsub_a : (deleteVertsEdges (delIntEdgesList G Ks) X).edgeFinset ⊆ (delIntEdgesList G Ks).edgeFinset :=
        fun e he => mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono (deleteVertsEdges_le _ _) (mem_edgeFinset.mp he))
      have hsub_b : G_sub.edgeFinset ⊆ (delIntEdgesList G Ks_sub).edgeFinset :=
        fun e he => mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono (deleteVertsEdges_le _ _) (mem_edgeFinset.mp he))
      have hc1 : E1.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeFinset.card =
          (delIntEdgesList G Ks).edgeFinset.card := Finset.card_sdiff_add_card_eq_card hsub_a
      have hc2 : E2.card + G_sub.edgeFinset.card = (delIntEdgesList G Ks_sub).edgeFinset.card :=
        Finset.card_sdiff_add_card_eq_card hsub_b
      have hnc1 : (delIntEdgesList G Ks).edgeFinset.card = (delIntEdgesList G Ks).edgeSet.ncard := by
        rw [← Set.ncard_coe_finset, (delIntEdgesList G Ks).coe_edgeFinset]
      have hnc2 : (deleteVertsEdges (delIntEdgesList G Ks) X).edgeFinset.card =
          (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard := by
        rw [← Set.ncard_coe_finset, (deleteVertsEdges (delIntEdgesList G Ks) X).coe_edgeFinset]
      have hnc3 : (delIntEdgesList G Ks_sub).edgeFinset.card = (delIntEdgesList G Ks_sub).edgeSet.ncard := by
        rw [← Set.ncard_coe_finset, (delIntEdgesList G Ks_sub).coe_edgeFinset]
      have hnc4 : G_sub.edgeFinset.card = G_sub.edgeSet.ncard := by
        rw [← Set.ncard_coe_finset, G_sub.coe_edgeFinset]
      omega
    have hmul : D * Δ_sub = D * w_sub + D * X.card := Nat.mul_add D w_sub X.card
    omega
  exact area.trans (by omega)
theorem selective_drop_IH_close {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S k))
    (hell : ellFam (shiftFam n m d S k) 2 = D + 1)
    (hIH : IH_shift_le k (targetLFam (shiftFam n m d S k)))
    {Ks Ks_sub : List (Finset (Fin N))} (hnd_sub : Ks_sub.Nodup) (hdisj_sub : Ks_sub.Pairwise Disjoint)
    (hsub_mem : ∀ K ∈ Ks_sub, K ∈ Ks)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)}
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hWtop_le : layerW (shiftFam n m d S k) (D + 1) ≤
      (Ks_sub.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (hW_drop : ∀ h ∈ Finset.Icc 1 D,
      layerW (shiftFam n m d S k) h ≤
        ((Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m (d + ((Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S (achievableSet Ks_sub X)) k) h)
    (hL_lt : targetLFam (shiftFam n m (d + ((Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks_sub X)) k) < targetLFam (shiftFam n m d S k)) :
    targetLFam (shiftFam n m d S k) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S k
  set w_sub := (Ks_sub.map (fun K => (K.card - 1) / 2)).sum
  set e_sub := (Ks_sub.map (fun K => (D - bdryDef G D K) / 2)).sum
  set Δ_sub := w_sub + X.card
  set F_sub := shiftFam n m (d + Δ_sub) (finsetAdd S (achievableSet Ks_sub X)) k
  apply selective_drop_IH_close_of_target hn hm hS hG hIH hnd_sub hdisj_sub
    hsub_mem hcomp he_X _ hL_lt
  change targetLFam F ≤ D*Δ_sub+e_sub+targetLFam F_sub
  have hLF_eq : targetLFam F = ∑ h ∈ Finset.Icc 1 (D + 1), layerW F h :=
    targetLFam_eq_sum_layerW_D (isValidFam_shiftFam hn hm d S k) hell
  have hsum_F : ∑ h ∈ Finset.Icc 1 (D + 1), layerW F h =
      (∑ h ∈ Finset.Icc 1 D, layerW F h) + layerW F (D + 1) := by
    rw [show Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) by ext x; simp; omega,
        Finset.sum_insert (by simp), add_comm]
  have hsum_sub_le : ∑ h ∈ Finset.Icc 1 D, layerW F_sub h ≤ targetLFam F_sub := by
    have hFsub_val := isValidFam_shiftFam hn hm (d + Δ_sub) (finsetAdd S (achievableSet Ks_sub X)) k
    by_cases hne : F_sub.Nonempty
    · have hell_pos : 1 ≤ ellFam F_sub 2 := by
        obtain ⟨p, hp⟩ := hne
        have h1 := isValidSeq_length_pos (hFsub_val p hp).1; have h2 := isValidSeq_length_pos (hFsub_val p hp).2
        have hle := Finset.le_sup (f := fun q : List ℕ × List ℕ => ellPair q.1 q.2 2) hp
        have hm0 : ((⟨0, h1⟩ : Fin p.1.length), (⟨0, h2⟩ : Fin p.2.length)) ∈
            (Finset.univ : Finset (Fin p.1.length × Fin p.2.length)).filter
              (fun q => q.1.val + 1 + (q.2.val + 1) = 2) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        have hs := Finset.le_sup (f := fun q : Fin p.1.length × Fin p.2.length => p.1[q.1] + p.2[q.2] - 1) hm0
        have hp1 := isValidSeq_pos (hFsub_val p hp).1 ⟨0, h1⟩
        have hp2 := isValidSeq_pos (hFsub_val p hp).2 ⟨0, h2⟩
        change p.1[(⟨0, h1⟩ : Fin p.1.length)] + p.2[(⟨0, h2⟩ : Fin p.2.length)] - 1 ≤ ellPair p.1 p.2 2 at hs
        change ellPair p.1 p.2 2 ≤ ellFam F_sub 2 at hle; omega
      have hsum_all := targetLFam_eq_sum_layerW_D hFsub_val (D := ellFam F_sub 2 - 1) (by
        change ellFam F_sub 2 = ellFam F_sub 2 - 1 + 1; omega)
      have hzero : ∀ h, ellFam F_sub 2 < h → layerW F_sub h = 0 := fun h hh => by
        unfold layerW; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro j hj; rcases Finset.mem_filter.mp hj with ⟨hjI, hj_ell⟩
        have hanti : ellFam F_sub j ≤ ellFam F_sub 2 := ellFam_antitone hFsub_val le_rfl (Finset.mem_Icc.mp hjI).1
        omega
      have hle_sum : ∑ h ∈ Finset.Icc 1 D, layerW F_sub h ≤
          ∑ h ∈ Finset.Icc 1 (ellFam F_sub 2), layerW F_sub h := by
        by_cases hle : D ≤ ellFam F_sub 2
        · exact Finset.sum_le_sum_of_subset (fun x hx => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hx).1, by
            have := (Finset.mem_Icc.mp hx).2; omega⟩)
        · rw [show Finset.Icc 1 D = Finset.Icc 1 (ellFam F_sub 2) ∪ Finset.Icc (ellFam F_sub 2 + 1) D by
            ext x; simp; omega,
            Finset.sum_union (Finset.disjoint_left.mpr (fun x h1 h2 => by
              have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega))]
          have hz : ∑ h ∈ Finset.Icc (ellFam F_sub 2 + 1) D, layerW F_sub h = 0 :=
            Finset.sum_eq_zero (fun h hh => hzero h (by have := (Finset.mem_Icc.mp hh).1; omega))
          omega
      have hsum_all' : targetLFam F_sub = ∑ h ∈ Finset.Icc 1 (ellFam F_sub 2), layerW F_sub h := by
        have heq : ellFam F_sub 2 - 1 + 1 = ellFam F_sub 2 := by omega
        change targetLFam F_sub = ∑ h ∈ Finset.Icc 1 (ellFam F_sub 2 - 1 + 1), layerW F_sub h at hsum_all
        rw [heq] at hsum_all; exact hsum_all
      rw [hsum_all']; exact hle_sum
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have h0 : ∀ h, layerW F_sub h = 0 := fun h => by unfold layerW; simp [hne, lenFam]
      rw [Finset.sum_eq_zero (fun h _ => h0 h)]; exact Nat.zero_le _
  have hsum_drop : ∑ h ∈ Finset.Icc 1 D, layerW F h ≤ D * Δ_sub + ∑ h ∈ Finset.Icc 1 D, layerW F_sub h := by
    calc ∑ h ∈ Finset.Icc 1 D, layerW F h
        ≤ ∑ h ∈ Finset.Icc 1 D, (Δ_sub + layerW F_sub h) := Finset.sum_le_sum (fun h hh => hW_drop h hh)
      _ = (∑ _h ∈ Finset.Icc 1 D, Δ_sub) + ∑ h ∈ Finset.Icc 1 D, layerW F_sub h := Finset.sum_add_distrib
      _ = D * Δ_sub + ∑ h ∈ Finset.Icc 1 D, layerW F_sub h := by rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; simp
  omega
end Erdos561
end Mod91
section Mod92
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma countGe_drop_exactRemQ_le (m : List ℕ) (hm : IsValidSeq m) (w bstar Z : ℕ)
    {v : ℕ} (hv : 1 ≤ v) :
    countGe ((exactRemQ m w bstar).drop Z) v ≤ exactRemQCount (m.drop Z) w bstar v := by
  by_cases hpos : 1 ≤ exactRemQCount m w bstar 1
  · have hval := isValidSeq_exactRemQ m w bstar hpos
    rw [ns_countGe_drop_antitone hval.2.2 Z v, countGe_exactRemQ m w bstar hv]
    unfold exactRemQCount
    by_cases hne : (Finset.Icc v (m.headD 0)).Nonempty
    · obtain ⟨j, hj, hjmax⟩ := Finset.exists_mem_eq_sup (Finset.Icc v (m.headD 0)) hne
        (fun j => countGe m j - min w (gap2Q w bstar j))
      rw [hjmax]
      by_cases hgt : countGe m j - min w (gap2Q w bstar j) ≤ Z
      · omega
      ·
        have hcg_drop : countGe (m.drop Z) j = countGe m j - Z :=
          ns_countGe_drop_antitone hm.2.2 Z j
        have hpos_drop : 0 < countGe (m.drop Z) j := by omega
        have hlen_drop : 0 < (m.drop Z).length := by
          have : countGe (m.drop Z) j ≤ (m.drop Z).length := by
            unfold countGe; exact List.length_filter_le ..
          omega
        have hmZ_val : IsValidSeq (m.drop Z) := isValidSeq_drop hm Z (by
          rw [List.length_drop] at hlen_drop; omega)
        have hj_le_head : j ≤ (m.drop Z).headD 0 := by
          have h0 := (getElem_ge_iff_lt_countGe hmZ_val.2.2 hlen_drop j).mpr hpos_drop
          cases hmd : m.drop Z with
          | nil => rw [hmd] at hlen_drop; simp at hlen_drop
          | cons y ys =>
            simp only [List.headD_cons]
            simp only [hmd, List.getElem_cons_zero] at h0; exact h0
        have hle := Finset.le_sup (f := fun t => countGe (m.drop Z) t - min w (gap2Q w bstar t))
          (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, hj_le_head⟩)
        change countGe (m.drop Z) j - min w (gap2Q w bstar j) ≤
          (Finset.Icc v ((m.drop Z).headD 0)).sup (fun t => countGe (m.drop Z) t - min w (gap2Q w bstar t)) at hle
        rw [hcg_drop] at hle
        omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sup_empty]; simp
  · have hnil : exactRemQ m w bstar = [] := by
      have h0 : countGe (exactRemQ m w bstar) 1 = 0 := by
        rw [countGe_exactRemQ m w bstar le_rfl]; omega
      by_contra hne
      have hmem : ∀ x ∈ exactRemQ m w bstar, 1 ≤ x := fun x hx => (mem_seqOfCounts_bounds _ _ hx).1
      cases hq : exactRemQ m w bstar with
      | nil => exact hne hq
      | cons x xs =>
        rw [hq] at h0 hmem
        have hx1 := hmem x (List.mem_cons_self ..)
        simp [countGe, hx1] at h0
    rw [hnil, List.drop_nil]; simp [countGe]
theorem arrowsFam_exactRemQ_shiftFam_blue {N : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S k))
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    (X : Finset (Fin N)) {bstar : ℕ}
    (hodd : K_star.card = 2 * (K_star.card / 2) + 1)
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bstar)
    {c : ℕ} (hc : c ≤ k) :
    let Ks_rest := Ks.erase K_star
    let Δ_rest := (Ks_rest.map (fun K => K.card / 2)).sum + X.card
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    let nc := dropSeqIter n c
    let mc := dropSeqIter m (k - c)
    let mt := exactRemQ mc (K_star.card / 2) bstar
    ArrowsFam H (shiftFam nc mt (d + Δ_rest) (finsetAdd S (achievableSet Ks_rest X)) 0) := by
  intro Ks_rest Δ_rest H nc mc mt p hp
  rcases mem_shiftFam_iff.mp hp with ⟨⟨hne1, hne2⟩, x', hx', c', hc', hp1, hp2⟩
  have hc'0 : c' = 0 := by omega
  subst hc'0
  rcases mem_finsetAdd_iff.mp hx' with ⟨x₀, hx₀S, y, hyA, rfl⟩
  rcases mem_achievableSet_iff.mp hyA with ⟨Ks₁, hKs₁_sub, r₁, hr₁X, rfl⟩
  have hx₀d := hS x₀ hx₀S
  have hnd_rest : Ks_rest.Nodup := hnd.erase K_star
  have htoFin_rest : Ks_rest.toFinset = Ks.toFinset.erase K_star := by
    ext K; simp only [Ks_rest, List.mem_toFinset, Finset.mem_erase, List.Nodup.mem_erase_iff hnd]
  rw [htoFin_rest] at hKs₁_sub
  have hsum_rest : ∑ K ∈ Ks₁, K.card / 2 + ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2 =
      (Ks_rest.map (fun K => K.card / 2)).sum := by
    rw [add_comm, Finset.sum_sdiff hKs₁_sub, ← htoFin_rest, List.sum_toFinset _ hnd_rest]
  set W₁ := ∑ K ∈ Ks₁, K.card / 2
  set W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
  obtain ⟨X₁, hX₁_sub, hX₁_card⟩ := Finset.exists_subset_card_eq hr₁X
  set X₂ := X \ X₁
  have hX₂_card : X₂.card = X.card - r₁ := by rw [Finset.card_sdiff_of_subset hX₁_sub, hX₁_card]
  have hp1_eq : p.1 = (dropSeqIter (n.drop x₀) c).drop (W₁ + r₁) := by
    have hpos_nc : ∀ z ∈ nc.drop (x₀ + (W₁ + r₁)), 1 ≤ z := fun z hz =>
      dropSeqIter_pos n c z (List.mem_of_mem_drop hz)
    rw [hp1, dropSeqIter_zero hpos_nc]
    dsimp only [nc]
    rw [← dropSeqIter_drop_comm hn.2.2 x₀ c, List.drop_drop, add_comm]
  have hp2_eq : p.2 = mt.drop ((d - x₀) + (W₂ + (X.card - r₁))) := by
    have hpos_mt : ∀ z ∈ mt.drop (d + Δ_rest - (x₀ + (W₁ + r₁))), 1 ≤ z := fun z hz =>
      (mem_seqOfCounts_bounds _ _ (List.mem_of_mem_drop hz)).1
    rw [hp2, Nat.sub_zero, dropSeqIter_zero hpos_mt]
    congr 1; dsimp only [Δ_rest]; omega
  set a₀ := dropSeqIter (n.drop x₀) c
  set b₀ := dropSeqIter (m.drop (d - x₀)) (k - c)
  have ha₀_ne : a₀ ≠ [] := by
    intro h; rw [h, List.drop_nil] at hp1_eq; exact hne1 hp1_eq
  have hmt_pos : 1 ≤ exactRemQCount mc (K_star.card / 2) bstar 1 := by
    by_contra h0; push Not at h0
    have hnil : mt = [] := by
      have hcnt0 : countGe mt 1 = 0 := by rw [countGe_exactRemQ mc _ _ le_rfl]; omega
      by_contra hne
      cases hq : mt with
      | nil => exact hne hq
      | cons z zs =>
        have hz1 : 1 ≤ z := (mem_seqOfCounts_bounds _ _ (by
          change z ∈ mt; rw [hq]; exact List.mem_cons_self ..)).1
        rw [hq] at hcnt0; simp [countGe, hz1] at hcnt0
    rw [hnil, List.drop_nil] at hp2_eq; exact hne2 hp2_eq
  have hmc_val : IsValidSeq mc := by
    have hne_mc : mc ≠ [] := by
      intro h; rw [h] at hmt_pos; unfold exactRemQCount at hmt_pos; simp at hmt_pos
    exact ⟨hne_mc, fun z hz => dropSeqIter_pos m (k - c) z hz, dropSeqIter_pairwise hm.2.2 (k - c)⟩
  have hb₀_eq : b₀ = mc.drop (d - x₀) := (dropSeqIter_drop_comm hm.2.2 (d - x₀) (k - c)).symm
  have hmt_val : IsValidSeq mt := isValidSeq_exactRemQ mc (K_star.card / 2) bstar hmt_pos
  have hp2_val : IsValidSeq p.2 := by
    rw [hp2_eq]; exact isValidSeq_drop hmt_val _ (by
      have := List.length_pos_iff.mpr hne2; rw [hp2_eq, List.length_drop] at this; omega)
  have hcnt_le : ∀ v, 1 ≤ v → countGe p.2 v ≤
      exactRemQCount (b₀.drop (W₂ + X₂.card)) (K_star.card / 2) bstar v := fun v hv => by
    rw [hp2_eq]
    have h1 := countGe_drop_exactRemQ_le mc hmc_val (K_star.card / 2) bstar ((d - x₀) + (W₂ + (X.card - r₁))) hv
    have h2 : mc.drop ((d - x₀) + (W₂ + (X.card - r₁))) = b₀.drop (W₂ + X₂.card) := by
      rw [hb₀_eq, List.drop_drop, hX₂_card]
    rwa [h2] at h1
  have hrem_b0_pos : 1 ≤ exactRemQCount (b₀.drop (W₂ + X₂.card)) (K_star.card / 2) bstar 1 := by
    have h1 := hcnt_le 1 le_rfl
    have h2 : countGe p.2 1 = p.2.length := ns_countGe_one_eq_length hp2_val
    have h3 := isValidSeq_length_pos hp2_val
    omega
  have hb₀'_pos : 1 ≤ (b₀.drop (W₂ + X₂.card)).length := by
    by_contra h0; push Not at h0
    have hnil : b₀.drop (W₂ + X₂.card) = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil] at hrem_b0_pos; unfold exactRemQCount at hrem_b0_pos; simp at hrem_b0_pos
  have hb₀_ne : b₀ ≠ [] := by
    intro h; rw [h, List.drop_nil] at hb₀'_pos; simp at hb₀'_pos
  have hmem₀ : (a₀, b₀) ∈ shiftFam n m d S k :=
    mem_shiftFam_iff.mpr ⟨⟨ha₀_ne, hb₀_ne⟩, x₀, hx₀S, c, hc, rfl, rfl⟩
  have ha₀_val : IsValidSeq a₀ := (isValidFam_shiftFam hn hm d S k _ hmem₀).1
  have hb₀_val : IsValidSeq b₀ := (isValidFam_shiftFam hn hm d S k _ hmem₀).2
  set G₁ := deleteVertsEdges G X₁
  have ha₀_r1_pos : 1 ≤ (a₀.drop r₁).length := by
    have h1 := List.length_pos_iff.mpr hne1
    rw [hp1_eq, List.length_drop] at h1; rw [List.length_drop]; omega
  have hArr_G1 : Arrows G₁ (starForestL (a₀.drop r₁)) (starForestL b₀) := by
    intro R₁ hR₁
    let R : SimpleGraph (Fin N) :=
      { Adj := fun u v => G.Adj u v ∧ (R₁.Adj u v ∨ (u ∈ X₁ ∨ v ∈ X₁))
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩⟩
        loopless := ⟨fun u ⟨h1, _⟩ => G.loopless.irrefl u h1⟩ }
    rcases hG (a₀, b₀) hmem₀ R (fun _ _ h => h.1) with ⟨⟨cR⟩⟩ | ⟨⟨cB⟩⟩
    · left
      set J_good := Finset.univ.filter (fun i : Fin a₀.length =>
        ∀ l : Fin a₀[i], R₁.Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩))
      have hbad : (Finset.univ \ J_good).card ≤ X₁.card := by
        refine le_trans (Finset.card_le_card (fun i hi => ?_)) (stars_touching_le_card cR X₁)
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        have hnot : i ∉ J_good := (Finset.mem_sdiff.mp hi).2
        have hex : ∃ l : Fin a₀[i], ¬ R₁.Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) := by
          by_contra hall; push Not at hall; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
        obtain ⟨l, hnl⟩ := hex
        have hRadj : R.Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) := cR.toHom.map_rel (by
          unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
        rcases hRadj.2 with h1 | (h0 | hl)
        · exact absurd h1 hnl
        · exact ⟨0, h0⟩
        · exact ⟨l.succ, hl⟩
      have hJg_card : (a₀.drop r₁).length ≤ J_good.card := by
        have h1 := Finset.card_sdiff_of_subset (Finset.subset_univ J_good)
        rw [Finset.card_univ, Fintype.card_fin] at h1
        rw [List.length_drop]; omega
      exact isContained_drop_of_good_stars ha₀_val cR r₁ J_good hJg_card
        (fun i hi l => (Finset.mem_filter.mp hi).2 l)
    · right
      have hle_B : G \ R ≤ G₁ \ R₁ := fun u v ⟨hGuv, hnotR⟩ => by
        have hnotX₁ : u ∉ X₁ ∧ v ∉ X₁ := ⟨fun hu => hnotR ⟨hGuv, Or.inr (Or.inl hu)⟩,
          fun hv => hnotR ⟨hGuv, Or.inr (Or.inr hv)⟩⟩
        exact ⟨⟨hGuv, hnotX₁.1, hnotX₁.2⟩, fun hR₁uv => hnotR ⟨hGuv, Or.inl hR₁uv⟩⟩
      exact ⟨⟨⟨cB.toHom.toFun, fun hadj => hle_B (cB.toHom.map_rel hadj)⟩, cB.injective⟩⟩
  have hbstar_G1 : ∑ x ∈ K_star, (delIntEdgesList G₁ Ks).degree x ≤ bstar := by
    refine le_trans (Finset.sum_le_sum (fun x _ => ?_)) hbstar
    rw [← (delIntEdgesList G₁ Ks).card_neighborFinset_eq_degree,
        ← (delIntEdgesList G Ks).card_neighborFinset_eq_degree]
    refine Finset.card_le_card (fun y hy => ?_)
    rw [mem_neighborFinset, delIntEdgesList_adj_iff] at hy ⊢
    exact ⟨hy.1.1, hy.2⟩
  have hH_eq : deleteVertsEdges (delIntEdgesList G₁ Ks) X₂ = H := by
    ext u v
    simp only [H, G₁, X₂, deleteVertsEdges, delIntEdgesList_adj_iff, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨⟨hGuv, hu1, hv1⟩, hnotK⟩, hu2, hv2⟩
      exact ⟨⟨hGuv, hnotK⟩, fun huX => hu2 ⟨huX, hu1⟩, fun hvX => hv2 ⟨hvX, hv1⟩⟩
    · rintro ⟨⟨hGuv, hnotK⟩, huX, hvX⟩
      exact ⟨⟨⟨hGuv, fun h => huX (hX₁_sub h), fun h => hvX (hX₁_sub h)⟩, hnotK⟩,
        fun h => huX h.1, fun h => hvX h.1⟩
  have ha₀_r1_val : IsValidSeq (a₀.drop r₁) := isValidSeq_drop ha₀_val r₁ (by
    rw [List.length_drop] at ha₀_r1_pos; omega)
  have hp1_eq' : p.1 = (a₀.drop r₁).drop W₁ := by
    rw [hp1_eq, List.drop_drop]; congr 1; omega
  have ha'_pos' : 1 ≤ ((a₀.drop r₁).drop W₁).length := by
    rw [← hp1_eq']; exact List.length_pos_iff.mpr hne1
  have hres := arrows_exactRemQ_single ha₀_r1_val hb₀_val hArr_G1 hK hKs₁_sub hodd hbstar_G1
    ha'_pos' hb₀'_pos hrem_b0_pos
  rw [hH_eq] at hres
  intro R_H hRH_le
  rcases hres R_H hRH_le with hred | hblue
  · left; rw [← hp1_eq'] at hred; exact hred
  · right
    have hbt_b0_val : IsValidSeq (exactRemQ (b₀.drop (W₂ + X₂.card)) (K_star.card / 2) bstar) :=
      isValidSeq_exactRemQ _ _ _ hrem_b0_pos
    exact starForestL_isContained_of_countGe_le hp2_val hbt_b0_val (fun v hv => by
      rw [countGe_exactRemQ _ _ _ hv]; exact hcnt_le v hv) hblue
end Erdos561
end Mod92
section Mod93
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma gap2Q_antitone (w bstar : ℕ) {u₁ u₂ : ℕ} (hle : u₁ ≤ u₂) :
    gap2Q w bstar u₂ ≤ gap2Q w bstar u₁ := by
  unfold gap2Q
  exact Nat.div_le_div_left (by omega) (by omega)
def exactRemQKCount (b : List ℕ) (w bstar k v : ℕ) : ℕ :=
  (Finset.Icc v (b.headD 0)).sup
    (fun j => countGe b j - if j ≤ k then w else min w (gap2Q w bstar (j - k)))
def exactRemQK (b : List ℕ) (w bstar k : ℕ) : List ℕ :=
  seqOfCounts (b.headD 0) (exactRemQKCount b w bstar k)
lemma exactRemQKCount_antitone (b : List ℕ) (w bstar k : ℕ) {x y : ℕ} (hxy : x ≤ y) :
    exactRemQKCount b w bstar k y ≤ exactRemQKCount b w bstar k x :=
  Finset.sup_mono (Finset.Icc_subset_Icc hxy le_rfl)
lemma exactRemQKCount_gt_head (b : List ℕ) (w bstar k : ℕ) {x : ℕ} (hx : b.headD 0 < x) :
    exactRemQKCount b w bstar k x = 0 := by
  unfold exactRemQKCount
  rw [Finset.Icc_eq_empty (by omega), Finset.sup_empty]; rfl
lemma countGe_exactRemQK (b : List ℕ) (w bstar k : ℕ) {v : ℕ} (hv : 1 ≤ v) :
    countGe (exactRemQK b w bstar k) v = exactRemQKCount b w bstar k v :=
  countGe_seqOfCounts (fun _ _ _ hxy => exactRemQKCount_antitone b w bstar k hxy)
    (fun _ hx => exactRemQKCount_gt_head b w bstar k hx) v hv
lemma isValidSeq_exactRemQK (b : List ℕ) (w bstar k : ℕ)
    (hpos : 1 ≤ exactRemQKCount b w bstar k 1) :
    IsValidSeq (exactRemQK b w bstar k) :=
  isValidSeq_seqOfCounts (fun _ _ _ hxy => exactRemQKCount_antitone b w bstar k hxy)
    (fun _ hx => exactRemQKCount_gt_head b w bstar k hx) hpos
lemma exactRemQKCount_le_countGe (b : List ℕ) (w bstar k v : ℕ) :
    exactRemQKCount b w bstar k v ≤ countGe b v := by
  unfold exactRemQKCount
  refine Finset.sup_le (fun j hj => ?_)
  have hvj : v ≤ j := (Finset.mem_Icc.mp hj).1
  have hmono : countGe b j ≤ countGe b v := by
    rw [countGe_eq_card_fin, countGe_eq_card_fin]
    exact Finset.card_le_card (fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hvj (Finset.mem_filter.mp hi).2⟩)
  omega
lemma exactRemQKCount_ge_sub (b : List ℕ) (w bstar k : ℕ) {v j : ℕ}
    (hvj : v ≤ j) (hj : j ≤ b.headD 0) :
    countGe b j - (if j ≤ k then w else min w (gap2Q w bstar (j - k))) ≤
      exactRemQKCount b w bstar k v :=
  Finset.le_sup (f := fun j => countGe b j - if j ≤ k then w else min w (gap2Q w bstar (j - k)))
    (Finset.mem_Icc.mpr ⟨hvj, hj⟩)
lemma exactRemQKCount_ge_drop (b : List ℕ) (hb : IsValidSeq b) (w bstar k : ℕ) {v : ℕ} :
    countGe (b.drop w) v ≤ exactRemQKCount b w bstar k v := by
  rw [ns_countGe_drop_antitone hb.2.2 w v]
  by_cases hvhead : v ≤ b.headD 0
  · have h1 := exactRemQKCount_ge_sub b w bstar k le_rfl hvhead
    split_ifs at h1
    · exact h1
    · have : min w (gap2Q w bstar (v - k)) ≤ w := Nat.min_le_left ..
      omega
  · have h0 : countGe b v = 0 := by
      rw [countGe_eq_card_fin, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _
      have hi0 : b[i] ≤ b[0]'(isValidSeq_length_pos hb) :=
        isValidSeq_antitone hb (show (⟨0, isValidSeq_length_pos hb⟩ : Fin b.length) ≤ i from
          Fin.mk_le_mk.mpr (Nat.zero_le _))
      have hhd : b.headD 0 = b[0]'(isValidSeq_length_pos hb) := by
        cases b with
        | nil => exact absurd rfl hb.1
        | cons x xs => rfl
      omega
    omega
lemma countGe_dropSeqIter_exactRemQK_le (m : List ℕ) (hm : IsValidSeq m)
    (w bstar k r : ℕ) (hr : r ≤ k) {v : ℕ} (hv : 1 ≤ v) :
    countGe (dropSeqIter (exactRemQK m w bstar k) r) v ≤
      exactRemQCount (dropSeqIter m r) w bstar v := by
  rw [caseII_countGe_dropSeqIter _ r v hv, countGe_exactRemQK m w bstar k (by omega)]
  unfold exactRemQKCount
  refine Finset.sup_le (fun j hj => ?_)
  have hj_lo : v + r ≤ j := (Finset.mem_Icc.mp hj).1
  set j' := j - r
  have hj'1 : 1 ≤ j' := by omega
  have hj'_ge : v ≤ j' := by omega
  have hcg_eq : countGe (dropSeqIter m r) j' = countGe m j := by
    rw [caseII_countGe_dropSeqIter m r j' hj'1]; congr 1; omega
  by_cases hj'_head : j' ≤ (dropSeqIter m r).headD 0
  · have hsub := exactRemQCount_ge_sub (dropSeqIter m r) w bstar hj'_ge hj'_head
    rw [hcg_eq] at hsub
    by_cases hjk : j ≤ k
    · simp only [hjk, ↓reduceIte]
      have : min w (gap2Q w bstar j') ≤ w := Nat.min_le_left ..
      omega
    · simp only [hjk, ↓reduceIte]
      have hq : gap2Q w bstar j' ≤ gap2Q w bstar (j - k) := gap2Q_antitone w bstar (by omega)
      have hmin : min w (gap2Q w bstar j') ≤ min w (gap2Q w bstar (j - k)) :=
        min_le_min_left w hq
      omega
  · have h0 : countGe (dropSeqIter m r) j' = 0 := by
      cases hmr : dropSeqIter m r with
      | nil => simp [countGe]
      | cons hd tl =>
        rw [hmr] at hj'_head
        simp only [List.headD_cons] at hj'_head
        have hanti : (hd :: tl).Pairwise (· ≥ ·) := hmr ▸ dropSeqIter_pairwise hm.2.2 r
        rw [countGe_eq_card_fin, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _
        have hle : (hd :: tl)[i] ≤ hd := by
          rcases i with ⟨idx, hidx⟩
          cases idx with
          | zero => simp
          | succ p => exact (List.pairwise_cons.mp hanti).1 _ (List.getElem_mem _)
        omega
    rw [← hcg_eq, h0]; omega
theorem arrowsFam_exactRemQK_shiftFam_blue {N : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S k))
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    (X : Finset (Fin N)) {bstar : ℕ}
    (hodd : K_star.card = 2 * (K_star.card / 2) + 1)
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bstar) :
    let Ks_rest := Ks.erase K_star
    let Δ_rest := (Ks_rest.map (fun K => K.card / 2)).sum + X.card
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    let mt := exactRemQK m (K_star.card / 2) bstar k
    ArrowsFam H (shiftFam n mt (d + Δ_rest) (finsetAdd S (achievableSet Ks_rest X)) k) := by
  intro Ks_rest Δ_rest H mt p hp
  obtain ⟨⟨hne1, hne2⟩, z, hz, c, hc, hp1, hp2⟩ := mem_shiftFam_iff.mp hp
  have hmt_pos : 1 ≤ exactRemQKCount m (K_star.card / 2) bstar k 1 := by
    by_contra h0; push Not at h0
    have hnil : mt = [] := by
      unfold mt exactRemQK seqOfCounts
      rw [List.flatMap_eq_nil_iff]
      intro i _
      have hi0 : exactRemQKCount m (K_star.card / 2) bstar k (i + 1) = 0 := by
        have := exactRemQKCount_antitone m (K_star.card / 2) bstar k (show 1 ≤ i + 1 by omega)
        omega
      simp [hi0]
    rw [hnil, List.drop_nil] at hp2
    simp [dropSeqIter] at hp2
    exact hne2 hp2
  have hmt_val : IsValidSeq mt := isValidSeq_exactRemQK m (K_star.card / 2) bstar k hmt_pos
  have hp1_val : IsValidSeq p.1 := (isValidFam_shiftFam hn hmt_val (d + Δ_rest) _ k p hp).1
  have hp2_val : IsValidSeq p.2 := (isValidFam_shiftFam hn hmt_val (d + Δ_rest) _ k p hp).2
  have hbase := arrowsFam_exactRemQ_shiftFam_blue hn hm hS hG Ks hnd hK X hodd hbstar hc
  set nc := dropSeqIter n c
  set mc := dropSeqIter m (k - c)
  set bt := exactRemQ mc (K_star.card / 2) bstar
  set q1 := nc.drop z
  set q2 := bt.drop (d + Δ_rest - z)
  have hq1_eq : q1 = p.1 := by
    dsimp only [q1, nc]; rw [hp1, dropSeqIter_drop_comm hn.2.2 z c]
  have hbt_pos : 1 ≤ exactRemQCount mc (K_star.card / 2) bstar 1 := by
    have h1p : 1 ≤ countGe p.2 1 := by
      rw [ns_countGe_one_eq_length hp2_val]; exact isValidSeq_length_pos hp2_val
    have hp2_comm : p.2 = (dropSeqIter mt (k - c)).drop (d + Δ_rest - z) := by
      rw [hp2, dropSeqIter_drop_comm hmt_val.2.2 (d + Δ_rest - z) (k - c)]
    have h1 : countGe p.2 1 ≤ countGe (dropSeqIter mt (k - c)) 1 := by
      rw [hp2_comm, ns_countGe_drop_antitone (dropSeqIter_pairwise hmt_val.2.2 (k - c))]; omega
    have h2 := countGe_dropSeqIter_exactRemQK_le m hm (K_star.card / 2) bstar k (k - c) (by omega) le_rfl
    dsimp only [mt, mc] at h1 ⊢; omega
  have hbt_val : IsValidSeq bt := isValidSeq_exactRemQ mc (K_star.card / 2) bstar hbt_pos
  have hcnt_le : ∀ v, 1 ≤ v → countGe p.2 v ≤ countGe q2 v := by
    intro v hv
    have hp2_comm : p.2 = (dropSeqIter mt (k - c)).drop (d + Δ_rest - z) := by
      rw [hp2, dropSeqIter_drop_comm hmt_val.2.2 (d + Δ_rest - z) (k - c)]
    rw [hp2_comm, ns_countGe_drop_antitone (dropSeqIter_pairwise hmt_val.2.2 (k - c)),
        ns_countGe_drop_antitone hbt_val.2.2]
    rw [countGe_exactRemQ mc (K_star.card / 2) bstar hv]
    have hstep := countGe_dropSeqIter_exactRemQK_le m hm (K_star.card / 2) bstar k (k - c) (by omega) hv
    dsimp only [mt, mc] at hstep ⊢; omega
  have hq2_ne : q2 ≠ [] := by
    intro hnil
    have h1 : 1 ≤ countGe p.2 1 := by rw [ns_countGe_one_eq_length hp2_val]; exact isValidSeq_length_pos hp2_val
    have h2 := hcnt_le 1 le_rfl
    have h3 : countGe q2 1 = 0 := by rw [hnil]; simp [countGe]
    omega
  have hq2_val : IsValidSeq q2 := isValidSeq_drop hbt_val (d + Δ_rest - z) (by
    have hlen : 1 ≤ q2.length := List.length_pos_iff.mpr hq2_ne
    dsimp only [q2] at hlen; rw [List.length_drop] at hlen; omega)
  have hq_mem : (q1, q2) ∈ shiftFam nc bt (d + Δ_rest) (finsetAdd S (achievableSet Ks_rest X)) 0 := by
    rw [mem_shiftFam_iff]
    refine ⟨⟨hq1_eq ▸ hne1, hq2_ne⟩, z, hz, 0, le_rfl, ?_, ?_⟩
    · exact (dropSeqIter_zero (fun y hy => by
        rw [hq1_eq] at hy; exact hp1_val.2.1 y hy)).symm
    · exact (dropSeqIter_zero (fun y hy => hq2_val.2.1 y hy)).symm
  intro R_H hRH_le
  rcases hbase (q1, q2) hq_mem R_H hRH_le with hred | hblue
  · left; rwa [hq1_eq] at hred
  · right; exact starForestL_isContained_of_countGe_le hp2_val hq2_val hcnt_le hblue
theorem arrowsFam_exactRemQK_shiftFam_red {N : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S k))
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    (X : Finset (Fin N)) {bstar : ℕ}
    (hodd : K_star.card = 2 * (K_star.card / 2) + 1)
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bstar) :
    let Ks_rest := Ks.erase K_star
    let Δ_rest := (Ks_rest.map (fun K => K.card / 2)).sum + X.card
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    let nt := exactRemQK n (K_star.card / 2) bstar k
    ArrowsFam H (shiftFam nt m (d + Δ_rest) (finsetAdd S (achievableSet Ks_rest X)) k) := by
  intro Ks_rest Δ_rest H nt
  have hS_sw : ∀ x ∈ S.image (fun y => d - y), x ≤ d := fun x hx => by
    rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩; omega
  have hG_sw : ArrowsFam G (shiftFam m n d (S.image (fun y => d - y)) k) := by
    rw [shiftFam_swap hS]; exact arrowsFam_image_swap hG
  have hres := arrowsFam_exactRemQK_shiftFam_blue hm hn hS_sw hG_sw Ks hnd hK X hodd hbstar
  have hS_rest_le : ∀ z ∈ finsetAdd S (achievableSet Ks_rest X), z ≤ d + Δ_rest := by
    intro z hz
    rcases mem_finsetAdd_iff.mp hz with ⟨x, hx, w, hw, rfl⟩
    have := hS x hx
    have hw_le : w ≤ Δ_rest := achievableSet_le_delta (hnd.erase K_star) hw
    omega
  have hS_sw_eq : (finsetAdd S (achievableSet Ks_rest X)).image (fun z => d + Δ_rest - z) =
      finsetAdd (S.image (fun y => d - y)) (achievableSet Ks_rest X) := by
    ext z
    simp only [Finset.mem_image, mem_finsetAdd_iff]
    constructor
    · rintro ⟨_, ⟨x, hx, w, hw, rfl⟩, rfl⟩
      have hx_le := hS x hx
      have hw_le : w ≤ Δ_rest := achievableSet_le_delta (hnd.erase K_star) hw
      refine ⟨d - x, ⟨x, hx, rfl⟩, Δ_rest - w, ?_, by omega⟩
      rcases mem_achievableSet_iff.mp hw with ⟨Ks₁, hsub₁, r₁, hr₁, rfl⟩
      rw [mem_achievableSet_iff]
      refine ⟨Ks_rest.toFinset \ Ks₁, Finset.sdiff_subset, X.card - r₁, by omega, ?_⟩
      have hsum : ∑ K ∈ Ks₁, K.card / 2 + ∑ K ∈ Ks_rest.toFinset \ Ks₁, K.card / 2 =
          (Ks_rest.map (fun K => K.card / 2)).sum := by
        rw [add_comm, Finset.sum_sdiff hsub₁, List.sum_toFinset _ (hnd.erase K_star)]
      dsimp only [Δ_rest]; omega
    · rintro ⟨_, ⟨x, hx, rfl⟩, w, hw, rfl⟩
      have hx_le := hS x hx
      have hw_le : w ≤ Δ_rest := achievableSet_le_delta (hnd.erase K_star) hw
      rcases mem_achievableSet_iff.mp hw with ⟨Ks₁, hsub₁, r₁, hr₁, rfl⟩
      refine ⟨x + (Δ_rest - ((∑ K ∈ Ks₁, K.card / 2) + r₁)),
        ⟨x, hx, Δ_rest - ((∑ K ∈ Ks₁, K.card / 2) + r₁), ?_, rfl⟩, by omega⟩
      rw [mem_achievableSet_iff]
      refine ⟨Ks_rest.toFinset \ Ks₁, Finset.sdiff_subset, X.card - r₁, by omega, ?_⟩
      have hsum : ∑ K ∈ Ks₁, K.card / 2 + ∑ K ∈ Ks_rest.toFinset \ Ks₁, K.card / 2 =
          (Ks_rest.map (fun K => K.card / 2)).sum := by
        rw [add_comm, Finset.sum_sdiff hsub₁, List.sum_toFinset _ (hnd.erase K_star)]
      dsimp only [Δ_rest]; omega
  have hswap := arrowsFam_image_swap hres
  have hsw2 := shiftFam_swap (n := nt) (m := m) (d := d + Δ_rest) (k := k) hS_rest_le
  rw [hS_sw_eq] at hsw2
  rw [hsw2] at hswap
  have hinv : ((shiftFam nt m (d + Δ_rest) (finsetAdd S (achievableSet Ks_rest X)) k).image
      Prod.swap).image Prod.swap =
      shiftFam nt m (d + Δ_rest) (finsetAdd S (achievableSet Ks_rest X)) k := by
    ext ⟨p1, p2⟩; simp
  rwa [hinv] at hswap
lemma targetLFam_lt_of_deg_lt_ell {N D : ℕ} (hD : 2 ≤ D) {H : SimpleGraph (Fin N)}
    (hH_deg : ∀ v : Fin N, H.degree v ≤ D - 1)
    {F F_sub : Finset (List ℕ × List ℕ)} (hF : IsValidFam F) (hFsub : IsValidFam F_sub)
    (hH : ArrowsFam H F_sub) (hell : ellFam F 2 = D + 1)
    (hle : ∀ h, 1 ≤ h → layerW F_sub h ≤ layerW F h) :
    targetLFam F_sub < targetLFam F := by
  have hell_sub : ellFam F_sub 2 ≤ D := by
    by_contra hgt; push Not at hgt
    have hne : F_sub.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have : ellFam F_sub 2 = 0 := by rw [hemp]; simp [ellFam]
      omega
    obtain ⟨⟨a, b⟩, hmem, hpmax⟩ := Finset.exists_mem_eq_sup F_sub hne (fun p => ellPair p.1 p.2 2)
    have h2 : D + 1 ≤ ellPair a b 2 := by
      have : ellFam F_sub 2 = ellPair a b 2 := by unfold ellFam; exact hpmax
      omega
    have ha : IsValidSeq a := (hFsub (a, b) hmem).1
    have hb : IsValidSeq b := (hFsub (a, b) hmem).2
    have ha0 := isValidSeq_length_pos ha; have hb0 := isValidSeq_length_pos hb
    have hsum_ge : D + 2 ≤ a[0]'ha0 + b[0]'hb0 := by
      have hle_ep : ellPair a b 2 ≤ a[0]'ha0 + b[0]'hb0 - 1 := by
        unfold ellPair
        refine Finset.sup_le (fun q _ => ?_)
        have haq : a[q.1] ≤ a[0]'ha0 :=
          isValidSeq_antitone ha (show (⟨0, ha0⟩ : Fin a.length) ≤ q.1 from Fin.mk_le_mk.mpr (Nat.zero_le _))
        have hbq : b[q.2] ≤ b[0]'hb0 :=
          isValidSeq_antitone hb (show (⟨0, hb0⟩ : Fin b.length) ≤ q.2 from Fin.mk_le_mk.mpr (Nat.zero_le _))
        dsimp only; omega
      omega
    have ha1 : 1 ≤ a[0]'ha0 := isValidSeq_pos ha ⟨0, ha0⟩
    have hb1 : 1 ≤ b[0]'hb0 := isValidSeq_pos hb ⟨0, hb0⟩
    have hnoCol := not_hasABColoring_of_arrows_heads (α := a[0]'ha0 - 1) (β := b[0]'hb0 - 1)
      ha hb (hH (a, b) hmem) (by omega) (by omega)
    have hcol : HasABColoring H (a[0]'ha0 - 1) (b[0]'hb0 - 1) :=
      hasABColoring_of_deg_lt_add (fun v => by have := hH_deg v; omega)
    exact hnoCol hcol
  rw [targetLFam_eq_sum_layerW hFsub, targetLFam_eq_sum_layerW hF, hell]
  have hsub_le : ∑ h ∈ Finset.Icc 1 (ellFam F_sub 2), layerW F_sub h ≤
      ∑ h ∈ Finset.Icc 1 D, layerW F h := by
    calc ∑ h ∈ Finset.Icc 1 (ellFam F_sub 2), layerW F_sub h
        ≤ ∑ h ∈ Finset.Icc 1 (ellFam F_sub 2), layerW F h :=
          Finset.sum_le_sum (fun h hh => hle h (Finset.mem_Icc.mp hh).1)
      _ ≤ ∑ h ∈ Finset.Icc 1 D, layerW F h :=
          Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hell_sub)
  have hsplit : ∑ h ∈ Finset.Icc 1 (D + 1), layerW F h =
      (∑ h ∈ Finset.Icc 1 D, layerW F h) + layerW F (D + 1) := by
    have hI : Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) := by
      ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI, Finset.sum_insert (by simp), add_comm]
  have hW_pos : 1 ≤ layerW F (D + 1) := by
    have hne : F.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have : ellFam F 2 = 0 := by rw [hemp]; simp [ellFam]
      omega
    have hlen2 : 2 ≤ lenFam F + 1 := by
      obtain ⟨p, hp⟩ := hne
      have h1 := isValidSeq_length_pos (hF p hp).1
      have h2 := isValidSeq_length_pos (hF p hp).2
      have hle_l : p.1.length + p.2.length - 1 ≤ lenFam F :=
        Finset.le_sup (f := fun q : List ℕ × List ℕ => q.1.length + q.2.length - 1) hp
      omega
    unfold layerW
    exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hlen2⟩, by omega⟩⟩
  omega
end Erdos561
end Mod93
section Mod94
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma arrows_deleteVertsEdges_right {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (_ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    (X : Finset (Fin N)) (hXb : X.card < b.length) :
    Arrows (deleteVertsEdges G X) (starForestL a) (starForestL (b.drop X.card)) := by
  intro R₁ hR₁_le
  have hR₁_leG : R₁ ≤ G := fun u v h => (hR₁_le h).1
  rcases hArr R₁ hR₁_leG with hred | hblue
  · exact Or.inl hred
  · right
    obtain ⟨cB⟩ := hblue
    let B := G \ R₁
    let J_good := Finset.univ.filter (fun i : Fin b.length =>
      ∀ l : Fin (b[i] + 1), cB ⟨i, l⟩ ∉ X)
    let J_bad := Finset.univ \ J_good
    have hJbad_sub : J_bad ⊆ Finset.univ.filter (fun i : Fin b.length =>
        ∃ l : Fin (b[i] + 1), cB ⟨i, l⟩ ∈ X) := by
      intro i hi
      have hnot := (Finset.mem_sdiff.mp hi).2
      have hex : ∃ l : Fin (b[i] + 1), cB ⟨i, l⟩ ∈ X := by
        by_contra hall; push Not at hall
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex⟩
    have hJbad_le : J_bad.card ≤ X.card :=
      le_trans (Finset.card_le_card hJbad_sub) (stars_touching_le_card cB X)
    have hJg_card : (b.drop X.card).length ≤ J_good.card := by
      have h1 : J_bad.card + J_good.card = b.length := by
        simpa [J_bad] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J_good)
      rw [List.length_drop]; omega
    exact isContained_drop_of_good_stars hb cB X.card J_good hJg_card (fun i hi l => by
      have hBadj : B.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) :=
        cB.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
      have h0X : cB ⟨i, 0⟩ ∉ X := (Finset.mem_filter.mp hi).2 0
      have hlX : cB ⟨i, l.succ⟩ ∉ X := (Finset.mem_filter.mp hi).2 l.succ
      exact ⟨⟨hBadj.1, h0X, hlX⟩, hBadj.2⟩)
private lemma delIntEdgesList_deleteVertsEdges_eq {N : ℕ} (G : SimpleGraph (Fin N))
    (Ks : List (Finset (Fin N))) (X : Finset (Fin N)) :
    delIntEdgesList (deleteVertsEdges G X) Ks = deleteVertsEdges (delIntEdgesList G Ks) X := by
  ext u v
  simp only [delIntEdgesList_adj_iff, deleteVertsEdges]
  tauto
private lemma degree_delIntEdgesList_deleteVertsEdges_le {N : ℕ} (G : SimpleGraph (Fin N))
    (Ks : List (Finset (Fin N))) (X : Finset (Fin N)) (v : Fin N) :
    (delIntEdgesList (deleteVertsEdges G X) Ks).degree v ≤ (delIntEdgesList G Ks).degree v := by
  rw [← (delIntEdgesList (deleteVertsEdges G X) Ks).card_neighborFinset_eq_degree,
      ← (delIntEdgesList G Ks).card_neighborFinset_eq_degree]
  refine Finset.card_le_card (fun w hw => ?_)
  rw [mem_neighborFinset, delIntEdgesList_adj_iff] at hw ⊢
  exact ⟨hw.1.1, hw.2⟩
theorem caseII_u43_m_obstruction_symm {N : ℕ} {G : SimpleGraph (Fin N)}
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
    a'.length + countGe b' h ≤ starPackCap a' K_star.card + 1 + tauAB H 0 (h - 1) := by
  intro W₁ W₂ a' b' H
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  have hb'_pos : 1 ≤ b'.length := by
    have h1 : countGe b' h ≤ b'.length := by
      rw [countGe_eq_card_fin]
      simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin b'.length => h ≤ b'[i]))
    have h2 : 1 ≤ countGe b' h := hb'_h
    omega
  have hXb : X.card < b.length := by
    dsimp only [b'] at hb'_pos; rw [List.length_drop] at hb'_pos; omega
  set G₁ := deleteVertsEdges G X
  set b₁ := b.drop X.card
  have hb₁_val : IsValidSeq b₁ := isValidSeq_drop hb X.card hXb
  have hArr1 : Arrows G₁ (starForestL b₁) (starForestL a) :=
    arrows_symm (arrows_deleteVertsEdges_right ha hb hArr X hXb)
  have hsdiff : (Ks.toFinset.erase K_star) \ Ks₂ = Ks₁ := Finset.sdiff_sdiff_eq_self hKs₁
  have hb₁_drop : b₁.drop (∑ K ∈ Ks₂, K.card / 2) = b' := by
    dsimp only [b₁, b', W₂, Ks₂]; rw [List.drop_drop, add_comm]
  have hres := u43_m_obstruction hb₁_val ha hArr1 hK (Ks₁ := Ks₂) Finset.sdiff_subset
    (X := ∅) hh (by rw [hb₁_drop]; exact hb'_h) (by rw [hsdiff]; simpa using hnot)
  have hH_eq : deleteVertsEdges (delIntEdgesList G₁ Ks) ∅ = H := by
    rw [delIntEdgesList_deleteVertsEdges_eq]
    ext u v; simp [H, deleteVertsEdges]
  dsimp only at hres
  rw [hsdiff, hb₁_drop, hH_eq, Finset.card_empty, add_zero, tauAB_comm] at hres
  change a'.length + countGe b' h ≤ starPackCap a' K_star.card + 1 + tauAB H 0 (h - 1)
  change countGe b' h + a'.length ≤ starPackCap a' K_star.card + 1 + tauAB H 0 (h - 1) at hres
  omega
theorem caseII_lemma43_q_obstruction_symm {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)} {bstar u v : ℕ}
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bstar)
    (hu : 1 ≤ u) (hv : 2 ≤ v)
    (ha'_u : 1 ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) u)
    (hgt : gap2Q (K_star.card / 2) bstar v <
      countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) v) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    countGe a' u + countGe b' v ≤ gap2Q (K_star.card / 2) bstar v + 1 + tauAB H (u - 1) (v - 1) := by
  intro W₁ W₂ a' b' H
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  have hb'_pos : 1 ≤ b'.length := by
    have h1 : countGe b' v ≤ b'.length := by
      rw [countGe_eq_card_fin]
      simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin b'.length => v ≤ b'[i]))
    have h2 : gap2Q (K_star.card / 2) bstar v < countGe b' v := hgt
    omega
  have hXb : X.card < b.length := by
    dsimp only [b'] at hb'_pos; rw [List.length_drop] at hb'_pos; omega
  set G₁ := deleteVertsEdges G X
  set b₁ := b.drop X.card
  have hb₁_val : IsValidSeq b₁ := isValidSeq_drop hb X.card hXb
  have hArr1 : Arrows G₁ (starForestL b₁) (starForestL a) :=
    arrows_symm (arrows_deleteVertsEdges_right ha hb hArr X hXb)
  have hsdiff : (Ks.toFinset.erase K_star) \ Ks₂ = Ks₁ := Finset.sdiff_sdiff_eq_self hKs₁
  have hb₁_drop : b₁.drop (∑ K ∈ Ks₂, K.card / 2) = b' := by
    dsimp only [b₁, b', W₂, Ks₂]; rw [List.drop_drop, add_comm]
  have hbstar1 : ∑ x ∈ K_star, (delIntEdgesList G₁ Ks).degree x ≤ bstar :=
    le_trans (Finset.sum_le_sum (fun x _ => degree_delIntEdgesList_deleteVertsEdges_le G Ks X x)) hbstar
  have hres := lemma43_q_obstruction hb₁_val ha hArr1 hK (Ks₁ := Ks₂) Finset.sdiff_subset
    (X := ∅) hbstar1 hv hu (by rw [hb₁_drop]; exact hgt) (by rw [hsdiff]; simpa using ha'_u)
  have hH_eq : deleteVertsEdges (delIntEdgesList G₁ Ks) ∅ = H := by
    rw [delIntEdgesList_deleteVertsEdges_eq]
    ext x y; simp [H, deleteVertsEdges]
  dsimp only at hres
  rw [hsdiff, hb₁_drop, hH_eq, Finset.card_empty, add_zero, tauAB_comm] at hres
  change countGe b' v + countGe a' u ≤ gap2Q (K_star.card / 2) bstar v + 1 + tauAB H (u - 1) (v - 1) at hres
  omega
theorem caseII_iso_tau_bound_symm {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)} {h : ℕ} (hh : 2 ≤ h)
    (hb'_pos : 1 ≤ (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hfit : excessSum (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) +
      2 * (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length ≤ K_star.card) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    let p_b := K_star.card + 1 - (excessSum b' + 2 * b'.length)
    countGe a' h ≤ p_b + tauAB H (h - 1) 0 := by
  intro W₁ W₂ a' b' H p_b
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  have hXb : X.card < b.length := by
    have h1 : 1 ≤ b'.length := hb'_pos
    dsimp only [b'] at h1; rw [List.length_drop] at h1; omega
  set G₁ := deleteVertsEdges G X
  set b₁ := b.drop X.card
  have hb₁_val : IsValidSeq b₁ := isValidSeq_drop hb X.card hXb
  have hArr1 : Arrows G₁ (starForestL b₁) (starForestL a) :=
    arrows_symm (arrows_deleteVertsEdges_right ha hb hArr X hXb)
  have hsdiff : (Ks.toFinset.erase K_star) \ Ks₂ = Ks₁ := Finset.sdiff_sdiff_eq_self hKs₁
  have hb₁_drop : b₁.drop (∑ K ∈ Ks₂, K.card / 2) = b' := by
    dsimp only [b₁, b', W₂, Ks₂]; rw [List.drop_drop, add_comm]
  have hres := iso_tau_bound hb₁_val ha hArr1 hK (Ks₁ := Ks₂) Finset.sdiff_subset
    (X := ∅) hh (by rw [hb₁_drop]; exact hb'_pos) (by rw [hb₁_drop]; exact hfit)
  have hH_eq : deleteVertsEdges (delIntEdgesList G₁ Ks) ∅ = H := by
    rw [delIntEdgesList_deleteVertsEdges_eq]
    ext x y; simp [H, deleteVertsEdges]
  dsimp only at hres
  rw [hsdiff, hb₁_drop, hH_eq, Finset.card_empty, add_zero, tauAB_comm] at hres
  exact hres
lemma gap2Q_lt_w {w bstar u : ℕ} (hw : 3 ≤ w) (hb : 3 * bstar < 2 * w) (hu : 2 ≤ u) :
    gap2Q w bstar u + 1 ≤ w := by
  have h1 : (u + 1) * gap2Q w bstar u ≤ 2 * w + 1 + bstar := by
    unfold gap2Q; rw [mul_comm]; exact Nat.div_mul_le_self (2 * w + 1 + bstar) (u + 1)
  have h2 : 3 * gap2Q w bstar u ≤ (u + 1) * gap2Q w bstar u :=
    Nat.mul_le_mul_right _ (by omega)
  omega
lemma layerW_exactRemQK_blue_le {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d k Δ_rest w bstar : ℕ} {S S_rest : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hS_rest : ∀ z ∈ S_rest, ∃ x ∈ S, x ≤ z ∧ z - x ≤ Δ_rest)
    (hmt_pos : 1 ≤ exactRemQKCount m w bstar k 1)
    {h : ℕ} (hh : 1 ≤ h) :
    layerW (shiftFam n (exactRemQK m w bstar k) (d + Δ_rest) S_rest k) h ≤
      layerW (shiftFam n m d S k) h := by
  set mt := exactRemQK m w bstar k
  have hmt_val : IsValidSeq mt := isValidSeq_exactRemQK m w bstar k hmt_pos
  have hF_val := isValidFam_shiftFam hn hm d S k
  have hFrem_val := isValidFam_shiftFam hn hmt_val (d + Δ_rest) S_rest k
  rw [layerW_eq_sup_singleton hFrem_val h hh]
  refine Finset.sup_le (fun ⟨p1, p2⟩ hp => ?_)
  by_cases h0 : layerW ({(p1, p2)} : Finset (List ℕ × List ℕ)) h = 0
  · omega
  have hp_pos : 1 ≤ layerW ({(p1, p2)} : Finset (List ℕ × List ℕ)) h := by omega
  obtain ⟨u, v, hu1, hv1, huv, hAu, hBv, hWeq⟩ :=
    layerW_singleton_achieved (hFrem_val (p1, p2) hp).1 (hFrem_val (p1, p2) hp).2 (h := h) hh hp_pos
  dsimp only at hAu hBv hWeq
  obtain ⟨_, z, hz, c, hc, hp1, hp2⟩ := mem_shiftFam_iff.mp hp
  dsimp only at hp1 hp2
  obtain ⟨x, hxS, hxz, hzx⟩ := hS_rest z hz
  have hxd := hS x hxS
  set a0 := dropSeqIter (n.drop x) c
  set b0 := dropSeqIter (m.drop (d - x)) (k - c)
  have hle_a : countGe p1 u ≤ countGe a0 u := by
    rw [hp1, caseII_countGe_dropSeqIter _ c u hu1, caseII_countGe_dropSeqIter _ c u hu1,
        ns_countGe_drop_antitone hn.2.2, ns_countGe_drop_antitone hn.2.2]
    omega
  have hle_b : countGe p2 v ≤ countGe b0 v := by
    rw [hp2, caseII_countGe_dropSeqIter _ (k - c) v hv1, caseII_countGe_dropSeqIter _ (k - c) v hv1,
        ns_countGe_drop_antitone hmt_val.2.2, ns_countGe_drop_antitone hm.2.2,
        countGe_exactRemQK m w bstar k (by omega)]
    have hle1 := exactRemQKCount_le_countGe m w bstar k (v + (k - c))
    omega
  have ha0_ne : a0 ≠ [] := by
    intro hnil; have : countGe a0 u = 0 := by rw [hnil]; simp [countGe]
    omega
  have hb0_ne : b0 ≠ [] := by
    intro hnil; have : countGe b0 v = 0 := by rw [hnil]; simp [countGe]
    omega
  have hmem0 : (a0, b0) ∈ shiftFam n m d S k := by
    rw [mem_shiftFam_iff]; exact ⟨⟨ha0_ne, hb0_ne⟩, x, hxS, c, hc, rfl, rfl⟩
  rw [hWeq, layerW_eq_sup_singleton hF_val h hh]
  refine le_trans ?_ (Finset.le_sup (f := fun q => layerW ({q} : Finset (List ℕ × List ℕ)) h) hmem0)
  have hge := layerW_singleton_ge_of_countGe (hF_val (a0, b0) hmem0).1 (hF_val (a0, b0) hmem0).2
    (show 1 ≤ countGe a0 u by omega) (show 1 ≤ countGe b0 v by omega)
  dsimp only at hge
  have huv' : u + v - 1 = h := by omega
  rw [huv'] at hge; omega
end Erdos561
end Mod94
section Mod95
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
def subGraphK_p {N : ℕ} (R : SimpleGraph (Fin N)) (Ks₁ : Finset (Finset (Fin N))) :
    SimpleGraph (Fin N) where
  Adj x y := R.Adj x y ∧ ∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K
  symm := ⟨fun _ _ ⟨h1, K, hK, hx, hy⟩ => ⟨h1.symm, K, hK, hy, hx⟩⟩
  loopless := ⟨fun x h => R.loopless.irrefl x h.1⟩
private lemma copy_leaf_inj_p {N : ℕ} {G : SimpleGraph (Fin N)} {a : List ℕ}
    (c : (starForestL a).Copy G) (i : Fin a.length) :
    Function.Injective (fun l : Fin a[i] => c ⟨i, l.succ⟩) := fun _ _ heq =>
  Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective heq)).2)
lemma exists_subset_rem_sum_le {α : Type*} [DecidableEq α] (K : Finset α) (f : α → ℕ)
    {t : ℕ} (ht : t ≤ K.card) :
    ∃ U ⊆ K, U.card = t ∧ ∑ x ∈ K \ U, f x ≤ (∑ x ∈ K, f x) - t := by
  have hne : (K.powersetCard t).Nonempty := by
    obtain ⟨U₀, hsub, hcard⟩ := Finset.exists_subset_card_eq ht
    exact ⟨U₀, Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩⟩
  obtain ⟨U, hUmem, hUmax⟩ := Finset.exists_max_image (K.powersetCard t) (fun S => ∑ x ∈ S, f x) hne
  rcases Finset.mem_powersetCard.mp hUmem with ⟨hUK, hUcard⟩
  refine ⟨U, hUK, hUcard, ?_⟩
  by_cases hall0 : ∀ y ∈ K \ U, f y = 0
  · rw [Finset.sum_eq_zero hall0]; exact Nat.zero_le _
  · push Not at hall0
    obtain ⟨y₀, hy₀mem, hy₀ne⟩ := hall0
    have hy₀K : y₀ ∈ K := (Finset.mem_sdiff.mp hy₀mem).1
    have hy₀notU : y₀ ∉ U := (Finset.mem_sdiff.mp hy₀mem).2
    have hUpos : ∀ x ∈ U, 1 ≤ f x := by
      intro x hx
      by_contra hlt; push Not at hlt
      let U' := insert y₀ (U.erase x)
      have hy₀notEr : y₀ ∉ U.erase x := fun h => hy₀notU (Finset.mem_of_mem_erase h)
      have hU'mem : U' ∈ K.powersetCard t := by
        refine Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hy₀K (Subset.trans (Finset.erase_subset ..) hUK), ?_⟩
        rw [Finset.card_insert_of_notMem hy₀notEr, Finset.card_erase_of_mem hx]
        have hpos : 1 ≤ U.card := Finset.card_pos.mpr ⟨x, hx⟩
        omega
      have hle := hUmax U' hU'mem
      have hsum_U' : ∑ z ∈ U', f z = f y₀ + ∑ z ∈ U.erase x, f z :=
        Finset.sum_insert hy₀notEr
      have hsum_U : f x + ∑ z ∈ U.erase x, f z = ∑ z ∈ U, f z :=
        Finset.add_sum_erase U f hx
      omega
    have ht_le_sum : t ≤ ∑ x ∈ U, f x := by
      calc t = ∑ _x ∈ U, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one, hUcard]
        _ ≤ ∑ x ∈ U, f x := Finset.sum_le_sum hUpos
    have hsplit : (∑ x ∈ K \ U, f x) + ∑ x ∈ U, f x = ∑ x ∈ K, f x := Finset.sum_sdiff hUK
    omega
set_option maxHeartbeats 400000 in
theorem split_pack_of_coloring {N u v t : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X U : Finset (Fin N)} {R₀ : SimpleGraph (Fin N)} {B_rem : ℕ}
    (hR₀deg : ∀ x, R₀.degree x ≤ u - 1)
    (hB₀deg : ∀ x, (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U \ R₀).degree x ≤ v - 1)
    (remaining : (∑ x ∈ K_star, R₀.degree x) - t ≤ B_rem)
    (hu : 2 ≤ u) (hv : 1 ≤ v) (ht_le : t ≤ K_star.card)
    (hgt_a : starPackCapGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) u
        (K_star.card - t + B_rem) <
      countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) u)
    (hgt_b : t < countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) v) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    countGe a' u + countGe b' v ≤
      starPackCapGe a' u (K_star.card - t + B_rem) + t + 1 + U.card := by
  intro W₁ W₂ a' b'
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  let mR := starPackCapGe a' u (K_star.card - t + B_rem)
  by_contra hbig; push Not at hbig
  set B₀ := deleteVertsEdges H U \ R₀
  obtain ⟨U_K, hUK_sub, hUK_card, hKred_deg⟩ :=
    exists_subset_rem_sum_le K_star (fun x => R₀.degree x) ht_le
  set K_red := K_star \ U_K
  have hKred_card : K_red.card = K_star.card - t := by
    rw [Finset.card_sdiff_of_subset hUK_sub, hUK_card]
  obtain ⟨U_R, hUR_sub, hUR_card⟩ :=
    Finset.exists_subset_card_eq (Nat.min_le_left U.card (countGe a' u - 1 - mR))
  set U_B := U \ U_R
  have hUB_card : U_B.card ≤ countGe b' v - 1 - t := by
    rw [Finset.card_sdiff_of_subset hUR_sub, hUR_card]; dsimp only [mR] at hbig ⊢; omega
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => G.Adj x y ∧
        ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_red ∧ y ∈ K_red) ∨
         (H.Adj x y ∧ (x ∈ U_R ∨ y ∈ U_R)) ∨ R₀.Adj x y)
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
        rcases h2 with ⟨C, hC, hx, hy⟩ | ⟨hx, hy⟩ | ⟨hH, hU⟩ | hR
        · exact Or.inl ⟨C, hC, hy, hx⟩
        · exact Or.inr (Or.inl ⟨hy, hx⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hH.symm, hU.symm⟩))
        · exact Or.inr (Or.inr (Or.inr hR.symm))⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  have hRle : R ≤ G := fun _ _ h => h.1
  rcases hArr R hRle with hred | hblue
  · obtain ⟨c⟩ := hred
    let RK₁ := subGraphK_p R Ks₁
    let I_K₁ := Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin a[i], RK₁.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    let I_UR := Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin (a[i] + 1), c ⟨i, l⟩ ∈ U_R)
    have hIK₁_le : I_K₁.card ≤ W₁ := by
      convert star_absorb_le_half_sum (R_K := RK₁) c (fun _ _ h => h.2)
    have hIUR_le : I_UR.card ≤ U_R.card := stars_touching_le_card c U_R
    let Big := Finset.univ.filter (fun i : Fin a.length => u ≤ a[i])
    let J := Big \ (I_K₁ ∪ I_UR)
    have hJ_ctr : ∀ i ∈ J, c ⟨i, 0⟩ ∈ K_red := by
      intro i hi
      have hBig := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
      have hnotK₁ : i ∉ I_K₁ := fun h1 => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ h1)
      have hnotUR : i ∉ I_UR := fun h1 => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ h1)
      by_contra hnotK
      have hsub : (Finset.univ : Finset (Fin a[i])).image (fun l => c ⟨i, l.succ⟩) ⊆
          R₀.neighborFinset (c ⟨i, 0⟩) := by
        intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
        rw [mem_neighborFinset]
        have hRadj : R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
          c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
        rcases hRadj.2 with hK1 | hKr | ⟨_, hUR⟩ | hR0
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hRadj, hK1⟩) hnotK₁
        · exact absurd hKr.1 hnotK
        · rcases hUR with hx | hy
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, hx⟩) hnotUR
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, hy⟩) hnotUR
        · exact hR0
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (copy_leaf_inj_p c i),
          Finset.card_univ, Fintype.card_fin, R₀.card_neighborFinset_eq_degree] at hc
      have := hR₀deg (c ⟨i, 0⟩); omega
    let V_in : Fin a.length → Finset (Fin N) := fun i =>
      insert (c ⟨i, 0⟩) (((Finset.univ : Finset (Fin a[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K_red)).image (fun l => c ⟨i, l.succ⟩))
    let E_out : Fin a.length → Finset (Fin N) := fun i =>
      ((Finset.univ : Finset (Fin a[i])).filter (fun l => c ⟨i, l.succ⟩ ∉ K_red)).image (fun l => c ⟨i, l.succ⟩)
    have hVin_sub : J.biUnion V_in ⊆ K_red := by
      intro x hx; rcases Finset.mem_biUnion.mp hx with ⟨i, hiJ, hxi⟩
      rcases Finset.mem_insert.mp hxi with rfl | h2
      · exact hJ_ctr i hiJ
      · rcases Finset.mem_image.mp h2 with ⟨l, hl, rfl⟩; exact (Finset.mem_filter.mp hl).2
    have hVin_disj : (J : Set (Fin a.length)).PairwiseDisjoint V_in := by
      intro i₁ _ i₂ _ hne; change Disjoint (V_in i₁) (V_in i₂)
      rw [Finset.disjoint_left]; intro x h1 h2
      have hg : ∀ i, x ∈ V_in i → ∃ l : Fin (a[i] + 1), c ⟨i, l⟩ = x := fun i hx => by
        rcases Finset.mem_insert.mp hx with rfl | h'
        · exact ⟨0, rfl⟩
        · rcases Finset.mem_image.mp h' with ⟨l, _, rfl⟩; exact ⟨l.succ, rfl⟩
      obtain ⟨l₁, hl₁⟩ := hg i₁ h1; obtain ⟨l₂, hl₂⟩ := hg i₂ h2
      exact hne (congrArg Sigma.fst (c.injective (hl₁.trans hl₂.symm)))
    have hEout_le : ∀ i ∈ J, (E_out i).card ≤ R₀.degree (c ⟨i, 0⟩) := by
      intro i hiJ
      have hnotK₁ : i ∉ I_K₁ := fun h1 => (Finset.mem_sdiff.mp hiJ).2 (Finset.mem_union_left _ h1)
      have hnotUR : i ∉ I_UR := fun h1 => (Finset.mem_sdiff.mp hiJ).2 (Finset.mem_union_right _ h1)
      rw [← R₀.card_neighborFinset_eq_degree]
      refine Finset.card_le_card (fun w hw => ?_)
      rcases Finset.mem_image.mp hw with ⟨l, hl, rfl⟩
      rw [mem_neighborFinset]
      have hRadj : R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
        c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
      rcases hRadj.2 with hK1 | hKr | ⟨_, hUR⟩ | hR0
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hRadj, hK1⟩) hnotK₁
      · exact absurd hKr.2 (Finset.mem_filter.mp hl).2
      · rcases hUR with hx | hy
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, hx⟩) hnotUR
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, hy⟩) hnotUR
      · exact hR0
    have hsum_in : ∑ i ∈ J, (V_in i).card ≤ K_star.card - t := by
      rw [← hKred_card, ← Finset.card_biUnion hVin_disj]; exact Finset.card_le_card hVin_sub
    have hsum_out : ∑ i ∈ J, (E_out i).card ≤ B_rem := by
      calc ∑ i ∈ J, (E_out i).card
          ≤ ∑ i ∈ J, R₀.degree (c ⟨i, 0⟩) := Finset.sum_le_sum hEout_le
        _ = ∑ x ∈ J.image (fun i => c ⟨i, 0⟩), R₀.degree x := by
            rw [Finset.sum_image (f := fun x => R₀.degree x)
              (g := fun i : Fin a.length => c ⟨i, 0⟩) (fun _ _ _ _ h => congrArg Sigma.fst (c.injective h))]
        _ ≤ ∑ x ∈ K_red, R₀.degree x :=
            Finset.sum_le_sum_of_subset (fun x hx => by
              rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩; exact hJ_ctr i hi)
        _ ≤ B_rem := hKred_deg.trans remaining
    have hper_star : ∀ i ∈ J, a[i] + 1 ≤ (V_in i).card + (E_out i).card := by
      intro i _
      have hnot0 : c ⟨i, 0⟩ ∉ ((Finset.univ : Finset (Fin a[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K_red)).image
          (fun l => c ⟨i, l.succ⟩) := by
        intro hm; rcases Finset.mem_image.mp hm with ⟨l, _, heq⟩
        have h2 := eq_of_heq (Sigma.ext_iff.mp (c.injective heq)).2; simp [Fin.ext_iff] at h2
      dsimp only [V_in, E_out]
      rw [Finset.card_insert_of_notMem hnot0,
          Finset.card_image_of_injective _ (copy_leaf_inj_p c i),
          Finset.card_image_of_injective _ (copy_leaf_inj_p c i)]
      have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin a[i])))
        (p := fun l : Fin a[i] => c ⟨i, l.succ⟩ ∈ K_red)
      rw [Finset.card_univ, Fintype.card_fin] at hpart; omega
    have hsum_J : ∑ i ∈ J, (a[i] + 1) ≤ K_star.card - t + B_rem := by
      calc ∑ i ∈ J, (a[i] + 1)
          ≤ ∑ i ∈ J, ((V_in i).card + (E_out i).card) := Finset.sum_le_sum hper_star
        _ = (∑ i ∈ J, (V_in i).card) + ∑ i ∈ J, (E_out i).card := Finset.sum_add_distrib
        _ ≤ K_star.card - t + B_rem := Nat.add_le_add hsum_in hsum_out
    have hBig_card : Big.card = countGe a u := (countGe_eq_card_fin a u).symm
    have hcg_a' : countGe a' u = countGe a u - W₁ := ns_countGe_drop_antitone ha.2.2 W₁ u
    have hJ_ge : countGe a' u - U_R.card ≤ J.card := by
      have h1 : Big.card ≤ J.card + (I_K₁ ∪ I_UR).card := by
        have hsub : Big ⊆ J ∪ (I_K₁ ∪ I_UR) := fun x hx => by
          by_cases h : x ∈ I_K₁ ∪ I_UR
          · exact Finset.mem_union_right _ h
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
        exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le ..)
      have h2 : (I_K₁ ∪ I_UR).card ≤ I_K₁.card + I_UR.card := Finset.card_union_le ..
      omega
    have hJ_pack_a : J.card ≤ starPackCapGe a u (K_star.card - t + B_rem) :=
      card_le_starPackCapGe_of_sum_le ha.2.2
        (fun i hi => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2) hsum_J
    have hUR_le : U_R.card ≤ countGe a' u - 1 - mR := by rw [hUR_card]; exact Nat.min_le_right ..
    have hgt_a' : mR < countGe a' u := hgt_a
    have hpack_le : starPackCapGe a u (K_star.card - t + B_rem) ≤ mR :=
      starPackCapGe_le_of_drop ha.2.2 hgt_a'
    omega
  · obtain ⟨c⟩ := hblue
    let BK₂ := subGraphK_p (G \ R) Ks₂
    let I_K₂ := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin b[i], BK₂.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    let I_X := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ X)
    let I_UK := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ U_K)
    let I_UB := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ U_B)
    have hIK₂_le : I_K₂.card ≤ W₂ := by
      convert star_absorb_le_half_sum (R_K := BK₂) c (fun _ _ h => h.2)
    have hIX_le : I_X.card ≤ X.card := stars_touching_le_card c X
    have hIUK_le : I_UK.card ≤ U_K.card := stars_touching_le_card c U_K
    have hIUB_le : I_UB.card ≤ U_B.card := stars_touching_le_card c U_B
    let BigB := Finset.univ.filter (fun i : Fin b.length => v ≤ b[i])
    have hBigB_sub : BigB ⊆ I_K₂ ∪ I_X ∪ I_UK ∪ I_UB := by
      intro i hi; by_contra hnot
      have hnotK₂ : i ∉ I_K₂ := fun h => hnot (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
      have hnotX : i ∉ I_X := fun h => hnot (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
      have hnotUK : i ∉ I_UK := fun h => hnot (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      have hnotUB : i ∉ I_UB := fun h => hnot (Finset.mem_union_right _ h)
      have hBig := (Finset.mem_filter.mp hi).2
      have hsub : (Finset.univ : Finset (Fin b[i])).image (fun l => c ⟨i, l.succ⟩) ⊆
          B₀.neighborFinset (c ⟨i, 0⟩) := by
        intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
        rw [mem_neighborFinset]
        have hBadj : (G \ R).Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
          c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
        have hGadj := hBadj.1; have hnotR := hBadj.2
        have hnotK : ∀ K ∈ Ks, ¬ (c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K) := by
          intro K hKmem ⟨h0K, hlK⟩
          by_cases hKeq : K = K_star
          · subst hKeq
            have h0notUK : c ⟨i, 0⟩ ∉ U_K := fun h => hnotUK (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h⟩)
            have hlnotUK : c ⟨i, l.succ⟩ ∉ U_K := fun h => hnotUK (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, h⟩)
            exact hnotR ⟨hGadj, Or.inr (Or.inl ⟨Finset.mem_sdiff.mpr ⟨h0K, h0notUK⟩, Finset.mem_sdiff.mpr ⟨hlK, hlnotUK⟩⟩)⟩
          · have hKer : K ∈ Ks.toFinset.erase K_star := Finset.mem_erase.mpr ⟨hKeq, List.mem_toFinset.mpr hKmem⟩
            by_cases hK1 : K ∈ Ks₁
            · exact hnotR ⟨hGadj, Or.inl ⟨K, hK1, h0K, hlK⟩⟩
            · exact hnotK₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hBadj, K, Finset.mem_sdiff.mpr ⟨hKer, hK1⟩, h0K, hlK⟩)
        have hHadj : H.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := by
          simp only [H, deleteVertsEdges, delIntEdgesList_adj_iff]
          exact ⟨⟨hGadj, hnotK⟩, fun h => hnotX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h⟩),
            fun h => hnotX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, h⟩)⟩
        have h0notU : c ⟨i, 0⟩ ∉ U := by
          intro h0U
          by_cases h0R : c ⟨i, 0⟩ ∈ U_R
          · exact hnotR ⟨hGadj, Or.inr (Or.inr (Or.inl ⟨hHadj, Or.inl h0R⟩))⟩
          · exact hnotUB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, Finset.mem_sdiff.mpr ⟨h0U, h0R⟩⟩)
        have hlnotU : c ⟨i, l.succ⟩ ∉ U := by
          intro hlU
          by_cases hlR : c ⟨i, l.succ⟩ ∈ U_R
          · exact hnotR ⟨hGadj, Or.inr (Or.inr (Or.inl ⟨hHadj, Or.inr hlR⟩))⟩
          · exact hnotUB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, Finset.mem_sdiff.mpr ⟨hlU, hlR⟩⟩)
        exact ⟨⟨hHadj, h0notU, hlnotU⟩, fun hR0 => hnotR ⟨hGadj, Or.inr (Or.inr (Or.inr hR0))⟩⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (copy_leaf_inj_p c i),
          Finset.card_univ, Fintype.card_fin, B₀.card_neighborFinset_eq_degree] at hc
      have hdegB : B₀.degree (c ⟨i, 0⟩) ≤ v - 1 := by convert hB₀deg (c ⟨i, 0⟩)
      omega
    have hc := Finset.card_le_card hBigB_sub
    have hBigB_eq : BigB.card = countGe b v := (countGe_eq_card_fin b v).symm
    have hcg_b' : countGe b' v = countGe b v - (W₂ + X.card) := ns_countGe_drop_antitone hb.2.2 (W₂ + X.card) v
    have h1 := Finset.card_union_le (I_K₂ ∪ I_X ∪ I_UK) I_UB
    have h2 := Finset.card_union_le (I_K₂ ∪ I_X) I_UK
    have h3 := Finset.card_union_le I_K₂ I_X
    have hgt_b' : t < countGe b' v := hgt_b
    omega
theorem lemma43_split_pack_obstruction {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)} {bstar u v t : ℕ}
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bstar)
    (hu : 2 ≤ u) (hv : 1 ≤ v) (ht_le : t ≤ K_star.card)
    (hgt_a : starPackCapGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) u (K_star.card - t + bstar) <
      countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) u)
    (hgt_b : t < countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) v) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    countGe a' u + countGe b' v ≤
      starPackCapGe a' u (K_star.card - t + bstar) + t + 1 + tauAB H (u - 1) (v - 1) := by
  intro W₁ W₂ a' b' H
  obtain ⟨U, ⟨R₀, le, red, blue⟩, card⟩ := exists_min_tauAB H (u - 1) (v - 1)
  have boundary : ∑ x ∈ K_star, R₀.degree x ≤ bstar := by
    apply le_trans (Finset.sum_le_sum fun x _ => degree_le_of_le (v := x)
      (le.trans ((deleteVertsEdges_le ..).trans (deleteVertsEdges_le ..)))) hbstar
  rw [← card]
  exact split_pack_of_coloring ha hb hArr hK hKs₁ red blue ((Nat.sub_le ..).trans boundary)
    hu hv ht_le hgt_a hgt_b
theorem lemma43_split_pack_obstruction_symm {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)} {bstar u v t : ℕ}
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bstar)
    (hu : 1 ≤ u) (hv : 2 ≤ v) (ht_le : t ≤ K_star.card)
    (hgt_b : starPackCapGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) v (K_star.card - t + bstar) <
      countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) v)
    (hgt_a : t < countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) u) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    countGe a' u + countGe b' v ≤
      starPackCapGe b' v (K_star.card - t + bstar) + t + 1 + tauAB H (u - 1) (v - 1) := by
  intro W₁ W₂ a' b' H
  let Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  have hcg_b0 : countGe b' v = countGe b v - (W₂ + X.card) := ns_countGe_drop_antitone hb.2.2 (W₂ + X.card) v
  have hX_lt : X.card < b.length := by
    have hpos : 1 ≤ countGe b' v := by dsimp only [b', W₂] at hgt_b ⊢; omega
    have hle : countGe b v ≤ b.length := by
      rw [countGe_eq_card_fin]; simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin b.length => v ≤ b[i]))
    omega
  have hG1_arr : Arrows (deleteVertsEdges G X) (starForestL a) (starForestL (b.drop X.card)) :=
    arrows_deleteVertsEdges_right ha hb hArr X hX_lt
  have hG1_sw : Arrows (deleteVertsEdges G X) (starForestL (b.drop X.card)) (starForestL a) :=
    arrows_symm hG1_arr
  have hb1 : IsValidSeq (b.drop X.card) := isValidSeq_drop hb X.card hX_lt
  have hKs₂_sub : Ks₂ ⊆ Ks.toFinset.erase K_star := Finset.sdiff_subset
  have hdiff_eq : (Ks.toFinset.erase K_star) \ Ks₂ = Ks₁ := Finset.sdiff_sdiff_eq_self hKs₁
  have hbstar1 : ∑ x ∈ K_star, (delIntEdgesList (deleteVertsEdges G X) Ks).degree x ≤ bstar := by
    refine le_trans (Finset.sum_le_sum (fun x _ => ?_)) hbstar
    rw [← (delIntEdgesList (deleteVertsEdges G X) Ks).card_neighborFinset_eq_degree,
        ← (delIntEdgesList G Ks).card_neighborFinset_eq_degree]
    refine Finset.card_le_card (fun w hw => ?_)
    rw [mem_neighborFinset, delIntEdgesList_adj_iff] at hw ⊢
    exact ⟨(deleteVertsEdges_le G X) hw.1, hw.2⟩
  have hdrop_eq : (b.drop X.card).drop W₂ = b' := by
    change (b.drop X.card).drop W₂ = b.drop (W₂ + X.card)
    rw [List.drop_drop, Nat.add_comm]
  have hH_eq : deleteVertsEdges (delIntEdgesList (deleteVertsEdges G X) Ks) ∅ = H := by
    ext x y; simp only [H, deleteVertsEdges, delIntEdgesList_adj_iff, Finset.notMem_empty,
      not_false_eq_true, and_true]; tauto
  have hgt_b' : starPackCapGe ((b.drop X.card).drop W₂) v (K_star.card - t + bstar) <
      countGe ((b.drop X.card).drop W₂) v := by rw [hdrop_eq]; exact hgt_b
  have hgt_a' : t < countGe (a.drop (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₂, K.card / 2 + (∅ : Finset (Fin N)).card)) u := by
    rw [hdiff_eq, Finset.card_empty, add_zero]; exact hgt_a
  have hres := lemma43_split_pack_obstruction hb1 ha hG1_sw hK hKs₂_sub (X := ∅) hbstar1 hv hu ht_le hgt_b' hgt_a'
  dsimp only at hres
  rw [hH_eq, hdrop_eq, hdiff_eq, Finset.card_empty, add_zero, tauAB_comm] at hres
  change countGe b' v + countGe a' u ≤
      starPackCapGe b' v (K_star.card - t + bstar) + t + 1 + tauAB H (u - 1) (v - 1) at hres
  omega
end Erdos561
end Mod95
section Mod96
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
def subGraphK_pt {N : ℕ} (G : SimpleGraph (Fin N)) (Ks : Finset (Finset (Fin N))) :
    SimpleGraph (Fin N) where
  Adj u v := G.Adj u v ∧ ∃ K ∈ Ks, u ∈ K ∧ v ∈ K
  symm := ⟨fun _ _ ⟨h1, K, hK, hu, hv⟩ => ⟨h1.symm, K, hK, hv, hu⟩⟩
  loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩
def redUnion_pt {N : ℕ} (G : SimpleGraph (Fin N)) (Ks₁ : Finset (Finset (Fin N)))
    (R_H : SimpleGraph (Fin N)) : SimpleGraph (Fin N) where
  Adj u v := (G.Adj u v ∧ ∃ K ∈ Ks₁, u ∈ K ∧ v ∈ K) ∨ R_H.Adj u v
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, K, hK, hu, hv⟩ | h2
    · exact Or.inl ⟨h1.symm, K, hK, hv, hu⟩
    · exact Or.inr h2.symm⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨h1, _⟩ | h2
    · exact G.loopless.irrefl u h1
    · exact R_H.loopless.irrefl u h2⟩
private lemma edgeFinset_card_eq_ncard_pt {N : ℕ} (G : SimpleGraph (Fin N)) :
    G.edgeFinset.card = G.edgeSet.ncard := by
  rw [Set.ncard_eq_toFinset_card' G.edgeSet]; congr 1
private lemma star_of_mem_star {N : ℕ} {B : SimpleGraph (Fin N)} {b : List ℕ}
    (c : (starForestL b).Copy B) {i₁ i₂ : Fin b.length} {l₁ : Fin (b[i₁] + 1)} {l₂ : Fin (b[i₂] + 1)}
    (heq : c ⟨i₁, l₁⟩ = c ⟨i₂, l₂⟩) : i₁ = i₂ :=
  congrArg Sigma.fst (c.injective heq)
private lemma starExcess_mixed_pt {N E_Z : ℕ} {B H_rem : SimpleGraph (Fin N)}
    {b : List ℕ} (c : (starForestL b).Copy B)
    (J₁ J₂ : Finset (Fin b.length)) (hdisj12 : Disjoint J₁ J₂)
    (L₂ : Fin b.length → Finset (Fin N))
    (hL₂_sub : ∀ i ∈ J₂, L₂ i ⊆ (Finset.univ : Finset (Fin b[i])).image (fun l => c ⟨i, l.succ⟩))
    (hex : StarExcessLe H_rem 1 E_Z)
    (hJ₁_in : ∀ i ∈ J₁, ∀ l : Fin b[i], H_rem.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    (hJ₂_in : ∀ i ∈ J₂, ∀ w ∈ L₂ i, H_rem.Adj (c ⟨i, 0⟩) w) :
    (∑ i ∈ J₁, (b[i] - 1)) + (∑ i ∈ J₂, ((L₂ i).card - 1)) ≤ E_Z := by
  set J := J₁ ∪ J₂
  let e := J.orderEmbOfFin rfl
  let ctr : Fin J.card → Fin N := fun k => c ⟨e k, 0⟩
  let leaves : Fin J.card → Finset (Fin N) := fun k =>
    if e k ∈ J₁ then (Finset.univ : Finset (Fin b[e k])).image (fun l => c ⟨e k, l.succ⟩)
    else L₂ (e k)
  have hmem_star : ∀ k x, x ∈ insert (ctr k) (leaves k) → ∃ l : Fin (b[e k] + 1), c ⟨e k, l⟩ = x := by
    intro k x hx
    rcases Finset.mem_insert.mp hx with rfl | h'
    · exact ⟨0, rfl⟩
    · dsimp only [leaves] at h'; split_ifs at h' with h1
      · rcases Finset.mem_image.mp h' with ⟨l, _, rfl⟩; exact ⟨l.succ, rfl⟩
      · have h2 : e k ∈ J₂ := by
          have hm : e k ∈ J := Finset.orderEmbOfFin_mem J rfl k
          rcases Finset.mem_union.mp hm with h | h
          · exact absurd h h1
          · exact h
        rcases Finset.mem_image.mp (hL₂_sub (e k) h2 h') with ⟨l, _, rfl⟩
        exact ⟨l.succ, rfl⟩
  have hctr_not : ∀ k : Fin J.card, ctr k ∉ leaves k := fun k hm => by
    have hsub : leaves k ⊆ (Finset.univ : Finset (Fin b[e k])).image (fun l => c ⟨e k, l.succ⟩) := by
      dsimp only [leaves]; split_ifs with h1
      · exact Subset.rfl
      · have h2 : e k ∈ J₂ := by
          rcases Finset.mem_union.mp (Finset.orderEmbOfFin_mem J rfl k) with h | h
          · exact absurd h h1
          · exact h
        exact hL₂_sub (e k) h2
    rcases Finset.mem_image.mp (hsub hm) with ⟨l, _, heq⟩
    have h2 := eq_of_heq (Sigma.ext_iff.mp (c.injective heq)).2; simp [Fin.ext_iff] at h2
  have hdisj : ∀ k₁ k₂ : Fin J.card, k₁ ≠ k₂ →
      Disjoint (insert (ctr k₁) (leaves k₁)) (insert (ctr k₂) (leaves k₂)) := by
    intro k₁ k₂ hne; rw [Finset.disjoint_left]; intro x h1 h2
    obtain ⟨l₁, hl₁⟩ := hmem_star k₁ x h1; obtain ⟨l₂, hl₂⟩ := hmem_star k₂ x h2
    exact hne (e.injective (star_of_mem_star c (hl₁.trans hl₂.symm)))
  have hadj : ∀ k : Fin J.card, ∀ w ∈ leaves k, H_rem.Adj (ctr k) w := by
    intro k w hw; dsimp only [leaves] at hw; split_ifs at hw with h1
    · rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩; exact hJ₁_in (e k) h1 l
    · have h2 : e k ∈ J₂ := by
        rcases Finset.mem_union.mp (Finset.orderEmbOfFin_mem J rfl k) with h | h
        · exact absurd h h1
        · exact h
      exact hJ₂_in (e k) h2 w hw
  have hex_res := hex ctr leaves hctr_not hdisj hadj
  have hJeq : J = Finset.univ.image (fun k : Fin J.card => e k) := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun hx => by have h : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin J rfl]; exact hx
                        exact h,
           fun ⟨k, hk⟩ => hk ▸ Finset.orderEmbOfFin_mem J rfl k⟩
  have hcards : ∀ k : Fin J.card, (leaves k).card - 1 =
      if e k ∈ J₁ then b[e k] - 1 else (L₂ (e k)).card - 1 := fun k => by
    dsimp only [leaves]; split_ifs with h1
    · have hinj : Function.Injective (fun l : Fin b[e k] => c ⟨e k, l.succ⟩) :=
        fun _ _ h => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    · rfl
  have hsum_eq : ∑ i ∈ J, (if i ∈ J₁ then b[i] - 1 else (L₂ i).card - 1) =
      ∑ k : Fin J.card, ((leaves k).card - 1) := by
    conv_lhs => rw [hJeq]
    rw [Finset.sum_image (fun _ _ _ _ h => e.injective h)]
    exact Finset.sum_congr rfl (fun k _ => (hcards k).symm)
  have hsplit : ∑ i ∈ J, (if i ∈ J₁ then b[i] - 1 else (L₂ i).card - 1) =
      (∑ i ∈ J₁, (b[i] - 1)) + ∑ i ∈ J₂, ((L₂ i).card - 1) := by
    dsimp only [J]; rw [Finset.sum_union hdisj12]
    congr 1
    · exact Finset.sum_congr rfl (fun i hi => by rw [if_pos hi])
    · exact Finset.sum_congr rfl (fun i hi => by rw [if_neg (Finset.disjoint_right.mp hdisj12 hi)])
  omega
set_option maxHeartbeats 600000 in
private lemma blue_peel_partition_M1_tight {N : ℕ}
    {B : SimpleGraph (Fin N)}
    {K_star : Finset (Fin N)}
    {Ks₂ : Finset (Finset (Fin N))}
    {X Z : Finset (Fin N)}
    {H_rem H₀ : SimpleGraph (Fin N)}
    {b : List ℕ} (hb : IsValidSeq b)
    (c : (starForestL b).Copy B)
    (hH₀_eq : H₀ = deleteVertsEdges H_rem Z)
    (hH₀_deg : ∀ v : Fin N, H₀.degree v ≤ 1)
    {E_Z : ℕ} (hex : StarExcessLe H_rem 1 E_Z)
    (hB_cov : ∀ u v, B.Adj u v →
      (∃ K ∈ Ks₂, u ∈ K ∧ v ∈ K) ∨ (u ∈ X ∨ v ∈ X) ∨
      (u ∈ K_star ∧ v ∈ K_star) ∨ H_rem.Adj u v) :
    let W₂ := ∑ K ∈ Ks₂, K.card / 2
    let b' := b.drop (W₂ + X.card)
    2 * b'.length + excessSum b' ≤ K_star.card + 2 * Z.card + E_Z + 2 * H₀.edgeSet.ncard := by
  intro W₂ b'
  let J_good := Finset.univ.filter (fun i : Fin b.length =>
    ∀ l : Fin b[i], H₀.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
  let J_bad := Finset.univ \ J_good
  let J_Ks₂ := J_bad.filter (fun i =>
    ∃ K ∈ Ks₂, ∃ l : Fin b[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K)
  let J_X := (J_bad \ J_Ks₂).filter (fun i =>
    ∃ l : Fin b[i], c ⟨i, 0⟩ ∈ X ∨ c ⟨i, l.succ⟩ ∈ X)
  let J_K := ((J_bad \ J_Ks₂) \ J_X).filter (fun i =>
    ∃ l : Fin b[i], c ⟨i, 0⟩ ∈ K_star ∧ c ⟨i, l.succ⟩ ∈ K_star)
  let J_Z := ((J_bad \ J_Ks₂) \ J_X) \ J_K
  let J_rem := Finset.univ \ (J_Ks₂ ∪ J_X)
  have hJKs₂_le : J_Ks₂.card ≤ W₂ := by
    let BKs₂ := subGraphK_pt B Ks₂
    have h := star_absorb_le_half_sum (R_K := BKs₂) c (fun _ _ h => h.2)
    refine Nat.le_trans (Finset.card_le_card (fun i hi => ?_)) h
    obtain ⟨K, hK, l, h0, hl⟩ := (Finset.mem_filter.mp hi).2
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, l,
      c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l),
      K, hK, h0, hl⟩
  have hJX_le : J_X.card ≤ X.card := by
    refine Nat.le_trans (Finset.card_le_card (fun i hi => ?_)) (stars_touching_le_card c X)
    obtain ⟨l, h0 | hl⟩ := (Finset.mem_filter.mp hi).2
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h0⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, hl⟩
  let V_in : Fin b.length → Finset (Fin N) := fun i =>
    insert (c ⟨i, 0⟩)
      (((Finset.univ : Finset (Fin b[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K_star)).image
        (fun l => c ⟨i, l.succ⟩))
  let E_out : Fin b.length → Finset (Fin N) := fun i =>
    ((Finset.univ : Finset (Fin b[i])).filter (fun l => c ⟨i, l.succ⟩ ∉ K_star)).image
      (fun l => c ⟨i, l.succ⟩)
  have hleaf_inj : ∀ i : Fin b.length, Function.Injective (fun l : Fin b[i] => c ⟨i, l.succ⟩) :=
    fun i _ _ h => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
  have hVin_sub : J_K.biUnion V_in ⊆ K_star := by
    intro x hx; rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
    rcases Finset.mem_insert.mp hxi with rfl | h2
    · exact (Classical.choose_spec (Finset.mem_filter.mp hi).2).1
    · rcases Finset.mem_image.mp h2 with ⟨l, hl, rfl⟩; exact (Finset.mem_filter.mp hl).2
  have hVin_disj : (J_K : Set (Fin b.length)).PairwiseDisjoint V_in := by
    intro i₁ _ i₂ _ hne; change Disjoint (V_in i₁) (V_in i₂)
    rw [Finset.disjoint_left]; intro x h1 h2
    have hg : ∀ i, x ∈ V_in i → ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ = x := fun i hx => by
      rcases Finset.mem_insert.mp hx with rfl | h'
      · exact ⟨0, rfl⟩
      · rcases Finset.mem_image.mp h' with ⟨l, _, rfl⟩; exact ⟨l.succ, rfl⟩
    obtain ⟨l₁, hl₁⟩ := hg i₁ h1; obtain ⟨l₂, hl₂⟩ := hg i₂ h2
    exact hne (star_of_mem_star c (hl₁.trans hl₂.symm))
  have hsum_in : ∑ i ∈ J_K, (V_in i).card ≤ K_star.card := by
    rw [← Finset.card_biUnion hVin_disj]; exact Finset.card_le_card hVin_sub
  have hEout_adj : ∀ i ∈ J_K, ∀ w ∈ E_out i, H_rem.Adj (c ⟨i, 0⟩) w := by
    intro i hi w hw
    have hi' := (Finset.mem_filter.mp hi).1
    have hbad : i ∈ J_bad := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi').1).1
    have hnotKs₂ : i ∉ J_Ks₂ := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi').1).2
    have hnotX : i ∉ J_X := (Finset.mem_sdiff.mp hi').2
    rcases Finset.mem_image.mp hw with ⟨l, hl, rfl⟩
    have hBadj : B.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
      c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
    rcases hB_cov _ _ hBadj with ⟨K, hK, h0, hll⟩ | hX | hKs | hHr
    · exact absurd (Finset.mem_filter.mpr ⟨hbad, K, hK, l, h0, hll⟩) hnotKs₂
    · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hbad, hnotKs₂⟩, l, hX⟩) hnotX
    · exact absurd hKs.2 (Finset.mem_filter.mp hl).2
    · exact hHr
  have hJK_sum : 2 * J_K.card + ∑ i ∈ J_K, (b[i] - 1) ≤ K_star.card + ∑ i ∈ J_K, (E_out i).card := by
    have hper : ∀ i ∈ J_K, 2 + (b[i] - 1) ≤ (V_in i).card + (E_out i).card := fun i _ => by
      have hbi_pos : 1 ≤ b[i] := hb.2.1 _ (List.getElem_mem _)
      have hnot0 : c ⟨i, 0⟩ ∉ ((Finset.univ : Finset (Fin b[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K_star)).image
          (fun l => c ⟨i, l.succ⟩) := by
        intro hm; rcases Finset.mem_image.mp hm with ⟨l, _, heq⟩
        have h2 := eq_of_heq (Sigma.ext_iff.mp (c.injective heq)).2; simp [Fin.ext_iff] at h2
      dsimp only [V_in, E_out]
      rw [Finset.card_insert_of_notMem hnot0,
          Finset.card_image_of_injective _ (hleaf_inj i),
          Finset.card_image_of_injective _ (hleaf_inj i)]
      have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin b[i])))
        (p := fun l : Fin b[i] => c ⟨i, l.succ⟩ ∈ K_star)
      rw [Finset.card_univ, Fintype.card_fin] at hpart; omega
    calc 2 * J_K.card + ∑ i ∈ J_K, (b[i] - 1)
        = ∑ i ∈ J_K, (2 + (b[i] - 1)) := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ J_K, ((V_in i).card + (E_out i).card) := Finset.sum_le_sum hper
      _ = (∑ i ∈ J_K, (V_in i).card) + ∑ i ∈ J_K, (E_out i).card := Finset.sum_add_distrib
      _ ≤ K_star.card + ∑ i ∈ J_K, (E_out i).card := Nat.add_le_add_right hsum_in _
  let J_K_inZ := J_K.filter (fun i => c ⟨i, 0⟩ ∈ Z)
  let J_K_outZ := J_K.filter (fun i => c ⟨i, 0⟩ ∉ Z)
  have hJK_split : ∑ i ∈ J_K, (E_out i).card =
      (∑ i ∈ J_K_inZ, (E_out i).card) + ∑ i ∈ J_K_outZ, (E_out i).card :=
    (Finset.sum_filter_add_sum_filter_not J_K (fun i => c ⟨i, 0⟩ ∈ Z) (fun i => (E_out i).card)).symm
  let E_out_H0 : Fin b.length → Finset (Fin N) := fun i => (E_out i).filter (fun w => w ∉ Z)
  let E_out_Z : Fin b.length → Finset (Fin N) := fun i => (E_out i).filter (fun w => w ∈ Z)
  have hEout_split : ∑ i ∈ J_K_outZ, (E_out i).card =
      (∑ i ∈ J_K_outZ, (E_out_H0 i).card) + ∑ i ∈ J_K_outZ, (E_out_Z i).card := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have h1 := Finset.card_filter_add_card_filter_not (s := E_out i) (p := fun w => w ∈ Z)
    dsimp only [E_out_H0, E_out_Z]; omega
  have hH0_pack : J_good.card + ∑ i ∈ J_K_outZ, (E_out_H0 i).card ≤ H₀.edgeSet.ncard := by
    have hpos : ∀ i : Fin b.length, 0 < b[i] := fun i => hb.2.1 _ (List.getElem_mem _)
    let fg : Fin b.length → Sym2 (Fin N) := fun i => s(c ⟨i, 0⟩, c ⟨i, (⟨0, hpos i⟩ : Fin b[i]).succ⟩)
    let S_g := J_good.image fg
    let fk : Fin b.length → Finset (Sym2 (Fin N)) := fun i => (E_out_H0 i).image (fun w => s(c ⟨i, 0⟩, w))
    let S_k := J_K_outZ.biUnion fk
    have hSg_card : S_g.card = J_good.card := by
      refine Finset.card_image_of_injOn (fun i₁ _ i₂ _ heq => ?_)
      have hmem : c ⟨i₁, 0⟩ ∈ fg i₂ := by rw [← heq]; exact Sym2.mem_mk_left ..
      rcases Sym2.mem_iff.mp hmem with h | h <;> exact star_of_mem_star c h
    have hfk_card : ∀ i ∈ J_K_outZ, (fk i).card = (E_out_H0 i).card := fun i _ =>
      Finset.card_image_of_injOn (fun w₁ _ w₂ _ heq => by
        have hmem : w₁ ∈ s(c ⟨i, 0⟩, w₂) := by rw [← heq]; exact Sym2.mem_mk_right ..
        rcases Sym2.mem_iff.mp hmem with h | h
        · have hmem' : w₂ ∈ s(c ⟨i, 0⟩, w₁) := by rw [heq]; exact Sym2.mem_mk_right ..
          rcases Sym2.mem_iff.mp hmem' with h' | h'
          · exact h.trans h'.symm
          · exact h'.symm
        · exact h)
    have hfk_mem : ∀ i e, e ∈ fk i → ∀ x ∈ e, ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ = x := by
      intro i e he x hx
      rcases Finset.mem_image.mp he with ⟨w, hw, rfl⟩
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact ⟨0, rfl⟩
      · rcases Finset.mem_image.mp (Finset.mem_filter.mp hw).1 with ⟨l, _, rfl⟩
        exact ⟨l.succ, rfl⟩
    have hfk_disj : (J_K_outZ : Set (Fin b.length)).PairwiseDisjoint fk := by
      intro i₁ _ i₂ _ hne; change Disjoint (fk i₁) (fk i₂)
      rw [Finset.disjoint_left]; intro e h1 h2
      rcases Finset.mem_image.mp h1 with ⟨w₁, _, rfl⟩
      obtain ⟨l₂, hl₂⟩ := hfk_mem i₂ s(c ⟨i₁, 0⟩, w₁) h2 (c ⟨i₁, 0⟩) (Sym2.mem_mk_left ..)
      exact hne (star_of_mem_star c hl₂.symm)
    have hSk_card : S_k.card = ∑ i ∈ J_K_outZ, (E_out_H0 i).card := by
      rw [Finset.card_biUnion hfk_disj]; exact Finset.sum_congr rfl hfk_card
    have hSgSk_disj : Disjoint S_g S_k := by
      rw [Finset.disjoint_left]; intro e h1 h2
      rcases Finset.mem_image.mp h1 with ⟨j, hj, rfl⟩
      rcases Finset.mem_biUnion.mp h2 with ⟨i, hi, hei⟩
      obtain ⟨l, hl⟩ := hfk_mem i (fg j) hei (c ⟨j, 0⟩) (Sym2.mem_mk_left ..)
      have hji : j = i := star_of_mem_star c hl.symm
      subst hji
      have h1a := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
      have hbad : j ∈ J_bad := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h1a).1).1
      exact (Finset.mem_sdiff.mp hbad).2 hj
    have hsub : S_g ∪ S_k ⊆ H₀.edgeFinset := by
      intro e he
      rcases Finset.mem_union.mp he with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨j, hj, rfl⟩
        rw [SimpleGraph.mem_edgeFinset]; exact (Finset.mem_filter.mp hj).2 ⟨0, hpos j⟩
      · rcases Finset.mem_biUnion.mp h2 with ⟨i, hi, hei⟩
        rcases Finset.mem_image.mp hei with ⟨w, hw, rfl⟩
        rw [SimpleGraph.mem_edgeFinset, hH₀_eq]
        exact ⟨hEout_adj i (Finset.mem_filter.mp hi).1 w (Finset.mem_filter.mp hw).1,
               (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hw).2⟩
    rw [← edgeFinset_card_eq_ncard_pt, ← hSg_card, ← hSk_card, ← Finset.card_union_of_disjoint hSgSk_disj]
    exact Finset.card_le_card hsub
  have hJZ_in_Hrem : ∀ i ∈ J_Z, ∀ l : Fin b[i], H_rem.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := by
    intro i hi l
    have hi' := (Finset.mem_sdiff.mp hi).1
    have hnotK : i ∉ J_K := (Finset.mem_sdiff.mp hi).2
    have hbad : i ∈ J_bad := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi').1).1
    have hnotKs₂ : i ∉ J_Ks₂ := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi').1).2
    have hnotX : i ∉ J_X := (Finset.mem_sdiff.mp hi').2
    have hBadj : B.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
      c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
    rcases hB_cov _ _ hBadj with ⟨K, hK, h0, hll⟩ | hX | hKs | hHr
    · exact absurd (Finset.mem_filter.mpr ⟨hbad, K, hK, l, h0, hll⟩) hnotKs₂
    · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hbad, hnotKs₂⟩, l, hX⟩) hnotX
    · exact absurd (Finset.mem_filter.mpr ⟨hi', l, hKs⟩) hnotK
    · exact hHr
  have hZ_pack : J_Z.card + (∑ i ∈ J_K_outZ, (E_out_Z i).card) + J_K_inZ.card ≤ Z.card := by
    let Z₁ := J_K_outZ.biUnion E_out_Z
    let Z₂ := J_K_inZ.image (fun i => c ⟨i, 0⟩)
    let Z_used := Z₁ ∪ Z₂
    have hZ₁_disj : (J_K_outZ : Set (Fin b.length)).PairwiseDisjoint E_out_Z := by
      intro i₁ _ i₂ _ hne; change Disjoint (E_out_Z i₁) (E_out_Z i₂)
      rw [Finset.disjoint_left]; intro x h1 h2
      rcases Finset.mem_image.mp (Finset.mem_filter.mp h1).1 with ⟨l₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp h2).1 with ⟨l₂, _, heq⟩
      exact hne (star_of_mem_star c heq.symm)
    have hZ₁_card : Z₁.card = ∑ i ∈ J_K_outZ, (E_out_Z i).card := Finset.card_biUnion hZ₁_disj
    have hZ₂_card : Z₂.card = J_K_inZ.card :=
      Finset.card_image_of_injOn (fun _ _ _ _ h => star_of_mem_star c h)
    have hZ12_disj : Disjoint Z₁ Z₂ := by
      rw [Finset.disjoint_left]; intro x h1 h2
      rcases Finset.mem_biUnion.mp h1 with ⟨i₁, hi₁, hx1⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hx1).1 with ⟨l₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨i₂, hi₂, heq⟩
      have h12 : i₂ = i₁ := star_of_mem_star c heq
      subst h12
      exact (Finset.mem_filter.mp hi₁).2 (Finset.mem_filter.mp hi₂).2
    have hZused_sub : Z_used ⊆ Z := Finset.union_subset
      (Finset.biUnion_subset.mpr (fun _ _ x hx => (Finset.mem_filter.mp hx).2))
      (Finset.image_subset_iff.mpr (fun _ hi => (Finset.mem_filter.mp hi).2))
    have hZused_star : ∀ x ∈ Z_used, ∃ i ∈ J_K, ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ = x := by
      intro x hx; rcases Finset.mem_union.mp hx with h1 | h2
      · rcases Finset.mem_biUnion.mp h1 with ⟨i, hi, hx1⟩
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hx1).1 with ⟨l, _, rfl⟩
        exact ⟨i, (Finset.mem_filter.mp hi).1, l.succ, rfl⟩
      · rcases Finset.mem_image.mp h2 with ⟨i, hi, rfl⟩
        exact ⟨i, (Finset.mem_filter.mp hi).1, 0, rfl⟩
    have hJZ_touch : J_Z.card ≤ (Z \ Z_used).card := by
      refine Nat.le_trans (Finset.card_le_card (fun i hi => ?_)) (stars_touching_le_card c (Z \ Z_used))
      have hnotK : i ∉ J_K := (Finset.mem_sdiff.mp hi).2
      have hbad : i ∈ J_bad := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).1).1
      have hnotg : i ∉ J_good := (Finset.mem_sdiff.mp hbad).2
      have hex_not : ∃ l : Fin b[i], ¬ H₀.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := by
        by_contra hall; push Not at hall
        exact hnotg (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
      obtain ⟨l, hnot⟩ := hex_not
      have hHr := hJZ_in_Hrem i hi l
      rw [hH₀_eq] at hnot; simp only [deleteVertsEdges] at hnot
      have hnot_used : ∀ ll : Fin (b[i] + 1), c ⟨i, ll⟩ ∉ Z_used := fun ll hm => by
        obtain ⟨j, hjK, l', heq⟩ := hZused_star _ hm
        exact hnotK ((star_of_mem_star c heq.symm) ▸ hjK)
      by_cases h0Z : c ⟨i, 0⟩ ∈ Z
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, Finset.mem_sdiff.mpr ⟨h0Z, hnot_used 0⟩⟩
      · have hlZ : c ⟨i, l.succ⟩ ∈ Z := by by_contra h'; exact hnot ⟨hHr, h0Z, h'⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, Finset.mem_sdiff.mpr ⟨hlZ, hnot_used l.succ⟩⟩
    have hsdiff := Finset.card_sdiff_add_card_eq_card hZused_sub
    have hcu := Finset.card_union_of_disjoint hZ12_disj
    dsimp only [Z_used] at hJZ_touch hsdiff
    omega
  have hEZ_pack : (∑ i ∈ J_Z, (b[i] - 1)) + ∑ i ∈ J_K_inZ, ((E_out i).card - 1) ≤ E_Z := by
    have hd : Disjoint J_Z J_K_inZ := Finset.disjoint_left.mpr (fun i h1 h2 =>
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_filter.mp h2).1)
    exact starExcess_mixed_pt c J_Z J_K_inZ hd E_out
      (fun i _ => Finset.image_subset_image (Finset.filter_subset ..))
      hex hJZ_in_Hrem (fun i hi => hEout_adj i (Finset.mem_filter.mp hi).1)
  have hEout_inZ_le : ∑ i ∈ J_K_inZ, (E_out i).card ≤
      J_K_inZ.card + ∑ i ∈ J_K_inZ, ((E_out i).card - 1) := by
    calc ∑ i ∈ J_K_inZ, (E_out i).card
        ≤ ∑ i ∈ J_K_inZ, (1 + ((E_out i).card - 1)) := Finset.sum_le_sum (fun _ _ => by omega)
      _ = J_K_inZ.card + ∑ i ∈ J_K_inZ, ((E_out i).card - 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have hJg_zero : ∑ i ∈ J_good, (b[i] - 1) = 0 := Finset.sum_eq_zero (fun i hi => by
    have hle : b[i] ≤ H₀.degree (c ⟨i, 0⟩) := by
      rw [← H₀.card_neighborFinset_eq_degree]
      calc b[i] = ((Finset.univ : Finset (Fin b[i])).image (fun l => c ⟨i, l.succ⟩)).card := by
              rw [Finset.card_image_of_injective _ (hleaf_inj i), Finset.card_univ, Fintype.card_fin]
        _ ≤ (H₀.neighborFinset (c ⟨i, 0⟩)).card := Finset.card_le_card (fun w hw => by
              rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
              exact (mem_neighborFinset ..).mpr ((Finset.mem_filter.mp hi).2 l))
    have := hH₀_deg (c ⟨i, 0⟩); omega)
  have hsub_JK : J_K ⊆ J_rem := fun i hi => by
    have h1 := (Finset.mem_filter.mp hi).1
    have hnotX : i ∉ J_X := (Finset.mem_sdiff.mp h1).2
    have hnotKs₂ : i ∉ J_Ks₂ := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h1).1).2
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hu => by rcases Finset.mem_union.mp hu with h | h <;> contradiction⟩
  have hsub_JZ : J_Z ⊆ J_rem := fun i hi => by
    have h1 := (Finset.mem_sdiff.mp hi).1
    have hnotX : i ∉ J_X := (Finset.mem_sdiff.mp h1).2
    have hnotKs₂ : i ∉ J_Ks₂ := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h1).1).2
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hu => by rcases Finset.mem_union.mp hu with h | h <;> contradiction⟩
  have hsub_Jg : J_good ⊆ J_rem := fun i hi => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hu => by
    rcases Finset.mem_union.mp hu with h | h
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hi
    · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1).2 hi⟩
  have hrem_eq : J_rem = J_K ∪ J_Z ∪ J_good := by
    refine Finset.Subset.antisymm (fun i hi => ?_)
      (Finset.union_subset (Finset.union_subset hsub_JK hsub_JZ) hsub_Jg)
    by_cases hg : i ∈ J_good
    · exact Finset.mem_union_right _ hg
    · have hbad : i ∈ J_bad := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hg⟩
      have hnotu : i ∉ J_Ks₂ ∪ J_X := (Finset.mem_sdiff.mp hi).2
      have h1 : i ∈ (J_bad \ J_Ks₂) \ J_X := Finset.mem_sdiff.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hbad, fun h => hnotu (Finset.mem_union_left _ h)⟩,
         fun h => hnotu (Finset.mem_union_right _ h)⟩
      by_cases hK : i ∈ J_K
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hK)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h1, hK⟩))
  have hd_KZ : Disjoint J_K J_Z := Finset.disjoint_sdiff
  have hd_KZg : Disjoint (J_K ∪ J_Z) J_good := by
    rw [Finset.disjoint_left]; intro i hi hg
    have hbad : i ∈ J_bad := by
      rcases Finset.mem_union.mp hi with h1 | h2
      · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).1).1
      · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).1).1
    exact (Finset.mem_sdiff.mp hbad).2 hg
  have hrem_card : J_rem.card = J_K.card + J_Z.card + J_good.card := by
    rw [hrem_eq, Finset.card_union_of_disjoint hd_KZg, Finset.card_union_of_disjoint hd_KZ]
  have hrem_ge : b'.length ≤ J_rem.card := by
    have h1 : J_rem.card + (J_Ks₂ ∪ J_X).card = b.length := by
      simpa [J_rem, Fintype.card_fin] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (J_Ks₂ ∪ J_X))
    have h2 : (J_Ks₂ ∪ J_X).card ≤ J_Ks₂.card + J_X.card := Finset.card_union_le ..
    dsimp only [b']; rw [List.length_drop]; omega
  have hexc_rem : excessSum b' ≤ ∑ i ∈ J_rem, (b[i] - 1) := by
    rw [← excessAbove_one_eq_excessSum]
    exact excessAbove_drop_le_sum hb.2.2 (W₂ + X.card) 1 J_rem hrem_ge
  have hsum_rem : ∑ i ∈ J_rem, (b[i] - 1) = (∑ i ∈ J_K, (b[i] - 1)) + (∑ i ∈ J_Z, (b[i] - 1)) := by
    rw [hrem_eq, Finset.sum_union hd_KZg, Finset.sum_union hd_KZ, hJg_zero, add_zero]
  omega
theorem peelDrop_M1_blue_tight {N D : ℕ}
    {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (_hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (_hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hW₁ : ∑ K ∈ Ks₁, K.card / 2 < a.length)
    (hnotfit : K_star.card <
      2 * (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length +
      excessSum (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card))) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    2 * b'.length + excessSum b' + 2 * (a'.length - 1) +
      (∑ h ∈ Finset.Icc 2 D, tauAB H 0 (h - 1)) ≤
    K_star.card + 2 * H.edgeSet.ncard := by
  intro W₁ W₂ a' b' H
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  set s := a'.length
  have hs_pos : 1 ≤ s := by dsimp only [s, a']; rw [List.length_drop]; omega
  have hno_red : ∀ (R_H : SimpleGraph (Fin N)) (U : Finset (Fin N)),
      R_H ≤ H → U.card ≤ s - 1 → (∀ u v, R_H.Adj u v → u ∈ U ∨ v ∈ U) →
      ∃ cB : (starForestL b).Copy (G \ redUnion_pt G Ks₁ R_H), True := by
    intro R_H U hRH_le hU_le hU_cov
    let R := redUnion_pt G Ks₁ R_H
    have hR_le : R ≤ G := fun u v h => by
      rcases h with ⟨h1, _⟩ | h2
      · exact h1
      · exact (delIntEdgesList_le G Ks) ((deleteVertsEdges_le _ _) (hRH_le h2))
    rcases hArr R hR_le with ⟨⟨cA⟩⟩ | ⟨⟨cB⟩⟩
    · exfalso
      let J₁ := Finset.univ.filter (fun i : Fin a.length =>
        ∃ l : Fin a[i], (subGraphK_pt R Ks₁).Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩))
      let J₂ := Finset.univ.filter (fun i : Fin a.length =>
        ∃ l : Fin (a[i] + 1), cA ⟨i, l⟩ ∈ U)
      have hcov : Finset.univ ⊆ J₁ ∪ J₂ := by
        intro i _
        have hpos : 0 < a[i] := ha.2.1 _ (List.getElem_mem _)
        let l₀ : Fin a[i] := ⟨0, hpos⟩
        have hRadj : R.Adj (cA ⟨i, 0⟩) (cA ⟨i, l₀.succ⟩) :=
          cA.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l₀)
        rcases (show (G.Adj (cA ⟨i, 0⟩) (cA ⟨i, l₀.succ⟩) ∧ ∃ K ∈ Ks₁, cA ⟨i, 0⟩ ∈ K ∧ cA ⟨i, l₀.succ⟩ ∈ K) ∨
            R_H.Adj (cA ⟨i, 0⟩) (cA ⟨i, l₀.succ⟩) from hRadj) with ⟨_, K, hK', h0, hl⟩ | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l₀, hRadj, K, hK', h0, hl⟩)
        · rcases hU_cov _ _ h2 with h0 | hl
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h0⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l₀.succ, hl⟩)
      have h1 : J₁.card ≤ W₁ := star_absorb_le_half_sum (R_K := subGraphK_pt R Ks₁) cA (fun _ _ h => h.2)
      have h2 : J₂.card ≤ U.card := stars_touching_le_card cA U
      have h3 : a.length ≤ J₁.card + J₂.card := by
        calc a.length = (Finset.univ : Finset (Fin a.length)).card := by simp
          _ ≤ (J₁ ∪ J₂).card := Finset.card_le_card hcov
          _ ≤ J₁.card + J₂.card := Finset.card_union_le ..
      dsimp only [s, a'] at hU_le; rw [List.length_drop] at hU_le; omega
    · exact ⟨cB, trivial⟩
  obtain ⟨Z₁, E₁, hZ₁_le, hstop, hZ₁_leE, he₁, htau₁, _, _⟩ :=
    peel_deg_gt_M_bounded (D := D) (M := 1) (by omega) H (s - 1)
  let H₁ := deleteVertsEdges H Z₁
  rcases hstop with hZ₁_eq | hdeg₁
  · obtain ⟨Z₂, E₂, hdeg₂, _, he₂, htau₂, _, hex₂⟩ := peel_deg_gt_M (D := D) (M := 1) (by omega) H₁
    let R_H := H \ H₁
    have hRH_le : R_H ≤ H := fun _ _ h => h.1
    have hRH_cov : ∀ u v, R_H.Adj u v → u ∈ Z₁ ∨ v ∈ Z₁ := fun u v ⟨h1, h2⟩ => by
      simp only [H₁, deleteVertsEdges] at h2; by_contra h'; push Not at h'; exact h2 ⟨h1, h'.1, h'.2⟩
    obtain ⟨cB, _⟩ := hno_red R_H Z₁ hRH_le hZ₁_le hRH_cov
    have hB_cov : ∀ u v, (G \ redUnion_pt G Ks₁ R_H).Adj u v →
        (∃ K ∈ Ks₂, u ∈ K ∧ v ∈ K) ∨ (u ∈ X ∨ v ∈ X) ∨
        (u ∈ K_star ∧ v ∈ K_star) ∨ H₁.Adj u v := by
      intro u v ⟨hG, hnotR⟩
      by_cases hX : u ∈ X ∨ v ∈ X
      · exact Or.inr (Or.inl hX)
      · push Not at hX
        by_cases hKint : ∃ K ∈ Ks, u ∈ K ∧ v ∈ K
        · obtain ⟨K, hKmem, hu, hv⟩ := hKint
          by_cases hKe : K = K_star
          · subst hKe; exact Or.inr (Or.inr (Or.inl ⟨hu, hv⟩))
          · have hKer : K ∈ Ks.toFinset.erase K_star :=
              Finset.mem_erase.mpr ⟨hKe, List.mem_toFinset.mpr hKmem⟩
            by_cases h1 : K ∈ Ks₁
            · exact absurd (Or.inl ⟨hG, K, h1, hu, hv⟩) hnotR
            · exact Or.inl ⟨K, Finset.mem_sdiff.mpr ⟨hKer, h1⟩, hu, hv⟩
        · have hHuv : H.Adj u v := ⟨(delIntEdgesList_adj_iff G Ks u v).mpr
            ⟨hG, fun K hKm h => hKint ⟨K, hKm, h⟩⟩, hX.1, hX.2⟩
          by_cases h1 : H₁.Adj u v
          · exact Or.inr (Or.inr (Or.inr h1))
          · exact absurd (Or.inr ⟨hHuv, h1⟩) hnotR
    have htight := blue_peel_partition_M1_tight hb cB (H_rem := H₁) (Z := Z₂) rfl hdeg₂ hex₂ hB_cov
    dsimp only [H₁, b', s, a', W₁, W₂, Ks₂] at he₁ he₂ htau₁ htau₂ hZ₁_eq htight ⊢
    rw [show (1 + 1 : ℕ) = 2 from rfl] at htau₁ htau₂
    omega
  · let k_R := min H₁.edgeSet.ncard (s - 1 - Z₁.card)
    have hkR_le : k_R ≤ H₁.edgeFinset.card := by
      rw [edgeFinset_card_eq_ncard_pt]; exact Nat.min_le_left ..
    obtain ⟨S_e, hSe_sub, hSe_card⟩ := Finset.exists_subset_card_eq hkR_le
    let R_m : SimpleGraph (Fin N) := {
      Adj := fun u v => s(u, v) ∈ S_e
      symm := ⟨fun _ _ h => by rwa [Sym2.eq_swap]⟩
      loopless := ⟨fun u h => by
        have h1 : s(u, u) ∈ H₁.edgeFinset := hSe_sub h
        rw [SimpleGraph.mem_edgeFinset] at h1; exact H₁.loopless.irrefl u h1⟩
    }
    have hRm_le : R_m ≤ H₁ := fun u v h => (SimpleGraph.mem_edgeFinset ..).mp (hSe_sub h)
    let U_m : Finset (Fin N) := S_e.image (fun e => (Quot.out e).1)
    have hUm_card : U_m.card ≤ k_R := le_trans Finset.card_image_le (le_of_eq hSe_card)
    have hUm_cov : ∀ u v, R_m.Adj u v → u ∈ U_m ∨ v ∈ U_m := fun u v h => by
      set e := s(u, v)
      have hq : s((Quot.out e).1, (Quot.out e).2) = e := Quot.out_eq e
      let x := (Quot.out e).1
      have hmem : x ∈ e := hq ▸ Sym2.mem_mk_left x (Quot.out e).2
      rcases Sym2.mem_iff.mp hmem with h1 | h1
      · exact Or.inl (Finset.mem_image.mpr ⟨e, h, h1⟩)
      · exact Or.inr (Finset.mem_image.mpr ⟨e, h, h1⟩)
    let R_H := (H \ H₁) ⊔ R_m
    have hRH_le : R_H ≤ H := fun u v h => by
      rcases h with h1 | h2
      · exact h1.1
      · exact (deleteVertsEdges_le _ _) (hRm_le h2)
    have hU_card : (Z₁ ∪ U_m).card ≤ s - 1 := by
      have := Finset.card_union_le Z₁ U_m; dsimp only [k_R] at hUm_card; omega
    have hU_cov : ∀ u v, R_H.Adj u v → u ∈ Z₁ ∪ U_m ∨ v ∈ Z₁ ∪ U_m := fun u v h => by
      rcases h with ⟨h1, h2⟩ | h3
      · simp only [H₁, deleteVertsEdges] at h2
        by_contra h'; push Not at h'
        exact h2 ⟨h1, fun hz => h'.1 (Finset.mem_union_left _ hz), fun hz => h'.2 (Finset.mem_union_left _ hz)⟩
      · rcases hUm_cov u v h3 with h1 | h2
        · exact Or.inl (Finset.mem_union_right _ h1)
        · exact Or.inr (Finset.mem_union_right _ h2)
    obtain ⟨cB, _⟩ := hno_red R_H (Z₁ ∪ U_m) hRH_le hU_card hU_cov
    let H_rem := H₁ \ R_m
    have hH₀_eq : H_rem = deleteVertsEdges H_rem ∅ := by
      ext u v; simp only [deleteVertsEdges, Finset.notMem_empty, not_false_eq_true, and_true]
    have hdeg_rem : ∀ v : Fin N, H_rem.degree v ≤ 1 := fun v => by
      have h1 : H_rem.degree v ≤ H₁.degree v := by
        rw [← H_rem.card_neighborFinset_eq_degree, ← H₁.card_neighborFinset_eq_degree]
        exact Finset.card_le_card (fun w hw => (mem_neighborFinset ..).mpr ((mem_neighborFinset ..).mp hw).1)
      exact le_trans h1 (hdeg₁ v)
    have hex_rem : StarExcessLe H_rem 1 0 := fun ctr leaves _ _ hadj => by
      refine Nat.le_of_eq (Finset.sum_eq_zero (fun i _ => ?_))
      have hsub : leaves i ⊆ H_rem.neighborFinset (ctr i) := fun w hw =>
        (mem_neighborFinset ..).mpr (hadj i w hw)
      have hc := Finset.card_le_card hsub
      rw [H_rem.card_neighborFinset_eq_degree] at hc
      have := hdeg_rem (ctr i); omega
    have hB_cov : ∀ u v, (G \ redUnion_pt G Ks₁ R_H).Adj u v →
        (∃ K ∈ Ks₂, u ∈ K ∧ v ∈ K) ∨ (u ∈ X ∨ v ∈ X) ∨
        (u ∈ K_star ∧ v ∈ K_star) ∨ H_rem.Adj u v := by
      intro u v ⟨hG, hnotR⟩
      by_cases hX : u ∈ X ∨ v ∈ X
      · exact Or.inr (Or.inl hX)
      · push Not at hX
        by_cases hKint : ∃ K ∈ Ks, u ∈ K ∧ v ∈ K
        · obtain ⟨K, hKmem, hu, hv⟩ := hKint
          by_cases hKe : K = K_star
          · subst hKe; exact Or.inr (Or.inr (Or.inl ⟨hu, hv⟩))
          · have hKer : K ∈ Ks.toFinset.erase K_star :=
              Finset.mem_erase.mpr ⟨hKe, List.mem_toFinset.mpr hKmem⟩
            by_cases h1 : K ∈ Ks₁
            · exact absurd (Or.inl ⟨hG, K, h1, hu, hv⟩) hnotR
            · exact Or.inl ⟨K, Finset.mem_sdiff.mpr ⟨hKer, h1⟩, hu, hv⟩
        · have hHuv : H.Adj u v := ⟨(delIntEdgesList_adj_iff G Ks u v).mpr
            ⟨hG, fun K hKm h => hKint ⟨K, hKm, h⟩⟩, hX.1, hX.2⟩
          by_cases h1 : H₁.Adj u v
          · by_cases h2 : R_m.Adj u v
            · exact absurd (Or.inr (Or.inr h2)) hnotR
            · exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))
          · exact absurd (Or.inr (Or.inl ⟨hHuv, h1⟩)) hnotR
    have htight := blue_peel_partition_M1_tight hb cB (H_rem := H_rem) (Z := ∅)
      hH₀_eq (fun v => by convert hdeg_rem v) hex_rem hB_cov
    have hHrem_edges : H_rem.edgeSet.ncard = H₁.edgeSet.ncard - k_R := by
      rw [Set.ncard_eq_toFinset_card' H_rem.edgeSet, ← edgeFinset_card_eq_ncard_pt]
      have heq : H_rem.edgeSet.toFinset = H₁.edgeFinset \ S_e := by
        ext e; induction e using Sym2.ind with
        | _ u v =>
          simp only [Set.mem_toFinset, Finset.mem_sdiff, SimpleGraph.mem_edgeFinset,
            SimpleGraph.mem_edgeSet, H_rem, R_m]; rfl
      have hsdiff := Finset.card_sdiff_add_card_eq_card hSe_sub
      rw [heq]; rw [hSe_card] at hsdiff; omega
    have htauH₁_zero : ∑ h ∈ Finset.Icc 2 D, tauAB H₁ 0 (h - 1) = 0 :=
      Finset.sum_eq_zero (fun h hh => tauAB_eq_zero_of_hasABColoring
        (hasABColoring_zeroOffset (fun v => by have := hdeg₁ v; dsimp only [H₁]; have := (Finset.mem_Icc.mp hh).1; omega) (Or.inl rfl)))
    simp only [Finset.card_empty, mul_zero, add_zero] at htight
    dsimp only [k_R, H₁, b', s, a', W₁, W₂, Ks₂] at he₁ htau₁ htauH₁_zero htight hHrem_edges hnotfit ⊢
    rw [show (1 + 1 : ℕ) = 2 from rfl] at htau₁
    omega
theorem peelDrop_M1_red_tight {N D : ℕ}
    {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hW₂ : (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card < b.length)
    (hnotfit : K_star.card <
      2 * (a.drop (∑ K ∈ Ks₁, K.card / 2)).length +
      excessSum (a.drop (∑ K ∈ Ks₁, K.card / 2))) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    2 * a'.length + excessSum a' + 2 * (b'.length - 1) +
      (∑ h ∈ Finset.Icc 2 D, tauAB H (h - 1) 0) ≤
    K_star.card + 2 * H.edgeSet.ncard := by
  intro W₁ W₂ a' b' H
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  have hXb : X.card < b.length := by omega
  set G₁ := deleteVertsEdges G X
  set b₁ := b.drop X.card
  have hb₁ : IsValidSeq b₁ := isValidSeq_drop hb X.card hXb
  have hArr1 : Arrows G₁ (starForestL b₁) (starForestL a) :=
    arrows_symm (arrows_deleteVertsEdges_right ha hb hArr X hXb)
  have hsdiff : (Ks.toFinset.erase K_star) \ Ks₂ = Ks₁ := Finset.sdiff_sdiff_eq_self hKs₁
  have hb₁_len : ∑ K ∈ Ks₂, K.card / 2 < b₁.length := by
    dsimp only [b₁]; rw [List.length_drop]; omega
  have hres := peelDrop_M1_blue_tight (D := D) hb₁ ha hArr1 hK (Ks₁ := Ks₂) Finset.sdiff_subset (X := ∅)
    hb₁_len (by simp only [hsdiff, Finset.card_empty, add_zero]; exact hnotfit)
  have hH_eq : deleteVertsEdges (delIntEdgesList G₁ Ks) ∅ = H := by
    ext u v; simp only [H, G₁, deleteVertsEdges, delIntEdgesList_adj_iff, Finset.notMem_empty,
      not_false_eq_true, and_true]; tauto
  have hb₁_drop : b₁.drop (∑ K ∈ Ks₂, K.card / 2) = b' := by
    dsimp only [b₁, b', W₂, Ks₂]; rw [List.drop_drop, Nat.add_comm]
  have htau_eq : ∑ h ∈ Finset.Icc 2 D, tauAB H (h - 1) 0 = ∑ h ∈ Finset.Icc 2 D, tauAB H 0 (h - 1) :=
    Finset.sum_congr rfl (fun h _ => tauAB_comm _ _ _)
  dsimp only at hres
  simp only [hsdiff, Finset.card_empty, add_zero, hH_eq, hb₁_drop] at hres
  rw [htau_eq]; exact hres
end Erdos561
end Mod96
