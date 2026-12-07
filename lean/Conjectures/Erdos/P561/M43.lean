import Mathlib.Order.Lattice.Nat
import Conjectures.Erdos.P561.M08
import Conjectures.Erdos.P561.M13
import Conjectures.Erdos.P561.M14
import Conjectures.Erdos.P561.M42
/- Adapted from github.com/rleshner/erdos-561 (1abd4cd12c3782d22916dbf41f4dfaf26c8f4cbc), MIT License, Copyright (c) 2026 Robert Leshner. -/
section Mod274
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private lemma greedy_dom_stage {N : ℕ} (H : SimpleGraph (Fin N)) (K_star : Finset (Fin N))
    (k : ℕ) (hk : 1 ≤ k) (S₀ : Finset (Fin N)) (hS₀ : S₀ ⊆ K_star) :
    ∃ S : Finset (Fin N), S₀ ⊆ S ∧ S ⊆ K_star ∧
      k * (S \ S₀).card + (K_star \ (S ∪ K_star.filter (fun v => ∃ s ∈ S, H.Adj s v))).card ≤
        (K_star \ (S₀ ∪ K_star.filter (fun v => ∃ s ∈ S₀, H.Adj s v))).card ∧
      ∀ v ∈ K_star, ((K_star \ (S ∪ K_star.filter (fun w => ∃ s ∈ S, H.Adj s w))) ∩
        insert v (H.neighborFinset v)).card < k := by
  let uncov : Finset (Fin N) → Finset (Fin N) := fun S =>
    K_star \ (S ∪ K_star.filter (fun w => ∃ s ∈ S, H.Adj s w))
  suffices hmain : ∀ m : ℕ, ∀ S : Finset (Fin N), (uncov S).card = m → S ⊆ K_star →
      ∃ S' : Finset (Fin N), S ⊆ S' ∧ S' ⊆ K_star ∧
        k * (S' \ S).card + (uncov S').card ≤ (uncov S).card ∧
        ∀ v ∈ K_star, (uncov S' ∩ insert v (H.neighborFinset v)).card < k by
    exact hmain (uncov S₀).card S₀ rfl hS₀
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro S hm hSK
    by_cases hex : ∃ v ∈ K_star, k ≤ (uncov S ∩ insert v (H.neighborFinset v)).card
    · obtain ⟨v, hvK, hvk⟩ := hex
      have hv_notS : v ∉ S := by
        intro hvS
        have hemp : uncov S ∩ insert v (H.neighborFinset v) = ∅ := by
          ext w; simp only [Finset.mem_inter, uncov, Finset.mem_sdiff, Finset.mem_union,
            Finset.mem_filter, Finset.mem_insert, mem_neighborFinset, Finset.notMem_empty, iff_false, not_and]
          rintro ⟨hwK, hnot⟩ hor
          rcases hor with rfl | hvw
          · exact hnot (Or.inl hvS)
          · exact hnot (Or.inr ⟨hwK, v, hvS, hvw⟩)
        rw [hemp, Finset.card_empty] at hvk; omega
      set S₁ := insert v S
      have hS₁K : S₁ ⊆ K_star := Finset.insert_subset_iff.mpr ⟨hvK, hSK⟩
      have hdrop : uncov S₁ ⊆ uncov S \ (uncov S ∩ insert v (H.neighborFinset v)) := by
        intro w hw
        have hw' := Finset.mem_sdiff.mp hw
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hw'.1, fun h => hw'.2 ?_⟩, fun h => hw'.2 ?_⟩
        · rcases Finset.mem_union.mp h with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem h1)
          · rcases Finset.mem_filter.mp h2 with ⟨hwK, s, hs, hsw⟩
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwK, s, Finset.mem_insert_of_mem hs, hsw⟩)
        · rcases Finset.mem_insert.mp (Finset.mem_inter.mp h).2 with rfl | hvw
          · exact Finset.mem_union_left _ (Finset.mem_insert_self w S)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw'.1, v, Finset.mem_insert_self v S,
              (mem_neighborFinset ..).mp hvw⟩)
      have hcard_drop : (uncov S₁).card + k ≤ (uncov S).card := by
        have h1 := Finset.card_le_card hdrop
        have h2 := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left (s₁ := uncov S) (s₂ := insert v (H.neighborFinset v)))
        omega
      obtain ⟨S', hS₁S', hS'K, hbd', hterm'⟩ := ih (uncov S₁).card (by omega) S₁ rfl hS₁K
      refine ⟨S', Finset.Subset.trans (Finset.subset_insert v S) hS₁S', hS'K, ?_, hterm'⟩
      have hsdiff_eq : (S' \ S).card = (S' \ S₁).card + 1 := by
        have hv_in : v ∈ S' \ S := Finset.mem_sdiff.mpr ⟨hS₁S' (Finset.mem_insert_self v S), hv_notS⟩
        have heq : (S' \ S).erase v = S' \ S₁ := by
          ext w; simp only [Finset.mem_erase, Finset.mem_sdiff, S₁, Finset.mem_insert]; tauto
        rw [← heq, Finset.card_erase_add_one hv_in]
      rw [hsdiff_eq, mul_add, mul_one]; omega
    · push Not at hex
      exact ⟨S, le_rfl, hSK, by simp, hex⟩
private lemma bipartite_sum_deg_eq {N : ℕ} (H : SimpleGraph (Fin N)) (A B : Finset (Fin N)) :
    ∑ u ∈ A, (B ∩ H.neighborFinset u).card = ∑ w ∈ B, (A ∩ H.neighborFinset w).card := by
  simp_rw [Finset.card_eq_sum_ones]
  have h1 : ∀ u ∈ A, ∑ _x ∈ B ∩ H.neighborFinset u, 1 = ∑ w ∈ B, if H.Adj u w then 1 else 0 := fun u _ => by
    rw [← Finset.sum_filter]; congr 1; ext w; simp [mem_neighborFinset]
  have h2 : ∀ w ∈ B, ∑ _x ∈ A ∩ H.neighborFinset w, 1 = ∑ u ∈ A, if H.Adj u w then 1 else 0 := fun w _ => by
    rw [← Finset.sum_filter]; congr 1; ext u
    simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_filter]
    exact ⟨fun ⟨hu, hwu⟩ => ⟨hu, hwu.symm⟩, fun ⟨hu, huw⟩ => ⟨hu, huw.symm⟩⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]
set_option maxHeartbeats 400000 in
theorem oddDegDComp_domination_two_fifths {N D : ℕ} (hD : 4 ≤ D)
    {G : SimpleGraph (Fin N)} {K_star : Finset (Fin N)}
    (hK : OddDegDComp G D K_star) :
    ∃ S : Finset (Fin N), S ⊆ K_star ∧ 5 * S.card ≤ 2 * K_star.card + 1 ∧
      ∀ v ∈ K_star, v ∈ S ∨ ∃ s ∈ S, G.Adj s v := by
  set H := inducedOn G K_star
  set n := K_star.card
  let cov : Finset (Fin N) → Finset (Fin N) := fun S => S ∪ K_star.filter (fun w => ∃ s ∈ S, H.Adj s w)
  let uncov : Finset (Fin N) → Finset (Fin N) := fun S => K_star \ cov S
  let Wset : Finset (Fin N) → Finset (Fin N) := fun S => cov S \ S
  have hHdeg_leD : ∀ v ∈ K_star, H.degree v ≤ D := fun v hv => by
    have hsub : H.neighborFinset v ⊆ G.neighborFinset v := fun w hw =>
      (mem_neighborFinset ..).mpr ((mem_neighborFinset ..).mp hw).2.2
    have hc := Finset.card_le_card hsub
    rw [H.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree, hK.hdeg_G v hv] at hc; exact hc
  have hHdef : ∀ A : Finset (Fin N), A ⊆ K_star →
      ∑ v ∈ A, (D - H.degree v) ≤ D - 2 := fun A hAK => by
    have hpt : ∀ v ∈ K_star, H.degree v = degIn G K_star v := fun v hv => by
      rw [← H.card_neighborFinset_eq_degree]; unfold degIn; congr 1; ext w
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
      exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun ⟨hw, hadj⟩ => ⟨hv, hw, hadj⟩⟩
    calc ∑ v ∈ A, (D - H.degree v)
        ≤ ∑ v ∈ K_star, (D - H.degree v) := Finset.sum_le_sum_of_subset hAK
      _ = ∑ v ∈ K_star, (D - degIn G K_star v) := Finset.sum_congr rfl (fun v hv => by rw [hpt v hv])
      _ = bdryDef G D K_star := rfl
      _ ≤ D - 2 := hK.hb_le
  have hpart_S : ∀ S : Finset (Fin N), S ⊆ K_star →
      S.card + (Wset S).card + (uncov S).card = n := fun S hSK => by
    have hcov_sub : cov S ⊆ K_star := Finset.union_subset hSK (Finset.filter_subset ..)
    have h1 := Finset.card_sdiff_add_card_eq_card hcov_sub
    have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_union_left (s₁ := S) (s₂ := K_star.filter (fun w => ∃ s ∈ S, H.Adj s w)))
    change (uncov S).card + (cov S).card = n at h1
    change (Wset S).card + S.card = (cov S).card at h2; omega
  have hnbr_split : ∀ S : Finset (Fin N), ∀ u ∈ uncov S,
      H.degree u = (uncov S ∩ H.neighborFinset u).card + (Wset S ∩ H.neighborFinset u).card := fun S u hu => by
    have hdisj : Disjoint (uncov S ∩ H.neighborFinset u) (Wset S ∩ H.neighborFinset u) :=
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
        (Finset.disjoint_left.mpr (fun w hw1 hw2 => (Finset.mem_sdiff.mp hw1).2 (Finset.mem_sdiff.mp hw2).1))
    have hunion : (uncov S ∩ H.neighborFinset u) ∪ (Wset S ∩ H.neighborFinset u) = H.neighborFinset u := by
      ext w; simp only [Finset.mem_union, Finset.mem_inter, mem_neighborFinset, uncov, Wset, Finset.mem_sdiff]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro huw
        have hwK : w ∈ K_star := huw.2.1
        by_cases hwc : w ∈ cov S
        · right; refine ⟨⟨hwc, fun hwS => (Finset.mem_sdiff.mp hu).2
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1, w, hwS, huw.symm⟩))⟩, huw⟩
        · exact Or.inl ⟨⟨hwK, hwc⟩, huw⟩
    calc H.degree u = (H.neighborFinset u).card := (H.card_neighborFinset_eq_degree u).symm
      _ = ((uncov S ∩ H.neighborFinset u) ∪ (Wset S ∩ H.neighborFinset u)).card := by rw [hunion]
      _ = (uncov S ∩ H.neighborFinset u).card + (Wset S ∩ H.neighborFinset u).card := Finset.card_union_of_disjoint hdisj
  obtain ⟨S₁, _, hS₁K, hbd1, hterm1⟩ := greedy_dom_stage H K_star 5 (by omega) ∅ (Finset.empty_subset _)
  obtain ⟨S₂, hS₁₂, hS₂K, hbd2, hterm2⟩ := greedy_dom_stage H K_star 4 (by omega) S₁ hS₁K
  obtain ⟨S₃, hS₂₃, hS₃K, hbd3, hterm3⟩ := greedy_dom_stage H K_star 3 (by omega) S₂ hS₂K
  have hu0_eq : (uncov ∅).card = n := by
    have heq : cov ∅ = ∅ := by ext w; simp [cov]
    simp [uncov, heq, n]
  rw [Finset.sdiff_empty] at hbd1
  set s₁ := S₁.card
  set s₂ := (S₂ \ S₁).card
  set s₃ := (S₃ \ S₂).card
  have hS₂_card : S₂.card = s₁ + s₂ := by
    have h1 := Finset.card_sdiff_add_card_eq_card hS₁₂; linarith only [h1]
  have hS₃_card : S₃.card = s₁ + s₂ + s₃ := by
    have h1 := Finset.card_sdiff_add_card_eq_card hS₂₃; linarith only [h1, hS₂_card]
  set U₁ := uncov S₁; set W₁ := Wset S₁
  set U₂ := uncov S₂; set W₂ := Wset S₂
  set U₃ := uncov S₃; set W₃ := Wset S₃
  change 5 * s₁ + U₁.card ≤ (uncov ∅).card at hbd1
  change 4 * s₂ + U₂.card ≤ U₁.card at hbd2
  change 3 * s₃ + U₃.card ≤ U₂.card at hbd3
  set P_v := U₃.filter (fun u => (U₃ ∩ H.neighborFinset u).card = 1)
  set I_q := U₃ \ P_v
  have hU₃_deg1 : ∀ u ∈ U₃, (U₃ ∩ H.neighborFinset u).card ≤ 1 := fun u hu => by
    have hlt : (U₃ ∩ insert u (H.neighborFinset u)).card < 3 := hterm3 u (Finset.mem_sdiff.mp hu).1
    have hnot : u ∉ U₃ ∩ H.neighborFinset u := fun h => H.loopless.irrefl u ((mem_neighborFinset ..).mp (Finset.mem_inter.mp h).2)
    have heq : U₃ ∩ insert u (H.neighborFinset u) = insert u (U₃ ∩ H.neighborFinset u) := by
      ext w; simp only [Finset.mem_inter, Finset.mem_insert]; constructor
      · rintro ⟨hw, rfl | h2⟩; exact Or.inl rfl; exact Or.inr ⟨hw, h2⟩
      · rintro (rfl | ⟨hw, h2⟩); exact ⟨hu, Or.inl rfl⟩; exact ⟨hw, Or.inr h2⟩
    rw [heq, Finset.card_insert_of_notMem hnot] at hlt; linarith only [hlt]
  have hIq_deg0 : ∀ u ∈ I_q, (U₃ ∩ H.neighborFinset u).card = 0 := fun u hu => by
    have h1 := hU₃_deg1 u (Finset.mem_sdiff.mp hu).1
    have h2 : (U₃ ∩ H.neighborFinset u).card ≠ 1 := fun h =>
      (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1, h⟩)
    omega
  have hPv_match : ∃ S_P : Finset (Fin N), S_P ⊆ P_v ∧ 2 * S_P.card = P_v.card ∧
      ∀ u ∈ P_v, u ∈ S_P ∨ ∃ s ∈ S_P, H.Adj s u := by
    let Gp := inducedOn H P_v
    have hGp_deg1 : ∀ u ∈ P_v, Gp.degree u = 1 := fun u hu => by
      have h1 := (Finset.mem_filter.mp hu).2
      have heq : Gp.neighborFinset u = U₃ ∩ H.neighborFinset u := by
        ext w; rw [SimpleGraph.mem_neighborFinset, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨_, hwP, huw⟩; exact ⟨(Finset.mem_filter.mp hwP).1, huw⟩
        · rintro ⟨hwU, huw⟩
          refine ⟨hu, Finset.mem_filter.mpr ⟨hwU, ?_⟩, huw⟩
          have hle := hU₃_deg1 w hwU
          have hpos : 0 < (U₃ ∩ H.neighborFinset w).card :=
            Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hu).1, (mem_neighborFinset ..).mpr huw.symm⟩⟩
          omega
      rw [← Gp.card_neighborFinset_eq_degree, heq, h1]
    have hGp_out : ∀ u ∉ P_v, Gp.degree u = 0 := fun u hu => by
      rw [← Gp.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw; exact hu ((mem_neighborFinset ..).mp hw).1
    have h2e : 2 * Gp.edgeFinset.card = P_v.card := by
      have hhand := Gp.sum_degrees_eq_twice_card_edges
      rw [← Finset.sum_subset (Finset.subset_univ P_v) (fun u _ hu => hGp_out u hu),
          Finset.sum_congr rfl hGp_deg1, Finset.sum_const, smul_eq_mul, mul_one] at hhand
      linarith only [hhand]
    let pick : Sym2 (Fin N) → Fin N := fun e =>
      if h : ∃ u ∈ P_v, u ∈ e then Classical.choose h else
        ⟨0, by have h1 := hK.hge; have h2 := Finset.card_le_univ K_star; rw [Fintype.card_fin] at h2; linarith only [h1, h2]⟩
    set S_P := Gp.edgeFinset.image pick
    have hpick_mem : ∀ e ∈ Gp.edgeFinset, pick e ∈ P_v ∧ pick e ∈ e := fun e he => by
      induction e using Sym2.ind with | _ x y =>
      have hxy := mem_edgeFinset.mp he
      have hex : ∃ u ∈ P_v, u ∈ s(x, y) := ⟨x, hxy.1, Sym2.mem_mk_left ..⟩
      dsimp only [pick]; rw [dif_pos hex]; exact Classical.choose_spec hex
    have hSP_sub : S_P ⊆ P_v := fun u hu => by
      rcases Finset.mem_image.mp hu with ⟨e, he, rfl⟩; exact (hpick_mem e he).1
    have hSP_card : S_P.card = Gp.edgeFinset.card := by
      refine Finset.card_image_of_injOn (fun e₁ he₁ e₂ he₂ hEq => ?_)
      have h1 := hpick_mem e₁ he₁; have h2 := hpick_mem e₂ he₂
      set u := pick e₁
      have hu2 : u ∈ e₂ := hEq ▸ h2.2
      have hdeg1 : (Gp.neighborFinset u).card ≤ 1 := by rw [Gp.card_neighborFinset_eq_degree, hGp_deg1 u h1.1]
      induction e₁ using Sym2.ind with | _ x₁ y₁ =>
      induction e₂ using Sym2.ind with | _ x₂ y₂ =>
      have ha1 : Gp.Adj x₁ y₁ := mem_edgeFinset.mp he₁
      have ha2 : Gp.Adj x₂ y₂ := mem_edgeFinset.mp he₂
      rcases Sym2.mem_iff.mp h1.2 with hx1 | hy1 <;> rcases Sym2.mem_iff.mp hu2 with hx2 | hy2
      · have hnb1 : y₁ ∈ Gp.neighborFinset u := (mem_neighborFinset ..).mpr (hx1 ▸ ha1)
        have hnb2 : y₂ ∈ Gp.neighborFinset u := (mem_neighborFinset ..).mpr (hx2 ▸ ha2)
        have hy : y₁ = y₂ := Finset.card_le_one.mp hdeg1 y₁ hnb1 y₂ hnb2
        rw [← hx1, ← hx2, hy]
      · have hnb1 : y₁ ∈ Gp.neighborFinset u := (mem_neighborFinset ..).mpr (hx1 ▸ ha1)
        have hnb2 : x₂ ∈ Gp.neighborFinset u := (mem_neighborFinset ..).mpr (hy2 ▸ ha2.symm)
        have hy : y₁ = x₂ := Finset.card_le_one.mp hdeg1 y₁ hnb1 x₂ hnb2
        rw [← hx1, ← hy2, hy, Sym2.eq_swap]
      · have hnb1 : x₁ ∈ Gp.neighborFinset u := (mem_neighborFinset ..).mpr (hy1 ▸ ha1.symm)
        have hnb2 : y₂ ∈ Gp.neighborFinset u := (mem_neighborFinset ..).mpr (hx2 ▸ ha2)
        have hy : x₁ = y₂ := Finset.card_le_one.mp hdeg1 x₁ hnb1 y₂ hnb2
        rw [← hy1, ← hx2, hy, Sym2.eq_swap]
      · have hnb1 : x₁ ∈ Gp.neighborFinset u := (mem_neighborFinset ..).mpr (hy1 ▸ ha1.symm)
        have hnb2 : x₂ ∈ Gp.neighborFinset u := (mem_neighborFinset ..).mpr (hy2 ▸ ha2.symm)
        have hy : x₁ = x₂ := Finset.card_le_one.mp hdeg1 x₁ hnb1 x₂ hnb2
        rw [← hy1, ← hy2, hy]
    refine ⟨S_P, hSP_sub, by linarith only [h2e, hSP_card], fun u hu => ?_⟩
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [Gp.card_neighborFinset_eq_degree, hGp_deg1 u hu]; omega : 0 < (Gp.neighborFinset u).card)
    have huw : Gp.Adj u w := (mem_neighborFinset ..).mp hw
    have he : s(u, w) ∈ Gp.edgeFinset := mem_edgeFinset.mpr huw
    have hp_mem : pick s(u, w) ∈ S_P := Finset.mem_image.mpr ⟨s(u, w), he, rfl⟩
    set z := pick s(u, w)
    rcases Sym2.mem_iff.mp (hpick_mem _ he).2 with h1 | h2
    · exact Or.inl (h1 ▸ hp_mem)
    · have h2' : z = w := h2
      exact Or.inr ⟨z, hp_mem, h2'.symm ▸ huw.2.2.symm⟩
  obtain ⟨S_P, hSP_sub, hSP_card, hSP_dom⟩ := hPv_match
  set p := S_P.card
  set q := I_q.card
  have hU₃_part : 2 * p + q = U₃.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun u => (U₃ ∩ H.neighborFinset u).card = 1) U₃)
    change q + P_v.card = U₃.card at h1; linarith only [h1, hSP_card]
  have hstage4 : ∃ R₂ : Finset (Fin N), R₂ ⊆ W₃ ∧
      2 * R₂.card + (I_q.filter (fun u => ∀ w ∈ R₂, ¬ H.Adj w u)).card ≤ q ∧
      ∀ w ∈ W₃ \ R₂, ((I_q.filter (fun u => ∀ z ∈ R₂, ¬ H.Adj z u)) ∩ H.neighborFinset w).card ≤ 1 := by
    suffices hm4 : ∀ m : ℕ, ∀ R : Finset (Fin N),
        (I_q.filter (fun u => ∀ z ∈ R, ¬ H.Adj z u)).card = m → R ⊆ W₃ →
        ∃ R' : Finset (Fin N), R ⊆ R' ∧ R' ⊆ W₃ ∧
          2 * (R' \ R).card + (I_q.filter (fun u => ∀ z ∈ R', ¬ H.Adj z u)).card ≤
            (I_q.filter (fun u => ∀ z ∈ R, ¬ H.Adj z u)).card ∧
          ∀ w ∈ W₃ \ R', ((I_q.filter (fun u => ∀ z ∈ R', ¬ H.Adj z u)) ∩ H.neighborFinset w).card ≤ 1 by
      obtain ⟨R₂, _, hR₂W, hbd, hterm⟩ := hm4 q ∅ (by simp [q]) (Finset.empty_subset _)
      rw [Finset.sdiff_empty] at hbd; simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
        Finset.filter_true] at hbd
      exact ⟨R₂, hR₂W, hbd, hterm⟩
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro R hm hRW
      set A_R := I_q.filter (fun u => ∀ z ∈ R, ¬ H.Adj z u)
      by_cases hex : ∃ w ∈ W₃ \ R, 2 ≤ (A_R ∩ H.neighborFinset w).card
      · obtain ⟨w, hwWR, hw2⟩ := hex
        have hwW : w ∈ W₃ := (Finset.mem_sdiff.mp hwWR).1
        have hw_notR : w ∉ R := (Finset.mem_sdiff.mp hwWR).2
        set R₁ := insert w R
        have hR₁W : R₁ ⊆ W₃ := Finset.insert_subset_iff.mpr ⟨hwW, hRW⟩
        set A_R₁ := I_q.filter (fun u => ∀ z ∈ R₁, ¬ H.Adj z u)
        have hdrop : A_R₁ = A_R \ (A_R ∩ H.neighborFinset w) := by
          ext u; simp only [A_R₁, A_R, R₁, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_filter,
            Finset.mem_insert, mem_neighborFinset]
          constructor
          · rintro ⟨huI, hall⟩
            exact ⟨⟨huI, fun z hz => hall z (Or.inr hz)⟩, fun ⟨_, hwu⟩ => hall w (Or.inl rfl) hwu⟩
          · rintro ⟨⟨huI, hall⟩, hnot⟩
            refine ⟨huI, fun z hz => ?_⟩
            rcases hz with rfl | hzR
            · exact fun hwu => hnot ⟨⟨huI, hall⟩, hwu⟩
            · exact hall z hzR
        have hcard_drop : A_R₁.card + 2 ≤ A_R.card := by
          have h1 := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left (s₁ := A_R) (s₂ := H.neighborFinset w))
          rw [← hdrop] at h1; linarith only [h1, hw2]
        obtain ⟨R', hR₁R', hR'W, hbd', hterm'⟩ := ih A_R₁.card (by linarith only [hcard_drop, hm]) R₁ rfl hR₁W
        refine ⟨R', Finset.Subset.trans (Finset.subset_insert w R) hR₁R', hR'W, ?_, hterm'⟩
        have hsdiff_eq : (R' \ R).card = (R' \ R₁).card + 1 := by
          have hw_in : w ∈ R' \ R := Finset.mem_sdiff.mpr ⟨hR₁R' (Finset.mem_insert_self w R), hw_notR⟩
          have heq : (R' \ R).erase w = R' \ R₁ := by
            ext z; simp only [Finset.mem_erase, Finset.mem_sdiff, R₁, Finset.mem_insert]; tauto
          rw [← heq, Finset.card_erase_add_one hw_in]
        change 2 * (R' \ R₁).card + _ ≤ A_R₁.card at hbd'
        change 2 * (R' \ R).card + _ ≤ A_R.card
        rw [hsdiff_eq]; linarith only [hbd', hcard_drop]
      · push Not at hex
        exact ⟨R, le_rfl, hRW, by simp [A_R], fun w hw => Nat.lt_succ_iff.mp (hex w hw)⟩
  obtain ⟨R₂, hR₂W, hR₂_bd, hR₂_term⟩ := hstage4
  set I_q' := I_q.filter (fun u => ∀ z ∈ R₂, ¬ H.Adj z u)
  set r := R₂.card
  set q' := I_q'.card
  change 2 * r + q' ≤ q at hR₂_bd
  set S_final := S₃ ∪ R₂ ∪ S_P ∪ I_q'
  have hSfin_sub : S_final ⊆ K_star := by
    refine Finset.union_subset (Finset.union_subset (Finset.union_subset hS₃K ?_) ?_) ?_
    · exact Finset.Subset.trans hR₂W (Finset.Subset.trans Finset.sdiff_subset (Finset.union_subset hS₃K (Finset.filter_subset ..)))
    · exact Finset.Subset.trans hSP_sub (Finset.Subset.trans (Finset.filter_subset ..) Finset.sdiff_subset)
    · exact Finset.Subset.trans (Finset.filter_subset ..) (Finset.Subset.trans Finset.sdiff_subset Finset.sdiff_subset)
  have hSfin_dom : ∀ v ∈ K_star, v ∈ S_final ∨ ∃ s ∈ S_final, G.Adj s v := fun v hvK => by
    by_cases hvc : v ∈ cov S₃
    · rcases Finset.mem_union.mp hvc with hvS | hvN
      · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hvS)))
      · rcases (Finset.mem_filter.mp hvN).2 with ⟨s, hs, hsv⟩
        exact Or.inr ⟨s, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hs)), hsv.2.2⟩
    · have hvU : v ∈ U₃ := Finset.mem_sdiff.mpr ⟨hvK, hvc⟩
      by_cases hvP : v ∈ P_v
      · rcases hSP_dom v hvP with hvSP | ⟨s, hsSP, hsv⟩
        · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_right _ hvSP))
        · exact Or.inr ⟨s, Finset.mem_union_left _ (Finset.mem_union_right _ hsSP), hsv.2.2⟩
      · have hvI : v ∈ I_q := Finset.mem_sdiff.mpr ⟨hvU, hvP⟩
        by_cases hvI' : v ∈ I_q'
        · exact Or.inl (Finset.mem_union_right _ hvI')
        · have hex : ∃ z ∈ R₂, H.Adj z v := by
            by_contra hno; push Not at hno; exact hvI' (Finset.mem_filter.mpr ⟨hvI, hno⟩)
          rcases hex with ⟨z, hzR, hzv⟩
          exact Or.inr ⟨z, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hzR)), hzv.2.2⟩
  have hSfin_card : S_final.card ≤ s₁ + s₂ + s₃ + r + p + q' := by
    have h1 : S_final.card ≤ (S₃ ∪ R₂ ∪ S_P).card + q' := Finset.card_union_le (S₃ ∪ R₂ ∪ S_P) I_q'
    have h2 : (S₃ ∪ R₂ ∪ S_P).card ≤ (S₃ ∪ R₂).card + p := Finset.card_union_le (S₃ ∪ R₂) S_P
    have h3 : (S₃ ∪ R₂).card ≤ S₃.card + r := Finset.card_union_le S₃ R₂
    linarith only [h1, h2, h3, hS₃_card]
  have hI1 : 5 * s₁ + 4 * s₂ + 3 * s₃ + 2 * p + 2 * r + q' ≤ n := by
    linarith only [hbd1, hbd2, hbd3, hu0_eq, hU₃_part, hR₂_bd]
  have hU₁_e_lb : (D - 3) * U₁.card ≤ (∑ w ∈ W₁, (U₁ ∩ H.neighborFinset w).card) + (D - 2) := by
    rw [← bipartite_sum_deg_eq H U₁ W₁]
    have hpt : ∀ u ∈ U₁, D - 3 ≤ (W₁ ∩ H.neighborFinset u).card + (D - H.degree u) := fun u hu => by
      have hsp : H.degree u = (U₁ ∩ H.neighborFinset u).card + (W₁ ∩ H.neighborFinset u).card := hnbr_split S₁ u hu
      have hlt : (U₁ ∩ insert u (H.neighborFinset u)).card < 5 := hterm1 u (Finset.mem_sdiff.mp hu).1
      have hnot : u ∉ U₁ ∩ H.neighborFinset u := fun h => H.loopless.irrefl u ((mem_neighborFinset ..).mp (Finset.mem_inter.mp h).2)
      have heq : U₁ ∩ insert u (H.neighborFinset u) = insert u (U₁ ∩ H.neighborFinset u) := by
        ext w; simp only [Finset.mem_inter, Finset.mem_insert]; constructor
        · rintro ⟨hw, rfl | h2⟩; exact Or.inl rfl; exact Or.inr ⟨hw, h2⟩
        · rintro (rfl | ⟨hw, h2⟩); exact ⟨hu, Or.inl rfl⟩; exact ⟨hw, Or.inr h2⟩
      rw [heq, Finset.card_insert_of_notMem hnot] at hlt
      have hle := hHdeg_leD u (Finset.mem_sdiff.mp hu).1
      have hsub := Nat.add_sub_of_le hle
      have hsub3 := Nat.add_sub_of_le (show 3 ≤ D by linarith only [hD])
      linarith only [hsp, hlt, hsub, hsub3]
    have hs := Finset.sum_le_sum hpt
    rw [Finset.sum_const, smul_eq_mul, mul_comm, Finset.sum_add_distrib] at hs
    have hd := hHdef U₁ Finset.sdiff_subset; linarith only [hs, hd]
  have hU₂_e_lb : (D - 2) * U₂.card ≤ (∑ w ∈ W₂, (U₂ ∩ H.neighborFinset w).card) + (D - 2) := by
    rw [← bipartite_sum_deg_eq H U₂ W₂]
    have hpt : ∀ u ∈ U₂, D - 2 ≤ (W₂ ∩ H.neighborFinset u).card + (D - H.degree u) := fun u hu => by
      have hsp : H.degree u = (U₂ ∩ H.neighborFinset u).card + (W₂ ∩ H.neighborFinset u).card := hnbr_split S₂ u hu
      have hlt : (U₂ ∩ insert u (H.neighborFinset u)).card < 4 := hterm2 u (Finset.mem_sdiff.mp hu).1
      have hnot : u ∉ U₂ ∩ H.neighborFinset u := fun h => H.loopless.irrefl u ((mem_neighborFinset ..).mp (Finset.mem_inter.mp h).2)
      have heq : U₂ ∩ insert u (H.neighborFinset u) = insert u (U₂ ∩ H.neighborFinset u) := by
        ext w; simp only [Finset.mem_inter, Finset.mem_insert]; constructor
        · rintro ⟨hw, rfl | h2⟩; exact Or.inl rfl; exact Or.inr ⟨hw, h2⟩
        · rintro (rfl | ⟨hw, h2⟩); exact ⟨hu, Or.inl rfl⟩; exact ⟨hw, Or.inr h2⟩
      rw [heq, Finset.card_insert_of_notMem hnot] at hlt
      have hle := hHdeg_leD u (Finset.mem_sdiff.mp hu).1
      have hsub := Nat.add_sub_of_le hle
      have hsub2 := Nat.add_sub_of_le (show 2 ≤ D by linarith only [hD])
      linarith only [hsp, hlt, hsub, hsub2]
    have hs := Finset.sum_le_sum hpt
    rw [Finset.sum_const, smul_eq_mul, mul_comm, Finset.sum_add_distrib] at hs
    have hd := hHdef U₂ Finset.sdiff_subset; linarith only [hs, hd]
  have hU₂_e_ub : ∑ w ∈ W₂, (U₂ ∩ H.neighborFinset w).card ≤ 3 * W₂.card := by
    calc ∑ w ∈ W₂, (U₂ ∩ H.neighborFinset w).card
        ≤ ∑ _w ∈ W₂, 3 := Finset.sum_le_sum (fun w hw => by
          have hwK : w ∈ K_star := (Finset.union_subset hS₂K (Finset.filter_subset ..)) (Finset.mem_sdiff.mp hw).1
          have hlt : (U₂ ∩ insert w (H.neighborFinset w)).card < 4 := hterm2 w hwK
          have hsub : U₂ ∩ H.neighborFinset w ⊆ U₂ ∩ insert w (H.neighborFinset w) :=
            Finset.inter_subset_inter_left (Finset.subset_insert ..)
          have hc := Finset.card_le_card hsub; linarith only [hlt, hc])
      _ = 3 * W₂.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hU₃_e_lb : (D - 1) * (2 * p) + D * q ≤ (∑ w ∈ W₃, (U₃ ∩ H.neighborFinset w).card) + (D - 2) := by
    rw [← bipartite_sum_deg_eq H U₃ W₃]
    have hpt : ∀ u ∈ U₃, (if u ∈ P_v then D - 1 else D) ≤ (W₃ ∩ H.neighborFinset u).card + (D - H.degree u) := fun u hu => by
      have hsp : H.degree u = (U₃ ∩ H.neighborFinset u).card + (W₃ ∩ H.neighborFinset u).card := hnbr_split S₃ u hu
      have hle := hHdeg_leD u (Finset.mem_sdiff.mp hu).1
      have hsub := Nat.add_sub_of_le hle
      have hsub1 := Nat.add_sub_of_le (show 1 ≤ D by linarith only [hD])
      split_ifs with huP
      · have h1 := (Finset.mem_filter.mp huP).2; linarith only [hsp, hsub, hsub1, h1]
      · have h0 := hIq_deg0 u (Finset.mem_sdiff.mpr ⟨hu, huP⟩); linarith only [hsp, hsub, h0]
    have hs := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib] at hs
    have hlhs : ∑ u ∈ U₃, (if u ∈ P_v then D - 1 else D) = (D - 1) * (2 * p) + D * q := by
      have hdisj : Disjoint P_v I_q := Finset.disjoint_sdiff
      have hunion : P_v ∪ I_q = U₃ := Finset.union_sdiff_of_subset (Finset.filter_subset ..)
      rw [← hunion, Finset.sum_union hdisj]
      have h1 : ∑ u ∈ P_v, (if u ∈ P_v then D - 1 else D) = (D - 1) * (2 * p) := by
        rw [Finset.sum_congr rfl (fun u hu => if_pos hu), Finset.sum_const, smul_eq_mul, mul_comm, hSP_card]
      have h2 : ∑ u ∈ I_q, (if u ∈ P_v then D - 1 else D) = D * q := by
        rw [Finset.sum_congr rfl (fun u hu => if_neg (Finset.mem_sdiff.mp hu).2), Finset.sum_const, smul_eq_mul, mul_comm]
      rw [h1, h2]
    rw [hlhs] at hs
    have hd := hHdef U₃ Finset.sdiff_subset; linarith only [hs, hd]
  have hU₃_e_ub : ∑ w ∈ W₃, (U₃ ∩ H.neighborFinset w).card ≤ 2 * W₃.card := by
    calc ∑ w ∈ W₃, (U₃ ∩ H.neighborFinset w).card
        ≤ ∑ _w ∈ W₃, 2 := Finset.sum_le_sum (fun w hw => by
          have hwK : w ∈ K_star := (Finset.union_subset hS₃K (Finset.filter_subset ..)) (Finset.mem_sdiff.mp hw).1
          have hlt : (U₃ ∩ insert w (H.neighborFinset w)).card < 3 := hterm3 w hwK
          have hsub : U₃ ∩ H.neighborFinset w ⊆ U₃ ∩ insert w (H.neighborFinset w) :=
            Finset.inter_subset_inter_left (Finset.subset_insert ..)
          have hc := Finset.card_le_card hsub; linarith only [hlt, hc])
      _ = 2 * W₃.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hIq'_e_lb : D * q' ≤ (W₃ \ R₂).card + (D - 2) := by
    have hle_sum : ∑ u ∈ I_q', ((W₃ \ R₂) ∩ H.neighborFinset u).card ≤ (W₃ \ R₂).card := by
      rw [bipartite_sum_deg_eq H I_q' (W₃ \ R₂)]
      calc ∑ w ∈ W₃ \ R₂, (I_q' ∩ H.neighborFinset w).card
          ≤ ∑ _w ∈ W₃ \ R₂, 1 := Finset.sum_le_sum (fun w hw => hR₂_term w hw)
        _ = (W₃ \ R₂).card := by simp
    have hpt : ∀ u ∈ I_q', D ≤ ((W₃ \ R₂) ∩ H.neighborFinset u).card + (D - H.degree u) := fun u hu => by
      have huI : u ∈ I_q := (Finset.mem_filter.mp hu).1
      have huU : u ∈ U₃ := (Finset.mem_sdiff.mp huI).1
      have hsp : H.degree u = (U₃ ∩ H.neighborFinset u).card + (W₃ ∩ H.neighborFinset u).card := hnbr_split S₃ u huU
      have h0 := hIq_deg0 u huI
      have hEq : (W₃ \ R₂) ∩ H.neighborFinset u = W₃ ∩ H.neighborFinset u := by
        ext w; simp only [Finset.mem_inter, Finset.mem_sdiff, mem_neighborFinset]
        constructor
        · rintro ⟨⟨hw, _⟩, huw⟩; exact ⟨hw, huw⟩
        · rintro ⟨hw, huw⟩
          exact ⟨⟨hw, fun hwR => (Finset.mem_filter.mp hu).2 w hwR huw.symm⟩, huw⟩
      rw [hEq]
      have hle := hHdeg_leD u (Finset.mem_sdiff.mp huU).1
      have hsub := Nat.add_sub_of_le hle
      linarith only [hsp, h0, hsub]
    have hs := Finset.sum_le_sum hpt
    rw [Finset.sum_const, smul_eq_mul, mul_comm, Finset.sum_add_distrib] at hs
    have hd := hHdef I_q' (Finset.Subset.trans (Finset.filter_subset ..) (Finset.Subset.trans Finset.sdiff_subset Finset.sdiff_subset))
    linarith only [hs, hle_sum, hd]
  have hW₁_eq : s₁ + W₁.card + U₁.card = n := hpart_S S₁ hS₁K
  have hW₂_eq : s₁ + s₂ + W₂.card + U₂.card = n := by have h := hpart_S S₂ hS₂K; linarith only [h, hS₂_card]
  have hW₃_eq : s₁ + s₂ + s₃ + W₃.card + (2 * p + q) = n := by have h := hpart_S S₃ hS₃K; linarith only [h, hS₃_card, hU₃_part]
  have hW₄_eq : (W₃ \ R₂).card + r = W₃.card := Finset.card_sdiff_add_card_eq_card hR₂W
  have hU₂_ge : 3 * s₃ + 2 * p + 2 * r + q' ≤ U₂.card := by linarith only [hbd3, hU₃_part, hR₂_bd]
  have hU₁_ge : 4 * s₂ + 3 * s₃ + 2 * p + 2 * r + q' ≤ U₁.card := by linarith only [hbd2, hU₂_ge]
  refine ⟨S_final, hSfin_sub, ?_, hSfin_dom⟩
  by_cases hD4 : D = 4
  · subst hD4
    have hU₁_e_ub4 : ∑ w ∈ W₁, (U₁ ∩ H.neighborFinset w).card ≤ 3 * W₁.card := by
      calc ∑ w ∈ W₁, (U₁ ∩ H.neighborFinset w).card
          ≤ ∑ _w ∈ W₁, 3 := Finset.sum_le_sum (fun w hw => by
            have hwc : w ∈ cov S₁ := (Finset.mem_sdiff.mp hw).1
            have hw_notS : w ∉ S₁ := (Finset.mem_sdiff.mp hw).2
            have hwN : w ∈ K_star.filter (fun z => ∃ s ∈ S₁, H.Adj s z) :=
              (Finset.mem_union.mp hwc).elim (fun h => absurd h hw_notS) id
            obtain ⟨hwK, s, hsS, hsw⟩ := Finset.mem_filter.mp hwN
            have hsub : U₁ ∩ H.neighborFinset w ⊆ (H.neighborFinset w).erase s := fun z hz => by
              rw [Finset.mem_erase, mem_neighborFinset]
              exact ⟨fun hzs => (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz).1).2 (Finset.mem_union_left _ (hzs ▸ hsS)),
                (mem_neighborFinset ..).mp (Finset.mem_inter.mp hz).2⟩
            have hs_in : s ∈ H.neighborFinset w := (mem_neighborFinset ..).mpr hsw.symm
            have hc := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem hs_in, H.card_neighborFinset_eq_degree] at hc
            have hle := hHdeg_leD w hwK
            exact le_trans hc (Nat.sub_le_sub_right hle 1))
        _ = 3 * W₁.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hE1 : 3 * s₁ + 16 * s₂ + 12 * s₃ + 8 * p + 8 * r + 4 * q' ≤ 3 * n + 2 := by
      linarith only [hU₁_e_lb, hU₁_e_ub4, hW₁_eq, hU₁_ge]
    have hE2 : 3 * s₁ + 3 * s₂ + 15 * s₃ + 10 * p + 10 * r + 5 * q' ≤ 3 * n + 2 := by
      linarith only [hU₂_e_lb, hU₂_e_ub, hW₂_eq, hU₂_ge]
    have hE3 : s₁ + s₂ + s₃ + 5 * p + 6 * r + 3 * q' ≤ n + 1 := by
      have h2 : 2 * (s₁ + s₂ + s₃ + 5 * p + 6 * r + 3 * q') ≤ 2 * (n + 1) := by
        linarith only [hU₃_e_lb, hU₃_e_ub, hW₃_eq, hR₂_bd]
      linarith only [h2]
    have hE4 : s₁ + s₂ + s₃ + 2 * p + 3 * r + 5 * q' ≤ n + 2 := by
      linarith only [hIq'_e_lb, hW₄_eq, hW₃_eq, hR₂_bd]
    have hcomb : 559 * S_final.card ≤ 222 * n + 188 := by
      linarith only [hSfin_card, hE1, hE2, hI1, hE3, hE4]
    have h5 : 559 * (5 * S_final.card) < 559 * (2 * n + 2) := by linarith only [hcomb]
    have hlt := Nat.lt_of_mul_lt_mul_left h5
    linarith only [hlt]
  ·
    have hD5 : 5 ≤ D := Nat.succ_le_of_lt (lt_of_le_of_ne hD (Ne.symm hD4))
    have hU₁_e_ub5 : ∑ w ∈ W₁, (U₁ ∩ H.neighborFinset w).card ≤ 4 * W₁.card := by
      calc ∑ w ∈ W₁, (U₁ ∩ H.neighborFinset w).card
          ≤ ∑ _w ∈ W₁, 4 := Finset.sum_le_sum (fun w hw => by
            have hwK : w ∈ K_star := (Finset.union_subset hS₁K (Finset.filter_subset ..)) (Finset.mem_sdiff.mp hw).1
            have hlt : (U₁ ∩ insert w (H.neighborFinset w)).card < 5 := hterm1 w hwK
            have hsub : U₁ ∩ H.neighborFinset w ⊆ U₁ ∩ insert w (H.neighborFinset w) :=
              Finset.inter_subset_inter_left (Finset.subset_insert ..)
            have hc := Finset.card_le_card hsub; linarith only [hlt, hc])
        _ = 4 * W₁.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hD5_add : ∀ a b : ℕ, a ≤ b → a + (b - a) = b := fun a b h => Nat.add_sub_of_le h
    have hD5_sub1 : (D - 3) + 1 = D - 2 := by
      have h1 := hD5_add 3 D (by linarith only [hD5])
      have h2 := hD5_add 2 D (by linarith only [hD5])
      linarith only [h1, h2]
    have hD5_sub3 : (D - 5) + 3 = D - 2 := by
      have h1 := hD5_add 5 D hD5
      have h2 := hD5_add 2 D (by linarith only [hD5])
      linarith only [h1, h2]
    have hD5_sub4 : 4 + (D - 5) = D - 1 := by
      have h1 := hD5_add 5 D hD5
      have h2 := hD5_add 1 D (by linarith only [hD5])
      linarith only [h1, h2]
    have hD5_sub5 : 5 + (D - 5) = D := hD5_add 5 D hD5
    have hD5_ge2 : 2 ≤ D - 3 := by
      have h1 := hD5_add 3 D (by linarith only [hD5]); linarith only [h1, hD5]
    have hD5_ge3 : 3 ≤ D - 2 := by
      have h1 := hD5_add 2 D (by linarith only [hD5]); linarith only [h1, hD5]
    have hD5_1 : 2 * U₁.card ≤ 4 * W₁.card + 3 := by
      by_cases h0 : U₁.card = 0
      · rw [h0]; linarith only []
      · have hpos : 1 ≤ U₁.card := Nat.pos_of_ne_zero h0
        have h1 : 2 * (U₁.card - 1) ≤ (D - 3) * (U₁.card - 1) := Nat.mul_le_mul_right _ hD5_ge2
        have h2 : (D - 3) * U₁.card = (D - 3) * (U₁.card - 1) + (D - 3) := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel hpos]
        have h4 : 2 * (U₁.card - 1) + 2 = 2 * U₁.card := by
          have := Nat.sub_add_cancel hpos; linarith only [this]
        linarith only [hU₁_e_lb, hU₁_e_ub5, h1, h2, hD5_sub1, h4]
    have hD5_2 : 3 * U₂.card ≤ 3 * W₂.card + 3 := by
      by_cases h0 : U₂.card = 0
      · rw [h0]; linarith only []
      · have hpos : 1 ≤ U₂.card := Nat.pos_of_ne_zero h0
        have h1 : 3 * (U₂.card - 1) ≤ (D - 2) * (U₂.card - 1) := Nat.mul_le_mul_right _ hD5_ge3
        have h2 : (D - 2) * U₂.card = (D - 2) * (U₂.card - 1) + (D - 2) := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel hpos]
        have h4 : 3 * (U₂.card - 1) + 3 = 3 * U₂.card := by
          have := Nat.sub_add_cancel hpos; linarith only [this]
        linarith only [hU₂_e_lb, hU₂_e_ub, h1, h2, h4]
    have hD5_3 : 8 * p + 5 * q ≤ 2 * W₃.card + 3 := by
      by_cases h0 : 2 * p + q = 0
      · have hp0 : p = 0 := by linarith only [h0]
        have hq0 : q = 0 := by linarith only [h0]
        rw [hp0, hq0]; linarith only []
      · have hpos : 1 ≤ 2 * p + q := Nat.pos_of_ne_zero h0
        have h1 : (D - 5) * 1 ≤ (D - 5) * (2 * p + q) := Nat.mul_le_mul_left _ hpos
        have h2a : (D - 1) * (2 * p) = 4 * (2 * p) + (D - 5) * (2 * p) := by
          rw [← Nat.add_mul, hD5_sub4]
        have h2b : D * q = 5 * q + (D - 5) * q := by
          rw [← Nat.add_mul, hD5_sub5]
        have h2c : (D - 5) * (2 * p + q) = (D - 5) * (2 * p) + (D - 5) * q := Nat.mul_add ..
        linarith only [hU₃_e_lb, hU₃_e_ub, h1, h2a, h2b, h2c, hD5_sub3]
    have hD5_4 : 5 * q' ≤ (W₃ \ R₂).card + 3 := by
      by_cases h0 : q' = 0
      · rw [h0]; linarith only []
      · have hpos : 1 ≤ q' := Nat.pos_of_ne_zero h0
        have h1 : (D - 5) * 1 ≤ (D - 5) * q' := Nat.mul_le_mul_left _ hpos
        have h2 : D * q' = 5 * q' + (D - 5) * q' := by
          rw [← Nat.add_mul, hD5_sub5]
        linarith only [hIq'_e_lb, h1, h2, hD5_sub3]
    have hE1 : 2 * s₁ + 12 * s₂ + 9 * s₃ + 6 * p + 6 * r + 3 * q' ≤ 2 * n + 1 := by
      have h2 : 2 * (2 * s₁ + 12 * s₂ + 9 * s₃ + 6 * p + 6 * r + 3 * q') < 2 * (2 * n + 2) := by
        linarith only [hD5_1, hW₁_eq, hU₁_ge]
      have hlt := Nat.lt_of_mul_lt_mul_left h2
      linarith only [hlt]
    have hE2 : s₁ + s₂ + 6 * s₃ + 4 * p + 4 * r + 2 * q' ≤ n + 1 := by
      have h3 : 3 * (s₁ + s₂ + 6 * s₃ + 4 * p + 4 * r + 2 * q') ≤ 3 * (n + 1) := by
        linarith only [hD5_2, hW₂_eq, hU₂_ge]
      linarith only [h3]
    have hE3 : 2 * s₁ + 2 * s₂ + 2 * s₃ + 12 * p + 14 * r + 7 * q' ≤ 2 * n + 3 := by
      linarith only [hD5_3, hW₃_eq, hR₂_bd]
    have hE4 : s₁ + s₂ + s₃ + 2 * p + 3 * r + 6 * q' ≤ n + 3 := by
      linarith only [hD5_4, hW₄_eq, hW₃_eq, hR₂_bd]
    have hcomb : 49 * S_final.card ≤ 19 * n + 20 := by
      linarith only [hSfin_card, hE1, hE2, hI1, hE3, hE4]
    have hn1 : 1 ≤ n := by have h := hK.hge; linarith only [h]
    have h5 : 49 * (5 * S_final.card) < 49 * (2 * n + 2) := by linarith only [hcomb, hn1]
    have hlt := Nat.lt_of_mul_lt_mul_left h5
    linarith only [hlt]
theorem oddDegDComp_partial_cover_bound {N D : ℕ} (hD : 4 ≤ D)
    {G : SimpleGraph (Fin N)} {K_star : Finset (Fin N)}
    (hK : OddDegDComp G D K_star) (m : ℕ) :
    ∃ R : SimpleGraph (Fin N), R ≤ inducedOn G K_star ∧ matchingNum R ≤ m ∧
      (2 * K_star.card + 1 ≤ 5 * m → ∀ v ∈ K_star, 1 ≤ R.degree v) ∧
      2 * (K_star.filter (fun v => R.degree v = 0)).card ≤ 2 * K_star.card + 1 - 5 * m := by
  obtain ⟨S, hSK, hS_card, hS_dom⟩ := oddDegDComp_domination_two_fifths hD hK
  set H := inducedOn G K_star
  have hHdeg_pos : ∀ v ∈ K_star, 1 ≤ H.degree v := fun v hv => by
    have hpt : H.degree v = degIn G K_star v := by
      rw [← H.card_neighborFinset_eq_degree]; unfold degIn; congr 1; ext w
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
      exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun ⟨hw, hadj⟩ => ⟨hv, hw, hadj⟩⟩
    have hdef : D - degIn G K_star v ≤ bdryDef G D K_star :=
      Finset.single_le_sum (f := fun u => D - degIn G K_star u) (fun _ _ => Nat.zero_le _) hv
    have := hK.hb_le; omega
  let mkR : Finset (Fin N) → SimpleGraph (Fin N) := fun S' =>
    { Adj := fun x y => H.Adj x y ∧ (x ∈ S' ∨ y ∈ S')
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
      loopless := ⟨fun x h => H.loopless.irrefl x h.1⟩ }
  have hmkR_le : ∀ S', mkR S' ≤ H := fun _ _ _ h => h.1
  have hmkR_nu : ∀ S', matchingNum (mkR S') ≤ S'.card := fun S' => by
    obtain ⟨M, hMle, hMdeg, hMc⟩ := hasMatchingOfSize_matchingNum (mkR S')
    have hsub : M.edgeFinset ⊆ S'.biUnion (fun s => (M.neighborFinset s).image (fun w => s(s, w))) := by
      intro e he; induction e using Sym2.ind with | _ x y =>
      have hMxy := mem_edgeFinset.mp he
      rcases (hMle hMxy).2 with hx | hy
      · exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨y, (mem_neighborFinset ..).mpr hMxy, rfl⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_image.mpr ⟨x, (mem_neighborFinset ..).mpr hMxy.symm, Sym2.eq_swap⟩⟩
    have hc := le_trans (Finset.card_le_card hsub) (Finset.card_biUnion_le.trans (by
      calc ∑ s ∈ S', ((M.neighborFinset s).image (fun w => s(s, w))).card
          ≤ ∑ s ∈ S', (M.neighborFinset s).card := Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
        _ ≤ ∑ _s ∈ S', 1 := Finset.sum_le_sum (fun s _ => by rw [M.card_neighborFinset_eq_degree]; exact hMdeg s)
        _ = S'.card := by simp))
    have hMe : M.edgeFinset.card = M.edgeSet.ncard := by rw [← M.coe_edgeFinset, Set.ncard_coe_finset]
    omega
  have hmkR_deg : ∀ S' : Finset (Fin N), S' ⊆ K_star → ∀ v ∈ K_star,
      (v ∈ S' ∨ ∃ s ∈ S', G.Adj s v) → 1 ≤ @SimpleGraph.degree _ (mkR S') v _ := fun S' hS'K v hvK hcov => by
    rw [← (mkR S').card_neighborFinset_eq_degree]
    rcases hcov with hvS' | ⟨s, hsS', hsv⟩
    · obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [H.card_neighborFinset_eq_degree]; exact hHdeg_pos v hvK : 0 < (H.neighborFinset v).card)
      exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset ..).mpr ⟨(mem_neighborFinset ..).mp hw, Or.inl hvS'⟩⟩
    · exact Finset.card_pos.mpr ⟨s, (mem_neighborFinset ..).mpr ⟨⟨hvK, hS'K hsS', hsv.symm⟩, Or.inr hsS'⟩⟩
  by_cases hm_ge : S.card ≤ m
  · refine ⟨mkR S, hmkR_le S, le_trans (hmkR_nu S) hm_ge,
      fun _ v hvK => by convert hmkR_deg S hSK v hvK (hS_dom v hvK), ?_⟩
    have hemp : K_star.filter (fun v => (mkR S).degree v = 0) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
      have hpos : 1 ≤ (mkR S).degree v := by convert hmkR_deg S hSK v (Finset.mem_filter.mp hv).1 (hS_dom v (Finset.mem_filter.mp hv).1)
      have h0 := (Finset.mem_filter.mp hv).2; omega
    have hzero : 2 * (K_star.filter (fun v => (mkR S).degree v = 0)).card ≤ 2 * K_star.card + 1 - 5 * m := by
      rw [hemp, Finset.card_empty, mul_zero]; exact Nat.zero_le _
    convert hzero
  ·
    push Not at hm_ge
    let assign : Fin N → Fin N := fun v =>
      if hv : v ∈ S then v
      else if h : ∃ s ∈ S, G.Adj s v then Classical.choose h
      else v
    let fiber : Fin N → Finset (Fin N) := fun s => K_star.filter (fun v => assign v = s)
    have hassign_in : ∀ v ∈ K_star, assign v ∈ S := fun v hv => by
      dsimp only [assign]
      by_cases hvS : v ∈ S
      · rw [dif_pos hvS]; exact hvS
      · rw [dif_neg hvS]
        have hex : ∃ s ∈ S, G.Adj s v := (hS_dom v hv).elim (fun h => absurd h hvS) id
        rw [dif_pos hex]; exact (Classical.choose_spec hex).1
    have hsum_fib : ∑ s ∈ S, (fiber s).card = K_star.card := by
      rw [← Finset.card_biUnion (fun s₁ _ s₂ _ hne => Finset.disjoint_left.mpr (fun v hv1 hv2 =>
        hne ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2)))]
      congr 1; ext v; simp only [Finset.mem_biUnion, fiber, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hv, _⟩ => hv, fun hv => ⟨assign v, hassign_in v hv, hv, rfl⟩⟩
    have hex_S' : ∃ S' : Finset (Fin N), S' ⊆ S ∧ S'.card = m ∧
        m * K_star.card ≤ S.card * ∑ s ∈ S', (fiber s).card := by
      by_cases hm0 : m = 0
      · subst hm0; exact ⟨∅, Finset.empty_subset _, Finset.card_empty, by simp⟩
      · have hne_P : (S.powersetCard m).Nonempty := by
          obtain ⟨S₀, hS₀sub, hS₀c⟩ := Finset.exists_subset_card_eq (le_of_lt hm_ge)
          exact ⟨S₀, Finset.mem_powersetCard.mpr ⟨hS₀sub, hS₀c⟩⟩
        obtain ⟨S', hS'P, hS'max⟩ := Finset.exists_max_image (S.powersetCard m) (fun T => ∑ s ∈ T, (fiber s).card) hne_P
        rcases Finset.mem_powersetCard.mp hS'P with ⟨hS'sub, hS'card⟩
        refine ⟨S', hS'sub, hS'card, ?_⟩
        have htot_eq : ∑ T ∈ S.powersetCard m, ∑ s ∈ T, (fiber s).card =
            Nat.choose (S.card - 1) (m - 1) * K_star.card := by
          rw [← hsum_fib]
          have hswap : ∑ T ∈ S.powersetCard m, ∑ s ∈ T, (fiber s).card =
              ∑ s ∈ S, ((S.powersetCard m).filter (fun T => s ∈ T)).card * (fiber s).card := by
            trans ∑ T ∈ S.powersetCard m, ∑ s ∈ S, (if s ∈ T then (fiber s).card else 0)
            · refine Finset.sum_congr rfl (fun T hT => ?_)
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                  Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hT).1]
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun s _ => ?_)
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
          rw [hswap, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun s hs => ?_)
          congr 1
          have hbij : (S.powersetCard m).filter (fun T => s ∈ T) =
              ((S.erase s).powersetCard (m - 1)).image (insert s) := by
            ext T; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image]
            constructor
            · rintro ⟨⟨hTS, hTc⟩, hsT⟩
              refine ⟨T.erase s, ⟨Finset.erase_subset_erase s hTS, by rw [Finset.card_erase_of_mem hsT, hTc]⟩,
                Finset.insert_erase hsT⟩
            · rintro ⟨T', ⟨hT'S, hT'c⟩, rfl⟩
              have hs_not : s ∉ T' := fun h => (Finset.mem_erase.mp (hT'S h)).1 rfl
              exact ⟨⟨Finset.insert_subset_iff.mpr ⟨hs, Finset.Subset.trans hT'S (Finset.erase_subset s S)⟩,
                by rw [Finset.card_insert_of_notMem hs_not, hT'c]; omega⟩, Finset.mem_insert_self s T'⟩
          rw [hbij, Finset.card_image_of_injOn (fun T₁ hT₁ T₂ hT₂ hEq => by
            have h1 : s ∉ T₁ := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hT₁).1 h)).1 rfl
            have h2 : s ∉ T₂ := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hT₂).1 h)).1 rfl
            have := congrArg (fun X => X.erase s) hEq
            rwa [Finset.erase_insert h1, Finset.erase_insert h2] at this),
            Finset.card_powersetCard, Finset.card_erase_of_mem hs]
        have hle_max : ∑ T ∈ S.powersetCard m, ∑ s ∈ T, (fiber s).card ≤
            (S.powersetCard m).card * ∑ s ∈ S', (fiber s).card := by
          calc ∑ T ∈ S.powersetCard m, ∑ s ∈ T, (fiber s).card
              ≤ ∑ _T ∈ S.powersetCard m, ∑ s ∈ S', (fiber s).card := Finset.sum_le_sum hS'max
            _ = (S.powersetCard m).card * ∑ s ∈ S', (fiber s).card := by rw [Finset.sum_const, smul_eq_mul]
        rw [htot_eq, Finset.card_powersetCard] at hle_max
        have hch_id : m * Nat.choose S.card m = S.card * Nat.choose (S.card - 1) (m - 1) := by
          have h1 := Nat.add_one_mul_choose_eq (S.card - 1) (m - 1)
          rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)] at h1
          linarith only [h1]
        have hch_pos : 0 < Nat.choose S.card m := Nat.choose_pos (le_of_lt hm_ge)
        have hmul : Nat.choose S.card m * (m * K_star.card) ≤
            Nat.choose S.card m * (S.card * ∑ s ∈ S', (fiber s).card) := by
          calc Nat.choose S.card m * (m * K_star.card)
              = (m * Nat.choose S.card m) * K_star.card := by ring
            _ = S.card * (Nat.choose (S.card - 1) (m - 1) * K_star.card) := by rw [hch_id]; ring
            _ ≤ S.card * (Nat.choose S.card m * ∑ s ∈ S', (fiber s).card) := Nat.mul_le_mul_left _ hle_max
            _ = Nat.choose S.card m * (S.card * ∑ s ∈ S', (fiber s).card) := by ring
        exact Nat.le_of_mul_le_mul_left hmul hch_pos
    obtain ⟨S', hS'sub, hS'card, hS'avg⟩ := hex_S'
    have hS'K : S' ⊆ K_star := Finset.Subset.trans hS'sub hSK
    refine ⟨mkR S', hmkR_le S', le_trans (hmkR_nu S') (le_of_eq hS'card),
      fun h5m => absurd h5m (by omega), ?_⟩
    set A := K_star.filter (fun v => (mkR S').degree v = 0)
    have hcov_sub : S'.biUnion fiber ⊆ K_star \ A := by
      intro v hv
      rcases Finset.mem_biUnion.mp hv with ⟨s, hsS', hvf⟩
      rcases Finset.mem_filter.mp hvf with ⟨hvK, hassign⟩
      refine Finset.mem_sdiff.mpr ⟨hvK, fun h0 => ?_⟩
      have hdeg0 := (Finset.mem_filter.mp h0).2
      have hcov_v : v ∈ S' ∨ ∃ s' ∈ S', G.Adj s' v := by
        dsimp only [assign] at hassign
        by_cases hvS : v ∈ S
        · rw [dif_pos hvS] at hassign; exact Or.inl (hassign ▸ hsS')
        · rw [dif_neg hvS] at hassign
          have hex : ∃ s' ∈ S, G.Adj s' v := (hS_dom v hvK).elim (fun h => absurd h hvS) id
          rw [dif_pos hex] at hassign
          exact Or.inr ⟨s, hsS', hassign ▸ (Classical.choose_spec hex).2⟩
      have hpos : 1 ≤ (mkR S').degree v := by convert hmkR_deg S' hS'K v hvK hcov_v
      exact absurd hdeg0 (Nat.ne_of_gt hpos)
    have hcov_card : ∑ s ∈ S', (fiber s).card = (S'.biUnion fiber).card := by
      rw [Finset.card_biUnion (fun s₁ _ s₂ _ hne => Finset.disjoint_left.mpr (fun v hv1 hv2 =>
        hne ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2)))]
    have hA_le : (∑ s ∈ S', (fiber s).card) + A.card ≤ K_star.card := by
      have h1 := Finset.card_le_card hcov_sub
      have h2 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun v => (mkR S').degree v = 0) K_star)
      change (K_star \ A).card + A.card = K_star.card at h2
      linarith only [h1, h2, hcov_card]
    have hKpos : 0 < K_star.card := by have h := hK.hge; linarith only [h]
    have h5step : 5 * m * K_star.card ≤ (2 * K_star.card + 1) * (K_star.card - A.card) := by
      calc 5 * m * K_star.card = 5 * (m * K_star.card) := by ring
        _ ≤ 5 * (S.card * ∑ s ∈ S', (fiber s).card) := Nat.mul_le_mul_left 5 hS'avg
        _ = (5 * S.card) * ∑ s ∈ S', (fiber s).card := by ring
        _ ≤ (2 * K_star.card + 1) * (K_star.card - A.card) :=
          Nat.mul_le_mul hS_card (Nat.le_sub_of_add_le hA_le)
    have hA_leK : A.card ≤ K_star.card := Finset.card_le_card (Finset.filter_subset ..)
    have hmul_sub : (2 * K_star.card + 1) * (K_star.card - A.card) + (2 * K_star.card + 1) * A.card =
        (2 * K_star.card + 1) * K_star.card := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hA_leK]
    have hmul_A : K_star.card * (2 * A.card + 5 * m) ≤ K_star.card * (2 * K_star.card + 1) := by
      nlinarith only [h5step, hmul_sub]
    have hres := Nat.le_of_mul_le_mul_left hmul_A hKpos
    have hres' : 2 * A.card ≤ 2 * K_star.card + 1 - 5 * m := Nat.le_sub_of_add_le hres
    convert hres'
end Erdos561
end Mod274
section Mod275
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
theorem sub2_t_le_Delta {N D : ℕ} {G : SimpleGraph (Fin N)}
    {K_star X : Finset (Fin N)}
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdges G K_star) X).degree v ≤ D - 1)
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (haD : a[0]'(isValidSeq_length_pos ha) = D)
    (hArr : Arrows G (starForestL a) (starForestL b)) :
    b.length ≤ K_star.card / 2 + X.card := by
  set H := deleteVertsEdges (delIntEdges G K_star) X
  have hHle : H ≤ G := fun _ _ h => h.1.1
  rcases hArr H hHle with ⟨⟨cA⟩⟩ | ⟨⟨cB⟩⟩
  · exfalso
    let i0 : Fin a.length := ⟨0, isValidSeq_length_pos ha⟩
    have hsub : (Finset.univ : Finset (Fin a[i0])).image (fun l => cA ⟨i0, l.succ⟩) ⊆
        H.neighborFinset (cA ⟨i0, 0⟩) := fun w hw => by
      rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
      exact (mem_neighborFinset ..).mpr (cA.toHom.map_rel
        (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i0 l))
    have hinj : Function.Injective (fun l : Fin a[i0] => cA ⟨i0, l.succ⟩) := fun l₁ l₂ h =>
      Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cA.injective h)).2)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
        H.card_neighborFinset_eq_degree] at hc
    have hdeg0 := hHdeg (cA ⟨i0, 0⟩)
    have hDpos : 1 ≤ D := by
      have := isValidSeq_pos ha i0; change 1 ≤ a[0]'(isValidSeq_length_pos ha) at this; omega
    change a[0]'(isValidSeq_length_pos ha) ≤ _ at hc; omega
  · have hcov : ∀ x y, (G \ H).Adj x y → (true = true ∧ x ∈ K_star ∧ y ∈ K_star) ∨
        x ∈ X ∨ y ∈ X ∨ (⊥ : SimpleGraph (Fin N)).Adj x y := fun x y ⟨hGxy, hnotH⟩ => by
      by_cases hK' : x ∈ K_star ∧ y ∈ K_star
      · exact Or.inl ⟨rfl, hK'⟩
      · by_cases hx : x ∈ X
        · exact Or.inr (Or.inl hx)
        · by_cases hy : y ∈ X
          · exact Or.inr (Or.inr (Or.inl hy))
          · exact absurd ⟨⟨hGxy, fun h => hK' ⟨h.1, h.2.1⟩⟩, hx, hy⟩ hnotH
    have hle := starForest_len_le_cover_matching (G₀ := G \ H) true hcov hb cB
    have hbot_nu : matchingNum (⊥ : SimpleGraph (Fin N)) = 0 := by
      apply Nat.eq_zero_of_le_zero
      obtain ⟨M, hMle, _, hMc⟩ := hasMatchingOfSize_matchingNum (⊥ : SimpleGraph (Fin N))
      have hMe : M = ⊥ := le_bot_iff.mp hMle
      subst hMe; simp at hMc; omega
    simp only [↓reduceIte, hbot_nu, add_zero] at hle
    exact hle
end Erdos561
end Mod275
section Mod276
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma sub2_arrows_sdiff_matching {N : ℕ} {G M : SimpleGraph (Fin N)}
    (hMdeg : ∀ v : Fin N, M.degree v ≤ 1)
    {a b : List ℕ} (hb_len : 0 < b.length) (hb0 : 2 ≤ b[0])
    (hArr : Arrows G (starForestL a) (starForestL b)) :
    (starForestL a).IsContained (G \ M) := by
  rcases hArr (G \ M) sdiff_le with hR | ⟨⟨cB⟩⟩
  · exact hR
  · exfalso
    let f : Fin b[(⟨0, hb_len⟩ : Fin b.length)] → Fin N := fun l => cB ⟨⟨0, hb_len⟩, l.succ⟩
    have hf_inj : Function.Injective f := fun l₁ l₂ hEq =>
      Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective hEq)).2)
    have hsub : (Finset.univ : Finset (Fin b[(⟨0, hb_len⟩ : Fin b.length)])).image f ⊆
        M.neighborFinset (cB ⟨⟨0, hb_len⟩, 0⟩) := by
      intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
      rw [mem_neighborFinset]
      have hB := cB.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) ⟨0, hb_len⟩ l)
      by_contra hnotM; exact hB.2 ⟨hB.1, hnotM⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin,
      M.card_neighborFinset_eq_degree] at hcard
    have hb0' : 2 ≤ b[(⟨0, hb_len⟩ : Fin b.length)] := hb0
    have := hMdeg (cB ⟨⟨0, hb_len⟩, 0⟩); omega
end Erdos561
end Mod276
section Mod277
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
theorem oddDegDComp_bdryEdgeCount_eq {N D : ℕ}
    {G : SimpleGraph (Fin N)} {K_star : Finset (Fin N)}
    (hK : OddDegDComp G D K_star) :
    bdryEdgeCount (delIntEdges G K_star) K_star = bdryDef G D K_star := by
  set H := delIntEdges G K_star
  have hdeg_H : ∀ v ∈ K_star, H.degree v = D - degIn G K_star v := fun v hv => by
    have hpart : (G.neighborFinset v).filter (fun w => w ∈ K_star) =
        K_star.filter (fun w => G.Adj v w) := by
      ext w; simp only [Finset.mem_filter, mem_neighborFinset]; tauto
    have hcomp : (G.neighborFinset v).filter (fun w => w ∉ K_star) = H.neighborFinset v := by
      ext w
      rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
      change (G.Adj v w ∧ w ∉ K_star) ↔ (G.Adj v w ∧ ¬ (v ∈ K_star ∧ w ∈ K_star ∧ G.Adj v w))
      exact ⟨fun ⟨hadj, hw⟩ => ⟨hadj, fun h => hw h.2.1⟩,
             fun ⟨hadj, hnot⟩ => ⟨hadj, fun hw => hnot ⟨hv, hw, hadj⟩⟩⟩
    have htot := Finset.card_filter_add_card_filter_not (s := G.neighborFinset v) (p := fun w => w ∈ K_star)
    rw [hpart, hcomp, G.card_neighborFinset_eq_degree, hK.hdeg_G v hv,
        H.card_neighborFinset_eq_degree] at htot
    unfold degIn; omega
  let E_b := H.edgeFinset.filter (fun e => ∃ v ∈ K_star, v ∈ e)
  have hcard_eq : E_b.card = ∑ v ∈ K_star, H.degree v := by
    have hbi : E_b = K_star.biUnion (fun v => (H.neighborFinset v).image (fun w => s(v, w))) := by
      ext e; induction e using Sym2.ind with | _ x y =>
      simp only [E_b, Finset.mem_filter, mem_edgeFinset, Finset.mem_biUnion, Finset.mem_image,
        mem_neighborFinset]
      constructor
      · rintro ⟨hHxy, v, hvK, hve⟩
        rcases Sym2.mem_iff.mp hve with rfl | rfl
        · exact ⟨v, hvK, y, hHxy, rfl⟩
        · exact ⟨v, hvK, x, hHxy.symm, Sym2.eq_swap⟩
      · rintro ⟨v, hvK, w, hHvw, hEq⟩
        rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hHvw, v, hvK, Sym2.mem_mk_left ..⟩
        · exact ⟨hHvw.symm, v, hvK, Sym2.mem_mk_right ..⟩
    have hdisj : (K_star : Set (Fin N)).PairwiseDisjoint
        (fun v => (H.neighborFinset v).image (fun w => s(v, w))) := by
      intro v₁ hv₁ v₂ hv₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro e he1 he2
      rcases Finset.mem_image.mp he1 with ⟨w₁, hw₁, rfl⟩
      rcases Finset.mem_image.mp he2 with ⟨w₂, hw₂, hEq⟩
      have hH1 : H.Adj v₁ w₁ := (mem_neighborFinset ..).mp hw₁
      rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨rfl, rfl⟩
      · exact hne h1.symm
      · exact hH1.2 ⟨hv₁, hv₂, hH1.1⟩
    rw [hbi, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Finset.card_image_of_injOn (fun w₁ _ w₂ hw₂ hEq => by
      have hne := H.ne_of_adj ((mem_neighborFinset ..).mp hw₂)
      rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · exact absurd h1 hne), H.card_neighborFinset_eq_degree]
  unfold bdryEdgeCount bdryDef
  change E_b.card = _
  rw [hcard_eq]
  exact Finset.sum_congr rfl hdeg_H
private lemma deg_le_two_max_path_component {N : ℕ} {H : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, H.degree v ≤ 2) {k : ℕ} (hk : 1 ≤ k)
    (f : Fin (k + 1) ↪ Fin N)
    (hf_adj : ∀ i : Fin k, H.Adj (f i.castSucc) (f i.succ))
    (hf_max : ¬ ∃ g : Fin (k + 2) ↪ Fin N, ∀ i : Fin (k + 1), H.Adj (g i.castSucc) (g i.succ)) :
    let C := (Finset.univ : Finset (Fin (k + 1))).image f
    (∀ u ∈ C, ∀ w : Fin N, H.Adj u w → w ∈ C) ∧
    (∀ i j : Fin (k + 1), H.Adj (f i) (f j) →
      i.val + 1 = j.val ∨ j.val + 1 = i.val ∨ (i.val = 0 ∧ j.val = k) ∨ (i.val = k ∧ j.val = 0)) := by
  intro C
  have hint_nbr : ∀ (j : Fin (k + 1)) (_hj0 : 0 < j.val) (hjk : j.val < k),
      H.neighborFinset (f j) = {f ⟨j.val - 1, by omega⟩, f ⟨j.val + 1, by omega⟩} := by
    intro j hj0 hjk
    let a := f ⟨j.val - 1, by omega⟩
    let b := f ⟨j.val + 1, by omega⟩
    have hab : a ≠ b := fun h => by
      have := congrArg Fin.val (f.injective h); dsimp only at this; omega
    have ha_mem : a ∈ H.neighborFinset (f j) := by
      rw [mem_neighborFinset]
      have h1 := hf_adj ⟨j.val - 1, by omega⟩
      have heq1 : (⟨j.val - 1, by omega⟩ : Fin k).castSucc = ⟨j.val - 1, by omega⟩ := rfl
      have heq2 : (⟨j.val - 1, by omega⟩ : Fin k).succ = j := Fin.ext (by simp only [Fin.val_succ]; omega)
      rw [heq1, heq2] at h1; exact h1.symm
    have hb_mem : b ∈ H.neighborFinset (f j) := by
      rw [mem_neighborFinset]
      have h1 := hf_adj ⟨j.val, hjk⟩
      have heq1 : (⟨j.val, hjk⟩ : Fin k).castSucc = j := Fin.ext rfl
      have heq2 : (⟨j.val, hjk⟩ : Fin k).succ = ⟨j.val + 1, by omega⟩ := rfl
      rw [heq1, heq2] at h1; exact h1
    have hsub : ({a, b} : Finset (Fin N)) ⊆ H.neighborFinset (f j) := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | h2
      · exact ha_mem
      · rw [Finset.mem_singleton.mp h2]; exact hb_mem
    have hcard : (H.neighborFinset (f j)).card ≤ ({a, b} : Finset (Fin N)).card := by
      rw [H.card_neighborFinset_eq_degree, Finset.card_pair hab]; exact hdeg (f j)
    exact (Finset.eq_of_subset_of_card_le hsub hcard).symm
  have h0_in : ∀ w : Fin N, H.Adj (f ⟨0, by omega⟩) w → w ∈ C := fun w hw => by
    by_contra hnot
    apply hf_max
    let g_fun : Fin (k + 2) → Fin N := fun i =>
      if h : i.val = 0 then w else f ⟨i.val - 1, by omega⟩
    have hg_inj : Function.Injective g_fun := fun i₁ i₂ hEq => by
      dsimp only [g_fun] at hEq
      split_ifs at hEq with h1 h2 h2
      · exact Fin.ext (by omega)
      · exact absurd (hEq ▸ Finset.mem_image.mpr ⟨⟨i₂.val - 1, by omega⟩, Finset.mem_univ _, rfl⟩) hnot
      · exact absurd (hEq.symm ▸ Finset.mem_image.mpr ⟨⟨i₁.val - 1, by omega⟩, Finset.mem_univ _, rfl⟩) hnot
      · have hv := congrArg Fin.val (f.injective hEq); dsimp only at hv; exact Fin.ext (by omega)
    refine ⟨⟨g_fun, hg_inj⟩, fun i => ?_⟩
    dsimp only [Function.Embedding.coeFn_mk, g_fun]
    by_cases hi0 : i.val = 0
    · have hc0 : i.castSucc.val = 0 := by simp [hi0]
      have hs0 : i.succ.val ≠ 0 := by simp
      rw [dif_pos hc0, dif_neg hs0]
      have heq : (⟨i.succ.val - 1, by omega⟩ : Fin (k + 1)) = ⟨0, by omega⟩ := Fin.ext (by simp [hi0])
      rw [heq]; exact hw.symm
    · have hc0 : i.castSucc.val ≠ 0 := by simp [hi0]
      have hs0 : i.succ.val ≠ 0 := by simp
      rw [dif_neg hc0, dif_neg hs0]
      have h1 := hf_adj ⟨i.val - 1, by omega⟩
      have heq1 : (⟨i.val - 1, by omega⟩ : Fin k).castSucc = ⟨i.castSucc.val - 1, by omega⟩ := Fin.ext (by simp)
      have heq2 : (⟨i.val - 1, by omega⟩ : Fin k).succ = ⟨i.succ.val - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [heq1, heq2] at h1; exact h1
  have hk_in : ∀ w : Fin N, H.Adj (f ⟨k, by omega⟩) w → w ∈ C := fun w hw => by
    by_contra hnot
    apply hf_max
    let g_fun : Fin (k + 2) → Fin N := fun i =>
      if h : i.val ≤ k then f ⟨i.val, by omega⟩ else w
    have hg_inj : Function.Injective g_fun := fun i₁ i₂ hEq => by
      dsimp only [g_fun] at hEq
      split_ifs at hEq with h1 h2 h2
      · have hv := congrArg Fin.val (f.injective hEq); dsimp only at hv; exact Fin.ext hv
      · exact absurd (hEq ▸ Finset.mem_image.mpr ⟨⟨i₁.val, by omega⟩, Finset.mem_univ _, rfl⟩) hnot
      · exact absurd (hEq.symm ▸ Finset.mem_image.mpr ⟨⟨i₂.val, by omega⟩, Finset.mem_univ _, rfl⟩) hnot
      · exact Fin.ext (by omega)
    refine ⟨⟨g_fun, hg_inj⟩, fun i => ?_⟩
    dsimp only [Function.Embedding.coeFn_mk, g_fun]
    by_cases hik : i.val = k
    · have hck : i.castSucc.val ≤ k := by simp; omega
      have hsk : ¬ i.succ.val ≤ k := by simp; omega
      rw [dif_pos hck, dif_neg hsk]
      have heq : (⟨i.castSucc.val, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := Fin.ext (by simp [hik])
      rw [heq]; exact hw
    · have hck : i.castSucc.val ≤ k := by simp; omega
      have hsk : i.succ.val ≤ k := by simp; omega
      rw [dif_pos hck, dif_pos hsk]
      have h1 := hf_adj ⟨i.val, by omega⟩
      have heq1 : (⟨i.val, by omega⟩ : Fin k).castSucc = ⟨i.castSucc.val, by omega⟩ := Fin.ext rfl
      have heq2 : (⟨i.val, by omega⟩ : Fin k).succ = ⟨i.succ.val, by omega⟩ := Fin.ext rfl
      rw [heq1, heq2] at h1; exact h1
  refine ⟨?_, ?_⟩
  · intro u hu w huw
    rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
    by_cases hi0 : i.val = 0
    · have heq : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [heq] at huw; exact h0_in w huw
    · by_cases hik : i.val = k
      · have heq : i = ⟨k, by omega⟩ := Fin.ext hik; rw [heq] at huw; exact hk_in w huw
      · have hmem : w ∈ H.neighborFinset (f i) := (mem_neighborFinset ..).mpr huw
        rw [hint_nbr i (by omega) (by omega)] at hmem
        rcases Finset.mem_insert.mp hmem with rfl | h2
        · exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
        · rw [Finset.mem_singleton.mp h2]; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  · intro i j hij
    by_cases hi_int : 0 < i.val ∧ i.val < k
    · have hmem : f j ∈ H.neighborFinset (f i) := (mem_neighborFinset ..).mpr hij
      rw [hint_nbr i hi_int.1 hi_int.2] at hmem
      rcases Finset.mem_insert.mp hmem with h1 | h2
      · have hv := congrArg Fin.val (f.injective h1); dsimp only at hv; right; left; omega
      · have hv := congrArg Fin.val (f.injective (Finset.mem_singleton.mp h2)); dsimp only at hv; left; omega
    · by_cases hj_int : 0 < j.val ∧ j.val < k
      · have hmem : f i ∈ H.neighborFinset (f j) := (mem_neighborFinset ..).mpr hij.symm
        rw [hint_nbr j hj_int.1 hj_int.2] at hmem
        rcases Finset.mem_insert.mp hmem with h1 | h2
        · have hv := congrArg Fin.val (f.injective h1); dsimp only at hv; left; omega
        · have hv := congrArg Fin.val (f.injective (Finset.mem_singleton.mp h2)); dsimp only at hv; right; left; omega
      · have hne : i ≠ j := fun h => H.loopless.irrefl (f i) (h ▸ hij)
        have hne_val : i.val ≠ j.val := fun h => hne (Fin.ext h)
        omega
set_option maxHeartbeats 600000 in
theorem deg_le_two_matching_split_3W1_2eHR {N : ℕ} (H : SimpleGraph (Fin N))
    (hdeg : ∀ v : Fin N, H.degree v ≤ 2) :
    ∃ M : SimpleGraph (Fin N), M ≤ H ∧ (∀ v : Fin N, M.degree v ≤ 1) ∧
      ∃ W₁ : Finset (Fin N),
        (∀ v : Fin N, (deleteVertsEdges (H \ M) W₁).degree v ≤ 1) ∧
        3 * W₁.card + 2 * (deleteVertsEdges (H \ M) W₁).edgeSet.ncard ≤ H.edgeSet.ncard := by
  suffices hmain : ∀ m : ℕ, ∀ (H : SimpleGraph (Fin N)), H.edgeSet.ncard = m →
      (∀ v : Fin N, H.degree v ≤ 2) →
      ∃ M : SimpleGraph (Fin N), M ≤ H ∧ (∀ v : Fin N, M.degree v ≤ 1) ∧
        ∃ W₁ : Finset (Fin N),
          (∀ v : Fin N, (deleteVertsEdges (H \ M) W₁).degree v ≤ 1) ∧
          3 * W₁.card + 2 * (deleteVertsEdges (H \ M) W₁).edgeSet.ncard ≤ H.edgeSet.ncard by
    exact hmain H.edgeSet.ncard H rfl hdeg
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro H hm hdegH
    by_cases he0 : H.edgeSet.ncard = 0
    · refine ⟨⊥, bot_le, fun v => by rw [← SimpleGraph.card_neighborFinset_eq_degree]; simp, ∅, fun v => ?_, ?_⟩
      · have hbot : H = ⊥ := by
          ext x y; simp only [bot_adj, iff_false]
          intro hxy
          have hpos : 0 < H.edgeFinset.card := Finset.card_pos.mpr ⟨s(x, y), mem_edgeFinset.mpr hxy⟩
          rw [← H.coe_edgeFinset, Set.ncard_coe_finset] at he0; omega
        rw [hbot, ← SimpleGraph.card_neighborFinset_eq_degree]
        have hemp : (deleteVertsEdges ((⊥ : SimpleGraph (Fin N)) \ ⊥) ∅).neighborFinset v = ∅ := by
          ext w; rw [SimpleGraph.mem_neighborFinset]
          simp only [Finset.notMem_empty, iff_false]
          intro h; exact h.1.1
        rw [hemp]; simp
      · have hle : (deleteVertsEdges (H \ ⊥) ∅).edgeSet.ncard ≤ H.edgeSet.ncard :=
          Set.ncard_le_ncard (SimpleGraph.edgeSet_mono (fun _ _ h => h.1.1)) (Set.toFinite _)
        rw [Finset.card_empty]; omega
    ·
      have hne_E : H.edgeFinset.Nonempty := by
        rw [← H.coe_edgeFinset, Set.ncard_coe_finset] at he0
        exact Finset.card_pos.mp (by omega)
      obtain ⟨e₀, he₀⟩ := hne_E
      have hex1 : ∃ f : Fin 2 ↪ Fin N, ∀ i : Fin 1, H.Adj (f i.castSucc) (f i.succ) := by
        induction e₀ using Sym2.ind with | _ x y =>
        have hxy : H.Adj x y := mem_edgeFinset.mp he₀
        have hne : x ≠ y := H.ne_of_adj hxy
        refine ⟨⟨fun i => if i.val = 0 then x else y, fun i₁ i₂ hEq => by
          fin_cases i₁ <;> fin_cases i₂ <;> simp_all⟩, fun i => by fin_cases i; exact hxy⟩
      let P : ℕ → Prop := fun k =>
        ∃ f : Fin (k + 1) ↪ Fin N, ∀ i : Fin k, H.Adj (f i.castSucc) (f i.succ)
      have hP1 : P 1 := hex1
      have hP_le : ∀ k, P k → k ≤ N := fun k ⟨f, _⟩ => by
        have := Fintype.card_le_of_injective f f.injective
        simp only [Fintype.card_fin] at this; omega
      set k := Nat.findGreatest P N
      have hk1 : 1 ≤ k := Nat.le_findGreatest (hP_le 1 hP1) hP1
      have hPk : P k := Nat.findGreatest_spec (show 1 ≤ N from hP_le 1 hP1) hP1
      have hk_max : ¬ P (k + 1) := fun h => by
        have hle := Nat.le_findGreatest (hP_le (k + 1) h) h
        omega
      obtain ⟨f, hf_adj⟩ := hPk
      obtain ⟨hC_closed, hC_edges⟩ := deg_le_two_max_path_component hdegH hk1 f hf_adj hk_max
      set C := (Finset.univ : Finset (Fin (k + 1))).image f
      set H_C := inducedOn H C
      set H' := deleteVertsEdges H C
      have hsplit_adj : ∀ x y, H.Adj x y ↔ H_C.Adj x y ∨ H'.Adj x y := fun x y => by
        constructor
        · intro hxy
          by_cases hx : x ∈ C
          · exact Or.inl ⟨hx, hC_closed x hx y hxy, hxy⟩
          · have hy : y ∉ C := fun hy => hx (hC_closed y hy x hxy.symm)
            exact Or.inr ⟨hxy, hx, hy⟩
        · rintro (h1 | h2); exact h1.2.2; exact h2.1
      have hdisj_E : Disjoint H_C.edgeFinset H'.edgeFinset := by
        rw [Finset.disjoint_left]; intro e he1 he2
        induction e using Sym2.ind with | _ x y =>
        exact (mem_edgeFinset.mp he2).2.1 (mem_edgeFinset.mp he1).1
      have hunion_E : H_C.edgeFinset ∪ H'.edgeFinset = H.edgeFinset := by
        ext e; induction e using Sym2.ind with | _ x y =>
        simp only [Finset.mem_union, mem_edgeFinset]; exact (hsplit_adj x y).symm
      have he_split : H_C.edgeSet.ncard + H'.edgeSet.ncard = H.edgeSet.ncard := by
        have hc := Finset.card_union_of_disjoint hdisj_E
        rw [hunion_E] at hc
        rw [← H_C.coe_edgeFinset, ← H'.coe_edgeFinset, ← H.coe_edgeFinset,
            Set.ncard_coe_finset, Set.ncard_coe_finset, Set.ncard_coe_finset]
        exact hc.symm
      let pathE : Finset (Sym2 (Fin N)) :=
        (Finset.univ : Finset (Fin k)).image (fun i => s(f i.castSucc, f i.succ))
      have hpathE_card : pathE.card = k := by
        rw [Finset.card_image_of_injective _ (f := fun i : Fin k => s(f i.castSucc, f i.succ)) (fun i₁ i₂ hEq => by
          rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
          · have hv := congrArg Fin.val (f.injective h1); simp only [Fin.val_castSucc] at hv; exact Fin.ext hv
          · have hv1 := congrArg Fin.val (f.injective h1)
            have hv2 := congrArg Fin.val (f.injective h2)
            simp only [Fin.val_castSucc, Fin.val_succ] at hv1 hv2; omega),
          Finset.card_univ, Fintype.card_fin]
      have hcyc_not_in : k ≥ 2 → s(f ⟨0, by omega⟩, f ⟨k, by omega⟩) ∉ pathE := fun hk2 hmem => by
        rcases Finset.mem_image.mp hmem with ⟨i, _, hEq⟩
        rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hv1 := congrArg Fin.val (f.injective h1); have hv2 := congrArg Fin.val (f.injective h2)
          simp only [Fin.val_castSucc, Fin.val_succ] at hv1 hv2; omega
        · have hv1 := congrArg Fin.val (f.injective h1); have hv2 := congrArg Fin.val (f.injective h2)
          simp only [Fin.val_castSucc, Fin.val_succ] at hv1 hv2; omega
      have hHC_edges_eq : H_C.edgeFinset =
          if H.Adj (f ⟨0, by omega⟩) (f ⟨k, by omega⟩) ∧ 2 ≤ k
          then insert (s(f ⟨0, by omega⟩, f ⟨k, by omega⟩)) pathE
          else pathE := by
        ext e; induction e using Sym2.ind with | _ x y =>
        constructor
        · intro he
          obtain ⟨hxC, hyC, hxy⟩ := mem_edgeFinset.mp he
          rcases Finset.mem_image.mp hxC with ⟨i, _, rfl⟩
          rcases Finset.mem_image.mp hyC with ⟨j, _, rfl⟩
          have hcase := hC_edges i j hxy
          have hpath_mem : ∀ r : Fin k, s(f r.castSucc, f r.succ) ∈ pathE := fun r =>
            Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩
          split_ifs with hcyc
          · rcases hcase with h1 | h2 | ⟨hi0, hjk⟩ | ⟨hik, hj0⟩
            · refine Finset.mem_insert_of_mem ?_
              have hlt : i.val < k := by omega
              have he1 : f i = f (⟨i.val, hlt⟩ : Fin k).castSucc := rfl
              have he2 : f j = f (⟨i.val, hlt⟩ : Fin k).succ := congrArg f (Fin.ext (by simp; omega))
              rw [he1, he2]; exact hpath_mem ⟨i.val, hlt⟩
            · refine Finset.mem_insert_of_mem ?_
              have hlt : j.val < k := by omega
              have he1 : f j = f (⟨j.val, hlt⟩ : Fin k).castSucc := rfl
              have he2 : f i = f (⟨j.val, hlt⟩ : Fin k).succ := congrArg f (Fin.ext (by simp; omega))
              rw [Sym2.eq_swap, he1, he2]; exact hpath_mem ⟨j.val, hlt⟩
            · have hi : f i = f ⟨0, by omega⟩ := congrArg f (Fin.ext hi0)
              have hj : f j = f ⟨k, by omega⟩ := congrArg f (Fin.ext hjk)
              rw [hi, hj]; exact Finset.mem_insert_self ..
            · have hi : f i = f ⟨k, by omega⟩ := congrArg f (Fin.ext hik)
              have hj : f j = f ⟨0, by omega⟩ := congrArg f (Fin.ext hj0)
              rw [hi, hj, Sym2.eq_swap]; exact Finset.mem_insert_self ..
          · rcases hcase with h1 | h2 | ⟨hi0, hjk⟩ | ⟨hik, hj0⟩
            · have hlt : i.val < k := by omega
              have he1 : f i = f (⟨i.val, hlt⟩ : Fin k).castSucc := rfl
              have he2 : f j = f (⟨i.val, hlt⟩ : Fin k).succ := congrArg f (Fin.ext (by simp; omega))
              rw [he1, he2]; exact hpath_mem ⟨i.val, hlt⟩
            · have hlt : j.val < k := by omega
              have he1 : f j = f (⟨j.val, hlt⟩ : Fin k).castSucc := rfl
              have he2 : f i = f (⟨j.val, hlt⟩ : Fin k).succ := congrArg f (Fin.ext (by simp; omega))
              rw [Sym2.eq_swap, he1, he2]; exact hpath_mem ⟨j.val, hlt⟩
            · have hi : f i = f ⟨0, by omega⟩ := congrArg f (Fin.ext hi0)
              have hj : f j = f ⟨k, by omega⟩ := congrArg f (Fin.ext hjk)
              rw [hi, hj] at hxy ⊢
              have hk1' : k = 1 := by by_contra hne; exact hcyc ⟨hxy, by omega⟩
              have he1 : f ⟨0, by omega⟩ = f (⟨0, hk1⟩ : Fin k).castSucc := rfl
              have he2 : f ⟨k, by omega⟩ = f (⟨0, hk1⟩ : Fin k).succ := congrArg f (Fin.ext (by simp; omega))
              rw [he1, he2]; exact hpath_mem ⟨0, hk1⟩
            · have hi : f i = f ⟨k, by omega⟩ := congrArg f (Fin.ext hik)
              have hj : f j = f ⟨0, by omega⟩ := congrArg f (Fin.ext hj0)
              rw [hi, hj] at hxy ⊢
              have hk1' : k = 1 := by by_contra hne; exact hcyc ⟨hxy.symm, by omega⟩
              have he1 : f ⟨0, by omega⟩ = f (⟨0, hk1⟩ : Fin k).castSucc := rfl
              have he2 : f ⟨k, by omega⟩ = f (⟨0, hk1⟩ : Fin k).succ := congrArg f (Fin.ext (by simp; omega))
              rw [Sym2.eq_swap, he1, he2]; exact hpath_mem ⟨0, hk1⟩
        · intro he
          have hmem_path : ∀ e' ∈ pathE, e' ∈ H_C.edgeFinset := fun e' he' => by
            rcases Finset.mem_image.mp he' with ⟨r, _, hEq⟩
            rw [← hEq]
            exact mem_edgeFinset.mpr ⟨Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩,
              Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, hf_adj r⟩
          split_ifs at he with hcyc
          · rcases Finset.mem_insert.mp he with hEq | hp
            · rw [hEq]
              exact mem_edgeFinset.mpr ⟨Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩,
                Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, hcyc.1⟩
            · exact hmem_path _ hp
          · exact hmem_path _ he
      have hHC_card : H_C.edgeSet.ncard =
          if H.Adj (f ⟨0, by omega⟩) (f ⟨k, by omega⟩) ∧ 2 ≤ k then k + 1 else k := by
        rw [← H_C.coe_edgeFinset, Set.ncard_coe_finset, hHC_edges_eq]
        split_ifs with hcyc
        · rw [Finset.card_insert_of_notMem (hcyc_not_in hcyc.2), hpathE_card]
        · exact hpathE_card
      have hHC_pos : 1 ≤ H_C.edgeSet.ncard := by rw [hHC_card]; split_ifs <;> omega
      let evenIdx : Finset (Fin k) := (Finset.univ : Finset (Fin k)).filter (fun i => i.val % 2 = 0)
      let M_C : SimpleGraph (Fin N) :=
        { Adj := fun x y => ∃ i ∈ evenIdx,
            (x = f i.castSucc ∧ y = f i.succ) ∨ (x = f i.succ ∧ y = f i.castSucc)
          symm := ⟨fun _ _ ⟨i, hi, h⟩ => ⟨i, hi, h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩)
            (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩⟩
          loopless := ⟨fun x ⟨i, _, h⟩ => by
            rcases h with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
            · have := congrArg Fin.val (f.injective h2); simp at this
            · have := congrArg Fin.val (f.injective h2); simp at this⟩ }
      have hMC_le : M_C ≤ H_C := by
        rintro x y ⟨i, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩,
            Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, hf_adj i⟩
        · exact ⟨Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩,
            Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, (hf_adj i).symm⟩
      have hMC_deg : ∀ v : Fin N, M_C.degree v ≤ 1 := fun v => by
        rw [← M_C.card_neighborFinset_eq_degree]
        refine Finset.card_le_one.mpr (fun w₁ hw₁ w₂ hw₂ => ?_)
        rw [mem_neighborFinset] at hw₁ hw₂
        rcases hw₁ with ⟨i₁, hi₁, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩ <;>
        rcases hw₂ with ⟨i₂, hi₂, ⟨h2, rfl⟩ | ⟨h2, rfl⟩⟩
        · have hv := congrArg Fin.val (f.injective (h1.symm.trans h2)); simp only [Fin.val_castSucc] at hv
          congr 1; exact Fin.ext (by simp; omega)
        · have he1 := (Finset.mem_filter.mp hi₁).2; have he2 := (Finset.mem_filter.mp hi₂).2
          have hv := congrArg Fin.val (f.injective (h1.symm.trans h2)); simp only [Fin.val_castSucc, Fin.val_succ] at hv; omega
        · have he1 := (Finset.mem_filter.mp hi₁).2; have he2 := (Finset.mem_filter.mp hi₂).2
          have hv := congrArg Fin.val (f.injective (h1.symm.trans h2)); simp only [Fin.val_castSucc, Fin.val_succ] at hv; omega
        · have hv := congrArg Fin.val (f.injective (h1.symm.trans h2)); simp only [Fin.val_succ] at hv
          congr 1; exact Fin.ext (by simp; omega)
      let W_C : Finset (Fin N) :=
        if H.Adj (f ⟨0, by omega⟩) (f ⟨k, by omega⟩) ∧ 2 ≤ k ∧ k % 2 = 0
        then {f ⟨k, by omega⟩} else ∅
      have hWC_sub : W_C ⊆ C := by
        dsimp only [W_C]; split_ifs
        · exact Finset.singleton_subset_iff.mpr (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
        · exact Finset.empty_subset _
      set R_C := deleteVertsEdges (H_C \ M_C) W_C
      have hRC_adj_char : ∀ i j : Fin (k + 1), R_C.Adj (f i) (f j) →
          (i.val + 1 = j.val ∧ i.val % 2 = 1) ∨
          (j.val + 1 = i.val ∧ j.val % 2 = 1) ∨
          (i.val = 0 ∧ j.val = k ∧ k % 2 = 1) ∨
          (i.val = k ∧ j.val = 0 ∧ k % 2 = 1) := by
        intro i j ⟨⟨⟨_, _, hxy⟩, hnotM⟩, hiW, hjW⟩
        rcases hC_edges i j hxy with h1 | h2 | ⟨hi0, hjk⟩ | ⟨hik, hj0⟩
        · by_cases hp : i.val % 2 = 0
          · exfalso; apply hnotM
            refine ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, Or.inl ⟨rfl, ?_⟩⟩
            congr 1; exact Fin.ext (by simp; omega)
          · exact Or.inl ⟨h1, by omega⟩
        · by_cases hp : j.val % 2 = 0
          · exfalso; apply hnotM
            refine ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, Or.inr ⟨?_, rfl⟩⟩
            congr 1; exact Fin.ext (by simp; omega)
          · exact Or.inr (Or.inl ⟨h2, by omega⟩)
        · by_cases hk2 : 2 ≤ k
          · by_cases hke : k % 2 = 0
            · exfalso; apply hjW; dsimp only [W_C]
              have h0k : H.Adj (f ⟨0, by omega⟩) (f ⟨k, by omega⟩) := by
                have hfi : f i = f ⟨0, by omega⟩ := congrArg f (Fin.ext hi0)
                have hfj : f j = f ⟨k, by omega⟩ := congrArg f (Fin.ext hjk)
                rwa [hfi, hfj] at hxy
              rw [if_pos ⟨h0k, hk2, hke⟩, Finset.mem_singleton]
              congr 1; exact Fin.ext hjk
            · exact Or.inr (Or.inr (Or.inl ⟨hi0, hjk, by omega⟩))
          · exfalso; apply hnotM
            refine ⟨⟨0, hk1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, Or.inl ⟨?_, ?_⟩⟩
            · congr 1; exact Fin.ext hi0
            · congr 1; exact Fin.ext (by simp; omega)
        · by_cases hk2 : 2 ≤ k
          · by_cases hke : k % 2 = 0
            · exfalso; apply hiW; dsimp only [W_C]
              have h0k : H.Adj (f ⟨0, by omega⟩) (f ⟨k, by omega⟩) := by
                have hfi : f i = f ⟨k, by omega⟩ := congrArg f (Fin.ext hik)
                have hfj : f j = f ⟨0, by omega⟩ := congrArg f (Fin.ext hj0)
                rw [hfi, hfj] at hxy; exact hxy.symm
              rw [if_pos ⟨h0k, hk2, hke⟩, Finset.mem_singleton]
              congr 1; exact Fin.ext hik
            · exact Or.inr (Or.inr (Or.inr ⟨hik, hj0, by omega⟩))
          · exfalso; apply hnotM
            refine ⟨⟨0, hk1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, Or.inr ⟨?_, ?_⟩⟩
            · congr 1; exact Fin.ext (by simp; omega)
            · congr 1; exact Fin.ext hj0
      have hRC_deg : ∀ v : Fin N, R_C.degree v ≤ 1 := fun v => by
        rw [← R_C.card_neighborFinset_eq_degree]
        refine Finset.card_le_one.mpr (fun w₁ hw₁ w₂ hw₂ => ?_)
        have h1 : R_C.Adj v w₁ := (mem_neighborFinset ..).mp hw₁
        have h2 : R_C.Adj v w₂ := (mem_neighborFinset ..).mp hw₂
        rcases Finset.mem_image.mp h1.1.1.1 with ⟨i, _, hvi⟩
        rcases Finset.mem_image.mp h1.1.1.2.1 with ⟨j₁, _, rfl⟩
        rcases Finset.mem_image.mp h2.1.1.2.1 with ⟨j₂, _, rfl⟩
        rw [← hvi] at h1 h2
        have hc1 := hRC_adj_char i j₁ h1
        have hc2 := hRC_adj_char i j₂ h2
        congr 1; exact Fin.ext (by rcases hc1 with h | h | h | h <;> rcases hc2 with h' | h' | h' | h' <;> omega)
      have hRC_bound : 3 * W_C.card + 2 * R_C.edgeSet.ncard ≤ H_C.edgeSet.ncard := by
        let oddIdx : Finset (Fin k) := (Finset.univ : Finset (Fin k)).filter (fun i => i.val % 2 = 1)
        have hodd_card : oddIdx.card = k / 2 := by
          have hbij : oddIdx = (Finset.range (k / 2)).attach.image (fun j => ⟨2 * j.1 + 1, by
              have := Finset.mem_range.mp j.2; omega⟩) := by
            ext i; simp only [oddIdx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, true_and, Subtype.exists]
            constructor
            · intro hodd
              exact ⟨i.val / 2, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp only; omega)⟩
            · rintro ⟨j, _, rfl⟩; simp
          rw [hbij, Finset.card_image_of_injective _ (f := fun j : {x // x ∈ Finset.range (k / 2)} =>
            (⟨2 * j.1 + 1, by have := Finset.mem_range.mp j.2; omega⟩ : Fin k)) (fun j₁ j₂ h => by
            have hv := congrArg Fin.val h; dsimp only at hv; exact Subtype.ext (by omega)),
            Finset.card_attach, Finset.card_range]
        by_cases hcyc : H.Adj (f ⟨0, by omega⟩) (f ⟨k, by omega⟩) ∧ 2 ≤ k
        · rw [hHC_card, if_pos hcyc]
          by_cases hke : k % 2 = 0
          · have hWC1 : W_C.card = 1 := by dsimp only [W_C]; rw [if_pos ⟨hcyc.1, hcyc.2, hke⟩, Finset.card_singleton]
            let oddDrop := oddIdx.erase ⟨k - 1, by omega⟩
            have hmem_km1 : (⟨k - 1, by omega⟩ : Fin k) ∈ oddIdx :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
            have hdrop_card : oddDrop.card = k / 2 - 1 := by
              rw [Finset.card_erase_of_mem hmem_km1, hodd_card]
            have hsub : R_C.edgeFinset ⊆ oddDrop.image (fun i => s(f i.castSucc, f i.succ)) := by
              intro e he; induction e using Sym2.ind with | _ x y =>
              have hadj := mem_edgeFinset.mp he
              rcases Finset.mem_image.mp hadj.1.1.1 with ⟨i, _, rfl⟩
              rcases Finset.mem_image.mp hadj.1.1.2.1 with ⟨j, _, rfl⟩
              have hfk_in : f ⟨k, by omega⟩ ∈ W_C := by
                dsimp only [W_C]; rw [if_pos ⟨hcyc.1, hcyc.2, hke⟩]; exact Finset.mem_singleton_self _
              have hi_nek : i.val ≠ k := fun h => hadj.2.1 (by
                have hEq : f i = f ⟨k, by omega⟩ := congrArg f (Fin.ext h)
                rwa [hEq])
              have hj_nek : j.val ≠ k := fun h => hadj.2.2 (by
                have hEq : f j = f ⟨k, by omega⟩ := congrArg f (Fin.ext h)
                rwa [hEq])
              rcases hRC_adj_char i j hadj with ⟨h1, hodd⟩ | ⟨h2, hodd⟩ | ⟨_, _, hodd⟩ | ⟨_, _, hodd⟩
              · refine Finset.mem_image.mpr ⟨⟨i.val, by omega⟩, Finset.mem_erase.mpr
                  ⟨fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega,
                   Finset.mem_filter.mpr ⟨Finset.mem_univ _, hodd⟩⟩, ?_⟩
                have he1 : f (⟨i.val, by omega⟩ : Fin k).castSucc = f i := rfl
                have he2 : f (⟨i.val, by omega⟩ : Fin k).succ = f j := congrArg f (Fin.ext (by simp; omega))
                rw [he1, he2]
              · refine Finset.mem_image.mpr ⟨⟨j.val, by omega⟩, Finset.mem_erase.mpr
                  ⟨fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega,
                   Finset.mem_filter.mpr ⟨Finset.mem_univ _, hodd⟩⟩, ?_⟩
                have he1 : f (⟨j.val, by omega⟩ : Fin k).castSucc = f j := rfl
                have he2 : f (⟨j.val, by omega⟩ : Fin k).succ = f i := congrArg f (Fin.ext (by simp; omega))
                rw [he1, he2, Sym2.eq_swap]
              · omega
              · omega
            have hc := le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (le_of_eq hdrop_card))
            rw [← R_C.coe_edgeFinset, Set.ncard_coe_finset]; omega
          · have hWC0 : W_C.card = 0 := by dsimp only [W_C]; rw [if_neg (by omega), Finset.card_empty]
            have hsub : R_C.edgeFinset ⊆ insert (s(f ⟨0, by omega⟩, f ⟨k, by omega⟩))
                (oddIdx.image (fun i => s(f i.castSucc, f i.succ))) := by
              intro e he; induction e using Sym2.ind with | _ x y =>
              have hadj := mem_edgeFinset.mp he
              rcases Finset.mem_image.mp hadj.1.1.1 with ⟨i, _, rfl⟩
              rcases Finset.mem_image.mp hadj.1.1.2.1 with ⟨j, _, rfl⟩
              rcases hRC_adj_char i j hadj with ⟨h1, hodd⟩ | ⟨h2, hodd⟩ | ⟨hi0, hjk, _⟩ | ⟨hik, hj0, _⟩
              · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨i.val, by omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hodd⟩, ?_⟩)
                have he1 : f (⟨i.val, by omega⟩ : Fin k).castSucc = f i := rfl
                have he2 : f (⟨i.val, by omega⟩ : Fin k).succ = f j := congrArg f (Fin.ext (by simp; omega))
                rw [he1, he2]
              · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨j.val, by omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hodd⟩, ?_⟩)
                have he1 : f (⟨j.val, by omega⟩ : Fin k).castSucc = f j := rfl
                have he2 : f (⟨j.val, by omega⟩ : Fin k).succ = f i := congrArg f (Fin.ext (by simp; omega))
                rw [he1, he2, Sym2.eq_swap]
              · rw [congrArg f (Fin.ext hi0 : i = ⟨0, by omega⟩), congrArg f (Fin.ext hjk : j = ⟨k, by omega⟩)]
                exact Finset.mem_insert_self ..
              · rw [congrArg f (Fin.ext hik : i = ⟨k, by omega⟩), congrArg f (Fin.ext hj0 : j = ⟨0, by omega⟩),
                    Sym2.eq_swap]
                exact Finset.mem_insert_self ..
            have hc := le_trans (Finset.card_le_card hsub)
              (le_trans (Finset.card_insert_le ..) (Nat.add_le_add_right (le_trans Finset.card_image_le (le_of_eq hodd_card)) 1))
            rw [← R_C.coe_edgeFinset, Set.ncard_coe_finset]; omega
        · rw [hHC_card, if_neg hcyc]
          have hWC0 : W_C.card = 0 := by
            dsimp only [W_C]; rw [if_neg (fun h => hcyc ⟨h.1, h.2.1⟩), Finset.card_empty]
          have hsub : R_C.edgeFinset ⊆ oddIdx.image (fun i => s(f i.castSucc, f i.succ)) := by
            intro e he; induction e using Sym2.ind with | _ x y =>
            have hadj := mem_edgeFinset.mp he
            rcases Finset.mem_image.mp hadj.1.1.1 with ⟨i, _, rfl⟩
            rcases Finset.mem_image.mp hadj.1.1.2.1 with ⟨j, _, rfl⟩
            rcases hRC_adj_char i j hadj with ⟨h1, hodd⟩ | ⟨h2, hodd⟩ | ⟨hi0, hjk, _⟩ | ⟨hik, hj0, _⟩
            · refine Finset.mem_image.mpr ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hodd⟩, ?_⟩
              have he1 : f (⟨i.val, by omega⟩ : Fin k).castSucc = f i := rfl
              have he2 : f (⟨i.val, by omega⟩ : Fin k).succ = f j := congrArg f (Fin.ext (by simp; omega))
              rw [he1, he2]
            · refine Finset.mem_image.mpr ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hodd⟩, ?_⟩
              have he1 : f (⟨j.val, by omega⟩ : Fin k).castSucc = f j := rfl
              have he2 : f (⟨j.val, by omega⟩ : Fin k).succ = f i := congrArg f (Fin.ext (by simp; omega))
              rw [he1, he2, Sym2.eq_swap]
            · exfalso
              have hxy := hadj.1.1.2.2
              have h0k : H.Adj (f ⟨0, by omega⟩) (f ⟨k, by omega⟩) := by
                rwa [congrArg f (Fin.ext hi0 : i = ⟨0, by omega⟩),
                     congrArg f (Fin.ext hjk : j = ⟨k, by omega⟩)] at hxy
              have hk1' : k = 1 := by by_contra hne; exact hcyc ⟨h0k, by omega⟩
              apply hadj.1.2
              refine ⟨⟨0, hk1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, Or.inl ⟨?_, ?_⟩⟩
              · exact congrArg f (Fin.ext hi0)
              · exact congrArg f (Fin.ext (by simp; omega))
            · exfalso
              have hxy := hadj.1.1.2.2
              have h0k : H.Adj (f ⟨0, by omega⟩) (f ⟨k, by omega⟩) := by
                rw [congrArg f (Fin.ext hik : i = ⟨k, by omega⟩),
                    congrArg f (Fin.ext hj0 : j = ⟨0, by omega⟩)] at hxy
                exact hxy.symm
              have hk1' : k = 1 := by by_contra hne; exact hcyc ⟨h0k, by omega⟩
              apply hadj.1.2
              refine ⟨⟨0, hk1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, Or.inr ⟨?_, ?_⟩⟩
              · exact congrArg f (Fin.ext (by simp; omega))
              · exact congrArg f (Fin.ext hj0)
          have hc := le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (le_of_eq hodd_card))
          rw [← R_C.coe_edgeFinset, Set.ncard_coe_finset]; omega
      have hH'_deg : ∀ v : Fin N, H'.degree v ≤ 2 := fun v =>
        le_trans (degree_le_of_le (v := v) (deleteVertsEdges_le H C)) (hdegH v)
      obtain ⟨M', hM'le, hM'deg, W₁', hW₁'deg, hW₁'bd⟩ :=
        ih H'.edgeSet.ncard (by omega) H' rfl hH'_deg
      set W₁'' := W₁' \ C
      have hR'_eq : deleteVertsEdges (H' \ M') W₁'' = deleteVertsEdges (H' \ M') W₁' := by
        ext x y; simp only [deleteVertsEdges, sdiff_adj, W₁'', Finset.mem_sdiff]
        constructor
        · rintro ⟨h1, h2, h3⟩; refine ⟨h1, fun hx => h2 ⟨hx, h1.1.2.1⟩, fun hy => h3 ⟨hy, h1.1.2.2⟩⟩
        · rintro ⟨h1, h2, h3⟩; exact ⟨h1, fun hx => h2 hx.1, fun hy => h3 hy.1⟩
      set M := M_C ⊔ M'
      set W₁ := W_C ∪ W₁''
      have hM_le : M ≤ H := sup_le (fun _ _ h => (hMC_le h).2.2) (fun _ _ h => (hM'le h).1)
      have hM_deg : ∀ v : Fin N, M.degree v ≤ 1 := fun v => by
        by_cases hv : v ∈ C
        · have heq : M.neighborFinset v = M_C.neighborFinset v := by
            ext w; rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
            exact ⟨fun h => h.elim id (fun h' => absurd hv (hM'le h').2.1), Or.inl⟩
          rw [← M.card_neighborFinset_eq_degree, heq, M_C.card_neighborFinset_eq_degree]; exact hMC_deg v
        · have heq : M.neighborFinset v = M'.neighborFinset v := by
            ext w; rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
            exact ⟨fun h => h.elim (fun h' => absurd (hMC_le h').1 hv) id, Or.inr⟩
          rw [← M.card_neighborFinset_eq_degree, heq, M'.card_neighborFinset_eq_degree]; exact hM'deg v
      set R' := deleteVertsEdges (H' \ M') W₁''
      have hR_eq : deleteVertsEdges (H \ M) W₁ = R_C ⊔ R' := by
        ext x y
        change ((H.Adj x y ∧ ¬ (M_C.Adj x y ∨ M'.Adj x y)) ∧ x ∉ W_C ∪ W₁'' ∧ y ∉ W_C ∪ W₁'') ↔
          (((H_C.Adj x y ∧ ¬ M_C.Adj x y) ∧ x ∉ W_C ∧ y ∉ W_C) ∨
           ((H'.Adj x y ∧ ¬ M'.Adj x y) ∧ x ∉ W₁'' ∧ y ∉ W₁''))
        simp only [Finset.mem_union, not_or]
        constructor
        · rintro ⟨⟨hHxy, hnotMC, hnotM'⟩, ⟨hxWC, hxW'⟩, ⟨hyWC, hyW'⟩⟩
          rcases (hsplit_adj x y).mp hHxy with hCxy | hH'xy
          · exact Or.inl ⟨⟨hCxy, hnotMC⟩, hxWC, hyWC⟩
          · exact Or.inr ⟨⟨hH'xy, hnotM'⟩, hxW', hyW'⟩
        · rintro (⟨⟨hCxy, hnotMC⟩, hxWC, hyWC⟩ | ⟨⟨hH'xy, hnotM'⟩, hxW', hyW'⟩)
          · refine ⟨⟨hCxy.2.2, hnotMC, fun h' => (hM'le h').2.1 hCxy.1⟩,
              ⟨hxWC, fun h => (Finset.mem_sdiff.mp h).2 hCxy.1⟩,
              ⟨hyWC, fun h => (Finset.mem_sdiff.mp h).2 hCxy.2.1⟩⟩
          · refine ⟨⟨hH'xy.1, fun h' => hH'xy.2.1 (hMC_le h').1, hnotM'⟩,
              ⟨fun h => hH'xy.2.1 (hWC_sub h), hxW'⟩,
              ⟨fun h => hH'xy.2.2 (hWC_sub h), hyW'⟩⟩
      have hR_deg : ∀ v : Fin N, (deleteVertsEdges (H \ M) W₁).degree v ≤ 1 := fun v => by
        rw [← (deleteVertsEdges (H \ M) W₁).card_neighborFinset_eq_degree]
        by_cases hv : v ∈ C
        · have heq : (deleteVertsEdges (H \ M) W₁).neighborFinset v = R_C.neighborFinset v := by
            ext w; rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset, hR_eq]
            exact ⟨fun h => h.elim id (fun h' => absurd hv h'.1.1.2.1), Or.inl⟩
          rw [heq, R_C.card_neighborFinset_eq_degree]; exact hRC_deg v
        · have heq : (deleteVertsEdges (H \ M) W₁).neighborFinset v = R'.neighborFinset v := by
            ext w; rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset, hR_eq]
            exact ⟨fun h => h.elim (fun h' => absurd h'.1.1.1 hv) id, Or.inr⟩
          rw [heq, R'.card_neighborFinset_eq_degree, hR'_eq]; exact hW₁'deg v
      have hR_edges : (deleteVertsEdges (H \ M) W₁).edgeSet.ncard ≤ R_C.edgeSet.ncard + R'.edgeSet.ncard := by
        rw [← (deleteVertsEdges (H \ M) W₁).coe_edgeFinset, Set.ncard_coe_finset,
            ← R_C.coe_edgeFinset, Set.ncard_coe_finset, ← R'.coe_edgeFinset, Set.ncard_coe_finset]
        have hsub : (deleteVertsEdges (H \ M) W₁).edgeFinset ⊆ R_C.edgeFinset ∪ R'.edgeFinset := by
          intro e he; induction e using Sym2.ind with | _ x y =>
          rw [Finset.mem_union, mem_edgeFinset, mem_edgeFinset]
          have h1 := mem_edgeFinset.mp he; rw [hR_eq] at h1; exact h1
        exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le ..)
      have hW_card : W₁.card ≤ W_C.card + W₁'.card :=
        le_trans (Finset.card_union_le ..) (Nat.add_le_add_left (Finset.card_le_card Finset.sdiff_subset) _)
      rw [hR'_eq] at hR_edges
      refine ⟨M, hM_le, fun v => by convert hM_deg v, W₁, fun v => by convert hR_deg v, ?_⟩
      linarith only [hRC_bound, hW₁'bd, he_split, hR_edges, hW_card]
theorem deg_le_two_nu_drop_exact_minus_one {N : ℕ} {H : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, H.degree v ≤ 2) {q : ℕ} (hq : q ≤ matchingNum H) :
    ∃ R : SimpleGraph (Fin N), R ≤ H ∧ matchingNum R ≤ q ∧
      matchingNum (H \ R) + q ≤ matchingNum H + 1 := by
  simpa only [Nat.min_eq_left hq] using deg_le_two_nu_split_succ H hdeg q
lemma copy_left_sdiff_matching {N : ℕ} {G M : SimpleGraph (Fin N)}
    (hM_deg : ∀ v : Fin N, M.degree v ≤ 1)
    {a b : List ℕ} (hb : IsValidSeq b) (hb2 : 2 ≤ b[0]'(isValidSeq_length_pos hb))
    (hArr : Arrows G (starForestL a) (starForestL b)) :
    starForestL a ⊑ G \ M := by
  exact sub2_arrows_sdiff_matching hM_deg (isValidSeq_length_pos hb) hb2 hArr
theorem a_top_deg2_matching_split_bounds {N D : ℕ} (hD : 4 ≤ D)
    {G : SimpleGraph (Fin N)} {K_star X U : Finset (Fin N)}
    (hH2_deg2 : ∀ v : Fin N, (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U).degree v ≤ 2)
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (haD : a[0]'(isValidSeq_length_pos ha) = D)
    (hb2 : 2 ≤ b[0]'(isValidSeq_length_pos hb))
    (hArr : Arrows G (starForestL a) (starForestL b)) :
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U
    (2 * a.length + (if X = ∅ ∧ U = ∅ then D - 1 else 0) ≤
      K_star.card + 2 * X.card + 2 * U.card + 2 * tauK H_2 1) ∧
    (2 * a.length + countGe a 2 + (if X = ∅ ∧ U = ∅ then D - 2 else 0) ≤
      K_star.card + 3 * X.card + 3 * U.card + H_2.edgeSet.ncard) := by
  intro H_2
  have hstar0_K : ∀ (R : SimpleGraph (Fin N)), R ≤ G → ∀ (c : (starForestL a).Copy R),
      X = ∅ ∧ U = ∅ →
      let i0 : Fin a.length := ⟨0, isValidSeq_length_pos ha⟩
      let starV0 := (Finset.univ : Finset (Fin (a[i0] + 1))).image (fun k => c ⟨i0, k⟩)
      c ⟨i0, 0⟩ ∈ K_star ∧ D - 1 ≤ (starV0 ∩ K_star).card := by
    intro R hRG c ⟨hX0, hU0⟩ i0 starV0
    have hH2_eq : H_2 = delIntEdges G K_star := by
      ext x y; simp [H_2, deleteVertsEdges, hX0, hU0]
    have hdeg_del : ∀ v : Fin N, (delIntEdges G K_star).degree v ≤ 2 := fun v => by
      have h1 : H_2.degree v ≤ 2 := hH2_deg2 v
      rw [hH2_eq] at h1; exact h1
    have hc0K : c ⟨i0, 0⟩ ∈ K_star := by
      by_contra hnotK
      have hsub : (Finset.univ : Finset (Fin a[i0])).image (fun l => c ⟨i0, l.succ⟩) ⊆
          (delIntEdges G K_star).neighborFinset (c ⟨i0, 0⟩) := by
        intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
        have hGadj := hRG (c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i0 l))
        exact (mem_neighborFinset ..).mpr ⟨hGadj, fun h => hnotK h.1⟩
      have hinj : Function.Injective (fun l : Fin a[i0] => c ⟨i0, l.succ⟩) := fun l₁ l₂ h =>
        Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
          (delIntEdges G K_star).card_neighborFinset_eq_degree] at hc
      have := hdeg_del (c ⟨i0, 0⟩); change a[0]'(isValidSeq_length_pos ha) ≤ _ at hc; omega
    refine ⟨hc0K, ?_⟩
    let L_out := (Finset.univ : Finset (Fin a[i0])).filter (fun l => c ⟨i0, l.succ⟩ ∉ K_star)
    let L_in := (Finset.univ : Finset (Fin a[i0])) \ L_out
    have hLout_le : L_out.card ≤ 2 := by
      have hsub : L_out.image (fun l => c ⟨i0, l.succ⟩) ⊆ (delIntEdges G K_star).neighborFinset (c ⟨i0, 0⟩) := by
        intro w hw; rcases Finset.mem_image.mp hw with ⟨l, hl, rfl⟩
        have hGadj := hRG (c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i0 l))
        exact (mem_neighborFinset ..).mpr ⟨hGadj, fun h => (Finset.mem_filter.mp hl).2 h.2.1⟩
      have hinj : Function.Injective (fun l : Fin a[i0] => c ⟨i0, l.succ⟩) := fun l₁ l₂ h =>
        Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj, (delIntEdges G K_star).card_neighborFinset_eq_degree] at hc
      exact le_trans hc (hdeg_del (c ⟨i0, 0⟩))
    have hsubK : insert (c ⟨i0, 0⟩) (L_in.image (fun l => c ⟨i0, l.succ⟩)) ⊆ starV0 ∩ K_star := by
      intro w hw; rcases Finset.mem_insert.mp hw with rfl | h2
      · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hc0K⟩
      · rcases Finset.mem_image.mp h2 with ⟨l, hl, rfl⟩
        have hlK : c ⟨i0, l.succ⟩ ∈ K_star := by
          by_contra hnot; exact (Finset.mem_sdiff.mp hl).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
        exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩, hlK⟩
    have hnot0 : c ⟨i0, 0⟩ ∉ L_in.image (fun l => c ⟨i0, l.succ⟩) := by
      intro hm; rcases Finset.mem_image.mp hm with ⟨l, _, hEq⟩
      exact Fin.succ_ne_zero l (eq_of_heq (Sigma.ext_iff.mp (c.injective hEq)).2)
    have hinj : Function.Injective (fun l : Fin a[i0] => c ⟨i0, l.succ⟩) := fun l₁ l₂ h =>
      Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
    have hc := Finset.card_le_card hsubK
    rw [Finset.card_insert_of_notMem hnot0, Finset.card_image_of_injective _ hinj] at hc
    have hpart := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ L_out)
    rw [Finset.card_univ, Fintype.card_fin] at hpart
    change L_in.card + L_out.card = a[0]'(isValidSeq_length_pos ha) at hpart
    omega
  constructor
  ·
    have htau_ne : {k : ℕ | ∃ W : Finset (Fin N), W.card = k ∧ HasABColoring (deleteVertsEdges H_2 W) 1 0}.Nonempty := by
      refine ⟨N, Finset.univ, by simp, (hasABColoring_zero_iff _ 1).mpr (fun v => ?_)⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hemp : (deleteVertsEdges H_2 Finset.univ).neighborFinset v = ∅ := by
        ext w; rw [SimpleGraph.mem_neighborFinset]; simp [deleteVertsEdges]
      rw [hemp]; simp
    obtain ⟨W, hW_card, hW_col⟩ := Nat.sInf_mem htau_ne
    change W.card = tauK H_2 1 at hW_card
    set M := deleteVertsEdges H_2 W
    have hM_deg : ∀ v : Fin N, M.degree v ≤ 1 := (hasABColoring_zero_iff M 1).mp hW_col
    obtain ⟨cA⟩ := copy_left_sdiff_matching hM_deg hb hb2 hArr
    set S := X ∪ U ∪ W
    let starV : Fin a.length → Finset (Fin N) := fun i =>
      (Finset.univ : Finset (Fin (a[i] + 1))).image (fun l => cA ⟨i, l⟩)
    have hSV_disj : ∀ i j : Fin a.length, i ≠ j → Disjoint (starV i) (starV j) := fun i j hij =>
      Finset.disjoint_left.mpr (fun w hw1 hw2 => by
        rcases Finset.mem_image.mp hw1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hw2 with ⟨_, _, hEq⟩
        exact hij (congrArg Sigma.fst (cA.injective hEq)).symm)
    let k_i : Fin a.length → ℕ := fun i => (starV i ∩ K_star).card
    let s_i : Fin a.length → ℕ := fun i => (starV i ∩ S).card
    have hsum_K : ∑ i : Fin a.length, k_i i ≤ K_star.card := by
      rw [← Finset.card_biUnion (fun i _ j _ hij =>
        Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hSV_disj i j hij))]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
    have hsum_S : ∑ i : Fin a.length, s_i i ≤ S.card := by
      rw [← Finset.card_biUnion (fun i _ j _ hij =>
        Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hSV_disj i j hij))]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
    have hcov : ∀ x y, (G \ M).Adj x y → (x ∈ K_star ∧ y ∈ K_star) ∨ x ∈ S ∨ y ∈ S := fun x y ⟨hGxy, hnotM⟩ => by
      by_contra hno; push Not at hno
      rcases hno with ⟨hnotK, hxS, hyS⟩
      simp only [S, Finset.mem_union, not_or] at hxS hyS
      exact hnotM ⟨⟨⟨(delIntEdges_adj ..).mpr ⟨hGxy, fun h => hnotK h.1 h.2⟩, hxS.1.1, hyS.1.1⟩, hxS.1.2, hyS.1.2⟩, hxS.2, hyS.2⟩
    have hpt : ∀ i : Fin a.length,
        2 + (if X = ∅ ∧ U = ∅ ∧ i.val = 0 then D - 1 else 0) ≤ k_i i + 2 * s_i i := by
      intro i
      by_cases hsi0 : s_i i = 0
      · have hnotS : ∀ k : Fin (a[i] + 1), cA ⟨i, k⟩ ∉ S := fun k hk => by
          have hpos : 1 ≤ s_i i := Finset.card_pos.mpr ⟨cA ⟨i, k⟩,
            Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩, hk⟩⟩
          omega
        have hallK : starV i ⊆ K_star := fun w hw => by
          rcases Finset.mem_image.mp hw with ⟨k, _, rfl⟩
          refine Fin.cases ?_ (fun l => ?_) k
          · let l0 : Fin a[i] := ⟨0, isValidSeq_pos ha i⟩
            have hadj := cA.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l0)
            rcases hcov _ _ hadj with ⟨h1, _⟩ | h0 | hl
            · exact h1
            · exact absurd h0 (hnotS 0)
            · exact absurd hl (hnotS l0.succ)
          · have hadj := cA.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
            rcases hcov _ _ hadj with ⟨_, h2⟩ | h0 | hl
            · exact h2
            · exact absurd h0 (hnotS 0)
            · exact absurd hl (hnotS l.succ)
        have hki_eq : k_i i = a[i] + 1 := by
          dsimp only [k_i]; rw [Finset.inter_eq_left.mpr hallK]; dsimp only [starV]
          rw [Finset.card_image_of_injective _ (f := fun k : Fin (a[i] + 1) => cA ⟨i, k⟩)
                (fun k₁ k₂ h => eq_of_heq (Sigma.ext_iff.mp (cA.injective h)).2),
              Finset.card_univ, Fintype.card_fin]
        have hai_pos := isValidSeq_pos ha i
        split_ifs with h0
        · have hi0 : i = ⟨0, isValidSeq_length_pos ha⟩ := Fin.ext h0.2.2
          rw [hi0] at hki_eq; change k_i _ = a[0]'(isValidSeq_length_pos ha) + 1 at hki_eq
          rw [← hi0] at hki_eq; omega
        · omega
      · split_ifs with h0
        · have hi0 : i = ⟨0, isValidSeq_length_pos ha⟩ := Fin.ext h0.2.2
          have hst := (hstar0_K (G \ M) (fun _ _ h => h.1) cA ⟨h0.1, h0.2.1⟩).2
          rw [← hi0] at hst; change D - 1 ≤ k_i i at hst; omega
        · omega
    have hsum_pt := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin a.length))) (fun i _ => hpt i)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_pt
    have h2s : ∑ _i : Fin a.length, 2 = 2 * a.length := by simp [mul_comm]
    have hbonus : ∑ i : Fin a.length, (if X = ∅ ∧ U = ∅ ∧ i.val = 0 then D - 1 else 0) =
        if X = ∅ ∧ U = ∅ then D - 1 else 0 := by
      by_cases hXU : X = ∅ ∧ U = ∅
      · rw [if_pos hXU]
        have heq : (Finset.univ : Finset (Fin a.length)).filter (fun i => X = ∅ ∧ U = ∅ ∧ i.val = 0) =
            {⟨0, isValidSeq_length_pos ha⟩} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => Fin.ext h.2.2, fun h => ⟨hXU.1, hXU.2, by rw [h]⟩⟩
        rw [← Finset.sum_filter, heq, Finset.sum_singleton]
      · rw [if_neg hXU]
        exact Finset.sum_eq_zero (fun i _ => if_neg (fun h => hXU ⟨h.1, h.2.1⟩))
    rw [h2s, hbonus] at hsum_pt
    have hS_le : S.card ≤ X.card + U.card + W.card :=
      le_trans (Finset.card_union_le ..) (Nat.add_le_add_right (Finset.card_union_le ..) _)
    linarith only [hsum_pt, hsum_K, hsum_S, hS_le, hW_card]
  ·
    obtain ⟨M, hM_le, hM_deg, W₁, hHR_deg1, hsplit_e⟩ := deg_le_two_matching_split_3W1_2eHR H_2 hH2_deg2
    set H_R := deleteVertsEdges (H_2 \ M) W₁
    obtain ⟨cA⟩ := copy_left_sdiff_matching hM_deg hb hb2 hArr
    set S := X ∪ U ∪ W₁
    let starV : Fin a.length → Finset (Fin N) := fun i =>
      (Finset.univ : Finset (Fin (a[i] + 1))).image (fun l => cA ⟨i, l⟩)
    have hSV_disj : ∀ i j : Fin a.length, i ≠ j → Disjoint (starV i) (starV j) := fun i j hij =>
      Finset.disjoint_left.mpr (fun w hw1 hw2 => by
        rcases Finset.mem_image.mp hw1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hw2 with ⟨_, _, hEq⟩
        exact hij (congrArg Sigma.fst (cA.injective hEq)).symm)
    let k_i : Fin a.length → ℕ := fun i => (starV i ∩ K_star).card
    let s_i : Fin a.length → ℕ := fun i => (starV i ∩ S).card
    let e_i : Fin a.length → ℕ := fun i =>
      if s_i i = 0 then ((Finset.univ : Finset (Fin a[i])).filter
        (fun l => H_R.Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩))).card else 0
    have hsum_K : ∑ i : Fin a.length, k_i i ≤ K_star.card := by
      rw [← Finset.card_biUnion (fun i _ j _ hij =>
        Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hSV_disj i j hij))]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
    have hsum_S : ∑ i : Fin a.length, s_i i ≤ S.card := by
      rw [← Finset.card_biUnion (fun i _ j _ hij =>
        Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hSV_disj i j hij))]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
    have hsum_e : ∑ i : Fin a.length, e_i i ≤ H_R.edgeSet.ncard := by
      let edgeSet_i : Fin a.length → Finset (Sym2 (Fin N)) := fun i =>
        if s_i i = 0 then
          ((Finset.univ : Finset (Fin a[i])).filter (fun l => H_R.Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩))).image
            (fun l => s(cA ⟨i, 0⟩, cA ⟨i, l.succ⟩))
        else ∅
      have hcard_ei : ∀ i : Fin a.length, e_i i = (edgeSet_i i).card := fun i => by
        dsimp only [e_i, edgeSet_i]; split_ifs
        · rw [Finset.card_image_of_injective _ (f := fun l : Fin a[i] => s(cA ⟨i, 0⟩, cA ⟨i, l.succ⟩))
            (fun l₁ l₂ hEq => by
              rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cA.injective h2)).2)
              · exact absurd (eq_of_heq (Sigma.ext_iff.mp (cA.injective h1)).2).symm (Fin.succ_ne_zero l₂))]
        · simp
      have hdisj_e : ((Finset.univ : Finset (Fin a.length)) : Set (Fin a.length)).PairwiseDisjoint edgeSet_i := by
        intro i _ j _ hij
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro e he1 he2
        dsimp only [edgeSet_i] at he1 he2
        split_ifs at he1 with h1
        · split_ifs at he2 with h2
          · rcases Finset.mem_image.mp he1 with ⟨l₁, _, rfl⟩
            rcases Finset.mem_image.mp he2 with ⟨l₂, _, hEq⟩
            rcases Sym2.eq_iff.mp hEq with ⟨h0, _⟩ | ⟨h0, _⟩
            · exact hij (congrArg Sigma.fst (cA.injective h0)).symm
            · exact hij (congrArg Sigma.fst (cA.injective h0)).symm
          · exact Finset.notMem_empty _ he2
        · exact Finset.notMem_empty _ he1
      have hsub_HR : Finset.univ.biUnion edgeSet_i ⊆ H_R.edgeFinset := by
        intro e he; rcases Finset.mem_biUnion.mp he with ⟨i, _, hei⟩
        dsimp only [edgeSet_i] at hei; split_ifs at hei
        · rcases Finset.mem_image.mp hei with ⟨l, hl, rfl⟩
          exact mem_edgeFinset.mpr (Finset.mem_filter.mp hl).2
        · exact absurd hei (Finset.notMem_empty _)
      calc ∑ i : Fin a.length, e_i i = ∑ i : Fin a.length, (edgeSet_i i).card := Finset.sum_congr rfl (fun i _ => hcard_ei i)
        _ = (Finset.univ.biUnion edgeSet_i).card := (Finset.card_biUnion hdisj_e).symm
        _ ≤ H_R.edgeFinset.card := Finset.card_le_card hsub_HR
        _ = H_R.edgeSet.ncard := by rw [← H_R.coe_edgeFinset, Set.ncard_coe_finset]
    have hcov : ∀ x y, (G \ M).Adj x y → (x ∈ K_star ∧ y ∈ K_star) ∨ x ∈ S ∨ y ∈ S ∨ H_R.Adj x y := by
      intro x y ⟨hGxy, hnotM⟩
      by_contra hno; push Not at hno
      rcases hno with ⟨hnotK, hxS, hyS, hnotHR⟩
      simp only [S, Finset.mem_union, not_or] at hxS hyS
      exact hnotHR ⟨⟨⟨⟨(delIntEdges_adj ..).mpr ⟨hGxy, fun h => hnotK h.1 h.2⟩, hxS.1.1, hyS.1.1⟩, hxS.1.2, hyS.1.2⟩, hnotM⟩, hxS.2, hyS.2⟩
    have hpt : ∀ i : Fin a.length,
        2 + (if 2 ≤ a[i] then 1 else 0) + (if X = ∅ ∧ U = ∅ ∧ i.val = 0 then D - 2 else 0) ≤
          k_i i + 3 * s_i i + 2 * e_i i := by
      intro i
      have hai_pos := isValidSeq_pos ha i
      by_cases hsi0 : s_i i = 0
      · have hnotS : ∀ k : Fin (a[i] + 1), cA ⟨i, k⟩ ∉ S := fun k hk => by
          have hpos : 1 ≤ s_i i := Finset.card_pos.mpr ⟨cA ⟨i, k⟩,
            Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩, hk⟩⟩
          omega
        have hei_eq : e_i i = ((Finset.univ : Finset (Fin a[i])).filter
            (fun l => H_R.Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩))).card := if_pos hsi0
        have hei_le1 : e_i i ≤ 1 := by
          rw [hei_eq]
          have hsub : ((Finset.univ : Finset (Fin a[i])).filter
              (fun l => H_R.Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩))).image (fun l => cA ⟨i, l.succ⟩) ⊆
              H_R.neighborFinset (cA ⟨i, 0⟩) := by
            intro w hw; rcases Finset.mem_image.mp hw with ⟨l, hl, rfl⟩
            exact (mem_neighborFinset ..).mpr (Finset.mem_filter.mp hl).2
          have hinj : Function.Injective (fun l : Fin a[i] => cA ⟨i, l.succ⟩) := fun l₁ l₂ h =>
            Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cA.injective h)).2)
          have hc := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ hinj, H_R.card_neighborFinset_eq_degree] at hc
          exact le_trans hc (hHR_deg1 _)
        by_cases hei0 : e_i i = 0
        ·
          have hallK : starV i ⊆ K_star := fun w hw => by
            rcases Finset.mem_image.mp hw with ⟨k, _, rfl⟩
            refine Fin.cases ?_ (fun l => ?_) k
            · let l0 : Fin a[i] := ⟨0, hai_pos⟩
              have hadj := cA.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l0)
              rcases hcov _ _ hadj with ⟨h1, _⟩ | h0 | hl | hHR
              · exact h1
              · exact absurd h0 (hnotS 0)
              · exact absurd hl (hnotS l0.succ)
              · exfalso
                have hpos : 1 ≤ e_i i := by
                  rw [hei_eq]; exact Finset.card_pos.mpr ⟨l0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHR⟩⟩
                omega
            · have hadj := cA.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
              rcases hcov _ _ hadj with ⟨_, h2⟩ | h0 | hl | hHR
              · exact h2
              · exact absurd h0 (hnotS 0)
              · exact absurd hl (hnotS l.succ)
              · exfalso
                have hpos : 1 ≤ e_i i := by
                  rw [hei_eq]; exact Finset.card_pos.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHR⟩⟩
                omega
          have hki_eq : k_i i = a[i] + 1 := by
            dsimp only [k_i]; rw [Finset.inter_eq_left.mpr hallK]; dsimp only [starV]
            rw [Finset.card_image_of_injective _ (f := fun k : Fin (a[i] + 1) => cA ⟨i, k⟩)
                  (fun k₁ k₂ h => eq_of_heq (Sigma.ext_iff.mp (cA.injective h)).2),
                Finset.card_univ, Fintype.card_fin]
          split_ifs with h2 h0 h0
          · have hi0 : i = ⟨0, isValidSeq_length_pos ha⟩ := Fin.ext h0.2.2
            rw [hi0] at hki_eq; change k_i _ = a[0]'(isValidSeq_length_pos ha) + 1 at hki_eq
            rw [← hi0] at hki_eq; omega
          · omega
          · have : a[i] = D := by simp [h0.2.2, haD]
            omega
          · omega
        ·
          have hei1 : e_i i = 1 := by omega
          by_cases hge2 : 2 ≤ a[i]
          · let L_HR := (Finset.univ : Finset (Fin a[i])).filter (fun l => H_R.Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩))
            let L_K := (Finset.univ : Finset (Fin a[i])) \ L_HR
            have hLHR1 : L_HR.card = 1 := by rw [← hei_eq]; exact hei1
            have hLK_card : L_K.card = a[i] - 1 := by
              have hpart := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ L_HR)
              rw [Finset.card_univ, Fintype.card_fin] at hpart
              change L_K.card + L_HR.card = a[i] at hpart; omega
            have hLK_inK : ∀ l ∈ L_K, cA ⟨i, 0⟩ ∈ K_star ∧ cA ⟨i, l.succ⟩ ∈ K_star := fun l hl => by
              have hnotHR : ¬ H_R.Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩) := fun h =>
                (Finset.mem_sdiff.mp hl).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              have hadj := cA.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
              rcases hcov _ _ hadj with hK' | h0 | hl' | hHR
              · exact hK'
              · exact absurd h0 (hnotS 0)
              · exact absurd hl' (hnotS l.succ)
              · exact absurd hHR hnotHR
            obtain ⟨l₁, hl₁⟩ := Finset.card_pos.mp (by omega : 0 < L_K.card)
            have hc0K : cA ⟨i, 0⟩ ∈ K_star := (hLK_inK l₁ hl₁).1
            have hsubK : insert (cA ⟨i, 0⟩) (L_K.image (fun l => cA ⟨i, l.succ⟩)) ⊆ starV i ∩ K_star := by
              intro w hw; rcases Finset.mem_insert.mp hw with rfl | h2
              · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hc0K⟩
              · rcases Finset.mem_image.mp h2 with ⟨l, hl, rfl⟩
                exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩, (hLK_inK l hl).2⟩
            have hnot0 : cA ⟨i, 0⟩ ∉ L_K.image (fun l => cA ⟨i, l.succ⟩) := by
              intro hm; rcases Finset.mem_image.mp hm with ⟨l, _, hEq⟩
              exact Fin.succ_ne_zero l (eq_of_heq (Sigma.ext_iff.mp (cA.injective hEq)).2)
            have hinj : Function.Injective (fun l : Fin a[i] => cA ⟨i, l.succ⟩) := fun l₁ l₂ h =>
              Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cA.injective h)).2)
            have hc := Finset.card_le_card hsubK
            rw [Finset.card_insert_of_notMem hnot0, Finset.card_image_of_injective _ hinj, hLK_card] at hc
            have hki_lb : a[i] ≤ k_i i := by change a[i] - 1 + 1 ≤ k_i i at hc; omega
            rw [if_pos hge2]
            split_ifs with h0
            · have : a[i] = D := by simp [h0.2.2, haD]
              omega
            · omega
          · rw [if_neg hge2]
            split_ifs with h0
            · have : a[i] = D := by simp [h0.2.2, haD]
              omega
            · omega
      ·
        split_ifs with h2 h0 h0
        · have hi0 : i = ⟨0, isValidSeq_length_pos ha⟩ := Fin.ext h0.2.2
          have hst := (hstar0_K (G \ M) (fun _ _ h => h.1) cA ⟨h0.1, h0.2.1⟩).2
          rw [← hi0] at hst; change D - 1 ≤ k_i i at hst; omega
        · omega
        · have : a[i] = D := by simp [h0.2.2, haD]
          omega
        · omega
    have hsum_pt := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin a.length))) (fun i _ => hpt i)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_pt
    have h2s : ∑ _i : Fin a.length, 2 = 2 * a.length := by simp [mul_comm]
    have hc2 : ∑ i : Fin a.length, (if 2 ≤ a[i] then 1 else 0) = countGe a 2 := by
      rw [countGe_eq_card_fin, Finset.card_filter]
    have hbonus : ∑ i : Fin a.length, (if X = ∅ ∧ U = ∅ ∧ i.val = 0 then D - 2 else 0) =
        if X = ∅ ∧ U = ∅ then D - 2 else 0 := by
      by_cases hXU : X = ∅ ∧ U = ∅
      · rw [if_pos hXU]
        have heq : (Finset.univ : Finset (Fin a.length)).filter (fun i => X = ∅ ∧ U = ∅ ∧ i.val = 0) =
            {⟨0, isValidSeq_length_pos ha⟩} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => Fin.ext h.2.2, fun h => ⟨hXU.1, hXU.2, by rw [h]⟩⟩
        rw [← Finset.sum_filter, heq, Finset.sum_singleton]
      · rw [if_neg hXU]
        exact Finset.sum_eq_zero (fun i _ => if_neg (fun h => hXU ⟨h.1, h.2.1⟩))
    rw [h2s, hc2, hbonus] at hsum_pt
    have hS_le : S.card ≤ X.card + U.card + W₁.card :=
      le_trans (Finset.card_union_le ..) (Nat.add_le_add_right (Finset.card_union_le ..) _)
    linarith only [hsum_pt, hsum_K, hsum_S, hsum_e, hS_le, hsplit_e]
end Erdos561
end Mod277
section Mod278
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
theorem leaf2_W1_le_nu_succ {N : ℕ} {G : SimpleGraph (Fin N)}
    {K_star X U : Finset (Fin N)}
    (hH2_deg2 : ∀ v : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U).degree v ≤ 2)
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    (hs_gt : K_star.card / 2 + X.card + 1 ≤ a.length) :
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U
    a.length + b.length - 1 ≤
      (K_star.card / 2 + X.card) + U.card + matchingNum H_2 + 1 := by
  intro H_2
  set w_star := K_star.card / 2
  set Δ := w_star + X.card
  set q := a.length - 1 - Δ
  set q_U := min q U.card
  set q_H := q - q_U
  have hqH_le : q_H ≤ matchingNum H_2 := by
    by_contra hgt; push Not at hgt
    rcases hArr G le_rfl with ⟨⟨cA⟩⟩ | ⟨⟨cB⟩⟩
    · have hcov : ∀ x y, G.Adj x y → (true = true ∧ x ∈ K_star ∧ y ∈ K_star) ∨
          x ∈ X ∪ U ∨ y ∈ X ∪ U ∨ H_2.Adj x y := fun x y hGxy => by
        by_cases hK' : x ∈ K_star ∧ y ∈ K_star; exact Or.inl ⟨rfl, hK'⟩
        by_cases hx : x ∈ X ∪ U; exact Or.inr (Or.inl hx)
        by_cases hy : y ∈ X ∪ U; exact Or.inr (Or.inr (Or.inl hy))
        exact Or.inr (Or.inr (Or.inr ⟨⟨⟨hGxy, fun h => hK' ⟨h.1, h.2.1⟩⟩,
          fun h => hx (Finset.mem_union_left _ h), fun h => hy (Finset.mem_union_left _ h)⟩,
          fun h => hx (Finset.mem_union_right _ h), fun h => hy (Finset.mem_union_right _ h)⟩))
      have hle := starForest_len_le_cover_matching true hcov ha cA
      simp only [↓reduceIte] at hle
      have hcu := Finset.card_union_le X U; omega
    · have hbot : G \ G = ⊥ := sdiff_self
      rw [hbot] at cB
      have hb0 := isValidSeq_pos hb ⟨0, isValidSeq_length_pos hb⟩
      exact cB.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun i => b[i])
        ⟨0, isValidSeq_length_pos hb⟩ ⟨0, hb0⟩)
  obtain ⟨U_R, hUR_sub, hUR_card⟩ := Finset.exists_subset_card_eq (show q_U ≤ U.card from Nat.min_le_right ..)
  obtain ⟨R_H, hRH_le, hRH_nu, hRH_bd⟩ := deg_le_two_nu_drop_exact_minus_one hH2_deg2 hqH_le
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => G.Adj x y ∧ ((x ∈ K_star ∧ y ∈ K_star) ∨ x ∈ X ∪ U_R ∨ y ∈ X ∪ U_R ∨ R_H.Adj x y)
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨a1, a2⟩ => Or.inl ⟨a2, a1⟩)
        (fun h => h.elim (fun h3 => Or.inr (Or.inr (Or.inl h3)))
          (fun h => h.elim (fun h3 => Or.inr (Or.inl h3)) (fun h3 => Or.inr (Or.inr (Or.inr h3.symm)))))⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  have hcB_ex : starForestL b ⊑ G \ R := by
    rcases hArr R (fun _ _ h => h.1) with ⟨⟨cA⟩⟩ | hblue
    · exfalso
      have hle := starForest_len_le_cover_matching (G₀ := R) true
        (fun x y h => h.2.elim (fun h1 => Or.inl ⟨rfl, h1⟩)
          (fun h1 => h1.elim (fun h2 => Or.inr (Or.inl h2))
            (fun h2 => h2.elim (fun h3 => Or.inr (Or.inr (Or.inl h3))) (fun h3 => Or.inr (Or.inr (Or.inr h3)))))) ha cA
      simp only [↓reduceIte] at hle
      have hcu := Finset.card_union_le X U_R; omega
    · exact hblue
  obtain ⟨cB⟩ := hcB_ex
  have hB_cov : ∀ x y, (G \ R).Adj x y → (false = true ∧ x ∈ K_star ∧ y ∈ K_star) ∨
      x ∈ U \ U_R ∨ y ∈ U \ U_R ∨ (H_2 \ R_H).Adj x y := fun x y ⟨hGxy, hnotR⟩ => by
    by_contra hno; push Not at hno
    rcases hno with ⟨_, hxU, hyU, hnotH⟩
    have hnotK : ¬ (x ∈ K_star ∧ y ∈ K_star) := fun h => hnotR ⟨hGxy, Or.inl h⟩
    have hxX : x ∉ X := fun h => hnotR ⟨hGxy, Or.inr (Or.inl (Finset.mem_union_left _ h))⟩
    have hyX : y ∉ X := fun h => hnotR ⟨hGxy, Or.inr (Or.inr (Or.inl (Finset.mem_union_left _ h)))⟩
    have hxUR : x ∉ U_R := fun h => hnotR ⟨hGxy, Or.inr (Or.inl (Finset.mem_union_right _ h))⟩
    have hyUR : y ∉ U_R := fun h => hnotR ⟨hGxy, Or.inr (Or.inr (Or.inl (Finset.mem_union_right _ h)))⟩
    have hxU' : x ∉ U := fun h => hxU (Finset.mem_sdiff.mpr ⟨h, hxUR⟩)
    have hyU' : y ∉ U := fun h => hyU (Finset.mem_sdiff.mpr ⟨h, hyUR⟩)
    have hH2 : H_2.Adj x y := ⟨⟨⟨hGxy, fun h => hnotK ⟨h.1, h.2.1⟩⟩, hxX, hyX⟩, hxU', hyU'⟩
    exact hnotH ⟨hH2, fun hRH => hnotR ⟨hGxy, Or.inr (Or.inr (Or.inr hRH))⟩⟩
  have hb_le := starForest_len_le_cover_matching false hB_cov hb cB
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hb_le
  have hUsdiff : (U \ U_R).card = U.card - q_U := by rw [Finset.card_sdiff_of_subset hUR_sub, hUR_card]
  change matchingNum (H_2 \ R_H) + q_H ≤ matchingNum H_2 + 1 at hRH_bd
  omega
theorem leaf2_three_s_add_c2_le {N : ℕ} {G : SimpleGraph (Fin N)}
    {K_star X U : Finset (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hb2 : 2 ≤ b[0]'(isValidSeq_length_pos hb))
    (hArr : Arrows G (starForestL a) (starForestL b)) :
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U
    3 * (a.length + countGe a 2) + 3 * matchingNum H_2 ≤
      2 * K_star.card + 6 * (X.card + U.card) + 3 * H_2.edgeSet.ncard := by
  intro H_2
  obtain ⟨M, hMle, hMdeg, hMc⟩ := hasMatchingOfSize_matchingNum H_2
  obtain ⟨cA⟩ := copy_left_sdiff_matching hMdeg hb hb2 hArr
  set S_bad := X ∪ U
  let starV : Fin a.length → Finset (Fin N) := fun i =>
    (Finset.univ : Finset (Fin (a[i] + 1))).image (fun l => cA ⟨i, l⟩)
  let starE : Fin a.length → Finset (Sym2 (Fin N)) := fun i =>
    ((Finset.univ : Finset (Fin a[i])).image (fun l => s(cA ⟨i, 0⟩, cA ⟨i, l.succ⟩))).filter
      (fun e => e ∈ (H_2 \ M).edgeFinset)
  have hSV_disj : ∀ i j : Fin a.length, i ≠ j → Disjoint (starV i) (starV j) := fun i j hij =>
    Finset.disjoint_left.mpr (fun w hw1 hw2 => by
      rcases Finset.mem_image.mp hw1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hw2 with ⟨_, _, hEq⟩
      exact hij (congrArg Sigma.fst (cA.injective hEq)).symm)
  have hSE_disj : ∀ i j : Fin a.length, i ≠ j → Disjoint (starE i) (starE j) := fun i j hij =>
    Finset.disjoint_left.mpr (fun e he1 he2 => by
      rcases Finset.mem_image.mp (Finset.mem_filter.mp he1).1 with ⟨l1, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp he2).1 with ⟨l2, _, hEq⟩
      rcases Sym2.eq_iff.mp hEq with ⟨h0, _⟩ | ⟨h0, _⟩
      · exact hij (congrArg Sigma.fst (cA.injective h0.symm))
      · exact hij (congrArg Sigma.fst (cA.injective h0.symm)))
  let w : Fin a.length → ℕ := fun i => if 2 ≤ a[i] then 2 else 1
  have hsum_w : ∑ i : Fin a.length, w i = a.length + countGe a 2 := by
    have hsplit : ∑ i : Fin a.length, w i = ∑ i : Fin a.length, (1 + if 2 ≤ a[i] then 1 else 0) :=
      Finset.sum_congr rfl (fun i _ => by dsimp only [w]; split_ifs <;> omega)
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
        ← countGe_eq_card_fin]
  let I_hit := (Finset.univ : Finset (Fin a.length)).filter (fun i => ¬ Disjoint (starV i) S_bad)
  let I_free := (Finset.univ : Finset (Fin a.length)) \ I_hit
  have hhit_le : I_hit.card ≤ S_bad.card := by
    have hex : ∀ i ∈ I_hit, ∃ v ∈ S_bad, v ∈ starV i := fun i hi => by
      obtain ⟨v, hv1, hv2⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hi).2
      exact ⟨v, hv2, hv1⟩
    choose f hfS hfV using hex
    refine Finset.card_le_card_of_injOn (fun i => if h : i ∈ I_hit then f i h else cA ⟨i, 0⟩)
      (fun i hi => by
        have hi' := Finset.mem_coe.mp hi; dsimp only; rw [dif_pos hi']
        exact Finset.mem_coe.mpr (hfS i hi')) ?_
    intro i₁ hi₁ i₂ hi₂ hEq
    have hi₁' := Finset.mem_coe.mp hi₁; have hi₂' := Finset.mem_coe.mp hi₂
    dsimp only at hEq; rw [dif_pos hi₁', dif_pos hi₂'] at hEq
    by_contra hne
    exact Finset.disjoint_left.mp (hSV_disj i₁ i₂ hne) (hfV i₁ hi₁') (hEq ▸ hfV i₂ hi₂')
  have hfree_pt : ∀ i ∈ I_free, 3 * w i ≤ 2 * (starV i ∩ K_star).card + 3 * (starE i).card := by
    intro i hi
    have hdisjS : Disjoint (starV i) S_bad := by
      by_contra hnd; exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnd⟩)
    have hnotS : ∀ k : Fin (a[i] + 1), cA ⟨i, k⟩ ∉ X ∧ cA ⟨i, k⟩ ∉ U := fun k => by
      have hm := Finset.disjoint_left.mp hdisjS (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
      simp only [S_bad, Finset.mem_union, not_or] at hm; exact hm
    have hleaf_case : ∀ l : Fin a[i],
        (cA ⟨i, 0⟩ ∈ K_star ∧ cA ⟨i, l.succ⟩ ∈ K_star) ∨ s(cA ⟨i, 0⟩, cA ⟨i, l.succ⟩) ∈ starE i := fun l => by
      by_cases hK' : cA ⟨i, 0⟩ ∈ K_star ∧ cA ⟨i, l.succ⟩ ∈ K_star
      · exact Or.inl hK'
      · right
        have hadj := cA.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩, ?_⟩
        rw [mem_edgeFinset, mem_edgeSet]
        exact ⟨⟨⟨⟨hadj.1, fun hint => hK' ⟨hint.1, hint.2.1⟩⟩, (hnotS 0).1, (hnotS l.succ).1⟩,
          (hnotS 0).2, (hnotS l.succ).2⟩, hadj.2⟩
    by_cases h2 : 2 ≤ a[i]
    · have hw2 : w i = 2 := if_pos h2
      rw [hw2]
      let l0 : Fin a[i] := ⟨0, by omega⟩
      let l1 : Fin a[i] := ⟨1, by omega⟩
      have hne01 : cA ⟨i, 0⟩ ≠ cA ⟨i, l0.succ⟩ := fun h =>
        Fin.succ_ne_zero l0 (eq_of_heq (Sigma.ext_iff.mp (cA.injective h.symm)).2)
      have hne02 : cA ⟨i, 0⟩ ≠ cA ⟨i, l1.succ⟩ := fun h =>
        Fin.succ_ne_zero l1 (eq_of_heq (Sigma.ext_iff.mp (cA.injective h.symm)).2)
      have hne12 : cA ⟨i, l0.succ⟩ ≠ cA ⟨i, l1.succ⟩ := fun h => by
        have hEq : l0.succ = l1.succ := eq_of_heq (Sigma.ext_iff.mp (cA.injective h)).2
        have : (0 : ℕ) = 1 := congrArg Fin.val (Fin.succ_injective _ hEq); omega
      rcases hleaf_case l0 with ⟨hc0, hcl0⟩ | he0 <;> rcases hleaf_case l1 with ⟨hc0', hcl1⟩ | he1
      · have hsub : ({cA ⟨i, 0⟩, cA ⟨i, l0.succ⟩, cA ⟨i, l1.succ⟩} : Finset (Fin N)) ⊆ starV i ∩ K_star := by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl
          · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hc0⟩
          · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l0.succ, Finset.mem_univ _, rfl⟩, hcl0⟩
          · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l1.succ, Finset.mem_univ _, rfl⟩, hcl1⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [hne01, hne02]), Finset.card_pair hne12] at hc; omega
      · have hsub : ({cA ⟨i, 0⟩, cA ⟨i, l0.succ⟩} : Finset (Fin N)) ⊆ starV i ∩ K_star := by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hc0⟩
          · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l0.succ, Finset.mem_univ _, rfl⟩, hcl0⟩
        have hc := Finset.card_le_card hsub; rw [Finset.card_pair hne01] at hc
        have he := Finset.card_pos.mpr ⟨_, he1⟩; omega
      · have hsub : ({cA ⟨i, 0⟩, cA ⟨i, l1.succ⟩} : Finset (Fin N)) ⊆ starV i ∩ K_star := by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hc0'⟩
          · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l1.succ, Finset.mem_univ _, rfl⟩, hcl1⟩
        have hc := Finset.card_le_card hsub; rw [Finset.card_pair hne02] at hc
        have he := Finset.card_pos.mpr ⟨_, he0⟩; omega
      · have hne_e : s(cA ⟨i, 0⟩, cA ⟨i, l0.succ⟩) ≠ s(cA ⟨i, 0⟩, cA ⟨i, l1.succ⟩) := fun h => by
          rcases Sym2.eq_iff.mp h with ⟨_, h2'⟩ | ⟨h1', _⟩
          · exact hne12 h2'
          · exact hne02 h1'
        have hsub : ({s(cA ⟨i, 0⟩, cA ⟨i, l0.succ⟩), s(cA ⟨i, 0⟩, cA ⟨i, l1.succ⟩)} : Finset (Sym2 (Fin N))) ⊆ starE i := by
          intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl; exact he0; exact he1
        have hc := Finset.card_le_card hsub; rw [Finset.card_pair hne_e] at hc; omega
    · have hw1 : w i = 1 := if_neg h2
      rw [hw1]
      let l0 : Fin a[i] := ⟨0, isValidSeq_pos ha i⟩
      have hne01 : cA ⟨i, 0⟩ ≠ cA ⟨i, l0.succ⟩ := fun h =>
        Fin.succ_ne_zero l0 (eq_of_heq (Sigma.ext_iff.mp (cA.injective h.symm)).2)
      rcases hleaf_case l0 with ⟨hc0, hcl0⟩ | he0
      · have hsub : ({cA ⟨i, 0⟩, cA ⟨i, l0.succ⟩} : Finset (Fin N)) ⊆ starV i ∩ K_star := by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hc0⟩
          · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l0.succ, Finset.mem_univ _, rfl⟩, hcl0⟩
        have hc := Finset.card_le_card hsub; rw [Finset.card_pair hne01] at hc; omega
      · have he := Finset.card_pos.mpr ⟨_, he0⟩; omega
  have hsum_hit : ∑ i ∈ I_hit, 3 * w i ≤ 6 * (X.card + U.card) := by
    calc ∑ i ∈ I_hit, 3 * w i ≤ ∑ _i ∈ I_hit, 6 :=
          Finset.sum_le_sum (fun i _ => by dsimp only [w]; split_ifs <;> omega)
      _ = I_hit.card * 6 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ S_bad.card * 6 := Nat.mul_le_mul_right 6 hhit_le
      _ ≤ (X.card + U.card) * 6 := Nat.mul_le_mul_right 6 (Finset.card_union_le X U)
      _ = 6 * (X.card + U.card) := Nat.mul_comm ..
  have hsum_V : ∑ i ∈ I_free, (starV i ∩ K_star).card ≤ K_star.card := by
    rw [← Finset.card_biUnion (fun i _ j _ hij =>
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hSV_disj i j hij))]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
  have hsum_E : ∑ i ∈ I_free, (starE i).card ≤ (H_2 \ M).edgeSet.ncard := by
    rw [← Finset.card_biUnion (fun i _ j _ hij => hSE_disj i j hij), ← (H_2 \ M).coe_edgeFinset, Set.ncard_coe_finset]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun i _ e he => (Finset.mem_filter.mp he).2))
  have hsum_free : ∑ i ∈ I_free, 3 * w i ≤ 2 * K_star.card + 3 * (H_2 \ M).edgeSet.ncard := by
    calc ∑ i ∈ I_free, 3 * w i
        ≤ ∑ i ∈ I_free, (2 * (starV i ∩ K_star).card + 3 * (starE i).card) := Finset.sum_le_sum hfree_pt
      _ = 2 * (∑ i ∈ I_free, (starV i ∩ K_star).card) + 3 * (∑ i ∈ I_free, (starE i).card) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * K_star.card + 3 * (H_2 \ M).edgeSet.ncard := by linarith only [hsum_V, hsum_E]
  have hpart : ∑ i ∈ I_free, 3 * w i + ∑ i ∈ I_hit, 3 * w i = 3 * (a.length + countGe a 2) := by
    rw [Finset.sum_sdiff (Finset.filter_subset _ _), ← Finset.mul_sum, hsum_w]
  have he_split := edgeSet_ncard_add_sdiff hMle
  linarith only [hpart, hsum_hit, hsum_free, he_split, hMc]
end Erdos561
end Mod278
section Mod279
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
theorem a_top_deg2_c3_edges_bound {N : ℕ}
    {G : SimpleGraph (Fin N)} {K_star X U : Finset (Fin N)}
    (hH2_deg2 : ∀ v : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U).degree v ≤ 2)
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hb2 : 2 ≤ b[0]'(isValidSeq_length_pos hb))
    (hArr : Arrows G (starForestL a) (starForestL b)) :
    2 * a.length + 2 * countGe a 3 ≤
      K_star.card + 4 * X.card + 4 * U.card +
        (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U).edgeSet.ncard := by
  set H := deleteVertsEdges (delIntEdges G K_star) X
  set H_2 := deleteVertsEdges H U
  obtain ⟨M, hM_le, hM_deg, W₁, hHR_deg1, hsplit_e⟩ := deg_le_two_matching_split_3W1_2eHR H_2 hH2_deg2
  set H_R := deleteVertsEdges (H_2 \ M) W₁
  obtain ⟨cA⟩ := copy_left_sdiff_matching hM_deg hb hb2 hArr
  set XU := X ∪ U
  let starV : Fin a.length → Finset (Fin N) := fun i =>
    (Finset.univ : Finset (Fin (a[i] + 1))).image (fun l => cA ⟨i, l⟩)
  have hSV_disj : ∀ i j : Fin a.length, i ≠ j → Disjoint (starV i) (starV j) := fun i j hij =>
    Finset.disjoint_left.mpr (fun w hw1 hw2 => by
      rcases Finset.mem_image.mp hw1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hw2 with ⟨_, _, hEq⟩
      exact hij (congrArg Sigma.fst (cA.injective hEq)).symm)
  let k_i : Fin a.length → ℕ := fun i => (starV i ∩ K_star).card
  let xu_i : Fin a.length → ℕ := fun i => (starV i ∩ XU).card
  let w_i : Fin a.length → ℕ := fun i => (starV i ∩ W₁).card
  let e_i : Fin a.length → ℕ := fun i =>
    if xu_i i = 0 ∧ w_i i = 0 then ((Finset.univ : Finset (Fin a[i])).filter
      (fun l => H_R.Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩))).card else 0
  have hsum_K : ∑ i : Fin a.length, k_i i ≤ K_star.card := by
    rw [← Finset.card_biUnion (fun i _ j _ hij =>
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hSV_disj i j hij))]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
  have hsum_XU : ∑ i : Fin a.length, xu_i i ≤ XU.card := by
    rw [← Finset.card_biUnion (fun i _ j _ hij =>
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hSV_disj i j hij))]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
  have hsum_W : ∑ i : Fin a.length, w_i i ≤ W₁.card := by
    rw [← Finset.card_biUnion (fun i _ j _ hij =>
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hSV_disj i j hij))]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
  have hsum_e : ∑ i : Fin a.length, e_i i ≤ H_R.edgeSet.ncard := by
    let edgeSet_i : Fin a.length → Finset (Sym2 (Fin N)) := fun i =>
      if xu_i i = 0 ∧ w_i i = 0 then
        ((Finset.univ : Finset (Fin a[i])).filter (fun l => H_R.Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩))).image
          (fun l => s(cA ⟨i, 0⟩, cA ⟨i, l.succ⟩))
      else ∅
    have hcard_ei : ∀ i : Fin a.length, e_i i = (edgeSet_i i).card := fun i => by
      dsimp only [e_i, edgeSet_i]; split_ifs
      · rw [Finset.card_image_of_injective _ (f := fun l : Fin a[i] => s(cA ⟨i, 0⟩, cA ⟨i, l.succ⟩))
          (fun l₁ l₂ hEq => by
            rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cA.injective h2)).2)
            · exact absurd (eq_of_heq (Sigma.ext_iff.mp (cA.injective h1)).2).symm (Fin.succ_ne_zero l₂))]
      · simp
    have hdisj_e : ((Finset.univ : Finset (Fin a.length)) : Set (Fin a.length)).PairwiseDisjoint edgeSet_i := by
      intro i _ j _ hij; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro e he1 he2
      dsimp only [edgeSet_i] at he1 he2; split_ifs at he1 with h1
      · split_ifs at he2 with h2
        · rcases Finset.mem_image.mp he1 with ⟨l₁, _, rfl⟩
          rcases Finset.mem_image.mp he2 with ⟨l₂, _, hEq⟩
          rcases Sym2.eq_iff.mp hEq with ⟨h0, _⟩ | ⟨h0, _⟩
          · exact hij (congrArg Sigma.fst (cA.injective h0)).symm
          · exact hij (congrArg Sigma.fst (cA.injective h0)).symm
        · exact Finset.notMem_empty _ he2
      · exact Finset.notMem_empty _ he1
    have hsub_e : Finset.univ.biUnion edgeSet_i ⊆ H_R.edgeFinset := by
      intro e he; rcases Finset.mem_biUnion.mp he with ⟨i, _, hi⟩
      dsimp only [edgeSet_i] at hi; split_ifs at hi with h0
      · rcases Finset.mem_image.mp hi with ⟨l, hl, rfl⟩
        exact mem_edgeFinset.mpr (Finset.mem_filter.mp hl).2
      · exact absurd hi (Finset.notMem_empty _)
    have hc := Finset.card_le_card hsub_e
    rw [Finset.card_biUnion hdisj_e] at hc
    have hHR_c : H_R.edgeFinset.card = H_R.edgeSet.ncard := by rw [← H_R.coe_edgeFinset, Set.ncard_coe_finset]
    calc ∑ i : Fin a.length, e_i i = ∑ i : Fin a.length, (edgeSet_i i).card := Finset.sum_congr rfl (fun i _ => hcard_ei i)
      _ ≤ H_R.edgeSet.ncard := by omega
  have hpt : ∀ i : Fin a.length,
      2 + (if 3 ≤ a[i] then 2 else 0) ≤ k_i i + 4 * xu_i i + 3 * w_i i + 2 * e_i i := fun i => by
    by_cases hxu : xu_i i = 0
    · have hnotXU : ∀ k : Fin (a[i] + 1), cA ⟨i, k⟩ ∉ XU := fun k hk => by
        have hpos : 1 ≤ xu_i i := Finset.card_pos.mpr ⟨cA ⟨i, k⟩,
          Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩, hk⟩⟩
        omega
      by_cases hw : w_i i = 0
      · have hnotW : ∀ k : Fin (a[i] + 1), cA ⟨i, k⟩ ∉ W₁ := fun k hk => by
          have hpos : 1 ≤ w_i i := Finset.card_pos.mpr ⟨cA ⟨i, k⟩,
            Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩, hk⟩⟩
          omega
        have hei_le1 : e_i i ≤ 1 := by
          dsimp only [e_i]; rw [if_pos ⟨hxu, hw⟩]
          have hsub : ((Finset.univ : Finset (Fin a[i])).filter (fun l => H_R.Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩))).image
              (fun l => cA ⟨i, l.succ⟩) ⊆ H_R.neighborFinset (cA ⟨i, 0⟩) := fun z hz => by
            rcases Finset.mem_image.mp hz with ⟨l, hl, rfl⟩
            exact (mem_neighborFinset ..).mpr (Finset.mem_filter.mp hl).2
          have hinj : Function.Injective (fun l : Fin a[i] => cA ⟨i, l.succ⟩) := fun l₁ l₂ h =>
            Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cA.injective h)).2)
          have hc := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ hinj, H_R.card_neighborFinset_eq_degree] at hc
          exact le_trans hc (hHR_deg1 _)
        have hleaf_cov : ∀ l : Fin a[i], (cA ⟨i, 0⟩ ∈ K_star ∧ cA ⟨i, l.succ⟩ ∈ K_star) ∨
            H_R.Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩) := fun l => by
          by_cases hK2 : cA ⟨i, 0⟩ ∈ K_star ∧ cA ⟨i, l.succ⟩ ∈ K_star
          · exact Or.inl hK2
          · right
            have hadj := cA.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
            have h0 := hnotXU 0; have hl := hnotXU l.succ
            simp only [XU, Finset.mem_union, not_or] at h0 hl
            exact ⟨⟨⟨⟨(delIntEdges_adj ..).mpr ⟨hadj.1, hK2⟩, h0.1, hl.1⟩, h0.2, hl.2⟩, hadj.2⟩,
              hnotW 0, hnotW l.succ⟩
        by_cases h3 : 3 ≤ a[i]
        · rw [if_pos h3]
          have he_cnt : ((Finset.univ : Finset (Fin a[i])).filter
              (fun l => H_R.Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩))).card = e_i i := by
            dsimp only [e_i]; rw [if_pos ⟨hxu, hw⟩]
          have hex_K : ∃ l : Fin a[i], ¬ H_R.Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩) := by
            by_contra hall; push Not at hall
            have heq : (Finset.univ : Finset (Fin a[i])).filter (fun l => H_R.Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩)) = Finset.univ := by
              ext l; simp [hall l]
            rw [heq, Finset.card_univ, Fintype.card_fin] at he_cnt; omega
          obtain ⟨l_in, hl_in⟩ := hex_K
          have hc0K : cA ⟨i, 0⟩ ∈ K_star := ((hleaf_cov l_in).elim id (fun h => absurd h hl_in)).1
          let L_in := (Finset.univ : Finset (Fin a[i])).filter (fun l => ¬ H_R.Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩))
          have hsubK : insert (cA ⟨i, 0⟩) (L_in.image (fun l => cA ⟨i, l.succ⟩)) ⊆ starV i ∩ K_star := fun z hz => by
            rcases Finset.mem_insert.mp hz with rfl | h2
            · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hc0K⟩
            · rcases Finset.mem_image.mp h2 with ⟨l, hl, rfl⟩
              have hlK := ((hleaf_cov l).elim id (fun h => absurd h (Finset.mem_filter.mp hl).2)).2
              exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩, hlK⟩
          have hnot0 : cA ⟨i, 0⟩ ∉ L_in.image (fun l => cA ⟨i, l.succ⟩) := fun hm => by
            rcases Finset.mem_image.mp hm with ⟨l, _, hEq⟩
            exact Fin.succ_ne_zero l (eq_of_heq (Sigma.ext_iff.mp (cA.injective hEq)).2)
          have hinj : Function.Injective (fun l : Fin a[i] => cA ⟨i, l.succ⟩) := fun l₁ l₂ h =>
            Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cA.injective h)).2)
          have hc := Finset.card_le_card hsubK
          rw [Finset.card_insert_of_notMem hnot0, Finset.card_image_of_injective _ hinj] at hc
          have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin a[i])))
            (p := fun l => H_R.Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩))
          rw [Finset.card_univ, Fintype.card_fin, he_cnt] at hpart
          change e_i i + L_in.card = a[i] at hpart
          change L_in.card + 1 ≤ k_i i at hc; omega
        · rw [if_neg h3, add_zero]
          by_cases he0 : e_i i = 0
          · let l0 : Fin a[i] := ⟨0, isValidSeq_pos ha i⟩
            have hnotHR : ¬ H_R.Adj (cA ⟨i, 0⟩) (cA ⟨i, l0.succ⟩) := fun h => by
              have hpos : 1 ≤ e_i i := by
                dsimp only [e_i]; rw [if_pos ⟨hxu, hw⟩]
                exact Finset.card_pos.mpr ⟨l0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
              omega
            have hK2 := (hleaf_cov l0).elim id (fun h => absurd h hnotHR)
            have hne : cA ⟨i, 0⟩ ≠ cA ⟨i, l0.succ⟩ := fun h =>
              Fin.succ_ne_zero l0 (eq_of_heq (Sigma.ext_iff.mp (cA.injective h.symm)).2)
            have hsub : ({cA ⟨i, 0⟩, cA ⟨i, l0.succ⟩} : Finset (Fin N)) ⊆ starV i ∩ K_star := fun z hz => by
              rcases Finset.mem_insert.mp hz with rfl | h2
              · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hK2.1⟩
              · rw [Finset.mem_singleton.mp h2]
                exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l0.succ, Finset.mem_univ _, rfl⟩, hK2.2⟩
            have hc := Finset.card_le_card hsub; rw [Finset.card_pair hne] at hc; change _ ≤ k_i i at hc; omega
          · omega
      ·
        by_cases h3 : 3 ≤ a[i]
        · rw [if_pos h3]
          have hc0K : cA ⟨i, 0⟩ ∈ K_star := by
            by_contra hnotK
            have hsub : (Finset.univ : Finset (Fin a[i])).image (fun l => cA ⟨i, l.succ⟩) ⊆
                H_2.neighborFinset (cA ⟨i, 0⟩) := fun z hz => by
              rcases Finset.mem_image.mp hz with ⟨l, _, rfl⟩
              have hadj := (cA.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)).1
              have h0 := hnotXU 0; have hl := hnotXU l.succ
              simp only [XU, Finset.mem_union, not_or] at h0 hl
              exact (mem_neighborFinset ..).mpr ⟨⟨(delIntEdges_adj ..).mpr ⟨hadj, fun h => hnotK h.1⟩, h0.1, hl.1⟩, h0.2, hl.2⟩
            have hinj : Function.Injective (fun l : Fin a[i] => cA ⟨i, l.succ⟩) := fun l₁ l₂ h =>
              Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cA.injective h)).2)
            have hc := Finset.card_le_card hsub
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
                H_2.card_neighborFinset_eq_degree] at hc
            have h2 := hH2_deg2 (cA ⟨i, 0⟩); omega
          have hki1 : 1 ≤ k_i i := Finset.card_pos.mpr ⟨cA ⟨i, 0⟩,
            Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hc0K⟩⟩
          omega
        · rw [if_neg h3]; omega
    · split_ifs <;> omega
  have hsum_pt := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin a.length))) (fun i _ => hpt i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_pt
  have h2s : ∑ _i : Fin a.length, (2 : ℕ) = 2 * a.length := by simp [mul_comm]
  have h2c3 : ∑ i : Fin a.length, (if 3 ≤ a[i] then (2 : ℕ) else 0) = 2 * countGe a 3 := by
    rw [countGe_eq_card_fin, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [h2s, h2c3] at hsum_pt
  have hXU_le : XU.card ≤ X.card + U.card := Finset.card_union_le X U
  linarith only [hsum_pt, hsum_K, hsum_XU, hsum_W, hsum_e, hXU_le, hsplit_e]
theorem deg_le_two_tauK1_le_matchingNum {N : ℕ} {H : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, H.degree v ≤ 2) :
    tauK H 1 ≤ matchingNum H := by
  obtain ⟨M, sub, matching, W, _, paid⟩ := deg_le_two_matching_split_3W1_2eHR H hdeg
  let H' := deleteVertsEdges H W
  let M' := deleteVertsEdges M W
  have sub' : M' ≤ H' := fun _ _ h => ⟨sub h.1, h.2⟩
  have rem : H' \ M' = deleteVertsEdges (H \ M) W := by
    ext x y
    simp only [H', M', deleteVertsEdges, SimpleGraph.sdiff_adj]
    tauto
  have eM' : M'.edgeSet.ncard ≤ matchingNum H' :=
    le_matchingNum_of_hasMatchingOfSize ⟨M', sub', fun v =>
      (degree_le_of_le (deleteVertsEdges_le M W)).trans (matching v), rfl⟩
  have eM : M.edgeSet.ncard ≤ matchingNum H :=
    le_matchingNum_of_hasMatchingOfSize ⟨M, sub, fun v => by convert matching v, rfl⟩
  have split := edge_count_sdiff_add sub'
  rw [rem] at split
  have after := matchingNum_add_tauK_one_le_edges H'
  have before := tauK_le_card_add_deleteVertsEdges H W 1
  have losses := edge_count_le_deg_mul_card_add_delete (H \ M)
    (fun v => by convert (degree_le_of_le (G := H \ M) (H := H) sdiff_le).trans (hdeg v)) W
  have all := edge_count_sdiff_add sub
  change tauK H 1 ≤ W.card + tauK H' 1 at before
  omega
theorem u1_caseB_bx_star_and_he_ub {N D : ℕ} (hD : 4 ≤ D)
    {G : SimpleGraph (Fin N)} {K_star X : Finset (Fin N)} (hK : OddDegDComp G D K_star)
    {Us : ℕ → Finset (Fin N)}
    (hUs_deg : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1)
    {a_x b_x : List ℕ} (ha_x : IsValidSeq a_x) (hb_x : IsValidSeq b_x)
    (hb_x_leD : ∀ i : Fin b_x.length, b_x[i] ≤ D)
    (hArr_x : Arrows G (starForestL a_x) (starForestL b_x))
    (hax_le : a_x.length ≤ K_star.card / 2)
    (hcaseB : X.card + (Us 3).card +
      matchingNum (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)) <
      a_x.length - 1) :
    (2 * b_x.length + countGe b_x 2 + (∑ h ∈ Finset.Icc 3 D, countGe b_x h) +
      (a_x.length - 1 - (X.card + (Us 3).card +
        matchingNum (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)))) ≤
      2 * (K_star.card / 2) + 1) ∧
    (∀ h ∈ Finset.Icc 3 D,
      countGe b_x h ≤ X.card + (if h ≤ D - 1 then (Us h).card else 0) + 2 * (K_star.card / 2 - a_x.length + 1)) := by
  set w_star := K_star.card / 2
  set r := X.card
  set H := deleteVertsEdges (delIntEdges G K_star) X
  set U := Us 3
  set H_2 := deleteVertsEdges H U
  set ax := a_x.length
  set delta := ax - 1 - (r + U.card + matchingNum H_2)
  have hK_card : K_star.card = 2 * w_star + 1 := by have := oddDegDComp_card_eq hK; omega
  constructor
  · have hSK_le : delta ≤ K_star.card := by omega
    obtain ⟨S_K, hSK_sub, hSK_card⟩ := Finset.exists_subset_card_eq hSK_le
    set V_cov := X ∪ U ∪ S_K
    let R_all : SimpleGraph (Fin N) :=
      { Adj := fun x y => G.Adj x y ∧ (x ∈ V_cov ∨ y ∈ V_cov ∨ H_2.Adj x y)
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by rcases h2 with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h.symm)⟩⟩
        loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
    have hRall_le : R_all ≤ G := fun _ _ h => h.1
    have hRall_nu : matchingNum R_all < ax := by
      obtain ⟨M, hMle, hMdeg, hMc⟩ := hasMatchingOfSize_matchingNum R_all
      let M_H2 : SimpleGraph (Fin N) :=
        { Adj := fun x y => M.Adj x y ∧ x ∉ V_cov ∧ y ∉ V_cov
          symm := ⟨fun _ _ ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
          loopless := ⟨fun x h => M.loopless.irrefl x h.1⟩ }
      have hMH2_le : M_H2 ≤ H_2 := fun x y ⟨hMxy, hx, hy⟩ =>
        (hMle hMxy).2.elim (fun h => absurd h hx) (fun h => h.elim (fun h' => absurd h' hy) id)
      have hMH2_deg : ∀ v : Fin N, M_H2.degree v ≤ 1 := fun v =>
        le_trans (degree_le_of_le (fun _ _ h => h.1)) (hMdeg v)
      have hMH2_nu := le_matchingNum_of_hasMatchingOfSize ⟨M_H2, hMH2_le, fun v => by convert hMH2_deg v, rfl⟩
      have hsub : M.edgeFinset ⊆ M_H2.edgeFinset ∪ V_cov.biUnion (fun v => (M.neighborFinset v).image (fun w => s(v, w))) := by
        intro e he; induction e using Sym2.ind with | _ x y =>
        have hMxy := mem_edgeFinset.mp he
        by_cases hx : x ∈ V_cov
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨y, (mem_neighborFinset ..).mpr hMxy, rfl⟩⟩)
        · by_cases hy : y ∈ V_cov
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_image.mpr ⟨x, (mem_neighborFinset ..).mpr hMxy.symm, Sym2.eq_swap⟩⟩)
          · exact Finset.mem_union_left _ (mem_edgeFinset.mpr ⟨hMxy, hx, hy⟩)
      have hcov_card : (V_cov.biUnion (fun v => (M.neighborFinset v).image (fun w => s(v, w)))).card ≤ V_cov.card :=
        Finset.card_biUnion_le.trans (by
          calc ∑ v ∈ V_cov, ((M.neighborFinset v).image (fun w => s(v, w))).card
              ≤ ∑ v ∈ V_cov, (M.neighborFinset v).card := Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
            _ ≤ ∑ _v ∈ V_cov, 1 := Finset.sum_le_sum (fun v _ => by rw [M.card_neighborFinset_eq_degree]; exact hMdeg v)
            _ = V_cov.card := by simp)
      have hc := le_trans (Finset.card_le_card hsub) (Finset.card_union_le ..)
      have hMe : M.edgeFinset.card = M.edgeSet.ncard := by rw [← M.coe_edgeFinset, Set.ncard_coe_finset]
      have hM2e : M_H2.edgeFinset.card = M_H2.edgeSet.ncard := by rw [← M_H2.coe_edgeFinset, Set.ncard_coe_finset]
      have hV_le : V_cov.card ≤ r + U.card + delta :=
        le_trans (Finset.card_union_le ..) (Nat.add_le_add (Finset.card_union_le ..) (le_of_eq hSK_card))
      omega
    have hcB_ex : starForestL b_x ⊑ G \ R_all := by
      rcases hArr_x R_all hRall_le with hred | hblue
      · exact absurd hred (not_copy_starForest_of_matchingNum_lt ha_x hRall_nu)
      · exact hblue
    obtain ⟨cB⟩ := hcB_ex
    have hsub_K : G \ R_all ≤ inducedOn G (K_star \ S_K) := fun x y ⟨hGxy, hnotR⟩ => by
      have hx_notV : x ∉ V_cov := fun hx => hnotR ⟨hGxy, Or.inl hx⟩
      have hy_notV : y ∉ V_cov := fun hy => hnotR ⟨hGxy, Or.inr (Or.inl hy)⟩
      have hnotH2 : ¬ H_2.Adj x y := fun h => hnotR ⟨hGxy, Or.inr (Or.inr h)⟩
      simp only [V_cov, Finset.mem_union, not_or] at hx_notV hy_notV
      have hK2 : x ∈ K_star ∧ y ∈ K_star := by
        by_contra hnotK
        exact hnotH2 ⟨⟨(delIntEdges_adj ..).mpr ⟨hGxy, hnotK⟩, hx_notV.1.1, hy_notV.1.1⟩, hx_notV.1.2, hy_notV.1.2⟩
      exact ⟨Finset.mem_sdiff.mpr ⟨hK2.1, hx_notV.2⟩, Finset.mem_sdiff.mpr ⟨hK2.2, hy_notV.2⟩, hGxy⟩
    let cBK : (starForestL b_x).Copy (inducedOn G (K_star \ S_K)) :=
      { toHom := { toFun := cB.toHom.toFun, map_rel' := fun h => hsub_K (cB.toHom.map_rel h) }, injective' := cB.injective }
    have hlb := starForest_copy_inducedOn_card_lb hb_x cBK
    have htot := sum_countGe_eq_excessSum_add_len hb_x hb_x_leD
    have hc1 := ns_countGe_one_eq_length hb_x
    have hsplit : ∑ h ∈ Finset.Icc 1 D, countGe b_x h = countGe b_x 1 + countGe b_x 2 + ∑ h ∈ Finset.Icc 3 D, countGe b_x h := by
      rw [show Finset.Icc 1 D = insert 1 (insert 2 (Finset.Icc 3 D)) by ext x; simp; omega,
          Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; omega
    have hsdiff_K : (K_star \ S_K).card + delta = 2 * w_star + 1 := by
      have h1 := Finset.card_sdiff_add_card_eq_card hSK_sub; omega
    omega
  · intro h hh
    have hq_le : 2 * ax - 1 ≤ K_star.card := by omega
    obtain ⟨Q, hQsub, hQcard⟩ := Finset.exists_subset_card_eq hq_le
    have hnuQ : matchingNum (inducedOn G Q) < ax := by
      obtain ⟨M, hMle, hMdeg, hMc⟩ := hasMatchingOfSize_matchingNum (inducedOn G Q)
      have hsum_deg : ∑ v : Fin N, M.degree v ≤ Q.card := by
        have hout : ∀ v ∉ Q, M.degree v = 0 := fun v hv => by
          rw [← M.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw; exact hv (hMle ((mem_neighborFinset ..).mp hw)).1
        rw [← Finset.sum_subset (Finset.subset_univ Q) (fun v _ hv => hout v hv)]
        calc ∑ v ∈ Q, M.degree v ≤ ∑ _v ∈ Q, 1 := Finset.sum_le_sum (fun v _ => hMdeg v)
          _ = Q.card := by simp
      have hhs := M.sum_degrees_eq_twice_card_edges
      have hMe : M.edgeFinset.card = M.edgeSet.ncard := by rw [← M.coe_edgeFinset, Set.ncard_coe_finset]
      omega
    have hcB_ex : starForestL b_x ⊑ G \ inducedOn G Q := by
      rcases hArr_x (inducedOn G Q) (fun _ _ h => h.2.2) with hred | hblue
      · exact absurd hred (not_copy_starForest_of_matchingNum_lt ha_x hnuQ)
      · exact hblue
    obtain ⟨cBQ⟩ := hcB_ex
    have hcb := clique_red_blue_vstar_bound_exact hQsub le_rfl (by have := (Finset.mem_Icc.mp hh).1; omega)
      (hUs_deg h hh) cBQ
    by_cases hD1 : h ≤ D - 1
    · rw [if_pos hD1] at hcb ⊢; omega
    · rw [if_neg hD1] at hcb ⊢; simp only [Finset.card_empty] at hcb; omega
end Erdos561
end Mod279
