import Mathlib.Order.Lattice.Nat
import Conjectures.Erdos.P561.M10
import Conjectures.Erdos.P561.M15
/- Adapted from github.com/rleshner/erdos-561 (1abd4cd12c3782d22916dbf41f4dfaf26c8f4cbc), MIT License, Copyright (c) 2026 Robert Leshner. -/
section Mod86
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
def exactRemQCount (b : List ℕ) (w bstar v : ℕ) : ℕ :=
  (Finset.Icc v (b.headD 0)).sup (fun j => countGe b j - min w (gap2Q w bstar j))
def exactRemQ (b : List ℕ) (w bstar : ℕ) : List ℕ :=
  seqOfCounts (b.headD 0) (exactRemQCount b w bstar)
lemma exactRemQCount_antitone (b : List ℕ) (w bstar : ℕ) {x y : ℕ} (hxy : x ≤ y) :
    exactRemQCount b w bstar y ≤ exactRemQCount b w bstar x :=
  Finset.sup_mono (Finset.Icc_subset_Icc hxy le_rfl)
lemma exactRemQCount_gt_head (b : List ℕ) (w bstar : ℕ) {x : ℕ} (hx : b.headD 0 < x) :
    exactRemQCount b w bstar x = 0 := by
  unfold exactRemQCount
  rw [Finset.Icc_eq_empty (by omega), Finset.sup_empty]; rfl
lemma countGe_exactRemQ (b : List ℕ) (w bstar : ℕ) {v : ℕ} (hv : 1 ≤ v) :
    countGe (exactRemQ b w bstar) v = exactRemQCount b w bstar v :=
  countGe_seqOfCounts (fun _ _ _ hxy => exactRemQCount_antitone b w bstar hxy)
    (fun _ hx => exactRemQCount_gt_head b w bstar hx) v hv
lemma isValidSeq_exactRemQ (b : List ℕ) (w bstar : ℕ)
    (hpos : 1 ≤ exactRemQCount b w bstar 1) :
    IsValidSeq (exactRemQ b w bstar) :=
  isValidSeq_seqOfCounts (fun _ _ _ hxy => exactRemQCount_antitone b w bstar hxy)
    (fun _ hx => exactRemQCount_gt_head b w bstar hx) hpos
lemma exactRemQCount_ge_sub (b : List ℕ) (w bstar : ℕ) {v j : ℕ}
    (hvj : v ≤ j) (hj : j ≤ b.headD 0) :
    countGe b j - min w (gap2Q w bstar j) ≤ exactRemQCount b w bstar v :=
  Finset.le_sup (f := fun j => countGe b j - min w (gap2Q w bstar j))
    (Finset.mem_Icc.mpr ⟨hvj, hj⟩)
lemma exactRemQCount_ge_drop (b : List ℕ) (hb : IsValidSeq b) (w bstar : ℕ) {v : ℕ} (_hv : 1 ≤ v) :
    countGe (b.drop w) v ≤ exactRemQCount b w bstar v := by
  rw [ns_countGe_drop_antitone hb.2.2 w v]
  by_cases hvhead : v ≤ b.headD 0
  · have h1 := exactRemQCount_ge_sub b w bstar le_rfl hvhead
    have h2 : min w (gap2Q w bstar v) ≤ w := Nat.min_le_left ..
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
set_option maxHeartbeats 400000 in
lemma stars_bad_le_exactRemQ {N : ℕ} {G B : SimpleGraph (Fin N)}
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)}
    {Ks₂ : Finset (Finset (Fin N))} {X : Finset (Fin N)} {bstar : ℕ}
    (hodd : K_star.card = 2 * (K_star.card / 2) + 1)
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bstar)
    (_hB_le : B ≤ G)
    (hB_cov : ∀ x y, B.Adj x y →
      (∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K) ∨ (x ∈ X ∨ y ∈ X) ∨
      (x ∈ K_star ∧ y ∈ K_star) ∨ (deleteVertsEdges (delIntEdgesList G Ks) X).Adj x y)
    {b : List ℕ} (_hb : IsValidSeq b) (c : (starForestL b).Copy B)
    {j : ℕ} (_hj1 : 1 ≤ j) :
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    let W₂ := ∑ K ∈ Ks₂, K.card / 2
    let J_good := Finset.univ.filter (fun i : Fin b.length =>
      j ≤ b[i] ∧ ∀ l : Fin b[i], H.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    countGe b j ≤ W₂ + X.card + min (K_star.card / 2) (gap2Q (K_star.card / 2) bstar j) + J_good.card := by
  intro H W₂ J_good
  set J_j := Finset.univ.filter (fun i : Fin b.length => j ≤ b[i])
  set J_bad := J_j \ J_good
  have hsub : J_good ⊆ J_j := fun i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩
  have hsplit : countGe b j = J_bad.card + J_good.card := by
    rw [countGe_eq_card_fin]
    change J_j.card = J_bad.card + J_good.card
    have hs := Finset.card_sdiff_of_subset hsub
    have hle := Finset.card_le_card hsub
    dsimp only [J_bad]; omega
  rw [hsplit]; gcongr
  set J_Ks₂ := J_bad.filter (fun i => ∃ K ∈ Ks₂, ∃ l : Fin b[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K)
  set J_X := (J_bad \ J_Ks₂).filter (fun i => ∃ l : Fin b[i], c ⟨i, 0⟩ ∈ X ∨ c ⟨i, l.succ⟩ ∈ X)
  set J_K := (J_bad \ J_Ks₂) \ J_X
  have hbad_card : J_bad.card = J_Ks₂.card + J_X.card + J_K.card := by
    have h1 : J_Ks₂ ⊆ J_bad := Finset.filter_subset ..
    have h2 : J_X ⊆ J_bad \ J_Ks₂ := Finset.filter_subset ..
    have hc1 : (J_bad \ J_Ks₂).card = J_bad.card - J_Ks₂.card := Finset.card_sdiff_of_subset h1
    have hc2 : J_K.card = (J_bad \ J_Ks₂).card - J_X.card := Finset.card_sdiff_of_subset h2
    have hle1 := Finset.card_le_card h1
    have hle2 := Finset.card_le_card h2
    omega
  have hKs₂_le : J_Ks₂.card ≤ W₂ := by
    have hsum_le : J_Ks₂.card ≤ ∑ K ∈ Ks₂, (J_Ks₂.filter (fun i =>
        ∃ l : Fin b[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K)).card := by
      have hbi : J_Ks₂ ⊆ Ks₂.biUnion (fun K => J_Ks₂.filter (fun i =>
          ∃ l : Fin b[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K)) := fun i hi => by
        rcases (Finset.mem_filter.mp hi).2 with ⟨K, hK, l, h0, hl⟩
        exact Finset.mem_biUnion.mpr ⟨K, hK, Finset.mem_filter.mpr ⟨hi, l, h0, hl⟩⟩
      exact le_trans (Finset.card_le_card hbi) Finset.card_biUnion_le
    refine le_trans hsum_le (Finset.sum_le_sum (fun K _ => ?_))
    set JK' := J_Ks₂.filter (fun i => ∃ l : Fin b[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K)
    have h2 : 2 * JK'.card ≤ K.card := by
      let f0 : JK' → Fin N := fun i => c ⟨i.1, 0⟩
      let f1 : JK' → Fin N := fun i => c ⟨i.1, (Classical.choose (Finset.mem_filter.mp i.2).2).succ⟩
      have h0_inj : Function.Injective f0 := fun a b hab =>
        Subtype.ext (Sigma.mk.inj (c.injective hab)).1
      have h1_inj : Function.Injective f1 := fun a b hab =>
        Subtype.ext (Sigma.mk.inj (c.injective hab)).1
      have hdisj_img : Disjoint (Finset.univ.image f0) (Finset.univ.image f1) := by
        rw [Finset.disjoint_left]
        intro x hx0 hx1
        rcases Finset.mem_image.mp hx0 with ⟨a, _, rfl⟩
        rcases Finset.mem_image.mp hx1 with ⟨b, _, hEq⟩
        have hsig := c.injective hEq
        have hab : b = a := Subtype.ext (Sigma.mk.inj hsig).1
        subst hab
        have h2' := eq_of_heq (Sigma.mk.inj hsig).2
        have hval := congrArg Fin.val h2'
        simp [Fin.succ] at hval
      have hsubK : Finset.univ.image f0 ∪ Finset.univ.image f1 ⊆ K := by
        intro x hx
        rcases Finset.mem_union.mp hx with h0 | h1
        · rcases Finset.mem_image.mp h0 with ⟨a, _, rfl⟩
          exact (Classical.choose_spec (Finset.mem_filter.mp a.2).2).1
        · rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩
          exact (Classical.choose_spec (Finset.mem_filter.mp a.2).2).2
      have hc := Finset.card_le_card hsubK
      rw [Finset.card_union_of_disjoint hdisj_img, Finset.card_image_of_injective _ h0_inj,
          Finset.card_image_of_injective _ h1_inj, Finset.card_univ, Fintype.card_coe] at hc
      omega
    omega
  have hX_le : J_X.card ≤ X.card := by
    refine le_trans (Finset.card_le_card (fun i hi => ?_)) (stars_touching_le_card c X)
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases (Finset.mem_filter.mp hi).2 with ⟨l, h0 | hl⟩
    · exact ⟨0, h0⟩
    · exact ⟨l.succ, hl⟩
  have hJK_inK : ∀ i ∈ J_K, ∃ l : Fin b[i], c ⟨i, 0⟩ ∈ K_star ∧ c ⟨i, l.succ⟩ ∈ K_star := by
    intro i hi
    have hbad : i ∈ J_bad := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).1
    have hnotKs₂ : i ∉ J_Ks₂ := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).2
    have hnotX : i ∉ J_X := (Finset.mem_sdiff.mp hi).2
    have hnotgood : i ∉ J_good := (Finset.mem_sdiff.mp hbad).2
    have hji : j ≤ b[i] := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hbad).1).2
    have hex : ∃ l : Fin b[i], ¬ H.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := by
      by_contra hall; push Not at hall
      exact hnotgood (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji, hall⟩)
    obtain ⟨l, hnotH⟩ := hex
    have hBadj : B.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := c.toHom.map_rel (by
      unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
    rcases hB_cov _ _ hBadj with ⟨K, hK, h0, hl⟩ | hX | hKstar | hH
    · exact absurd (Finset.mem_filter.mpr ⟨hbad, K, hK, l, h0, hl⟩) hnotKs₂
    · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hbad, hnotKs₂⟩, l, hX⟩) hnotX
    · exact ⟨l, hKstar⟩
    · exact absurd hH hnotH
  have hJK_le_w : J_K.card ≤ K_star.card / 2 := by
    have h2 : 2 * J_K.card ≤ K_star.card := by
      let f0 : J_K → Fin N := fun i => c ⟨i.1, 0⟩
      let f1 : J_K → Fin N := fun i => c ⟨i.1, (Classical.choose (hJK_inK i.1 i.2)).succ⟩
      have h0_inj : Function.Injective f0 := fun a b hab =>
        Subtype.ext (Sigma.mk.inj (c.injective hab)).1
      have h1_inj : Function.Injective f1 := fun a b hab =>
        Subtype.ext (Sigma.mk.inj (c.injective hab)).1
      have hdisj_img : Disjoint (Finset.univ.image f0) (Finset.univ.image f1) := by
        rw [Finset.disjoint_left]
        intro x hx0 hx1
        rcases Finset.mem_image.mp hx0 with ⟨a, _, rfl⟩
        rcases Finset.mem_image.mp hx1 with ⟨b, _, hEq⟩
        have hsig := c.injective hEq
        have hab : b = a := Subtype.ext (Sigma.mk.inj hsig).1
        subst hab
        have h2' := eq_of_heq (Sigma.mk.inj hsig).2
        have hval := congrArg Fin.val h2'
        simp [Fin.succ] at hval
      have hsubK : Finset.univ.image f0 ∪ Finset.univ.image f1 ⊆ K_star := by
        intro x hx
        rcases Finset.mem_union.mp hx with h0 | h1
        · rcases Finset.mem_image.mp h0 with ⟨a, _, rfl⟩
          exact (Classical.choose_spec (hJK_inK a.1 a.2)).1
        · rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩
          exact (Classical.choose_spec (hJK_inK a.1 a.2)).2
      have hc := Finset.card_le_card hsubK
      rw [Finset.card_union_of_disjoint hdisj_img, Finset.card_image_of_injective _ h0_inj,
          Finset.card_image_of_injective _ h1_inj, Finset.card_univ, Fintype.card_coe] at hc
      omega
    omega
  have hJK_le_q : J_K.card ≤ gap2Q (K_star.card / 2) bstar j := by
    unfold gap2Q
    rw [Nat.le_div_iff_mul_le (by omega : 0 < j + 1), ← hodd]
    have hper : ∀ i ∈ J_K, j + 1 ≤
        1 + (Finset.univ.filter (fun l : Fin b[i] => c ⟨i, l.succ⟩ ∈ K_star)).card +
            (delIntEdgesList G Ks).degree (c ⟨i, 0⟩) := by
      intro i hi
      have hji : j ≤ b[i] := (Finset.mem_filter.mp (Finset.mem_sdiff.mp
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).1).1).2
      have hcenter : c ⟨i, 0⟩ ∈ K_star := (Classical.choose_spec (hJK_inK i hi)).1
      set Lin := Finset.univ.filter (fun l : Fin b[i] => c ⟨i, l.succ⟩ ∈ K_star)
      set Lout := Finset.univ.filter (fun l : Fin b[i] => c ⟨i, l.succ⟩ ∉ K_star)
      have hpart : b[i] = Lin.card + Lout.card := by
        have hdisj : Disjoint Lin Lout := by
          rw [Finset.disjoint_left]; intro l h1 h2
          exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        have hunion : Lin ∪ Lout = Finset.univ := by
          ext l; simp only [Lin, Lout, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact Classical.em _
        have hc := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_univ, Fintype.card_fin] at hc
        exact hc
      have hout_le : Lout.card ≤ (delIntEdgesList G Ks).degree (c ⟨i, 0⟩) := by
        rw [← (delIntEdgesList G Ks).card_neighborFinset_eq_degree]
        let g : Fin b[i] → Fin N := fun l => c ⟨i, l.succ⟩
        have hginj : Function.Injective g := fun l₁ l₂ heq => by
          have h2' := eq_of_heq (Sigma.mk.inj (c.injective heq)).2
          exact Fin.ext (by have := congrArg Fin.val h2'; simp [Fin.succ] at this; omega)
        have hgsub : Lout.image g ⊆ (delIntEdgesList G Ks).neighborFinset (c ⟨i, 0⟩) := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨l, hl, rfl⟩
          have hnotK : c ⟨i, l.succ⟩ ∉ K_star := (Finset.mem_filter.mp hl).2
          have hBadj : B.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := c.toHom.map_rel (by
            unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
          rw [mem_neighborFinset]
          have hnotKs₂ : i ∉ J_Ks₂ := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).2
          have hnotX : i ∉ J_X := (Finset.mem_sdiff.mp hi).2
          have hbad : i ∈ J_bad := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).1
          rcases hB_cov _ _ hBadj with ⟨K, hK, h0, hll⟩ | hX | ⟨_, hll⟩ | hH
          · exact absurd (Finset.mem_filter.mpr ⟨hbad, K, hK, l, h0, hll⟩) hnotKs₂
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hbad, hnotKs₂⟩, l, hX⟩) hnotX
          · exact absurd hll hnotK
          · exact hH.1
        have hc := Finset.card_le_card hgsub
        rwa [Finset.card_image_of_injective _ hginj] at hc
      omega
    have hsum1 : J_K.card * (j + 1) ≤
        ∑ i ∈ J_K, (1 + (Finset.univ.filter (fun l : Fin b[i] => c ⟨i, l.succ⟩ ∈ K_star)).card +
          (delIntEdgesList G Ks).degree (c ⟨i, 0⟩)) := by
      calc J_K.card * (j + 1) = ∑ _i ∈ J_K, (j + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum hper
    rw [Finset.sum_add_distrib] at hsum1
    have hverts_le : ∑ i ∈ J_K, (1 + (Finset.univ.filter (fun l : Fin b[i] => c ⟨i, l.succ⟩ ∈ K_star)).card) ≤
        K_star.card := by
      let S_i : Fin b.length → Finset (Fin N) := fun i =>
        insert (c ⟨i, 0⟩) ((Finset.univ.filter (fun l : Fin b[i] => c ⟨i, l.succ⟩ ∈ K_star)).image
          (fun l => c ⟨i, l.succ⟩))
      have hcard_Si : ∀ i ∈ J_K, (S_i i).card =
          1 + (Finset.univ.filter (fun l : Fin b[i] => c ⟨i, l.succ⟩ ∈ K_star)).card := fun i _ => by
        dsimp only [S_i]
        have hnot : c ⟨i, 0⟩ ∉ (Finset.univ.filter (fun l : Fin b[i] => c ⟨i, l.succ⟩ ∈ K_star)).image
            (fun l => c ⟨i, l.succ⟩) := by
          intro hm
          rcases Finset.mem_image.mp hm with ⟨l, _, heq⟩
          have h2' := eq_of_heq (Sigma.mk.inj (c.injective heq)).2
          have hval := congrArg Fin.val h2'; simp [Fin.succ] at hval
        rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective]
        · omega
        · intro l₁ l₂ heq
          have h2' := eq_of_heq (Sigma.mk.inj (c.injective heq)).2
          exact Fin.ext (by have := congrArg Fin.val h2'; simp [Fin.succ] at this; omega)
      have hpw : (J_K : Set (Fin b.length)).PairwiseDisjoint S_i := by
        intro i₁ _ i₂ _ hne
        change Disjoint (S_i i₁) (S_i i₂)
        rw [Finset.disjoint_left]
        intro v hv₁ hv₂
        have hmem_v : ∀ i, v ∈ S_i i → ∃ idx : Fin (b[i] + 1), c ⟨i, idx⟩ = v := fun i hv => by
          rcases Finset.mem_insert.mp hv with rfl | himg
          · exact ⟨0, rfl⟩
          · rcases Finset.mem_image.mp himg with ⟨l, _, rfl⟩; exact ⟨l.succ, rfl⟩
        obtain ⟨idx₁, h₁⟩ := hmem_v i₁ hv₁
        obtain ⟨idx₂, h₂⟩ := hmem_v i₂ hv₂
        exact hne (Sigma.mk.inj (c.injective (h₁.trans h₂.symm))).1
      have hbi_sub : J_K.biUnion S_i ⊆ K_star := by
        intro v hv
        rcases Finset.mem_biUnion.mp hv with ⟨i, hi, hvi⟩
        rcases Finset.mem_insert.mp hvi with rfl | himg
        · exact (Classical.choose_spec (hJK_inK i hi)).1
        · rcases Finset.mem_image.mp himg with ⟨l, hl, rfl⟩
          exact (Finset.mem_filter.mp hl).2
      calc ∑ i ∈ J_K, (1 + (Finset.univ.filter (fun l : Fin b[i] => c ⟨i, l.succ⟩ ∈ K_star)).card)
          = ∑ i ∈ J_K, (S_i i).card := Finset.sum_congr rfl (fun i hi => (hcard_Si i hi).symm)
        _ = (J_K.biUnion S_i).card := (Finset.card_biUnion hpw).symm
        _ ≤ K_star.card := Finset.card_le_card hbi_sub
    have hdeg_le : ∑ i ∈ J_K, (delIntEdgesList G Ks).degree (c ⟨i, 0⟩) ≤ bstar := by
      have hinj : Set.InjOn (fun i : Fin b.length => c ⟨i, 0⟩) (J_K : Set (Fin b.length)) :=
        fun i₁ _ i₂ _ h => (Sigma.mk.inj (c.injective h)).1
      have hsub : J_K.image (fun i : Fin b.length => c ⟨i, 0⟩) ⊆ K_star := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        exact (Classical.choose_spec (hJK_inK i hi)).1
      calc ∑ i ∈ J_K, (delIntEdgesList G Ks).degree (c ⟨i, 0⟩)
          = ∑ x ∈ J_K.image (fun i : Fin b.length => c ⟨i, 0⟩), (delIntEdgesList G Ks).degree x :=
            (Finset.sum_image (f := fun x => (delIntEdgesList G Ks).degree x) hinj).symm
        _ ≤ ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x := Finset.sum_le_sum_of_subset hsub
        _ ≤ bstar := hbstar
    omega
  have hJK_min : J_K.card ≤ min (K_star.card / 2) (gap2Q (K_star.card / 2) bstar j) :=
    le_min hJK_le_w hJK_le_q
  rw [hbad_card]; omega
end Erdos561
end Mod86
section Mod87
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
theorem arrows_exactRemQ_single {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)} {bstar : ℕ}
    (hodd : K_star.card = 2 * (K_star.card / 2) + 1)
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bstar)
    (_ha'_pos : 1 ≤ (a.drop (∑ K ∈ Ks₁, K.card / 2)).length) :
    (hb'_pos : 1 ≤ (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length) →
    (hrem_pos : 1 ≤ exactRemQCount
      (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card))
      (K_star.card / 2) bstar 1) →
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    Arrows H (starForestL a') (starForestL (exactRemQ b' (K_star.card / 2) bstar)) := by
  intro _ hrem_pos W₁ W₂ a' b' H R_H hRH_le
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  set w := K_star.card / 2
  set b_tilde := exactRemQ b' w bstar
  have hbt_val : IsValidSeq b_tilde := isValidSeq_exactRemQ b' w bstar hrem_pos
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => G.Adj x y ∧ ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ R_H.Adj x y)
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨K, hK', hx, hy⟩ => Or.inl ⟨K, hK', hy, hx⟩)
        (fun h => Or.inr h.symm)⟩⟩
      loopless := ⟨fun x ⟨h1, _⟩ => G.loopless.irrefl x h1⟩ }
  have hR_le : R ≤ G := fun _ _ h => h.1
  rcases hArr R hR_le with ⟨⟨cR⟩⟩ | ⟨⟨cB⟩⟩
  ·
    left
    set J_in := Finset.univ.filter (fun i : Fin a.length =>
      ∀ l : Fin a[i], R_H.Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩))
    have hbad_le : (Finset.univ \ J_in).card ≤ W₁ := by
      set J_bad := Finset.univ \ J_in
      have hbad_Ks1 : ∀ i ∈ J_bad, ∃ K ∈ Ks₁, ∃ l : Fin a[i], cR ⟨i, 0⟩ ∈ K ∧ cR ⟨i, l.succ⟩ ∈ K := by
        intro i hi
        have hnot : i ∉ J_in := (Finset.mem_sdiff.mp hi).2
        have hex : ∃ l : Fin a[i], ¬ R_H.Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) := by
          by_contra hall; push Not at hall; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
        obtain ⟨l, hnotRH⟩ := hex
        have hRadj : R.Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) := cR.toHom.map_rel (by
          unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
        rcases hRadj.2 with ⟨K, hK', h0, hl⟩ | hRH
        · exact ⟨K, hK', l, h0, hl⟩
        · exact absurd hRH hnotRH
      have hsum_le : J_bad.card ≤ ∑ K ∈ Ks₁, (J_bad.filter (fun i =>
          ∃ l : Fin a[i], cR ⟨i, 0⟩ ∈ K ∧ cR ⟨i, l.succ⟩ ∈ K)).card := by
        have hbi : J_bad ⊆ Ks₁.biUnion (fun K => J_bad.filter (fun i =>
            ∃ l : Fin a[i], cR ⟨i, 0⟩ ∈ K ∧ cR ⟨i, l.succ⟩ ∈ K)) := fun i hi => by
          rcases hbad_Ks1 i hi with ⟨K, hK', l, h0, hl⟩
          exact Finset.mem_biUnion.mpr ⟨K, hK', Finset.mem_filter.mpr ⟨hi, l, h0, hl⟩⟩
        exact le_trans (Finset.card_le_card hbi) Finset.card_biUnion_le
      refine le_trans hsum_le (Finset.sum_le_sum (fun K _ => ?_))
      set JK' := J_bad.filter (fun i => ∃ l : Fin a[i], cR ⟨i, 0⟩ ∈ K ∧ cR ⟨i, l.succ⟩ ∈ K)
      have h2 : 2 * JK'.card ≤ K.card := by
        let f0 : JK' → Fin N := fun i => cR ⟨i.1, 0⟩
        let f1 : JK' → Fin N := fun i => cR ⟨i.1, (Classical.choose (Finset.mem_filter.mp i.2).2).succ⟩
        have h0_inj : Function.Injective f0 := fun x y hxy =>
          Subtype.ext (Sigma.mk.inj (cR.injective hxy)).1
        have h1_inj : Function.Injective f1 := fun x y hxy =>
          Subtype.ext (Sigma.mk.inj (cR.injective hxy)).1
        have hdisj : Disjoint (Finset.univ.image f0) (Finset.univ.image f1) := by
          rw [Finset.disjoint_left]; intro x hx0 hx1
          rcases Finset.mem_image.mp hx0 with ⟨p, _, rfl⟩
          rcases Finset.mem_image.mp hx1 with ⟨q, _, hEq⟩
          have hsig := cR.injective hEq
          have hpq : q = p := Subtype.ext (Sigma.mk.inj hsig).1
          subst hpq
          have h2' := eq_of_heq (Sigma.mk.inj hsig).2
          have hval := congrArg Fin.val h2'; simp [Fin.succ] at hval
        have hsubK : Finset.univ.image f0 ∪ Finset.univ.image f1 ⊆ K := by
          intro x hx
          rcases Finset.mem_union.mp hx with h0 | h1
          · rcases Finset.mem_image.mp h0 with ⟨p, _, rfl⟩
            exact (Classical.choose_spec (Finset.mem_filter.mp p.2).2).1
          · rcases Finset.mem_image.mp h1 with ⟨p, _, rfl⟩
            exact (Classical.choose_spec (Finset.mem_filter.mp p.2).2).2
        have hc := Finset.card_le_card hsubK
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ h0_inj,
            Finset.card_image_of_injective _ h1_inj, Finset.card_univ, Fintype.card_coe] at hc
        omega
      omega
    have hJin_card : a'.length ≤ J_in.card := by
      have h1 := Finset.card_sdiff_of_subset (Finset.subset_univ J_in)
      rw [Finset.card_univ, Fintype.card_fin] at h1
      have hlen : a'.length = a.length - W₁ := List.length_drop ..
      omega
    exact isContained_drop_of_good_stars ha cR W₁ J_in hJin_card (fun i hi l => (Finset.mem_filter.mp hi).2 l)
  ·
    right
    set B := G \ R
    have hB_le : B ≤ G := fun _ _ h => h.1
    have hB_cov : ∀ x y, B.Adj x y →
        (∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K) ∨ (x ∈ X ∨ y ∈ X) ∨ (x ∈ K_star ∧ y ∈ K_star) ∨ H.Adj x y := by
      intro x y ⟨hGxy, hnotR⟩
      rcases gapSplit_edge_cover hK hKs₁ hGxy with ⟨K, hK1, hx, hy⟩ | hKstar | ⟨K, hK2, hx, hy⟩ | hX | hH
      · exact absurd ⟨hGxy, Or.inl ⟨K, hK1, hx, hy⟩⟩ hnotR
      · exact Or.inr (Or.inr (Or.inl hKstar))
      · exact Or.inl ⟨K, hK2, hx, hy⟩
      · exact Or.inr (Or.inl hX)
      · exact Or.inr (Or.inr (Or.inr hH))
    set J_H := Finset.univ.filter (fun i : Fin b.length =>
      ∀ l : Fin b[i], H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩))
    have hJH_in_BH : ∀ i ∈ J_H, ∀ l : Fin b[i], (H \ R_H).Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := by
      intro i hi l
      have hBadj : B.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := cB.toHom.map_rel (by
        unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
      exact ⟨(Finset.mem_filter.mp hi).2 l, fun hRH => hBadj.2 ⟨hBadj.1, Or.inr hRH⟩⟩
    set L_H := J_H.sort (· ≤ ·)
    set r_list := L_H.map (fun i : Fin b.length => b[i])
    have hL_len : L_H.length = J_H.card := J_H.length_sort (· ≤ ·)
    have hL_nd : L_H.Nodup := J_H.sort_nodup (· ≤ ·)
    have hL_mem : ∀ i, i ∈ L_H ↔ i ∈ J_H := fun i => J_H.mem_sort (· ≤ ·)
    have hcount_r : ∀ v, 1 ≤ v → countGe b_tilde v ≤ countGe r_list v := by
      intro v hv
      rw [countGe_exactRemQ b' w bstar hv]
      unfold exactRemQCount
      refine Finset.sup_le (fun j hj => ?_)
      have hvj : v ≤ j := (Finset.mem_Icc.mp hj).1
      have hj1 : 1 ≤ j := le_trans hv hvj
      have hst := stars_bad_le_exactRemQ hodd hbstar hB_le hB_cov hb cB hj1
      dsimp only at hst
      have hcb' : countGe b' j = countGe b j - (W₂ + X.card) :=
        ns_countGe_drop_antitone hb.2.2 (W₂ + X.card) j
      set J_good := Finset.univ.filter (fun i : Fin b.length =>
        j ≤ b[i] ∧ ∀ l : Fin b[i], H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩))
      have hJgood_le : J_good.card ≤ countGe r_list v := by
        unfold countGe
        rw [List.filter_map, List.length_map]
        have hsub : J_good ⊆ (L_H.filter (fun i : Fin b.length => decide (v ≤ b[i]))).toFinset := by
          intro i hi
          rcases Finset.mem_filter.mp hi with ⟨_, hji, hH⟩
          rw [List.mem_toFinset, List.mem_filter]
          exact ⟨(hL_mem i).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH⟩),
            decide_eq_true (le_trans hvj hji)⟩
        have hc := Finset.card_le_card hsub
        have hnd_flt : (L_H.filter (fun i : Fin b.length => decide (v ≤ b[i]))).Nodup := hL_nd.filter _
        rw [List.toFinset_card_of_nodup hnd_flt] at hc
        exact hc
      change countGe b j ≤ W₂ + X.card + min w (gap2Q w bstar j) + J_good.card at hst
      omega
    have hr_val : IsValidSeq r_list := by
      have hlen_pos : 1 ≤ r_list.length := by
        have h1 := hcount_r 1 le_rfl
        have hbt1 : countGe b_tilde 1 = b_tilde.length := ns_countGe_one_eq_length hbt_val
        have hbt_pos := isValidSeq_length_pos hbt_val
        have hr1 : countGe r_list 1 ≤ r_list.length := by
          unfold countGe; exact List.length_filter_le ..
        omega
      refine ⟨List.length_pos_iff.mp (by omega), fun x hx => ?_, ?_⟩
      · rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
        exact isValidSeq_pos hb i
      · rw [List.pairwise_map]
        exact (J_H.pairwise_sort (· ≤ ·)).imp (fun {i₁ i₂} hle => isValidSeq_antitone hb hle)
    have hr_cont : (starForestL r_list).IsContained (H \ R_H) := by
      have hlen_eq : r_list.length = L_H.length := List.length_map ..
      let idxOf : Fin r_list.length → Fin b.length := fun k => L_H[k.val]'(by omega)
      have hidx_mem : ∀ k, idxOf k ∈ J_H := fun k => (hL_mem _).mp (List.getElem_mem _)
      have hidx_inj : Function.Injective idxOf := fun k₁ k₂ heq =>
        Fin.ext ((List.Nodup.getElem_inj_iff hL_nd).mp heq)
      have hsz_eq : ∀ k : Fin r_list.length, b[idxOf k] = r_list[k] := fun k => by
        show b[L_H[k.val]'(by omega)] = (L_H.map (fun i : Fin b.length => b[i]))[k.val]'k.isLt
        rw [List.getElem_map]
      refine ⟨⟨⟨fun v => cB ⟨idxOf v.1, ⟨v.2.val, by rw [hsz_eq]; exact v.2.isLt⟩⟩, ?_⟩, ?_⟩⟩
      · rintro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ hadj
        unfold starForestL at hadj; rw [starForest_adj] at hadj
        rcases hadj with ⟨hne, hk, h0 | h0⟩
        · dsimp only at hk; subst hk
          have hj10 : j₁.val = 0 := h0
          have hj2 : 0 < j₂.val := by
            by_contra h; push Not at h
            exact hne (Sigma.ext rfl (heq_of_eq (Fin.ext (by omega : j₁.val = j₂.val))))
          let l : Fin b[idxOf k₁] := ⟨j₂.val - 1, by have := j₂.isLt; rw [hsz_eq]; omega⟩
          have hadjH := hJH_in_BH (idxOf k₁) (hidx_mem k₁) l
          have heq1 : (⟨j₁.val, by rw [hsz_eq]; exact j₁.isLt⟩ : Fin (b[idxOf k₁] + 1)) = 0 :=
            Fin.ext hj10
          have heq2 : (⟨j₂.val, by rw [hsz_eq]; exact j₂.isLt⟩ : Fin (b[idxOf k₁] + 1)) = l.succ :=
            Fin.ext (by simp [l, Fin.succ]; omega)
          rw [heq1, heq2]; exact hadjH
        · dsimp only at hk; subst hk
          have hj20 : j₂.val = 0 := h0
          have hj1 : 0 < j₁.val := by
            by_contra h; push Not at h
            exact hne (Sigma.ext rfl (heq_of_eq (Fin.ext (by omega : j₁.val = j₂.val))))
          let l : Fin b[idxOf k₁] := ⟨j₁.val - 1, by have := j₁.isLt; rw [hsz_eq]; omega⟩
          have hadjH := (hJH_in_BH (idxOf k₁) (hidx_mem k₁) l).symm
          have heq1 : (⟨j₁.val, by rw [hsz_eq]; exact j₁.isLt⟩ : Fin (b[idxOf k₁] + 1)) = l.succ :=
            Fin.ext (by simp [l, Fin.succ]; omega)
          have heq2 : (⟨j₂.val, by rw [hsz_eq]; exact j₂.isLt⟩ : Fin (b[idxOf k₁] + 1)) = 0 :=
            Fin.ext hj20
          rw [heq1, heq2]; exact hadjH
      · rintro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ heq
        have hsig := cB.injective heq
        have h1 : idxOf k₁ = idxOf k₂ := (Sigma.mk.inj hsig).1
        have hk : k₁ = k₂ := hidx_inj h1
        subst hk
        have h2 := eq_of_heq (Sigma.mk.inj hsig).2
        have hv : j₁.val = j₂.val := by
          have := congrArg Fin.val h2; dsimp only at this; exact this
        exact Sigma.ext rfl (heq_of_eq (Fin.ext hv))
    exact starForestL_isContained_of_countGe_le hbt_val hr_val hcount_r hr_cont
theorem arrows_exactRemQ_single_left {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)} {bstar : ℕ}
    (hodd : K_star.card = 2 * (K_star.card / 2) + 1)
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bstar)
    (ha'_pos : 1 ≤ (a.drop ((∑ K ∈ Ks₁, K.card / 2) + X.card)).length)
    (hb'_pos : 1 ≤ (b.drop (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2)).length)
    (hrem_pos : 1 ≤ exactRemQCount
      (a.drop ((∑ K ∈ Ks₁, K.card / 2) + X.card))
      (K_star.card / 2) bstar 1) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop (W₁ + X.card)
    let b' := b.drop W₂
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    Arrows H (starForestL (exactRemQ a' (K_star.card / 2) bstar)) (starForestL b') := by
  intro W₁ W₂ a' b' H
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  have hKs₂_sub : Ks₂ ⊆ Ks.toFinset.erase K_star := Finset.sdiff_subset
  have hsdiff : (Ks.toFinset.erase K_star) \ Ks₂ = Ks₁ := Finset.sdiff_sdiff_eq_self hKs₁
  have hArr_sw : Arrows G (starForestL b) (starForestL a) := arrows_symm hArr
  have hres := arrows_exactRemQ_single hb ha hArr_sw hK hKs₂_sub hodd hbstar
    hb'_pos (by rwa [hsdiff]) (by rwa [hsdiff])
  rw [hsdiff] at hres
  exact arrows_symm hres
end Erdos561
end Mod87
section Mod88
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private lemma domNumOn_linear_of_pow {N D m c_m c_all c_bdry : ℕ}
    {G : SimpleGraph (Fin N)} {K : Finset (Fin N)}
    (hK : OddDegDComp G D K) (hm : 2 ≤ m) (hb_le : bdryDef G D K ≤ D)
    (hcm : 1000 ≤ c_m * m)
    (h1 : (m - 1) ^ (D + 1) * 1000 ≤ c_all * m ^ (D + 1))
    (h2 : (m - 1) ^ (D - bdryDef G D K + 1) * 1000 ≤ c_bdry * m ^ (D - bdryDef G D K + 1)) :
    let w := K.card / 2
    let b := bdryDef G D K
    1000 * domNumOn G K ≤ (2 * w + 1) * (c_m + c_all) + c_bdry * b := by
  intro w b
  have hcard : K.card = 2 * w + 1 := by have := oddDegDComp_card_eq hK; omega
  have hdeg : ∀ v ∈ K, degIn G K v ≤ D := fun v hv => by
    have h1' : degIn G K v ≤ G.degree v := by
      rw [degIn_eq_card_nbrIn, ← G.card_neighborFinset_eq_degree]
      exact Finset.card_le_card (fun u hu => (mem_neighborFinset ..).mpr (Finset.mem_filter.mp hu).2)
    have := hK.hdeg_G v hv; omega
  have hwf := weighted_finset_domination G K hdeg (a := 1) (m := m) le_rfl (by omega)
  let K_bdry := K.filter (fun v => degIn G K v < D)
  let K_full := K.filter (fun v => ¬ degIn G K v < D)
  have hKb_card : K_bdry.card ≤ b := by
    calc K_bdry.card = ∑ _v ∈ K_bdry, 1 := by simp
      _ ≤ ∑ v ∈ K_bdry, (D - degIn G K v) := Finset.sum_le_sum (fun v hv => by
          have := (Finset.mem_filter.mp hv).2; omega)
      _ ≤ ∑ v ∈ K, (D - degIn G K v) := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = b := rfl
  have hsum_split : ∑ v ∈ K, (m - 1) ^ (degIn G K v + 1) * m ^ (D - degIn G K v) =
      (∑ v ∈ K_bdry, (m - 1) ^ (degIn G K v + 1) * m ^ (D - degIn G K v)) +
      (∑ v ∈ K_full, (m - 1) ^ (degIn G K v + 1) * m ^ (D - degIn G K v)) :=
    (Finset.sum_filter_add_sum_filter_not K (fun v => degIn G K v < D) _).symm
  have hfull_le : ∑ v ∈ K_full, (m - 1) ^ (degIn G K v + 1) * m ^ (D - degIn G K v) ≤
      K.card * (m - 1) ^ (D + 1) := by
    have heq : ∑ v ∈ K_full, (m - 1) ^ (degIn G K v + 1) * m ^ (D - degIn G K v) =
        K_full.card * (m - 1) ^ (D + 1) := by
      calc ∑ v ∈ K_full, (m - 1) ^ (degIn G K v + 1) * m ^ (D - degIn G K v)
          = ∑ _v ∈ K_full, (m - 1) ^ (D + 1) := Finset.sum_congr rfl (fun v hv => by
              have hle := hdeg v (Finset.mem_filter.mp hv).1
              have hge := (Finset.mem_filter.mp hv).2
              have hEq : degIn G K v = D := by omega
              rw [hEq, Nat.sub_self, pow_zero, mul_one])
        _ = K_full.card * (m - 1) ^ (D + 1) := by rw [Finset.sum_const, smul_eq_mul]
    rw [heq]; exact Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _))
  have hbdry_le : ∑ v ∈ K_bdry, (m - 1) ^ (degIn G K v + 1) * m ^ (D - degIn G K v) ≤
      b * ((m - 1) ^ (D - b + 1) * m ^ b) := by
    have hper : ∀ v ∈ K_bdry, (m - 1) ^ (degIn G K v + 1) * m ^ (D - degIn G K v) ≤
        (m - 1) ^ (D - b + 1) * m ^ b := fun v hv => by
      have hvK := (Finset.mem_filter.mp hv).1
      have hdv_le := hdeg v hvK
      have hdef_v : D - degIn G K v ≤ b :=
        Finset.single_le_sum (f := fun x => D - degIn G K x) (fun _ _ => Nat.zero_le _) hvK
      have hdv_ge : D - b ≤ degIn G K v := by omega
      have h1_eq : (m - 1) ^ (degIn G K v + 1) = (m - 1) ^ (D - b + 1) * (m - 1) ^ (degIn G K v - (D - b)) := by
        rw [← pow_add]; congr 1; omega
      have h2_eq : m ^ b = m ^ (degIn G K v - (D - b)) * m ^ (D - degIn G K v) := by
        rw [← pow_add]; congr 1; omega
      rw [h1_eq, h2_eq, mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
    calc ∑ v ∈ K_bdry, (m - 1) ^ (degIn G K v + 1) * m ^ (D - degIn G K v)
        ≤ ∑ _v ∈ K_bdry, ((m - 1) ^ (D - b + 1) * m ^ b) := Finset.sum_le_sum hper
      _ = K_bdry.card * ((m - 1) ^ (D - b + 1) * m ^ b) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ b * ((m - 1) ^ (D - b + 1) * m ^ b) := Nat.mul_le_mul_right _ hKb_card
  have hm_pos : 0 < m ^ (D + 1) := pow_pos (by omega) _
  have hterm1 : 1000 * (K.card * 1 * m ^ D) ≤ K.card * c_m * m ^ (D + 1) := by
    calc 1000 * (K.card * 1 * m ^ D) = K.card * (1000 * m ^ D) := by ring
      _ ≤ K.card * ((c_m * m) * m ^ D) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcm)
      _ = K.card * c_m * m ^ (D + 1) := by rw [pow_succ]; ring
  have hterm2 : 1000 * (K.card * (m - 1) ^ (D + 1)) ≤ K.card * c_all * m ^ (D + 1) := by
    calc 1000 * (K.card * (m - 1) ^ (D + 1)) = K.card * ((m - 1) ^ (D + 1) * 1000) := by ring
      _ ≤ K.card * (c_all * m ^ (D + 1)) := Nat.mul_le_mul_left _ h1
      _ = K.card * c_all * m ^ (D + 1) := by ring
  have hterm3 : 1000 * (b * ((m - 1) ^ (D - b + 1) * m ^ b)) ≤ (c_bdry * b) * m ^ (D + 1) := by
    have hexp : D - b + 1 + b = D + 1 := by omega
    calc 1000 * (b * ((m - 1) ^ (D - b + 1) * m ^ b))
        = b * (((m - 1) ^ (D - b + 1) * 1000) * m ^ b) := by ring
      _ ≤ b * ((c_bdry * m ^ (D - b + 1)) * m ^ b) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2)
      _ = (c_bdry * b) * (m ^ (D - b + 1) * m ^ b) := by ring
      _ = (c_bdry * b) * m ^ (D + 1) := by rw [← pow_add, hexp]
  have htot : (1000 * domNumOn G K) * m ^ (D + 1) ≤
      ((2 * w + 1) * (c_m + c_all) + c_bdry * b) * m ^ (D + 1) := by
    have hmul : 1000 * (domNumOn G K * m ^ (D + 1)) ≤
        1000 * (K.card * 1 * m ^ D) +
        1000 * (b * ((m - 1) ^ (D - b + 1) * m ^ b)) +
        1000 * (K.card * (m - 1) ^ (D + 1)) := by
      rw [hsum_split] at hwf; omega
    calc (1000 * domNumOn G K) * m ^ (D + 1)
        = 1000 * (domNumOn G K * m ^ (D + 1)) := by ring
      _ ≤ K.card * c_m * m ^ (D + 1) + (c_bdry * b) * m ^ (D + 1) + K.card * c_all * m ^ (D + 1) := by omega
      _ = ((2 * w + 1) * (c_m + c_all) + c_bdry * b) * m ^ (D + 1) := by rw [hcard]; ring
  exact Nat.le_of_mul_le_mul_right htot hm_pos
private lemma pow_ratio_mono {m k₁ k₂ c : ℕ} (hm : 2 ≤ m) (hle : k₁ ≤ k₂)
    (hbase : (m - 1) ^ k₁ * 1000 ≤ c * m ^ k₁) :
    (m - 1) ^ k₂ * 1000 ≤ c * m ^ k₂ := by
  have hsplit : k₂ = k₁ + (k₂ - k₁) := by omega
  rw [hsplit, pow_add, pow_add]
  calc (m - 1) ^ k₁ * (m - 1) ^ (k₂ - k₁) * 1000
      = ((m - 1) ^ k₁ * 1000) * (m - 1) ^ (k₂ - k₁) := by ring
    _ ≤ (c * m ^ k₁) * m ^ (k₂ - k₁) :=
          Nat.mul_le_mul hbase (Nat.pow_le_pow_left (by omega) _)
    _ = c * (m ^ k₁ * m ^ (k₂ - k₁)) := by ring
theorem domNumOn_oddDegDComp_bands {N D : ℕ} {G : SimpleGraph (Fin N)} {K : Finset (Fin N)}
    (hK : OddDegDComp G D K) (hb : 3 * bdryDef G D K ≤ D - 1) (hb7 : D ≤ 7 → bdryDef G D K ≤ 1) :
    let w := K.card / 2
    let b := bdryDef G D K
    (7 ≤ D → domNumOn G K + gap2Q w b D ≤ w) ∧
    (7 ≤ D → 1000 * domNumOn G K ≤ 702 * w + 351 + 134 * b) ∧
    (8 ≤ D → 1000 * domNumOn G K ≤ 652 * w + 326 + 134 * b) ∧
    (9 ≤ D → 1000 * domNumOn G K ≤ 614 * w + 307 + 140 * b) ∧
    (10 ≤ D → 1000 * domNumOn G K ≤ 572 * w + 286 + 170 * b) ∧
    (12 ≤ D → 1000 * domNumOn G K ≤ 510 * w + 255 + 140 * b) ∧
    (14 ≤ D → 1000 * domNumOn G K ≤ 464 * w + 232 + 135 * b) ∧
    (20 ≤ D → 1000 * domNumOn G K ≤ 372 * w + 186 + 136 * b) ∧
    (30 ≤ D → 1000 * domNumOn G K ≤ 278 * w + 139 + 110 * b) := by
  intro w b
  have hb_le : b ≤ D := by omega
  have h7 : 7 ≤ D → 1000 * domNumOn G K ≤ 702 * w + 351 + 134 * b := fun hD => by
    have hb_ge7 : 7 ≤ D - b + 1 := by
      by_cases hle7 : D ≤ 7
      · have := hb7 hle7; omega
      · omega
    have h := domNumOn_linear_of_pow (m := 4) (c_m := 250) (c_all := 101) (c_bdry := 134)
      hK (by omega) hb_le (by norm_num)
      (pow_ratio_mono (m := 4) (k₁ := 8) (by omega) (by omega) (by norm_num))
      (pow_ratio_mono (m := 4) (k₁ := 7) (by omega) hb_ge7 (by norm_num))
    dsimp only at h; omega
  have h8 : 8 ≤ D → 1000 * domNumOn G K ≤ 652 * w + 326 + 134 * b := fun hD => by
    have h := domNumOn_linear_of_pow (m := 4) (c_m := 250) (c_all := 76) (c_bdry := 134)
      hK (by omega) hb_le (by norm_num)
      (pow_ratio_mono (m := 4) (k₁ := 9) (by omega) (by omega) (by norm_num))
      (pow_ratio_mono (m := 4) (k₁ := 7) (by omega) (by omega) (by norm_num))
    dsimp only at h; omega
  have h9 : 9 ≤ D → 1000 * domNumOn G K ≤ 614 * w + 307 + 140 * b := fun hD => by
    have h := domNumOn_linear_of_pow (m := 4) (c_m := 250) (c_all := 57) (c_bdry := 140)
      hK (by omega) hb_le (by norm_num)
      (pow_ratio_mono (m := 4) (k₁ := 10) (by omega) (by omega) (by norm_num))
      (pow_ratio_mono (m := 4) (k₁ := 7) (by omega) (by omega) (by norm_num))
    dsimp only at h; omega
  have hsum7 : 7 ≤ D → domNumOn G K + gap2Q w b D ≤ w := fun hD => by
    have hw_ge : D ≤ 2 * w := by have := hK.hge; have := oddDegDComp_card_eq hK; omega
    by_cases hD9 : 9 ≤ D
    · have hd := h9 hD9
      have hq : 10 * gap2Q w b D ≤ 2 * w + 1 + b := by
        unfold gap2Q
        have h1 := Nat.mul_le_mul_right ((2 * w + 1 + b) / (D + 1)) (show 10 ≤ D + 1 by omega)
        have h2 := Nat.div_mul_le_self (2 * w + 1 + b) (D + 1)
        linarith
      omega
    · by_cases hD8 : D = 8
      · have hd := h8 (by omega)
        have hb2 : b ≤ 2 := by omega
        have hq : 9 * gap2Q w b D ≤ 2 * w + 1 + b := by
          unfold gap2Q
          have h1 := Nat.mul_le_mul_right ((2 * w + 1 + b) / (D + 1)) (show 9 ≤ D + 1 by omega)
          have h2 := Nat.div_mul_le_self (2 * w + 1 + b) (D + 1)
          linarith
        omega
      · have hd := h7 hD
        have hb1 : b ≤ 1 := hb7 (by omega)
        have hq : 8 * gap2Q w b D ≤ 2 * w + 1 + b := by
          unfold gap2Q
          have h1 := Nat.mul_le_mul_right ((2 * w + 1 + b) / (D + 1)) (show 8 ≤ D + 1 by omega)
          have h2 := Nat.div_mul_le_self (2 * w + 1 + b) (D + 1)
          linarith
        omega
  have h10 : 10 ≤ D → 1000 * domNumOn G K ≤ 572 * w + 286 + 170 * b := fun hD => by
    have h := domNumOn_linear_of_pow (m := 5) (c_m := 200) (c_all := 86) (c_bdry := 170)
      hK (by omega) hb_le (by norm_num)
      (pow_ratio_mono (m := 5) (k₁ := 11) (by omega) (by omega) (by norm_num))
      (pow_ratio_mono (m := 5) (k₁ := 8) (by omega) (by omega) (by norm_num))
    dsimp only at h; omega
  have h12 : 12 ≤ D → 1000 * domNumOn G K ≤ 510 * w + 255 + 140 * b := fun hD => by
    have h := domNumOn_linear_of_pow (m := 5) (c_m := 200) (c_all := 55) (c_bdry := 140)
      hK (by omega) hb_le (by norm_num)
      (pow_ratio_mono (m := 5) (k₁ := 13) (by omega) (by omega) (by norm_num))
      (pow_ratio_mono (m := 5) (k₁ := 9) (by omega) (by omega) (by norm_num))
    dsimp only at h; omega
  have h14 : 14 ≤ D → 1000 * domNumOn G K ≤ 464 * w + 232 + 135 * b := fun hD => by
    have h := domNumOn_linear_of_pow (m := 6) (c_m := 167) (c_all := 65) (c_bdry := 135)
      hK (by omega) hb_le (by norm_num)
      (pow_ratio_mono (m := 6) (k₁ := 15) (by omega) (by omega) (by norm_num))
      (pow_ratio_mono (m := 6) (k₁ := 11) (by omega) (by omega) (by norm_num))
    dsimp only at h; omega
  have h20 : 20 ≤ D → 1000 * domNumOn G K ≤ 372 * w + 186 + 136 * b := fun hD => by
    have h := domNumOn_linear_of_pow (m := 8) (c_m := 125) (c_all := 61) (c_bdry := 136)
      hK (by omega) hb_le (by norm_num)
      (pow_ratio_mono (m := 8) (k₁ := 21) (by omega) (by omega) (by norm_num))
      (pow_ratio_mono (m := 8) (k₁ := 15) (by omega) (by omega) (by norm_num))
    dsimp only at h; omega
  have h30 : 30 ≤ D → 1000 * domNumOn G K ≤ 278 * w + 139 + 110 * b := fun hD => by
    have h := domNumOn_linear_of_pow (m := 10) (c_m := 100) (c_all := 39) (c_bdry := 110)
      hK (by omega) hb_le (by norm_num)
      (pow_ratio_mono (m := 10) (k₁ := 31) (by omega) (by omega) (by norm_num))
      (pow_ratio_mono (m := 10) (k₁ := 21) (by omega) (by omega) (by norm_num))
    dsimp only at h; omega
  exact ⟨hsum7, h7, h8, h9, h10, h12, h14, h20, h30⟩
private lemma arrows_dom_D_split {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)}
    {ax bx : List ℕ} (hax : IsValidSeq ax) (_hbx : IsValidSeq bx)
    (hArr : Arrows G (starForestL ax) (starForestL bx))
    {Ks : List (Finset (Fin N))} (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hbdry_le : ∀ K ∈ Ks, 3 * bdryDef G D K ≤ D - 1)
    (hbdry_deg : ∀ K ∈ Ks, ∑ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K)
    {X X_R : Finset (Fin N)} (_hXR : X_R ⊆ X)
    (hH_deg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    {Ks_R Ks_dom : Finset (Finset (Fin N))}
    (hKsR : Ks_R ⊆ Ks.toFinset) (hKsdom : Ks_dom ⊆ Ks.toFinset \ Ks_R) :
    ax.length ≤ (∑ K ∈ Ks_R, K.card / 2) + X_R.card + ∑ K ∈ Ks_dom, domNumOn G K ∨
    countGe bx D ≤ (X \ X_R).card +
      ∑ K ∈ (Ks.toFinset \ Ks_R) \ Ks_dom, gap2Q (K.card / 2) (bdryDef G D K) D := by
  have hex_dom : ∀ K : {K // K ∈ Ks_dom}, ∃ Q : Finset (Fin N), IsDomSet G K.1 Q ∧ Q.card = domNumOn G K.1 :=
    fun K => exists_min_domSet G K.1
  choose fQ hfQ_dom hfQ_card using hex_dom
  let S_dom : Finset (Fin N) := Ks_dom.attach.biUnion fQ
  have hSdom_le : S_dom.card ≤ ∑ K ∈ Ks_dom, domNumOn G K := by
    calc S_dom.card ≤ ∑ K ∈ Ks_dom.attach, (fQ K).card := Finset.card_biUnion_le
      _ = ∑ K ∈ Ks_dom.attach, domNumOn G K.1 := Finset.sum_congr rfl (fun K _ => hfQ_card K)
      _ = ∑ K ∈ Ks_dom, domNumOn G K := Finset.sum_attach Ks_dom (fun K => domNumOn G K)
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => G.Adj x y ∧
        ((∃ K ∈ Ks_R, x ∈ K ∧ y ∈ K) ∨
         (x ∈ X_R ∨ y ∈ X_R) ∨
         (∃ K : {K // K ∈ Ks_dom}, x ∈ K.1 ∧ y ∈ K.1 ∧ (x ∈ fQ K ∨ y ∈ fQ K)))
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
        rcases h2 with ⟨K, hK, hx, hy⟩ | (hx | hy) | ⟨K, hx, hy, hQ⟩
        · exact Or.inl ⟨K, hK, hy, hx⟩
        · exact Or.inr (Or.inl (Or.inr hx))
        · exact Or.inr (Or.inl (Or.inl hy))
        · exact Or.inr (Or.inr ⟨K, hy, hx, hQ.symm⟩)⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  rcases hArr R (fun _ _ h => h.1) with hred | hblue
  · left
    obtain ⟨c⟩ := hred
    let RK : SimpleGraph (Fin N) :=
      { Adj := fun x y => R.Adj x y ∧ ∃ K ∈ Ks_R, x ∈ K ∧ y ∈ K
        symm := ⟨fun _ _ ⟨h1, C, hC, hx, hy⟩ => ⟨h1.symm, C, hC, hy, hx⟩⟩
        loopless := ⟨fun x h => R.loopless.irrefl x h.1⟩ }
    let I_K := Finset.univ.filter (fun i : Fin ax.length => ∃ l : Fin ax[i], RK.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    let I_S := Finset.univ.filter (fun i : Fin ax.length => ∃ l : Fin (ax[i] + 1), c ⟨i, l⟩ ∈ X_R ∪ S_dom)
    have hIK_le : I_K.card ≤ ∑ K ∈ Ks_R, K.card / 2 := by
      convert star_absorb_le_half_sum (R_K := RK) c (fun _ _ h => h.2)
    have hIS_le : I_S.card ≤ X_R.card + S_dom.card :=
      le_trans (stars_touching_le_card c (X_R ∪ S_dom)) (Finset.card_union_le X_R S_dom)
    have hall : (Finset.univ : Finset (Fin ax.length)) ⊆ I_K ∪ I_S := fun i _ => by
      have hpos : 0 < ax[i] := isValidSeq_pos hax i
      have hRadj : R.Adj (c ⟨i, 0⟩) (c ⟨i, ⟨1, by omega⟩⟩) :=
        c.toHom.map_rel (starForest_adj_center_leaf (s := ax.length) (n := fun r => ax[r]) i ⟨0, hpos⟩)
      rcases hRadj.2 with hK | (hx | hy) | ⟨K, _, _, hQ | hQ⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, hpos⟩, hRadj, hK⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, Finset.mem_union_left _ hx⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, by omega⟩, Finset.mem_union_left _ hy⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0,
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨K, Finset.mem_attach _ _, hQ⟩)⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, by omega⟩,
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨K, Finset.mem_attach _ _, hQ⟩)⟩)
    have hc := le_trans (Finset.card_le_card hall) (Finset.card_union_le I_K I_S)
    rw [Finset.card_univ, Fintype.card_fin] at hc
    omega
  · right
    obtain ⟨c⟩ := hblue
    set B := G \ R
    set H := deleteVertsEdges (delIntEdgesList G Ks) X
    set Ks_B := (Ks.toFinset \ Ks_R) \ Ks_dom
    set Big := (Finset.univ : Finset (Fin bx.length)).filter (fun i => D ≤ bx[i])
    set I_XB := Finset.univ.filter (fun i : Fin bx.length => ∃ l : Fin (bx[i] + 1), c ⟨i, l⟩ ∈ X \ X_R)
    have hIXB_le : I_XB.card ≤ (X \ X_R).card := stars_touching_le_card c (X \ X_R)
    set J := Big \ I_XB
    have hdeg_B_lt : ∀ v : Fin N,
        (∃ K ∈ Ks_R, v ∈ K) ∨ (∃ K ∈ Ks_dom, v ∈ K) ∨ v ∈ X_R → B.degree v ≤ D - 1 := by
      intro v hv
      by_cases hvXR : v ∈ X_R
      · have h0 : B.degree v = 0 := by
          rw [← B.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro u hu; have hBadj := (mem_neighborFinset ..).mp hu
          exact hBadj.2 ⟨hBadj.1, Or.inr (Or.inl (Or.inl hvXR))⟩
        omega
      · have hex_R : ∃ u : Fin N, R.Adj v u := by
          rcases hv with ⟨K, hK, hvK⟩ | ⟨K, hK, hvK⟩ | hvX
          · have hKl : K ∈ Ks := List.mem_toFinset.mp (hKsR hK)
            have hKb := hbdry_le K hKl
            have hdv : 1 ≤ degIn G K v := by
              have hdef : D - degIn G K v ≤ bdryDef G D K :=
                Finset.single_le_sum (f := fun x => D - degIn G K x) (fun _ _ => Nat.zero_le _) hvK
              omega
            obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [← degIn_eq_card_nbrIn]; omega : 0 < (nbrIn G K v).card)
            exact ⟨u, (Finset.mem_filter.mp hu).2, Or.inl ⟨K, hK, hvK, (Finset.mem_filter.mp hu).1⟩⟩
          · have hKl : K ∈ Ks := List.mem_toFinset.mp (Finset.mem_sdiff.mp (hKsdom hK)).1
            have hKb := hbdry_le K hKl
            have hdv : 1 ≤ degIn G K v := by
              have hdef : D - degIn G K v ≤ bdryDef G D K :=
                Finset.single_le_sum (f := fun x => D - degIn G K x) (fun _ _ => Nat.zero_le _) hvK
              omega
            rcases (hfQ_dom ⟨K, hK⟩).2 v hvK with hvQ | ⟨u, huQ, huv⟩
            · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [← degIn_eq_card_nbrIn]; omega : 0 < (nbrIn G K v).card)
              exact ⟨u, (Finset.mem_filter.mp hu).2, Or.inr (Or.inr ⟨⟨K, hK⟩, hvK, (Finset.mem_filter.mp hu).1, Or.inl hvQ⟩)⟩
            · exact ⟨u, huv.symm, Or.inr (Or.inr ⟨⟨K, hK⟩, hvK, (hfQ_dom ⟨K, hK⟩).1 huQ, Or.inr huQ⟩)⟩
          · exact absurd hvX hvXR
        obtain ⟨u, huR⟩ := hex_R
        have hGdeg : G.degree v ≤ D := by
          rcases hv with ⟨K, hK, hvK⟩ | ⟨K, hK, hvK⟩ | hvX
          · exact le_of_eq ((hcomp K (List.mem_toFinset.mp (hKsR hK))).hdeg_G v hvK)
          · exact le_of_eq ((hcomp K (List.mem_toFinset.mp (Finset.mem_sdiff.mp (hKsdom hK)).1)).hdeg_G v hvK)
          · exact absurd hvX hvXR
        have hsub : B.neighborFinset v ⊆ (G.neighborFinset v).erase u := by
          intro w hw; have hBadj := (mem_neighborFinset ..).mp hw
          exact Finset.mem_erase.mpr ⟨fun hEq => hBadj.2 (hEq ▸ huR), (mem_neighborFinset ..).mpr hBadj.1⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem ((mem_neighborFinset ..).mpr huR.1),
            B.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hc
        omega
    have hJ_ctr : ∀ i ∈ J, ∃ K ∈ Ks_B, c ⟨i, 0⟩ ∈ K := by
      intro i hi
      have hbi : D ≤ bx[i] := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
      have hnotXB : ∀ l : Fin (bx[i] + 1), c ⟨i, l⟩ ∉ X \ X_R := fun l hl =>
        (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hl⟩)
      have hdegB : D ≤ B.degree (c ⟨i, 0⟩) := by
        rw [← B.card_neighborFinset_eq_degree]
        have hsub : (Finset.univ : Finset (Fin bx[i])).image (fun l => c ⟨i, l.succ⟩) ⊆
            B.neighborFinset (c ⟨i, 0⟩) := by
          intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
          exact (mem_neighborFinset ..).mpr (c.toHom.map_rel (starForest_adj_center_leaf (s := bx.length) (n := fun r => bx[r]) i l))
        have hinj : Function.Injective (fun l : Fin bx[i] => c ⟨i, l.succ⟩) := fun _ _ h =>
          Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hc; omega
      by_contra hno; push Not at hno
      have hnotK : ∀ K ∈ Ks, c ⟨i, 0⟩ ∉ K := fun K hK hc0 => by
        have hKf : K ∈ Ks.toFinset := List.mem_toFinset.mpr hK
        by_cases h1 : K ∈ Ks_R
        · have := hdeg_B_lt (c ⟨i, 0⟩) (Or.inl ⟨K, h1, hc0⟩); omega
        · by_cases h2 : K ∈ Ks_dom
          · have := hdeg_B_lt (c ⟨i, 0⟩) (Or.inr (Or.inl ⟨K, h2, hc0⟩)); omega
          · exact hno K (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hKf, h1⟩, h2⟩) hc0
      have hnotX : ∀ l : Fin (bx[i] + 1), c ⟨i, l⟩ ∉ X := fun l hl => by
        by_cases hlR : c ⟨i, l⟩ ∈ X_R
        · have hBadj : B.Adj (c ⟨i, 0⟩) (c ⟨i, ⟨1, by omega⟩⟩) :=
            c.toHom.map_rel (starForest_adj_center_leaf (s := bx.length) (n := fun r => bx[r]) i ⟨0, by omega⟩)
          by_cases hl0 : l = 0
          · subst hl0; exact hBadj.2 ⟨hBadj.1, Or.inr (Or.inl (Or.inl hlR))⟩
          · have hlp : 0 < l.val := Fin.pos_of_ne_zero hl0
            have hBadj' : B.Adj (c ⟨i, 0⟩) (c ⟨i, l⟩) := by
              have hl' : l = (⟨l.val - 1, by have := l.isLt; omega⟩ : Fin bx[i]).succ := Fin.ext (by simp; omega)
              rw [hl']; exact c.toHom.map_rel (starForest_adj_center_leaf (s := bx.length) (n := fun r => bx[r]) i ⟨l.val - 1, by have := l.isLt; omega⟩)
            exact hBadj'.2 ⟨hBadj'.1, Or.inr (Or.inl (Or.inr hlR))⟩
        · exact hnotXB l (Finset.mem_sdiff.mpr ⟨hl, hlR⟩)
      have hsub : (Finset.univ : Finset (Fin bx[i])).image (fun l => c ⟨i, l.succ⟩) ⊆
          H.neighborFinset (c ⟨i, 0⟩) := by
        intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
        rw [mem_neighborFinset]
        have hBadj : B.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
          c.toHom.map_rel (starForest_adj_center_leaf (s := bx.length) (n := fun r => bx[r]) i l)
        exact ⟨(delIntEdgesList_adj_iff G Ks _ _).mpr ⟨hBadj.1, fun K hK ⟨hc0, _⟩ => hnotK K hK hc0⟩,
               hnotX 0, hnotX l.succ⟩
      have hinj : Function.Injective (fun l : Fin bx[i] => c ⟨i, l.succ⟩) := fun _ _ h =>
        Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
          H.card_neighborFinset_eq_degree] at hc
      have := hH_deg (c ⟨i, 0⟩); omega
    let J_K : Finset (Fin N) → Finset (Fin bx.length) := fun K => J.filter (fun i => c ⟨i, 0⟩ ∈ K)
    have hJ_sub : J ⊆ Ks_B.biUnion J_K := fun i hi => by
      obtain ⟨K, hK, hmem⟩ := hJ_ctr i hi
      exact Finset.mem_biUnion.mpr ⟨K, hK, Finset.mem_filter.mpr ⟨hi, hmem⟩⟩
    have hJK_le : ∀ K ∈ Ks_B, (J_K K).card ≤ gap2Q (K.card / 2) (bdryDef G D K) D := by
      intro K hK
      have hKlist : K ∈ Ks := List.mem_toFinset.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hK).1).1
      have hKc := hcomp K hKlist
      have hKcard_eq : K.card = 2 * (K.card / 2) + 1 := by have := oddDegDComp_card_eq hKc; omega
      let V_in : Fin bx.length → Finset (Fin N) := fun i =>
        insert (c ⟨i, 0⟩) (((Finset.univ : Finset (Fin bx[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K)).image (fun l => c ⟨i, l.succ⟩))
      let E_out : Fin bx.length → Finset (Fin N) := fun i =>
        ((Finset.univ : Finset (Fin bx[i])).filter (fun l => c ⟨i, l.succ⟩ ∉ K)).image (fun l => c ⟨i, l.succ⟩)
      have hinj_leaf : ∀ i, Function.Injective (fun l : Fin bx[i] => c ⟨i, l.succ⟩) := fun i _ _ heq =>
        Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective heq)).2)
      have hVin_sub : (J_K K).biUnion V_in ⊆ K := by
        intro v hv; rcases Finset.mem_biUnion.mp hv with ⟨i, hi, hvi⟩
        rcases Finset.mem_insert.mp hvi with rfl | h2
        · exact (Finset.mem_filter.mp hi).2
        · rcases Finset.mem_image.mp h2 with ⟨l, hl, rfl⟩; exact (Finset.mem_filter.mp hl).2
      have hVin_disj : ((J_K K : Finset (Fin bx.length)) : Set (Fin bx.length)).PairwiseDisjoint V_in := by
        intro i₁ _ i₂ _ hne; change Disjoint (V_in i₁) (V_in i₂); rw [Finset.disjoint_left]
        intro v h1 h2
        have hg : ∀ i, v ∈ V_in i → ∃ l : Fin (bx[i] + 1), c ⟨i, l⟩ = v := fun i hv => by
          rcases Finset.mem_insert.mp hv with rfl | h'
          · exact ⟨0, rfl⟩
          · rcases Finset.mem_image.mp h' with ⟨l, _, rfl⟩; exact ⟨l.succ, rfl⟩
        obtain ⟨l₁, hl₁⟩ := hg i₁ h1; obtain ⟨l₂, hl₂⟩ := hg i₂ h2
        exact hne (congrArg Sigma.fst (c.injective (hl₁.trans hl₂.symm)))
      have hEout_le : ∀ i ∈ J_K K, (E_out i).card ≤ (delIntEdgesList G Ks).degree (c ⟨i, 0⟩) := by
        intro i hi
        rw [← (delIntEdgesList G Ks).card_neighborFinset_eq_degree]
        refine Finset.card_le_card (fun w hw => ?_)
        rcases Finset.mem_image.mp hw with ⟨l, hl, rfl⟩
        rw [mem_neighborFinset, delIntEdgesList_adj_iff]
        refine ⟨(c.toHom.map_rel (starForest_adj_center_leaf (s := bx.length) (n := fun r => bx[r]) i l)).1,
          fun C hC ⟨hc0, hcl⟩ => ?_⟩
        have hc0K : c ⟨i, 0⟩ ∈ K := (Finset.mem_filter.mp hi).2
        have hnotK : c ⟨i, l.succ⟩ ∉ K := (Finset.mem_filter.mp hl).2
        have hneKC : K ≠ C := fun hEq => hnotK (hEq ▸ hcl)
        have haux : ∀ L : List (Finset (Fin N)), L.Pairwise Disjoint →
            ∀ A ∈ L, ∀ B' ∈ L, A ≠ B' → Disjoint A B' := by
          intro L; induction L with
          | nil => intro _ _ h; cases h
          | cons A' L' ihL =>
            intro hP A hA B' hB' hne'
            rw [List.pairwise_cons] at hP
            rcases List.mem_cons.mp hA with rfl | hA' <;> rcases List.mem_cons.mp hB' with rfl | hB''
            · exact absurd rfl hne'
            · exact hP.1 B' hB''
            · exact (hP.1 A hA').symm
            · exact ihL hP.2 A hA' B' hB'' hne'
        exact Finset.disjoint_left.mp (haux Ks hdisj K hKlist C hC hneKC) hc0K hc0
      have hsum_in : ∑ i ∈ J_K K, (V_in i).card ≤ K.card := by
        rw [← Finset.card_biUnion hVin_disj]; exact Finset.card_le_card hVin_sub
      have hsum_out : ∑ i ∈ J_K K, (E_out i).card ≤ bdryDef G D K := by
        calc ∑ i ∈ J_K K, (E_out i).card
            ≤ ∑ i ∈ J_K K, (delIntEdgesList G Ks).degree (c ⟨i, 0⟩) := Finset.sum_le_sum hEout_le
          _ = ∑ v ∈ (J_K K).image (fun i => c ⟨i, 0⟩), (delIntEdgesList G Ks).degree v := by
              rw [Finset.sum_image (f := fun v => (delIntEdgesList G Ks).degree v) (g := fun i : Fin bx.length => c ⟨i, 0⟩)
                (fun i₁ _ i₂ _ h => congrArg Sigma.fst (c.injective h))]
          _ ≤ ∑ v ∈ K, (delIntEdgesList G Ks).degree v :=
              Finset.sum_le_sum_of_subset (fun v hv => by
                rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩; exact (Finset.mem_filter.mp hi).2)
          _ ≤ bdryDef G D K := hbdry_deg K hKlist
      have hper : ∀ i ∈ J_K K, D + 1 ≤ (V_in i).card + (E_out i).card := by
        intro i hi
        have hbi : D ≤ bx[i] := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).1).2
        have hnot0 : c ⟨i, 0⟩ ∉ ((Finset.univ : Finset (Fin bx[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K)).image (fun l => c ⟨i, l.succ⟩) := by
          intro hm; rcases Finset.mem_image.mp hm with ⟨l, _, heq⟩
          have h2 := eq_of_heq (Sigma.ext_iff.mp (c.injective heq)).2; simp [Fin.ext_iff] at h2
        have hVc : (V_in i).card = 1 + ((Finset.univ : Finset (Fin bx[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K)).card := by
          dsimp only [V_in]; rw [Finset.card_insert_of_notMem hnot0, Finset.card_image_of_injective _ (hinj_leaf i)]; omega
        have hEc : (E_out i).card = ((Finset.univ : Finset (Fin bx[i])).filter (fun l => c ⟨i, l.succ⟩ ∉ K)).card := by
          dsimp only [E_out]; rw [Finset.card_image_of_injective _ (hinj_leaf i)]
        have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin bx[i])))
          (p := fun l => c ⟨i, l.succ⟩ ∈ K)
        rw [Finset.card_univ, Fintype.card_fin] at hpart; omega
      have hmul : (D + 1) * (J_K K).card ≤ K.card + bdryDef G D K := by
        calc (D + 1) * (J_K K).card = ∑ _i ∈ J_K K, (D + 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ i ∈ J_K K, ((V_in i).card + (E_out i).card) := Finset.sum_le_sum hper
          _ = (∑ i ∈ J_K K, (V_in i).card) + ∑ i ∈ J_K K, (E_out i).card := Finset.sum_add_distrib
          _ ≤ K.card + bdryDef G D K := Nat.add_le_add hsum_in hsum_out
      unfold gap2Q
      rw [Nat.le_div_iff_mul_le (by omega : 0 < D + 1)]
      have hcomm : (J_K K).card * (D + 1) = (D + 1) * (J_K K).card := mul_comm _ _
      omega
    have hJ_le : J.card ≤ ∑ K ∈ Ks_B, gap2Q (K.card / 2) (bdryDef G D K) D :=
      le_trans (Finset.card_le_card hJ_sub) (le_trans Finset.card_biUnion_le (Finset.sum_le_sum hJK_le))
    have hBig_sub : Big ⊆ J ∪ I_XB := fun i hi => by
      by_cases h : i ∈ I_XB; exact Finset.mem_union_right _ h; exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi, h⟩)
    have hBig_eq : Big.card = countGe bx D := (countGe_eq_card_fin bx D).symm
    have hle := le_trans (Finset.card_le_card hBig_sub) (Finset.card_union_le _ _)
    omega
theorem shiftFam_k0_D_Cb_dom_bound {N D w : ℕ} (hD : 7 ≤ D) {G : SimpleGraph (Fin N)}
    {ax bx : List ℕ} (hax : IsValidSeq ax) (hbx : IsValidSeq bx)
    (hArr : Arrows G (starForestL ax) (starForestL bx))
    (hbxD : 1 ≤ countGe bx D)
    {Ks : List (Finset (Fin N))} (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hbdry_le : ∀ K ∈ Ks, 3 * bdryDef G D K ≤ D - 1)
    (hbdry7 : ∀ K ∈ Ks, D ≤ 7 → bdryDef G D K ≤ 1)
    (hbdry_deg : ∀ K ∈ Ks, ∑ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks) (hw_eq : K_star.card / 2 = w)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hH_deg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let Δ' := W₁ + W₂ + X.card
    ax.length + countGe bx D - 1 ≤ Δ' + domNumOn G K_star + gap2Q w (bdryDef G D K_star) D - 1 := by
  intro W₁ W₂ Δ'
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  have hK_mem : K_star ∈ Ks.toFinset := List.mem_toFinset.mpr hK
  have hKs₁_sub : Ks₁ ⊆ Ks.toFinset := Finset.Subset.trans hKs₁ (Finset.erase_subset _ _)
  have hdom_q : ∀ K ∈ Ks.toFinset, domNumOn G K + gap2Q (K.card / 2) (bdryDef G D K) D ≤ K.card / 2 :=
    fun K hKm => (domNumOn_oddDegDComp_bands (hcomp K (List.mem_toFinset.mp hKm))
      (hbdry_le K (List.mem_toFinset.mp hKm)) (hbdry7 K (List.mem_toFinset.mp hKm))).1 hD
  have hdom_pos : 1 ≤ domNumOn G K_star := by
    obtain ⟨Q, hQ, hQc⟩ := exists_min_domSet G K_star
    have hKne : K_star.Nonempty := Finset.card_pos.mp (by have := (hcomp K_star hK).hge; omega)
    obtain ⟨v, hv⟩ := hKne
    rcases hQ.2 v hv with hvQ | ⟨u, huQ, _⟩
    · rw [← hQc]; exact Finset.card_pos.mpr ⟨v, hvQ⟩
    · rw [← hQc]; exact Finset.card_pos.mpr ⟨u, huQ⟩
  have hW1_W2_sum : W₁ + W₂ = ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 := by
    dsimp only [W₁, W₂]; rw [add_comm, Finset.sum_sdiff hKs₁]
  by_cases hgt1 : W₁ + X.card < ax.length
  · have hsplit_dom := arrows_dom_D_split (by omega) hax hbx hArr hdisj hcomp hbdry_le hbdry_deg
      (X_R := X) Finset.Subset.rfl hH_deg (Ks_R := Ks₁) (Ks_dom := Ks.toFinset \ Ks₁) hKs₁_sub Finset.Subset.rfl
    have hbx0 : ¬ countGe bx D ≤ (X \ X).card + ∑ K ∈ (Ks.toFinset \ Ks₁) \ (Ks.toFinset \ Ks₁), gap2Q (K.card / 2) (bdryDef G D K) D := by
      simp; omega
    have hax_le : ax.length ≤ W₁ + X.card + ∑ K ∈ Ks.toFinset \ Ks₁, domNumOn G K := hsplit_dom.resolve_right hbx0
    have hsplit_q := arrows_dom_D_split (by omega) hax hbx hArr hdisj hcomp hbdry_le hbdry_deg
      (X_R := X) Finset.Subset.rfl hH_deg (Ks_R := Ks₁) (Ks_dom := ∅) hKs₁_sub (Finset.empty_subset _)
    have hax_no : ¬ ax.length ≤ W₁ + X.card + ∑ K ∈ (∅ : Finset (Finset (Fin N))), domNumOn G K := by
      simp; omega
    have hbx_le : countGe bx D ≤ ∑ K ∈ Ks.toFinset \ Ks₁, gap2Q (K.card / 2) (bdryDef G D K) D := by
      simpa using hsplit_q.resolve_left hax_no
    have hKs_sdiff : Ks.toFinset \ Ks₁ = insert K_star Ks₂ := by
      ext K; simp only [Ks₂, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      constructor
      · intro ⟨hKf, hnot⟩
        by_cases hEq : K = K_star
        · exact Or.inl hEq
        · exact Or.inr ⟨⟨hEq, hKf⟩, hnot⟩
      · rintro (hEq | ⟨⟨_, hKf⟩, hnot⟩)
        · rw [hEq]; exact ⟨hK_mem, fun h => (Finset.notMem_erase K_star Ks.toFinset) (hKs₁ h)⟩
        · exact ⟨hKf, hnot⟩
    have hK_not2 : K_star ∉ Ks₂ := fun h => (Finset.notMem_erase K_star Ks.toFinset) (Finset.mem_sdiff.mp h).1
    have hsum_add : (∑ K ∈ Ks.toFinset \ Ks₁, domNumOn G K) +
        (∑ K ∈ Ks.toFinset \ Ks₁, gap2Q (K.card / 2) (bdryDef G D K) D) ≤
        W₂ + domNumOn G K_star + gap2Q w (bdryDef G D K_star) D := by
      rw [hKs_sdiff, Finset.sum_insert hK_not2, Finset.sum_insert hK_not2, hw_eq]
      have h2 : (∑ K ∈ Ks₂, domNumOn G K) + (∑ K ∈ Ks₂, gap2Q (K.card / 2) (bdryDef G D K) D) ≤ W₂ := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum (fun K hK2 => hdom_q K (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hK2).1))
      omega
    omega
  · push Not at hgt1
    by_cases hgt2 : W₁ < ax.length
    · have hex_XR : ax.length - W₁ - 1 ≤ X.card := by omega
      obtain ⟨X_R, hXR_sub, hXR_card⟩ := Finset.exists_subset_card_eq hex_XR
      have hsplit := arrows_dom_D_split (by omega) hax hbx hArr hdisj hcomp hbdry_le hbdry_deg
        hXR_sub hH_deg (Ks_R := Ks₁) (Ks_dom := ∅) hKs₁_sub (Finset.empty_subset _)
      have hax_no : ¬ ax.length ≤ W₁ + X_R.card + ∑ K ∈ (∅ : Finset (Finset (Fin N))), domNumOn G K := by
        simp; omega
      have hbx_le : countGe bx D ≤ (X \ X_R).card + ∑ K ∈ Ks.toFinset \ Ks₁, gap2Q (K.card / 2) (bdryDef G D K) D := by
        simpa using hsplit.resolve_left hax_no
      have hX_sdiff : (X \ X_R).card = X.card - X_R.card := Finset.card_sdiff_of_subset hXR_sub
      have hKs_sdiff : Ks.toFinset \ Ks₁ = insert K_star Ks₂ := by
        ext K; simp only [Ks₂, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        constructor
        · intro ⟨hKf, hnot⟩
          by_cases hEq : K = K_star; exact Or.inl hEq; exact Or.inr ⟨⟨hEq, hKf⟩, hnot⟩
        · rintro (hEq | ⟨⟨_, hKf⟩, hnot⟩)
          · rw [hEq]; exact ⟨hK_mem, fun h => (Finset.notMem_erase K_star Ks.toFinset) (hKs₁ h)⟩
          · exact ⟨hKf, hnot⟩
      have hK_not2 : K_star ∉ Ks₂ := fun h => (Finset.notMem_erase K_star Ks.toFinset) (Finset.mem_sdiff.mp h).1
      have hq_le : ∑ K ∈ Ks.toFinset \ Ks₁, gap2Q (K.card / 2) (bdryDef G D K) D ≤
          W₂ + gap2Q w (bdryDef G D K_star) D := by
        rw [hKs_sdiff, Finset.sum_insert hK_not2, hw_eq]
        have h2 : ∑ K ∈ Ks₂, gap2Q (K.card / 2) (bdryDef G D K) D ≤ W₂ :=
          Finset.sum_le_sum (fun K hK2 => le_trans (Nat.le_add_left ..) (hdom_q K (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hK2).1)))
        omega
      omega
    · push Not at hgt2
      set cands := Ks₁.powerset.filter (fun A => ∑ K ∈ A, K.card / 2 < ax.length)
      have hcne : cands.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by
        simp; exact isValidSeq_length_pos hax⟩⟩
      obtain ⟨Ks₁', hKs₁'_mem, hKs₁'_max⟩ := Finset.exists_max_image cands (fun A => ∑ K ∈ A, K.card / 2) hcne
      have hKs₁'_sub : Ks₁' ⊆ Ks₁ := Finset.mem_powerset.mp (Finset.mem_filter.mp hKs₁'_mem).1
      have hW1'_lt : ∑ K ∈ Ks₁', K.card / 2 < ax.length := (Finset.mem_filter.mp hKs₁'_mem).2
      have hrem_ne : (Ks₁ \ Ks₁').Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hEq : Ks₁' = Ks₁ := Finset.Subset.antisymm hKs₁'_sub (Finset.sdiff_eq_empty_iff_subset.mp hemp)
        rw [hEq] at hW1'_lt; omega
      obtain ⟨K₀, hK₀_rem⟩ := hrem_ne
      have hK₀_1 : K₀ ∈ Ks₁ := (Finset.mem_sdiff.mp hK₀_rem).1
      have hK₀_not : K₀ ∉ Ks₁' := (Finset.mem_sdiff.mp hK₀_rem).2
      have hK₀_ge : ax.length ≤ (∑ K ∈ Ks₁', K.card / 2) + K₀.card / 2 := by
        by_contra hlt; push Not at hlt
        have hins : insert K₀ Ks₁' ∈ cands := Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.insert_subset hK₀_1 hKs₁'_sub), by rw [Finset.sum_insert hK₀_not]; omega⟩
        have hmax := hKs₁'_max _ hins
        rw [Finset.sum_insert hK₀_not] at hmax
        have hK₀_pos : 1 ≤ K₀.card / 2 := by
          have := (hcomp K₀ (List.mem_toFinset.mp (hKs₁_sub hK₀_1))).hge; omega
        omega
      have hK₀_ne : K₀ ≠ K_star := Finset.ne_of_mem_erase (hKs₁ hK₀_1)
      have hK₀_f : K₀ ∈ Ks.toFinset := hKs₁_sub hK₀_1
      have hKs₁'_f : Ks₁' ⊆ Ks.toFinset := Finset.Subset.trans hKs₁'_sub hKs₁_sub
      have hKstar_not1' : K_star ∉ Ks₁' := fun h => (Finset.notMem_erase K_star Ks.toFinset) (hKs₁ (hKs₁'_sub h))
      set Rest := ((Ks.toFinset \ Ks₁').erase K₀).erase K_star
      have hRest_sum : (∑ K ∈ Ks₁', K.card / 2) + K₀.card / 2 + ∑ K ∈ Rest, K.card / 2 = W₁ + W₂ := by
        have hEq_set : Ks.toFinset.erase K_star = insert K₀ (Ks₁' ∪ Rest) := by
          ext K; simp only [Rest, Finset.mem_erase, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff]
          constructor
          · intro ⟨hne, hKf⟩
            by_cases hEq0 : K = K₀; exact Or.inl hEq0
            by_cases h1' : K ∈ Ks₁'; exact Or.inr (Or.inl h1')
            exact Or.inr (Or.inr ⟨hne, hEq0, hKf, h1'⟩)
          · rintro (rfl | h1' | ⟨hne, _, hKf, _⟩)
            · exact ⟨hK₀_ne, hK₀_f⟩
            · exact ⟨fun hEq => hKstar_not1' (hEq ▸ h1'), hKs₁'_f h1'⟩
            · exact ⟨hne, hKf⟩
        have hnot0 : K₀ ∉ Ks₁' ∪ Rest := fun h => by
          rcases Finset.mem_union.mp h with h1 | h2
          · exact hK₀_not h1
          · exact (Finset.mem_erase.mp (Finset.mem_erase.mp h2).2).1 rfl
        have hdisj_1R : Disjoint Ks₁' Rest := Finset.disjoint_left.mpr (fun K h1 h2 =>
          (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_erase.mp h2).2).2).2 h1)
        rw [hW1_W2_sum, hEq_set, Finset.sum_insert hnot0, Finset.sum_union hdisj_1R]; omega
      have hRest_q : ∑ K ∈ Rest, gap2Q (K.card / 2) (bdryDef G D K) D ≤ ∑ K ∈ Rest, K.card / 2 :=
        Finset.sum_le_sum (fun K hKR => le_trans (Nat.le_add_left ..)
          (hdom_q K (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hKR).2).2).1))
      by_cases hdom0 : ax.length ≤ (∑ K ∈ Ks₁', K.card / 2) + domNumOn G K₀
      · have hsplit := arrows_dom_D_split (by omega) hax hbx hArr hdisj hcomp hbdry_le hbdry_deg
          (X_R := ∅) (Finset.empty_subset _) hH_deg (Ks_R := Ks₁') (Ks_dom := ∅) hKs₁'_f (Finset.empty_subset _)
        have hax_no : ¬ ax.length ≤ (∑ K ∈ Ks₁', K.card / 2) + (∅ : Finset (Finset (Fin N))).card +
            ∑ K ∈ (∅ : Finset (Finset (Fin N))), domNumOn G K := by simp; omega
        have hbx_le : countGe bx D ≤ X.card + ∑ K ∈ Ks.toFinset \ Ks₁', gap2Q (K.card / 2) (bdryDef G D K) D := by
          simpa using hsplit.resolve_left hax_no
        have hK₀_in : K₀ ∈ Ks.toFinset \ Ks₁' := Finset.mem_sdiff.mpr ⟨hK₀_f, hK₀_not⟩
        have hKstar_in : K_star ∈ (Ks.toFinset \ Ks₁').erase K₀ :=
          Finset.mem_erase.mpr ⟨hK₀_ne.symm, Finset.mem_sdiff.mpr ⟨hK_mem, hKstar_not1'⟩⟩
        have hsum_q : ∑ K ∈ Ks.toFinset \ Ks₁', gap2Q (K.card / 2) (bdryDef G D K) D =
            gap2Q (K₀.card / 2) (bdryDef G D K₀) D + gap2Q w (bdryDef G D K_star) D +
              ∑ K ∈ Rest, gap2Q (K.card / 2) (bdryDef G D K) D := by
          rw [← Finset.add_sum_erase _ _ hK₀_in, ← Finset.add_sum_erase _ _ hKstar_in, hw_eq]; ring
        have hK₀_dq := hdom_q K₀ hK₀_f
        omega
      · push Not at hdom0
        have hK₀_sub : ({K₀} : Finset (Finset (Fin N))) ⊆ Ks.toFinset \ Ks₁' :=
          Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hK₀_f, hK₀_not⟩)
        have hsplit := arrows_dom_D_split (by omega) hax hbx hArr hdisj hcomp hbdry_le hbdry_deg
          (X_R := ∅) (Finset.empty_subset _) hH_deg (Ks_R := Ks₁') (Ks_dom := {K₀}) hKs₁'_f hK₀_sub
        have hax_no : ¬ ax.length ≤ (∑ K ∈ Ks₁', K.card / 2) + (∅ : Finset (Finset (Fin N))).card +
            ∑ K ∈ ({K₀} : Finset (Finset (Fin N))), domNumOn G K := by simp; omega
        have hbx_le : countGe bx D ≤ X.card + ∑ K ∈ (Ks.toFinset \ Ks₁') \ {K₀}, gap2Q (K.card / 2) (bdryDef G D K) D := by
          simpa using hsplit.resolve_left hax_no
        have hsdiff_eq : (Ks.toFinset \ Ks₁') \ {K₀} = (Ks.toFinset \ Ks₁').erase K₀ := Finset.sdiff_singleton_eq_erase ..
        have hKstar_in : K_star ∈ (Ks.toFinset \ Ks₁').erase K₀ :=
          Finset.mem_erase.mpr ⟨hK₀_ne.symm, Finset.mem_sdiff.mpr ⟨hK_mem, hKstar_not1'⟩⟩
        have hsum_q : ∑ K ∈ (Ks.toFinset \ Ks₁') \ {K₀}, gap2Q (K.card / 2) (bdryDef G D K) D =
            gap2Q w (bdryDef G D K_star) D + ∑ K ∈ Rest, gap2Q (K.card / 2) (bdryDef G D K) D := by
          rw [hsdiff_eq, ← Finset.add_sum_erase _ _ hKstar_in, hw_eq]
        omega
theorem shiftFam_k0_D_Cb_small_ax_ge7 {N D w : ℕ} (hD : 7 ≤ D) {G : SimpleGraph (Fin N)}
    {ax bx : List ℕ} (hax : IsValidSeq ax) (hbx : IsValidSeq bx)
    (hArr : Arrows G (starForestL ax) (starForestL bx))
    {Ks : List (Finset (Fin N))} (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hbdry_le : ∀ K ∈ Ks, 3 * bdryDef G D K ≤ D - 1)
    (hbdry7 : ∀ K ∈ Ks, D ≤ 7 → bdryDef G D K ≤ 1)
    (hbdry_deg : ∀ K ∈ Ks, ∑ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks) (hw_eq : K_star.card / 2 = w)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hH_deg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    (hax_le_W1 : ax.length ≤ ∑ K ∈ Ks₁, K.card / 2) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    ax.length + countGe bx D - 1 ≤ W₁ + W₂ + X.card + gap2Q w (bdryDef G D K_star) D - 1 := by
  intro W₁ W₂
  have hK_mem : K_star ∈ Ks.toFinset := List.mem_toFinset.mpr hK
  have hKs₁_sub : Ks₁ ⊆ Ks.toFinset := Finset.Subset.trans hKs₁ (Finset.erase_subset _ _)
  have hdom_q : ∀ K ∈ Ks.toFinset, domNumOn G K + gap2Q (K.card / 2) (bdryDef G D K) D ≤ K.card / 2 :=
    fun K hKm => (domNumOn_oddDegDComp_bands (hcomp K (List.mem_toFinset.mp hKm))
      (hbdry_le K (List.mem_toFinset.mp hKm)) (hbdry7 K (List.mem_toFinset.mp hKm))).1 hD
  have hW1_W2_sum : W₁ + W₂ = ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 := by
    dsimp only [W₁, W₂]; rw [add_comm, Finset.sum_sdiff hKs₁]
  set cands := Ks₁.powerset.filter (fun A => ∑ K ∈ A, K.card / 2 < ax.length)
  have hcne : cands.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by
    simp; exact isValidSeq_length_pos hax⟩⟩
  obtain ⟨Ks₁', hKs₁'_mem, hKs₁'_max⟩ := Finset.exists_max_image cands (fun A => ∑ K ∈ A, K.card / 2) hcne
  have hKs₁'_sub : Ks₁' ⊆ Ks₁ := Finset.mem_powerset.mp (Finset.mem_filter.mp hKs₁'_mem).1
  have hW1'_lt : ∑ K ∈ Ks₁', K.card / 2 < ax.length := (Finset.mem_filter.mp hKs₁'_mem).2
  have hrem_ne : (Ks₁ \ Ks₁').Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hEq : Ks₁' = Ks₁ := Finset.Subset.antisymm hKs₁'_sub (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    rw [hEq] at hW1'_lt; omega
  obtain ⟨K₀, hK₀_rem⟩ := hrem_ne
  have hK₀_1 : K₀ ∈ Ks₁ := (Finset.mem_sdiff.mp hK₀_rem).1
  have hK₀_not : K₀ ∉ Ks₁' := (Finset.mem_sdiff.mp hK₀_rem).2
  have hK₀_ge : ax.length ≤ (∑ K ∈ Ks₁', K.card / 2) + K₀.card / 2 := by
    by_contra hlt; push Not at hlt
    have hins : insert K₀ Ks₁' ∈ cands := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hK₀_1 hKs₁'_sub), by rw [Finset.sum_insert hK₀_not]; omega⟩
    have hmax := hKs₁'_max _ hins
    rw [Finset.sum_insert hK₀_not] at hmax
    have hK₀_pos : 1 ≤ K₀.card / 2 := by
      have := (hcomp K₀ (List.mem_toFinset.mp (hKs₁_sub hK₀_1))).hge; omega
    omega
  have hK₀_ne : K₀ ≠ K_star := Finset.ne_of_mem_erase (hKs₁ hK₀_1)
  have hK₀_f : K₀ ∈ Ks.toFinset := hKs₁_sub hK₀_1
  have hKs₁'_f : Ks₁' ⊆ Ks.toFinset := Finset.Subset.trans hKs₁'_sub hKs₁_sub
  have hKstar_not1' : K_star ∉ Ks₁' := fun h => (Finset.notMem_erase K_star Ks.toFinset) (hKs₁ (hKs₁'_sub h))
  set Rest := ((Ks.toFinset \ Ks₁').erase K₀).erase K_star
  have hRest_sum : (∑ K ∈ Ks₁', K.card / 2) + K₀.card / 2 + ∑ K ∈ Rest, K.card / 2 = W₁ + W₂ := by
    have hEq_set : Ks.toFinset.erase K_star = insert K₀ (Ks₁' ∪ Rest) := by
      ext K; simp only [Rest, Finset.mem_erase, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · intro ⟨hne, hKf⟩
        by_cases hEq0 : K = K₀; exact Or.inl hEq0
        by_cases h1' : K ∈ Ks₁'; exact Or.inr (Or.inl h1')
        exact Or.inr (Or.inr ⟨hne, hEq0, hKf, h1'⟩)
      · rintro (rfl | h1' | ⟨hne, _, hKf, _⟩)
        · exact ⟨hK₀_ne, hK₀_f⟩
        · exact ⟨fun hEq => hKstar_not1' (hEq ▸ h1'), hKs₁'_f h1'⟩
        · exact ⟨hne, hKf⟩
    have hnot0 : K₀ ∉ Ks₁' ∪ Rest := fun h => by
      rcases Finset.mem_union.mp h with h1 | h2
      · exact hK₀_not h1
      · exact (Finset.mem_erase.mp (Finset.mem_erase.mp h2).2).1 rfl
    have hdisj_1R : Disjoint Ks₁' Rest := Finset.disjoint_left.mpr (fun K h1 h2 =>
      (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_erase.mp h2).2).2).2 h1)
    rw [hW1_W2_sum, hEq_set, Finset.sum_insert hnot0, Finset.sum_union hdisj_1R]; omega
  have hRest_q : ∑ K ∈ Rest, gap2Q (K.card / 2) (bdryDef G D K) D ≤ ∑ K ∈ Rest, K.card / 2 :=
    Finset.sum_le_sum (fun K hKR => le_trans (Nat.le_add_left ..)
      (hdom_q K (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hKR).2).2).1))
  by_cases hdom0 : ax.length ≤ (∑ K ∈ Ks₁', K.card / 2) + domNumOn G K₀
  · have hsplit := arrows_dom_D_split (by omega) hax hbx hArr hdisj hcomp hbdry_le hbdry_deg
      (X_R := ∅) (Finset.empty_subset _) hH_deg (Ks_R := Ks₁') (Ks_dom := ∅) hKs₁'_f (Finset.empty_subset _)
    have hax_no : ¬ ax.length ≤ (∑ K ∈ Ks₁', K.card / 2) + (∅ : Finset (Finset (Fin N))).card +
        ∑ K ∈ (∅ : Finset (Finset (Fin N))), domNumOn G K := by simp; omega
    have hbx_le : countGe bx D ≤ X.card + ∑ K ∈ Ks.toFinset \ Ks₁', gap2Q (K.card / 2) (bdryDef G D K) D := by
      simpa using hsplit.resolve_left hax_no
    have hK₀_in : K₀ ∈ Ks.toFinset \ Ks₁' := Finset.mem_sdiff.mpr ⟨hK₀_f, hK₀_not⟩
    have hKstar_in : K_star ∈ (Ks.toFinset \ Ks₁').erase K₀ :=
      Finset.mem_erase.mpr ⟨hK₀_ne.symm, Finset.mem_sdiff.mpr ⟨hK_mem, hKstar_not1'⟩⟩
    have hsum_q : ∑ K ∈ Ks.toFinset \ Ks₁', gap2Q (K.card / 2) (bdryDef G D K) D =
        gap2Q (K₀.card / 2) (bdryDef G D K₀) D + gap2Q w (bdryDef G D K_star) D +
          ∑ K ∈ Rest, gap2Q (K.card / 2) (bdryDef G D K) D := by
      rw [← Finset.add_sum_erase _ _ hK₀_in, ← Finset.add_sum_erase _ _ hKstar_in, hw_eq]; ring
    have hK₀_dq := hdom_q K₀ hK₀_f
    omega
  · push Not at hdom0
    have hK₀_sub : ({K₀} : Finset (Finset (Fin N))) ⊆ Ks.toFinset \ Ks₁' :=
      Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hK₀_f, hK₀_not⟩)
    have hsplit := arrows_dom_D_split (by omega) hax hbx hArr hdisj hcomp hbdry_le hbdry_deg
      (X_R := ∅) (Finset.empty_subset _) hH_deg (Ks_R := Ks₁') (Ks_dom := {K₀}) hKs₁'_f hK₀_sub
    have hax_no : ¬ ax.length ≤ (∑ K ∈ Ks₁', K.card / 2) + (∅ : Finset (Finset (Fin N))).card +
        ∑ K ∈ ({K₀} : Finset (Finset (Fin N))), domNumOn G K := by simp; omega
    have hbx_le : countGe bx D ≤ X.card + ∑ K ∈ (Ks.toFinset \ Ks₁') \ {K₀}, gap2Q (K.card / 2) (bdryDef G D K) D := by
      simpa using hsplit.resolve_left hax_no
    have hsdiff_eq : (Ks.toFinset \ Ks₁') \ {K₀} = (Ks.toFinset \ Ks₁').erase K₀ := Finset.sdiff_singleton_eq_erase ..
    have hKstar_in : K_star ∈ (Ks.toFinset \ Ks₁').erase K₀ :=
      Finset.mem_erase.mpr ⟨hK₀_ne.symm, Finset.mem_sdiff.mpr ⟨hK_mem, hKstar_not1'⟩⟩
    have hsum_q : ∑ K ∈ (Ks.toFinset \ Ks₁') \ {K₀}, gap2Q (K.card / 2) (bdryDef G D K) D =
        gap2Q w (bdryDef G D K_star) D + ∑ K ∈ Rest, gap2Q (K.card / 2) (bdryDef G D K) D := by
      rw [hsdiff_eq, ← Finset.add_sum_erase _ _ hKstar_in, hw_eq]
    omega
end Erdos561
end Mod88
section Mod89
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private lemma star_sum_eq_excessSum_add_len {b : List ℕ} (hb : ∀ x ∈ b, 1 ≤ x) :
    b.sum = excessSum b + b.length := by
  have h1 : b.sum = ∑ i : Fin b.length, b[i] := by rw [← List.sum_ofFn]; simp
  unfold excessSum
  rw [h1]
  have h2 : ∑ i : Fin b.length, (b[i] - 1) + b.length = ∑ i : Fin b.length, (b[i] - 1 + 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin]
  rw [h2]
  exact Finset.sum_congr rfl (fun i _ => by have := hb b[i] (List.getElem_mem _); omega)
def subGraphK {N : ℕ} (R : SimpleGraph (Fin N)) (Ks₁ : Finset (Finset (Fin N))) : SimpleGraph (Fin N) where
  Adj x y := R.Adj x y ∧ ∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K
  symm := ⟨fun _ _ ⟨h1, K, hK, hx, hy⟩ => ⟨h1.symm, K, hK, hy, hx⟩⟩
  loopless := ⟨fun x h => R.loopless.irrefl x h.1⟩
private lemma copy_leaf_inj {N : ℕ} {G : SimpleGraph (Fin N)} {a : List ℕ}
    (c : (starForestL a).Copy G) (i : Fin a.length) :
    Function.Injective (fun l : Fin a[i] => c ⟨i, l.succ⟩) := fun _ _ heq =>
  Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective heq)).2)
private lemma copy_vert_inj {N : ℕ} {G : SimpleGraph (Fin N)} {a : List ℕ}
    (c : (starForestL a).Copy G) (i : Fin a.length) :
    Function.Injective (fun l : Fin (a[i] + 1) => c ⟨i, l⟩) := fun _ _ heq =>
  eq_of_heq (Sigma.ext_iff.mp (c.injective heq)).2
def starPackCap (b' : List ℕ) (V : ℕ) : ℕ :=
  ((Finset.range (b'.length + 1)).filter (fun j => (b'.drop (b'.length - j)).sum + j ≤ V)).sup id
lemma starPackCap_mem_spec (b' : List ℕ) (V : ℕ) :
    starPackCap b' V ≤ b'.length ∧
    (b'.drop (b'.length - starPackCap b' V)).sum + starPackCap b' V ≤ V := by
  set S := (Finset.range (b'.length + 1)).filter (fun j => (b'.drop (b'.length - j)).sum + j ≤ V)
  have h0 : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), by simp⟩
  have hne : S.Nonempty := ⟨0, h0⟩
  obtain ⟨m, hmS, hmsup⟩ := Finset.exists_mem_eq_sup S hne id
  have heq : starPackCap b' V = m := hmsup
  rw [heq]
  have hm := Finset.mem_filter.mp hmS
  exact ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hm.1), hm.2⟩
lemma starPackCap_ge_of_le {b' : List ℕ} {V j : ℕ} (hj : j ≤ b'.length)
    (hsum : (b'.drop (b'.length - j)).sum + j ≤ V) :
    j ≤ starPackCap b' V := by
  have hmem : j ∈ (Finset.range (b'.length + 1)).filter (fun k => (b'.drop (b'.length - k)).sum + k ≤ V) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), hsum⟩
  exact Finset.le_sup (f := id) hmem
lemma starPackCap_lt_of_not_fit {b' : List ℕ} (hb' : IsValidSeq b') {V : ℕ}
    (hnot : V < excessSum b' + 2 * b'.length) :
    starPackCap b' V < b'.length := by
  have ⟨hle, hsum⟩ := starPackCap_mem_spec b' V
  by_contra hge; push Not at hge
  have heq : starPackCap b' V = b'.length := le_antisymm hle hge
  rw [heq, Nat.sub_self, List.drop_zero] at hsum
  have hex : b'.sum = excessSum b' + b'.length := star_sum_eq_excessSum_add_len hb'.2.1
  omega
lemma starPackCap_3_bound {b' : List ℕ} (hb' : IsValidSeq b') (V : ℕ) :
    3 * starPackCap b' V ≤ V + (b'.length - countGe b' 2) := by
  set m := starPackCap b' V
  have ⟨hmle, hmsum⟩ := starPackCap_mem_spec b' V
  set tail := b'.drop (b'.length - m)
  have htlen : tail.length = m := by simp [tail]; omega
  have hge2 : m - (b'.length - countGe b' 2) ≤ countGe tail 2 := by
    have h1 := ns_countGe_drop_antitone hb'.2.2 (b'.length - m) 2
    change countGe tail 2 = countGe b' 2 - (b'.length - m) at h1
    omega
  have htsum : tail.length + countGe tail 2 ≤ tail.sum := by
    have h1 : tail.sum = ∑ i : Fin tail.length, tail[i] := by rw [← List.sum_ofFn]; simp
    have h2 : countGe tail 2 = (Finset.univ.filter (fun i : Fin tail.length => 2 ≤ tail[i])).card :=
      countGe_eq_card_fin tail 2
    rw [h1, h2]
    have hstep : ∀ i : Fin tail.length, 1 + (if 2 ≤ tail[i] then 1 else 0) ≤ tail[i] := fun i => by
      have hpos : 1 ≤ tail[i] := hb'.2.1 _ (List.mem_of_mem_drop (List.getElem_mem _))
      split_ifs <;> omega
    have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hstep i)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_univ, Fintype.card_fin, Finset.sum_boole, Nat.cast_id] at hs
    exact hs
  omega
theorem u43_m_obstruction {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)} {h : ℕ} (hh : 2 ≤ h)
    (ha'_h : 1 ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) h)
    (hnot : K_star.card < excessSum (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) +
      2 * (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    countGe a' h + b'.length ≤ starPackCap b' K_star.card + 1 + tauAB H (h - 1) 0 := by
  intro W₁ W₂ a' b' H
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  set m := starPackCap b' K_star.card
  have hb'_pos : 1 ≤ b'.length := by
    by_contra h0; push Not at h0
    have hnil : b' = [] := List.eq_nil_of_length_eq_zero (by omega)
    dsimp only [b', W₂, Ks₂] at hnil
    rw [hnil] at hnot; simp [excessSum] at hnot
  have hb'_val : IsValidSeq b' := isValidSeq_drop hb (W₂ + X.card) (by
    dsimp only [b'] at hb'_pos; rw [List.length_drop] at hb'_pos; omega)
  have hm_lt : m < b'.length := starPackCap_lt_of_not_fit hb'_val hnot
  by_contra hbig; push Not at hbig
  obtain ⟨U, hUcol, hUcard⟩ := exists_min_tauAB H (h - 1) 0
  have hHU_deg : ∀ v : Fin N, (deleteVertsEdges H U).degree v ≤ h - 1 := by
    obtain ⟨R₀, hR₀le, hR₀deg, hB₀deg⟩ := hUcol
    intro v
    have hB0 : (deleteVertsEdges H U) \ R₀ = ⊥ := by
      ext x y; simp only [bot_adj, iff_false]; intro hadj
      have hpos : 1 ≤ ((deleteVertsEdges H U) \ R₀).degree x := by
        rw [← ((deleteVertsEdges H U) \ R₀).card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset ..).mpr hadj⟩
      have := hB₀deg x; omega
    have hEq : deleteVertsEdges H U = R₀ := le_antisymm (fun x y hxy => by
      by_contra hn; have : ((deleteVertsEdges H U) \ R₀).Adj x y := ⟨hxy, hn⟩
      rw [hB0] at this; exact this) hR₀le
    rw [hEq]; exact hR₀deg v
  set uR := min U.card (countGe a' h - 1)
  obtain ⟨U_R, hUR_sub, hUR_card⟩ := Finset.exists_subset_card_eq (Nat.min_le_left U.card (countGe a' h - 1))
  set U_B := U \ U_R
  have hUB_card : U_B.card ≤ b'.length - 1 - m := by
    rw [Finset.card_sdiff_of_subset hUR_sub, hUR_card]
    omega
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => G.Adj x y ∧
        ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨
         (H.Adj x y ∧ ((x ∈ U_R ∨ y ∈ U_R) ∨ (x ∉ U ∧ y ∉ U))))
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
        rcases h2 with ⟨C, hC, hx, hy⟩ | ⟨hH, hU⟩
        · exact Or.inl ⟨C, hC, hy, hx⟩
        · exact Or.inr ⟨hH.symm, hU.elim (fun h => Or.inl h.symm) (fun h => Or.inr ⟨h.2, h.1⟩)⟩⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  have hRle : R ≤ G := fun _ _ h => h.1
  rcases hArr R hRle with hred | hblue
  · obtain ⟨c⟩ := hred
    let RK₁ := subGraphK R Ks₁
    let I_K₁ := Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin a[i], RK₁.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    let I_UR := Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin (a[i] + 1), c ⟨i, l⟩ ∈ U_R)
    have hIK₁_le : I_K₁.card ≤ W₁ := by
      convert star_absorb_le_half_sum (R_K := RK₁) c (fun _ _ h => h.2)
    have hIUR_le : I_UR.card ≤ U_R.card := stars_touching_le_card c U_R
    have hBig_sub : Finset.univ.filter (fun i : Fin a.length => h ≤ a[i]) ⊆ I_K₁ ∪ I_UR := by
      intro i hi
      have hhi : h ≤ a[i] := (Finset.mem_filter.mp hi).2
      by_contra hnot_mem
      have hnotK₁ : i ∉ I_K₁ := fun h1 => hnot_mem (Finset.mem_union_left _ h1)
      have hnotUR : i ∉ I_UR := fun h1 => hnot_mem (Finset.mem_union_right _ h1)
      have hsub : (Finset.univ : Finset (Fin a[i])).image (fun l => c ⟨i, l.succ⟩) ⊆
          (deleteVertsEdges H U).neighborFinset (c ⟨i, 0⟩) := by
        intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
        rw [mem_neighborFinset]
        have hRadj : R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
          c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
        rcases hRadj.2 with hK1 | ⟨hH, hU⟩
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hRadj, hK1⟩) hnotK₁
        · rcases hU with (hx | hy) | ⟨hx, hy⟩
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, hx⟩) hnotUR
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, hy⟩) hnotUR
          · exact ⟨hH, hx, hy⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (copy_leaf_inj c i),
          Finset.card_univ, Fintype.card_fin, (deleteVertsEdges H U).card_neighborFinset_eq_degree] at hcard
      have := hHU_deg (c ⟨i, 0⟩); omega
    have hcg_le : countGe a h ≤ W₁ + U_R.card := by
      rw [countGe_eq_card_fin]
      exact le_trans (Finset.card_le_card hBig_sub) (le_trans (Finset.card_union_le _ _) (by omega))
    have hcg_a' : countGe a' h = countGe a h - W₁ := ns_countGe_drop_antitone ha.2.2 W₁ h
    have ha'_h' : 1 ≤ countGe a' h := ha'_h
    have hUR_le : U_R.card ≤ countGe a' h - 1 := hUR_card ▸ Nat.min_le_right _ _
    omega
  · obtain ⟨c⟩ := hblue
    let B := G \ R
    let BK₂ : SimpleGraph (Fin N) :=
      { Adj := fun x y => B.Adj x y ∧ ∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K
        symm := ⟨fun _ _ ⟨h1, C, hC, hx, hy⟩ => ⟨h1.symm, C, hC, hy, hx⟩⟩
        loopless := ⟨fun x h => B.loopless.irrefl x h.1⟩ }
    let I_K₂ := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin b[i], BK₂.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    let I_XUB := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ X ∪ U_B)
    have hIK₂_le : I_K₂.card ≤ W₂ := by
      convert star_absorb_le_half_sum (R_K := BK₂) c (fun _ _ h => h.2)
    have hIXUB_le : I_XUB.card ≤ X.card + U_B.card :=
      le_trans (stars_touching_le_card c (X ∪ U_B)) (Finset.card_union_le X U_B)
    let J := Finset.univ \ (I_K₂ ∪ I_XUB)
    have hJ_in_K : ∀ i ∈ J, ∀ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ K_star := by
      intro i hi l
      have hnotK₂ : i ∉ I_K₂ := fun h1 => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ h1)
      have hnotXUB : i ∉ I_XUB := fun h1 => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ h1)
      have hedge_in_K : ∀ l' : Fin b[i], c ⟨i, 0⟩ ∈ K_star ∧ c ⟨i, l'.succ⟩ ∈ K_star := by
        intro l'
        have hBadj : B.Adj (c ⟨i, 0⟩) (c ⟨i, l'.succ⟩) :=
          c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l')
        rcases gapSplit_edge_cover hK hKs₁ hBadj.1 with h1 | h2 | h3 | h4 | h5
        · exact absurd ⟨hBadj.1, Or.inl h1⟩ hBadj.2
        · exact h2
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l', hBadj, h3⟩) hnotK₂
        · rcases h4 with hx | hy
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, Finset.mem_union_left _ hx⟩) hnotXUB
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l'.succ, Finset.mem_union_left _ hy⟩) hnotXUB
        ·
          by_cases hxU : c ⟨i, 0⟩ ∈ U
          · by_cases hxUR : c ⟨i, 0⟩ ∈ U_R
            · exact absurd ⟨hBadj.1, Or.inr ⟨h5, Or.inl (Or.inl hxUR)⟩⟩ hBadj.2
            · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, Finset.mem_union_right _
                (Finset.mem_sdiff.mpr ⟨hxU, hxUR⟩)⟩) hnotXUB
          · by_cases hyU : c ⟨i, l'.succ⟩ ∈ U
            · by_cases hyUR : c ⟨i, l'.succ⟩ ∈ U_R
              · exact absurd ⟨hBadj.1, Or.inr ⟨h5, Or.inl (Or.inr hyUR)⟩⟩ hBadj.2
              · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l'.succ, Finset.mem_union_right _
                  (Finset.mem_sdiff.mpr ⟨hyU, hyUR⟩)⟩) hnotXUB
            · exact absurd ⟨hBadj.1, Or.inr ⟨h5, Or.inr ⟨hxU, hyU⟩⟩⟩ hBadj.2
      by_cases hl0 : l = 0
      · subst hl0; exact (hedge_in_K ⟨0, isValidSeq_pos hb i⟩).1
      · have hpos : 0 < l.val := Fin.pos_of_ne_zero hl0
        have hl' : l = (⟨l.val - 1, by omega⟩ : Fin b[i]).succ := Fin.ext (by simp; omega)
        rw [hl']; exact (hedge_in_K ⟨l.val - 1, by omega⟩).2
    have hJ_sum_le : ∑ i ∈ J, (b[i] + 1) ≤ K_star.card := by
      let Vstar : Fin b.length → Finset (Fin N) := fun i => Finset.univ.image (fun l : Fin (b[i] + 1) => c ⟨i, l⟩)
      have hVsub : J.biUnion Vstar ⊆ K_star := by
        intro v hv; rcases Finset.mem_biUnion.mp hv with ⟨i, hiJ, hvi⟩
        rcases Finset.mem_image.mp hvi with ⟨l, _, rfl⟩
        exact hJ_in_K i hiJ l
      have hVdisj : (J : Set (Fin b.length)).PairwiseDisjoint Vstar := by
        intro i₁ _ i₂ _ hne
        change Disjoint (Vstar i₁) (Vstar i₂)
        rw [Finset.disjoint_left]; intro v h1 h2
        rcases Finset.mem_image.mp h1 with ⟨l₁, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨l₂, _, heq⟩
        exact hne (congrArg Sigma.fst (c.injective heq.symm))
      have hVcard : ∀ i, (Vstar i).card = b[i] + 1 := fun i => by
        dsimp only [Vstar]
        rw [Finset.card_image_of_injective _ (copy_vert_inj c i), Finset.card_univ, Fintype.card_fin]
      calc ∑ i ∈ J, (b[i] + 1) = ∑ i ∈ J, (Vstar i).card := Finset.sum_congr rfl (fun i _ => (hVcard i).symm)
        _ = (J.biUnion Vstar).card := (Finset.card_biUnion hVdisj).symm
        _ ≤ K_star.card := Finset.card_le_card hVsub
    have hJ_le_m : J.card ≤ m := by
      have htail := drop_tail_sum_le_sum_subset hb.2.2 J
      have hJle_b : J.card ≤ b.length := by simpa using Finset.card_le_univ J
      have hb'_len_eq : b'.length = b.length - (W₂ + X.card) := List.length_drop ..
      have hJle_b' : J.card ≤ b'.length := by
        by_contra hgt; push Not at hgt
        have htail_le : (b.drop (b.length - b'.length)).sum + b'.length ≤ (b.drop (b.length - J.card)).sum + J.card := by
          have hsum_le : (b.drop (b.length - b'.length)).sum ≤ (b.drop (b.length - J.card)).sum := by
            have heq : b.drop (b.length - J.card) =
                (b.drop (b.length - J.card)).take ((b.length - b'.length) - (b.length - J.card)) ++
                (b.drop (b.length - J.card)).drop ((b.length - b'.length) - (b.length - J.card)) :=
              (List.take_append_drop _ _).symm
            rw [List.drop_drop, show b.length - J.card + (b.length - b'.length - (b.length - J.card)) = b.length - b'.length by omega] at heq
            rw [heq, List.sum_append]; omega
          omega
        have hb'_eq : b.drop (b.length - b'.length) = b' := by
          change b.drop (b.length - b'.length) = b.drop (W₂ + X.card)
          congr 1; omega
        rw [hb'_eq] at htail_le
        have hsum_b' : b'.sum = excessSum b' + b'.length := star_sum_eq_excessSum_add_len hb'_val.2.1
        have hnot' : K_star.card < excessSum b' + 2 * b'.length := hnot
        have : ∑ i ∈ J, (b[i] + 1) = (∑ i ∈ J, b[i]) + J.card := by rw [Finset.sum_add_distrib]; simp
        omega
      have hdrop_eq : b'.drop (b'.length - J.card) = b.drop (b.length - J.card) := by
        change (b.drop (W₂ + X.card)).drop (b'.length - J.card) = b.drop (b.length - J.card)
        rw [List.drop_drop]; congr 1; omega
      refine starPackCap_ge_of_le hJle_b' ?_
      rw [hdrop_eq]
      have : ∑ i ∈ J, (b[i] + 1) = (∑ i ∈ J, b[i]) + J.card := by rw [Finset.sum_add_distrib]; simp
      omega
    have h1 : (I_K₂ ∪ I_XUB).card ≤ W₂ + X.card + U_B.card := le_trans (Finset.card_union_le _ _) (by omega)
    have h2 : J.card + (I_K₂ ∪ I_XUB).card = b.length := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (I_K₂ ∪ I_XUB))
      simpa [J] using this
    have hb'_len : b'.length = b.length - (W₂ + X.card) := List.length_drop ..
    omega
theorem lemma43_q_obstruction {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)} {bstar u v : ℕ}
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bstar)
    (hu : 2 ≤ u) (hv : 1 ≤ v)
    (hgt : gap2Q (K_star.card / 2) bstar u < countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) u)
    (hb'_v : 1 ≤ countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) v) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    countGe a' u + countGe b' v ≤ gap2Q (K_star.card / 2) bstar u + 1 + tauAB H (u - 1) (v - 1) := by
  intro W₁ W₂ a' b' H
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  set q := gap2Q (K_star.card / 2) bstar u
  by_contra hbig; push Not at hbig
  obtain ⟨U, hUcol, hUcard⟩ := exists_min_tauAB H (u - 1) (v - 1)
  obtain ⟨R₀, hR₀le, hR₀deg, hB₀deg⟩ := hUcol
  set B₀ := deleteVertsEdges H U \ R₀
  obtain ⟨U_R, hUR_sub, hUR_card⟩ := Finset.exists_subset_card_eq (Nat.min_le_left U.card (countGe a' u - 1 - q))
  set U_B := U \ U_R
  have hgt' : q < countGe a' u := hgt
  have hUB_card : U_B.card ≤ countGe b' v - 1 := by
    rw [Finset.card_sdiff_of_subset hUR_sub, hUR_card]; omega
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => G.Adj x y ∧
        ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_star ∧ y ∈ K_star) ∨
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
    let RK₁ := subGraphK R Ks₁
    let I_K₁ := Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin a[i], RK₁.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    let I_UR := Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin (a[i] + 1), c ⟨i, l⟩ ∈ U_R)
    have hIK₁_le : I_K₁.card ≤ W₁ := by
      convert star_absorb_le_half_sum (R_K := RK₁) c (fun _ _ h => h.2)
    have hIUR_le : I_UR.card ≤ U_R.card := stars_touching_le_card c U_R
    let Big := Finset.univ.filter (fun i : Fin a.length => u ≤ a[i])
    let J := Big \ (I_K₁ ∪ I_UR)
    have hJ_ctr : ∀ i ∈ J, c ⟨i, 0⟩ ∈ K_star := by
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
        rcases hRadj.2 with hK1 | hKst | ⟨_, hUR⟩ | hR0
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hRadj, hK1⟩) hnotK₁
        · exact absurd hKst.1 hnotK
        · rcases hUR with hx | hy
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, hx⟩) hnotUR
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, hy⟩) hnotUR
        · exact hR0
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (copy_leaf_inj c i),
          Finset.card_univ, Fintype.card_fin, R₀.card_neighborFinset_eq_degree] at hc
      have := hR₀deg (c ⟨i, 0⟩); omega
    let V_in : Fin a.length → Finset (Fin N) := fun i =>
      insert (c ⟨i, 0⟩) (((Finset.univ : Finset (Fin a[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K_star)).image (fun l => c ⟨i, l.succ⟩))
    let E_out : Fin a.length → Finset (Fin N) := fun i =>
      ((Finset.univ : Finset (Fin a[i])).filter (fun l => c ⟨i, l.succ⟩ ∉ K_star)).image (fun l => c ⟨i, l.succ⟩)
    have hJ_card_bound : (u + 1) * J.card ≤ K_star.card + bstar := by
      have hVin_sub : J.biUnion V_in ⊆ K_star := by
        intro x hx; rcases Finset.mem_biUnion.mp hx with ⟨i, hiJ, hxi⟩
        rcases Finset.mem_insert.mp hxi with rfl | h2
        · exact hJ_ctr i hiJ
        · rcases Finset.mem_image.mp h2 with ⟨l, hl, rfl⟩; exact (Finset.mem_filter.mp hl).2
      have hVin_disj : (J : Set (Fin a.length)).PairwiseDisjoint V_in := by
        intro i₁ _ i₂ _ hne
        change Disjoint (V_in i₁) (V_in i₂)
        rw [Finset.disjoint_left]; intro x h1 h2
        have hg : ∀ i, x ∈ V_in i → ∃ l : Fin (a[i] + 1), c ⟨i, l⟩ = x := fun i hx => by
          rcases Finset.mem_insert.mp hx with rfl | h'
          · exact ⟨0, rfl⟩
          · rcases Finset.mem_image.mp h' with ⟨l, _, rfl⟩; exact ⟨l.succ, rfl⟩
        obtain ⟨l₁, hl₁⟩ := hg i₁ h1; obtain ⟨l₂, hl₂⟩ := hg i₂ h2
        exact hne (congrArg Sigma.fst (c.injective (hl₁.trans hl₂.symm)))
      have hEout_le : ∀ i ∈ J, (E_out i).card ≤ (delIntEdgesList G Ks).degree (c ⟨i, 0⟩) := by
        intro i hiJ
        have hnotK₁ : i ∉ I_K₁ := fun h1 => (Finset.mem_sdiff.mp hiJ).2 (Finset.mem_union_left _ h1)
        have hnotUR : i ∉ I_UR := fun h1 => (Finset.mem_sdiff.mp hiJ).2 (Finset.mem_union_right _ h1)
        rw [← (delIntEdgesList G Ks).card_neighborFinset_eq_degree]
        refine Finset.card_le_card (fun w hw => ?_)
        rcases Finset.mem_image.mp hw with ⟨l, hl, rfl⟩
        rw [mem_neighborFinset]
        have hRadj : R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
          c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
        rcases hRadj.2 with hK1 | hKst | ⟨hH, _⟩ | hR0
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hRadj, hK1⟩) hnotK₁
        · exact absurd hKst.2 (Finset.mem_filter.mp hl).2
        · exact (deleteVertsEdges_le _ _) hH
        · exact (deleteVertsEdges_le _ _) ((deleteVertsEdges_le _ _) (hR₀le hR0))
      have hsum_in : ∑ i ∈ J, (V_in i).card ≤ K_star.card := by
        rw [← Finset.card_biUnion hVin_disj]; exact Finset.card_le_card hVin_sub
      have hsum_out : ∑ i ∈ J, (E_out i).card ≤ bstar := by
        calc ∑ i ∈ J, (E_out i).card
            ≤ ∑ i ∈ J, (delIntEdgesList G Ks).degree (c ⟨i, 0⟩) := Finset.sum_le_sum hEout_le
          _ = ∑ x ∈ J.image (fun i => c ⟨i, 0⟩), (delIntEdgesList G Ks).degree x := by
              rw [Finset.sum_image (f := fun x => (delIntEdgesList G Ks).degree x) (g := fun i : Fin a.length => c ⟨i, 0⟩)
                (fun i₁ _ i₂ _ h => congrArg Sigma.fst (c.injective h))]
          _ ≤ ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x :=
              Finset.sum_le_sum_of_subset (fun x hx => by
                rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩; exact hJ_ctr i hi)
          _ ≤ bstar := hbstar
      have hper_star : ∀ i ∈ J, u + 1 ≤ (V_in i).card + (E_out i).card := by
        intro i hiJ
        have hBig := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hiJ).1).2
        have hnot0 : c ⟨i, 0⟩ ∉ ((Finset.univ : Finset (Fin a[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K_star)).image (fun l => c ⟨i, l.succ⟩) := by
          intro hm; rcases Finset.mem_image.mp hm with ⟨l, _, heq⟩
          have h2 := eq_of_heq (Sigma.ext_iff.mp (c.injective heq)).2
          simp [Fin.ext_iff] at h2
        have hVc : (V_in i).card = 1 + ((Finset.univ : Finset (Fin a[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K_star)).card := by
          dsimp only [V_in]; rw [Finset.card_insert_of_notMem hnot0, Finset.card_image_of_injective _ (copy_leaf_inj c i)]
          omega
        have hEc : (E_out i).card = ((Finset.univ : Finset (Fin a[i])).filter (fun l => c ⟨i, l.succ⟩ ∉ K_star)).card := by
          dsimp only [E_out]; rw [Finset.card_image_of_injective _ (copy_leaf_inj c i)]
        have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin a[i])))
          (p := fun l => c ⟨i, l.succ⟩ ∈ K_star)
        rw [Finset.card_univ, Fintype.card_fin] at hpart
        omega
      calc (u + 1) * J.card = ∑ _i ∈ J, (u + 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ i ∈ J, ((V_in i).card + (E_out i).card) := Finset.sum_le_sum hper_star
        _ = (∑ i ∈ J, (V_in i).card) + ∑ i ∈ J, (E_out i).card := Finset.sum_add_distrib
        _ ≤ K_star.card + bstar := Nat.add_le_add hsum_in hsum_out
    have hJ_le_q : J.card ≤ q := by
      dsimp only [q, gap2Q]
      rw [Nat.le_div_iff_mul_le (by omega : 0 < u + 1)]
      have hKcard : K_star.card ≤ 2 * (K_star.card / 2) + 1 := by omega
      have hcomm : J.card * (u + 1) = (u + 1) * J.card := mul_comm _ _
      omega
    have hBig_le : Big.card ≤ J.card + I_K₁.card + I_UR.card := by
      have h1 : Big ⊆ J ∪ (I_K₁ ∪ I_UR) := fun i hi => by
        by_cases h : i ∈ I_K₁ ∪ I_UR; exact Finset.mem_union_right _ h; exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi, h⟩)
      have h2 := le_trans (Finset.card_le_card h1) (Finset.card_union_le _ _)
      have h3 := Finset.card_union_le I_K₁ I_UR
      omega
    have hBig_eq : Big.card = countGe a u := (countGe_eq_card_fin a u).symm
    have hcg_a' : countGe a' u = countGe a u - W₁ := ns_countGe_drop_antitone ha.2.2 W₁ u
    have hUR_le : U_R.card ≤ countGe a' u - 1 - q := hUR_card ▸ Nat.min_le_right _ _
    omega
  · obtain ⟨c⟩ := hblue
    let B := G \ R
    let BK₂ : SimpleGraph (Fin N) :=
      { Adj := fun x y => B.Adj x y ∧ ∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K
        symm := ⟨fun _ _ ⟨h1, C, hC, hx, hy⟩ => ⟨h1.symm, C, hC, hy, hx⟩⟩
        loopless := ⟨fun x h => B.loopless.irrefl x h.1⟩ }
    let I_K₂ := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin b[i], BK₂.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    let I_XUB := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ X ∪ U_B)
    have hIK₂_le : I_K₂.card ≤ W₂ := by
      convert star_absorb_le_half_sum (R_K := BK₂) c (fun _ _ h => h.2)
    have hIXUB_le : I_XUB.card ≤ X.card + U_B.card :=
      le_trans (stars_touching_le_card c (X ∪ U_B)) (Finset.card_union_le X U_B)
    have hBig_sub : Finset.univ.filter (fun i : Fin b.length => v ≤ b[i]) ⊆ I_K₂ ∪ I_XUB := by
      intro i hi
      have hvi : v ≤ b[i] := (Finset.mem_filter.mp hi).2
      by_contra hnot_mem
      have hnotK₂ : i ∉ I_K₂ := fun h1 => hnot_mem (Finset.mem_union_left _ h1)
      have hnotXUB : i ∉ I_XUB := fun h1 => hnot_mem (Finset.mem_union_right _ h1)
      have hsub : (Finset.univ : Finset (Fin b[i])).image (fun l => c ⟨i, l.succ⟩) ⊆
          B₀.neighborFinset (c ⟨i, 0⟩) := by
        intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
        rw [mem_neighborFinset]
        have hBadj : B.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
          c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
        rcases gapSplit_edge_cover hK hKs₁ hBadj.1 with h1 | h2 | h3 | h4 | h5
        · exact absurd ⟨hBadj.1, Or.inl h1⟩ hBadj.2
        · exact absurd ⟨hBadj.1, Or.inr (Or.inl h2)⟩ hBadj.2
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hBadj, h3⟩) hnotK₂
        · rcases h4 with hx | hy
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, Finset.mem_union_left _ hx⟩) hnotXUB
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, Finset.mem_union_left _ hy⟩) hnotXUB
        · have hxNotU : c ⟨i, 0⟩ ∉ U := fun hxU => by
            by_cases hxUR : c ⟨i, 0⟩ ∈ U_R
            · exact hBadj.2 ⟨hBadj.1, Or.inr (Or.inr (Or.inl ⟨h5, Or.inl hxUR⟩))⟩
            · exact hnotXUB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxU, hxUR⟩)⟩)
          have hyNotU : c ⟨i, l.succ⟩ ∉ U := fun hyU => by
            by_cases hyUR : c ⟨i, l.succ⟩ ∈ U_R
            · exact hBadj.2 ⟨hBadj.1, Or.inr (Or.inr (Or.inl ⟨h5, Or.inr hyUR⟩))⟩
            · exact hnotXUB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hyU, hyUR⟩)⟩)
          have hnotR0 : ¬ R₀.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := fun hR0 =>
            hBadj.2 ⟨hBadj.1, Or.inr (Or.inr (Or.inr hR0))⟩
          exact ⟨⟨h5, hxNotU, hyNotU⟩, hnotR0⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (copy_leaf_inj c i),
          Finset.card_univ, Fintype.card_fin, B₀.card_neighborFinset_eq_degree] at hc
      have := hB₀deg (c ⟨i, 0⟩); omega
    have hcg_le : countGe b v ≤ W₂ + X.card + U_B.card := by
      rw [countGe_eq_card_fin]
      exact le_trans (Finset.card_le_card hBig_sub) (le_trans (Finset.card_union_le _ _) (by omega))
    have hcg_b' : countGe b' v = countGe b v - (W₂ + X.card) := ns_countGe_drop_antitone hb.2.2 (W₂ + X.card) v
    have hbv_pos : 1 ≤ countGe b' v := hb'_v
    omega
theorem iso_tau_bound {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)} {h : ℕ} (hh : 2 ≤ h)
    (ha'_pos : 1 ≤ (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (hfit : excessSum (a.drop (∑ K ∈ Ks₁, K.card / 2)) + 2 * (a.drop (∑ K ∈ Ks₁, K.card / 2)).length ≤ K_star.card) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    let p_a := K_star.card + 1 - (excessSum a' + 2 * a'.length)
    countGe b' h ≤ p_a + tauAB H 0 (h - 1) := by
  intro W₁ W₂ a' b' H p_a
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  obtain ⟨V_h, hVcol, hVcard⟩ := exists_min_tauAB H 0 (h - 1)
  have hHV_deg : ∀ v : Fin N, (deleteVertsEdges H V_h).degree v ≤ h - 1 := by
    obtain ⟨R₀, _, hR₀deg, hB₀deg⟩ := hVcol
    intro v
    have hR0 : R₀ = ⊥ := by
      ext x y; simp only [bot_adj, iff_false]; intro hadj
      have hpos : 1 ≤ R₀.degree x := by
        rw [← R₀.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset ..).mpr hadj⟩
      have := hR₀deg x; omega
    subst hR0
    have hsub : (deleteVertsEdges H V_h).neighborFinset v ⊆ (deleteVertsEdges H V_h \ ⊥).neighborFinset v :=
      fun w hw => by rw [mem_neighborFinset, sdiff_adj]; exact ⟨(mem_neighborFinset ..).mp hw, by simp⟩
    calc (deleteVertsEdges H V_h).degree v = ((deleteVertsEdges H V_h).neighborFinset v).card :=
            ((deleteVertsEdges H V_h).card_neighborFinset_eq_degree v).symm
      _ ≤ ((deleteVertsEdges H V_h \ ⊥).neighborFinset v).card := Finset.card_le_card hsub
      _ = (deleteVertsEdges H V_h \ ⊥).degree v := (deleteVertsEdges H V_h \ ⊥).card_neighborFinset_eq_degree v
      _ ≤ h - 1 := hB₀deg v
  set u := min K_star.card p_a
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq (Nat.min_le_left K_star.card p_a)
  set K' := K_star \ U
  have hK'card : K'.card = K_star.card - u := by rw [Finset.card_sdiff_of_subset hUsub, hUcard]
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => G.Adj x y ∧ ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K' ∧ y ∈ K'))
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨K, hK, hx, hy⟩ => Or.inl ⟨K, hK, hy, hx⟩) (fun ⟨hx, hy⟩ => Or.inr ⟨hy, hx⟩)⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  have hRle : R ≤ G := fun _ _ h => h.1
  rcases hArr R hRle with hred | hblue
  · obtain ⟨c⟩ := hred
    exfalso
    have h := (red_Kstar_HR_edge_bounds (R := R) (H_R := ⊥) (Ks₁ := Ks₁) (K_star := K')
      (fun x y hxy => by rcases hxy.2 with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inl h2)) ha c).2
      (fun v => by simp)
    have hb0 : bdryEdgeCount (⊥ : SimpleGraph (Fin N)) K' = 0 := by unfold bdryEdgeCount; simp
    have he0 : (⊥ : SimpleGraph (Fin N)).edgeSet.ncard = 0 := by simp
    simp only [hb0, he0, mul_zero, add_zero, Nat.sub_zero] at h
    have h' : excessSum a' + 2 * a'.length ≤ K'.card := h
    have ha'_p : 1 ≤ a'.length := ha'_pos
    have hfit' : excessSum a' + 2 * a'.length ≤ K_star.card := hfit
    have hp_leK : p_a ≤ K_star.card := by dsimp only [p_a]; omega
    have hu_eq : u = p_a := min_eq_right hp_leK
    dsimp only [p_a] at hK'card hu_eq
    omega
  · obtain ⟨c⟩ := hblue
    let B := G \ R
    let BK₂ : SimpleGraph (Fin N) :=
      { Adj := fun x y => B.Adj x y ∧ ∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K
        symm := ⟨fun _ _ ⟨h1, C, hC, hx, hy⟩ => ⟨h1.symm, C, hC, hy, hx⟩⟩
        loopless := ⟨fun x h => B.loopless.irrefl x h.1⟩ }
    let I_K₂ := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin b[i], BK₂.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    let I_S := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ X ∪ U ∪ V_h)
    have hIK₂_le : I_K₂.card ≤ W₂ := by
      convert star_absorb_le_half_sum (R_K := BK₂) c (fun _ _ h => h.2)
    have hIS_le : I_S.card ≤ X.card + u + V_h.card := by
      have h1 : I_S.card ≤ (X ∪ U ∪ V_h).card := stars_touching_le_card c (X ∪ U ∪ V_h)
      have h2 := Finset.card_union_le (X ∪ U) V_h
      have h3 := Finset.card_union_le X U
      omega
    have hBig_sub : Finset.univ.filter (fun i : Fin b.length => h ≤ b[i]) ⊆ I_K₂ ∪ I_S := by
      intro i hi
      have hhi : h ≤ b[i] := (Finset.mem_filter.mp hi).2
      by_contra hnot_mem
      have hnotK₂ : i ∉ I_K₂ := fun h1 => hnot_mem (Finset.mem_union_left _ h1)
      have hnotS : i ∉ I_S := fun h1 => hnot_mem (Finset.mem_union_right _ h1)
      have hsub : (Finset.univ : Finset (Fin b[i])).image (fun l => c ⟨i, l.succ⟩) ⊆
          (deleteVertsEdges H V_h).neighborFinset (c ⟨i, 0⟩) := by
        intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
        rw [mem_neighborFinset]
        have hBadj : B.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
          c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
        rcases gapSplit_edge_cover hK hKs₁ hBadj.1 with h1 | h2 | h3 | h4 | h5
        · exact absurd ⟨hBadj.1, Or.inl h1⟩ hBadj.2
        · have hxNotU : c ⟨i, 0⟩ ∉ U := fun hx => hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, Finset.mem_union_left _ (Finset.mem_union_right _ hx)⟩)
          have hyNotU : c ⟨i, l.succ⟩ ∉ U := fun hy => hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, Finset.mem_union_left _ (Finset.mem_union_right _ hy)⟩)
          exact absurd ⟨hBadj.1, Or.inr ⟨Finset.mem_sdiff.mpr ⟨h2.1, hxNotU⟩, Finset.mem_sdiff.mpr ⟨h2.2, hyNotU⟩⟩⟩ hBadj.2
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hBadj, h3⟩) hnotK₂
        · rcases h4 with hx | hy
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, Finset.mem_union_left _ (Finset.mem_union_left _ hx)⟩) hnotS
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, Finset.mem_union_left _ (Finset.mem_union_left _ hy)⟩) hnotS
        · have hxNotV : c ⟨i, 0⟩ ∉ V_h := fun hx => hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, Finset.mem_union_right _ hx⟩)
          have hyNotV : c ⟨i, l.succ⟩ ∉ V_h := fun hy => hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, Finset.mem_union_right _ hy⟩)
          exact ⟨h5, hxNotV, hyNotV⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (copy_leaf_inj c i),
          Finset.card_univ, Fintype.card_fin, (deleteVertsEdges H V_h).card_neighborFinset_eq_degree] at hc
      have := hHV_deg (c ⟨i, 0⟩); omega
    have hcg_le : countGe b h ≤ W₂ + X.card + u + V_h.card := by
      rw [countGe_eq_card_fin]
      exact le_trans (Finset.card_le_card hBig_sub) (le_trans (Finset.card_union_le _ _) (by omega))
    have hcg_b' : countGe b' h = countGe b h - (W₂ + X.card) := ns_countGe_drop_antitone hb.2.2 (W₂ + X.card) h
    have hu_le : u ≤ p_a := Nat.min_le_right _ _
    omega
set_option maxHeartbeats 400000 in
private lemma zero_bstar_mega_blue_pack {N : ℕ} {G : SimpleGraph (Fin N)}
    {b : List ℕ} (hb : IsValidSeq b)
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X U_B : Finset (Fin N)} {r : ℕ}
    {R : SimpleGraph (Fin N)}
    (hR_def : ∀ x y, R.Adj x y ↔ G.Adj x y ∧
      ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U_B).Adj x y))
    (c : (starForestL b).Copy (G \ R)) :
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    let M_def := ∑ h ∈ Finset.Icc 2 r, (countGe b' h - tauAB H 0 (h - 1))
    2 * (b'.length - U_B.card) + M_def ≤ K_star.card := by
  intro W₂ b' H M_def
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  let B := G \ R
  let BK₂ : SimpleGraph (Fin N) :=
    { Adj := fun x y => B.Adj x y ∧ ∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K
      symm := ⟨fun _ _ ⟨h1, C, hC, hx, hy⟩ => ⟨h1.symm, C, hC, hy, hx⟩⟩
      loopless := ⟨fun x h => B.loopless.irrefl x h.1⟩ }
  let I_K₂ := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin b[i], BK₂.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
  let I_X := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ X)
  have hIK₂_le : I_K₂.card ≤ W₂ := by convert star_absorb_le_half_sum (R_K := BK₂) c (fun _ _ h => h.2)
  have hIX_le : I_X.card ≤ X.card := stars_touching_le_card c X
  let I_rem := Finset.univ \ (I_K₂ ∪ I_X)
  have hIrem_card : b'.length ≤ I_rem.card := by
    have h1 : (I_K₂ ∪ I_X).card ≤ W₂ + X.card := le_trans (Finset.card_union_le _ _) (by omega)
    have h2 : I_rem.card + (I_K₂ ∪ I_X).card = b.length := by
      simpa [I_rem] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (I_K₂ ∪ I_X))
    rw [List.length_drop]; omega
  have hIrem_edge : ∀ i ∈ I_rem, ∀ l : Fin b[i],
      (c ⟨i, 0⟩ ∈ K_star ∧ c ⟨i, l.succ⟩ ∈ K_star) ∨ H.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := by
    intro i hi l
    have hnotK₂ : i ∉ I_K₂ := fun h1 => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ h1)
    have hnotX : i ∉ I_X := fun h1 => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ h1)
    have hBadj : B.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
      c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun s => b[s]) i l)
    rcases gapSplit_edge_cover hK hKs₁ hBadj.1 with h1 | h2 | h3 | h4 | h5
    · exact absurd ((hR_def _ _).mpr ⟨hBadj.1, Or.inl h1⟩) hBadj.2
    · exact Or.inl h2
    · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hBadj, h3⟩) hnotK₂
    · rcases h4 with hx | hy
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, hx⟩) hnotX
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, hy⟩) hnotX
    · exact Or.inr h5
  let J_U := I_rem.filter (fun i => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ U_B)
  let J_K := I_rem \ J_U
  have hJU_le : J_U.card ≤ U_B.card := by
    have hsub : J_U ⊆ Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ U_B) :=
      fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    exact le_trans (Finset.card_le_card hsub) (stars_touching_le_card c U_B)
  have hJK_ge : b'.length - U_B.card ≤ J_K.card := by
    have hpart : J_K.card + J_U.card = I_rem.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    omega
  have hJK_in_K : ∀ i ∈ J_K, ∀ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ K_star := by
    intro i hi l
    have hi_rem : i ∈ I_rem := (Finset.mem_sdiff.mp hi).1
    have hnotU : ∀ l' : Fin (b[i] + 1), c ⟨i, l'⟩ ∉ U_B := fun l' hmem =>
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨hi_rem, l', hmem⟩)
    have hedgeK : ∀ l' : Fin b[i], c ⟨i, 0⟩ ∈ K_star ∧ c ⟨i, l'.succ⟩ ∈ K_star := fun l' => by
      rcases hIrem_edge i hi_rem l' with hK2 | hH
      · exact hK2
      · exfalso
        have hBadj : B.Adj (c ⟨i, 0⟩) (c ⟨i, l'.succ⟩) :=
          c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun s => b[s]) i l')
        exact hBadj.2 ((hR_def _ _).mpr ⟨hBadj.1, Or.inr ⟨hH, hnotU 0, hnotU l'.succ⟩⟩)
    by_cases hl0 : l = 0
    · subst hl0; exact (hedgeK ⟨0, isValidSeq_pos hb i⟩).1
    · have hpos : 0 < l.val := Fin.pos_of_ne_zero hl0
      have hl' : l = (⟨l.val - 1, by omega⟩ : Fin b[i]).succ := Fin.ext (by simp; omega)
      rw [hl']; exact (hedgeK ⟨l.val - 1, by omega⟩).2
  let J_U_in := J_U.filter (fun i => c ⟨i, 0⟩ ∈ K_star)
  let J_U_out := J_U.filter (fun i => c ⟨i, 0⟩ ∉ K_star)
  let e_out : Fin b.length → ℕ := fun i =>
    ((Finset.univ : Finset (Fin b[i])).filter (fun l => c ⟨i, l.succ⟩ ∉ K_star)).card
  let k_in : Fin b.length → ℕ := fun i =>
    ((Finset.univ : Finset (Fin b[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K_star)).card
  have hke_sum : ∀ i, k_in i + e_out i = b[i] := fun i => by
    dsimp only [k_in, e_out]
    simpa using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin b[i])))
      (p := fun l => c ⟨i, l.succ⟩ ∈ K_star)
  have hH_tau_ge : ∀ h ∈ Finset.Icc 2 r,
      (J_U_out.filter (fun i => h ≤ b[i])).card + (J_U_in.filter (fun i => h ≤ e_out i)).card ≤
        tauAB H 0 (h - 1) := by
    intro h hh
    have hh2 : 2 ≤ h := (Finset.mem_Icc.mp hh).1
    obtain ⟨V_h, hVcol, hVcard⟩ := exists_min_tauAB H 0 (h - 1)
    have hHV_deg : ∀ v : Fin N, (deleteVertsEdges H V_h).degree v ≤ h - 1 := by
      obtain ⟨R₀, _, hR₀deg, hB₀deg⟩ := hVcol
      intro v
      have hR0 : R₀ = ⊥ := by
        ext x y; simp only [bot_adj, iff_false]; intro hadj
        have hpos : 1 ≤ R₀.degree x := by
          rw [← R₀.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset ..).mpr hadj⟩
        have := hR₀deg x; omega
      subst hR0
      have hsub : (deleteVertsEdges H V_h).neighborFinset v ⊆ (deleteVertsEdges H V_h \ ⊥).neighborFinset v :=
        fun w hw => by rw [mem_neighborFinset, sdiff_adj]; exact ⟨(mem_neighborFinset ..).mp hw, by simp⟩
      calc (deleteVertsEdges H V_h).degree v = ((deleteVertsEdges H V_h).neighborFinset v).card :=
              ((deleteVertsEdges H V_h).card_neighborFinset_eq_degree v).symm
        _ ≤ ((deleteVertsEdges H V_h \ ⊥).neighborFinset v).card := Finset.card_le_card hsub
        _ = (deleteVertsEdges H V_h \ ⊥).degree v := (deleteVertsEdges H V_h \ ⊥).card_neighborFinset_eq_degree v
        _ ≤ h - 1 := hB₀deg v
    let S_h := J_U_out.filter (fun i => h ≤ b[i]) ∪ J_U_in.filter (fun i => h ≤ e_out i)
    have hdisj_io : Disjoint (J_U_out.filter (fun i => h ≤ b[i])) (J_U_in.filter (fun i => h ≤ e_out i)) :=
      Finset.disjoint_left.mpr (fun i h1 h2 =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2)
    have hSh_sub : S_h ⊆ Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ V_h) := by
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hnoV; push Not at hnoV
      rcases Finset.mem_union.mp hi with hout | hin
      · have hi_rem : i ∈ I_rem := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hout).1).1).1
        have hnotK : c ⟨i, 0⟩ ∉ K_star := (Finset.mem_filter.mp (Finset.mem_filter.mp hout).1).2
        have hbi : h ≤ b[i] := (Finset.mem_filter.mp hout).2
        have hsub : (Finset.univ : Finset (Fin b[i])).image (fun l => c ⟨i, l.succ⟩) ⊆
            (deleteVertsEdges H V_h).neighborFinset (c ⟨i, 0⟩) := by
          intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
          rw [mem_neighborFinset]
          rcases hIrem_edge i hi_rem l with hK2 | hH
          · exact absurd hK2.1 hnotK
          · exact ⟨hH, hnoV 0, hnoV l.succ⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ (copy_leaf_inj c i),
            Finset.card_univ, Fintype.card_fin, (deleteVertsEdges H V_h).card_neighborFinset_eq_degree] at hc
        have := hHV_deg (c ⟨i, 0⟩); omega
      · have hi_rem : i ∈ I_rem := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hin).1).1).1
        have hei : h ≤ e_out i := (Finset.mem_filter.mp hin).2
        have hsub : ((Finset.univ : Finset (Fin b[i])).filter (fun l => c ⟨i, l.succ⟩ ∉ K_star)).image (fun l => c ⟨i, l.succ⟩) ⊆
            (deleteVertsEdges H V_h).neighborFinset (c ⟨i, 0⟩) := by
          intro w hw; rcases Finset.mem_image.mp hw with ⟨l, hl, rfl⟩
          rw [mem_neighborFinset]
          rcases hIrem_edge i hi_rem l with hK2 | hH
          · exact absurd hK2.2 (Finset.mem_filter.mp hl).2
          · exact ⟨hH, hnoV 0, hnoV l.succ⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ (copy_leaf_inj c i),
            (deleteVertsEdges H V_h).card_neighborFinset_eq_degree] at hc
        have := hHV_deg (c ⟨i, 0⟩); dsimp only [e_out] at hei; omega
    calc (J_U_out.filter (fun i => h ≤ b[i])).card + (J_U_in.filter (fun i => h ≤ e_out i)).card
        = S_h.card := (Finset.card_union_of_disjoint hdisj_io).symm
      _ ≤ V_h.card := le_trans (Finset.card_le_card hSh_sub) (stars_touching_le_card c V_h)
      _ = tauAB H 0 (h - 1) := hVcard
  have hMdef_le : M_def ≤ (∑ i ∈ J_K, (b[i] - 1)) + ∑ i ∈ J_U_in, k_in i := by
    have hper_h : ∀ h ∈ Finset.Icc 2 r,
        countGe b' h - tauAB H 0 (h - 1) ≤
          (J_K.filter (fun i => h ≤ b[i])).card + (J_U_in.filter (fun i => e_out i < h ∧ h ≤ b[i])).card := by
      intro h hh
      have hcg : countGe b' h ≤ (I_rem.filter (fun i => h ≤ b[i])).card :=
        countGe_drop_le_subset_filter hb.2.2 (by rw [← List.length_drop]; exact hIrem_card) h
      have hpart1 : (I_rem.filter (fun i => h ≤ b[i])).card =
          (J_K.filter (fun i => h ≤ b[i])).card + (J_U.filter (fun i => h ≤ b[i])).card := by
        have hU : I_rem.filter (fun i => h ≤ b[i]) = J_K.filter (fun i => h ≤ b[i]) ∪ J_U.filter (fun i => h ≤ b[i]) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨hi, hb'⟩
            by_cases hU : i ∈ J_U
            · exact Or.inr ⟨hU, hb'⟩
            · exact Or.inl ⟨Finset.mem_sdiff.mpr ⟨hi, hU⟩, hb'⟩
          · rintro (⟨hi, hb'⟩ | ⟨hi, hb'⟩)
            · exact ⟨(Finset.mem_sdiff.mp hi).1, hb'⟩
            · exact ⟨(Finset.mem_filter.mp hi).1, hb'⟩
        have hd : Disjoint (J_K.filter (fun i => h ≤ b[i])) (J_U.filter (fun i => h ≤ b[i])) :=
          Finset.disjoint_left.mpr (fun i h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1)
        rw [hU, Finset.card_union_of_disjoint hd]
      have hpart2 : (J_U.filter (fun i => h ≤ b[i])).card =
          (J_U_in.filter (fun i => h ≤ b[i])).card + (J_U_out.filter (fun i => h ≤ b[i])).card := by
        have hU : J_U.filter (fun i => h ≤ b[i]) = J_U_in.filter (fun i => h ≤ b[i]) ∪ J_U_out.filter (fun i => h ≤ b[i]) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨hi, hb'⟩
            by_cases hK : c ⟨i, 0⟩ ∈ K_star
            · exact Or.inl ⟨Finset.mem_filter.mpr ⟨hi, hK⟩, hb'⟩
            · exact Or.inr ⟨Finset.mem_filter.mpr ⟨hi, hK⟩, hb'⟩
          · rintro (⟨hi, hb'⟩ | ⟨hi, hb'⟩)
            · exact ⟨(Finset.mem_filter.mp hi).1, hb'⟩
            · exact ⟨(Finset.mem_filter.mp hi).1, hb'⟩
        have hd : Disjoint (J_U_in.filter (fun i => h ≤ b[i])) (J_U_out.filter (fun i => h ≤ b[i])) :=
          Finset.disjoint_left.mpr (fun i h1 h2 =>
            (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2)
        rw [hU, Finset.card_union_of_disjoint hd]
      have hpart3 : (J_U_in.filter (fun i => h ≤ b[i])).card =
          (J_U_in.filter (fun i => h ≤ e_out i)).card + (J_U_in.filter (fun i => e_out i < h ∧ h ≤ b[i])).card := by
        have hU : J_U_in.filter (fun i => h ≤ b[i]) =
            J_U_in.filter (fun i => h ≤ e_out i) ∪ J_U_in.filter (fun i => e_out i < h ∧ h ≤ b[i]) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_union]
          have := hke_sum i
          constructor
          · rintro ⟨hi, hb'⟩
            by_cases h1 : h ≤ e_out i
            · exact Or.inl ⟨hi, h1⟩
            · exact Or.inr ⟨hi, by omega, hb'⟩
          · rintro (⟨hi, h1⟩ | ⟨hi, _, hb'⟩)
            · exact ⟨hi, by omega⟩
            · exact ⟨hi, hb'⟩
        have hd : Disjoint (J_U_in.filter (fun i => h ≤ e_out i)) (J_U_in.filter (fun i => e_out i < h ∧ h ≤ b[i])) :=
          Finset.disjoint_left.mpr (fun i h1 h2 => by
            have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega)
        rw [hU, Finset.card_union_of_disjoint hd]
      have htau := hH_tau_ge h hh
      omega
    calc M_def ≤ ∑ h ∈ Finset.Icc 2 r, ((J_K.filter (fun i => h ≤ b[i])).card +
            (J_U_in.filter (fun i => e_out i < h ∧ h ≤ b[i])).card) := Finset.sum_le_sum hper_h
      _ = (∑ h ∈ Finset.Icc 2 r, (J_K.filter (fun i => h ≤ b[i])).card) +
          (∑ h ∈ Finset.Icc 2 r, (J_U_in.filter (fun i => e_out i < h ∧ h ≤ b[i])).card) := Finset.sum_add_distrib
      _ ≤ (∑ i ∈ J_K, (b[i] - 1)) + ∑ i ∈ J_U_in, k_in i := by
          refine Nat.add_le_add ?_ ?_
          · simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
            refine Finset.sum_le_sum (fun i _ => ?_)
            rw [Finset.sum_boole, Nat.cast_id]
            have hsub : (Finset.Icc 2 r).filter (fun h => h ≤ b[i]) ⊆ Finset.Icc 2 b[i] := fun h hh => by
              simp only [Finset.mem_filter, Finset.mem_Icc] at hh ⊢; exact ⟨hh.1.1, hh.2⟩
            calc ((Finset.Icc 2 r).filter (fun h => h ≤ b[i])).card ≤ (Finset.Icc 2 b[i]).card := Finset.card_le_card hsub
              _ = b[i] - 1 := by rw [Nat.card_Icc]; omega
          · simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
            refine Finset.sum_le_sum (fun i _ => ?_)
            rw [Finset.sum_boole, Nat.cast_id]
            have hsub : (Finset.Icc 2 r).filter (fun h => e_out i < h ∧ h ≤ b[i]) ⊆
                Finset.Icc (e_out i + 1) b[i] := fun h hh => by
              simp only [Finset.mem_filter, Finset.mem_Icc] at hh ⊢; omega
            calc ((Finset.Icc 2 r).filter (fun h => e_out i < h ∧ h ≤ b[i])).card
                ≤ (Finset.Icc (e_out i + 1) b[i]).card := Finset.card_le_card hsub
              _ = b[i] - e_out i := by rw [Nat.card_Icc]; have := hke_sum i; omega
              _ = k_in i := by have := hke_sum i; omega
  let V_K : Fin b.length → Finset (Fin N) := fun i =>
    insert (c ⟨i, 0⟩) (((Finset.univ : Finset (Fin b[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K_star)).image (fun l => c ⟨i, l.succ⟩))
  have hdisj_KU : Disjoint J_K J_U_in := Finset.disjoint_left.mpr (fun i h1 h2 =>
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_filter.mp h2).1)
  have hVsub : (J_K ∪ J_U_in).biUnion V_K ⊆ K_star := by
    intro x hx; rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
    rcases Finset.mem_insert.mp hxi with rfl | h2
    · rcases Finset.mem_union.mp hi with hiK | hiU
      · exact hJK_in_K i hiK 0
      · exact (Finset.mem_filter.mp hiU).2
    · rcases Finset.mem_image.mp h2 with ⟨l, hl, rfl⟩; exact (Finset.mem_filter.mp hl).2
  have hVdisj : ((J_K ∪ J_U_in : Finset (Fin b.length)) : Set (Fin b.length)).PairwiseDisjoint V_K := by
    intro i₁ _ i₂ _ hne; change Disjoint (V_K i₁) (V_K i₂); rw [Finset.disjoint_left]
    intro x h1 h2
    have hg : ∀ i, x ∈ V_K i → ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ = x := fun i hx => by
      rcases Finset.mem_insert.mp hx with rfl | h'
      · exact ⟨0, rfl⟩
      · rcases Finset.mem_image.mp h' with ⟨l, _, rfl⟩; exact ⟨l.succ, rfl⟩
    obtain ⟨l₁, hl₁⟩ := hg i₁ h1; obtain ⟨l₂, hl₂⟩ := hg i₂ h2
    exact hne (congrArg Sigma.fst (c.injective (hl₁.trans hl₂.symm)))
  have hVcard : ∀ i, (V_K i).card = 1 + k_in i := fun i => by
    have hnot0 : c ⟨i, 0⟩ ∉ ((Finset.univ : Finset (Fin b[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K_star)).image (fun l => c ⟨i, l.succ⟩) := by
      intro hm; rcases Finset.mem_image.mp hm with ⟨l, _, heq⟩
      have h2 := eq_of_heq (Sigma.ext_iff.mp (c.injective heq)).2; simp [Fin.ext_iff] at h2
    dsimp only [V_K, k_in]
    rw [Finset.card_insert_of_notMem hnot0, Finset.card_image_of_injective _ (copy_leaf_inj c i)]
    omega
  have hJK_kin : ∀ i ∈ J_K, k_in i = b[i] := fun i hi => by
    dsimp only [k_in]
    have hall : (Finset.univ : Finset (Fin b[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K_star) = Finset.univ := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact hJK_in_K i hi l.succ
    rw [hall, Finset.card_univ, Fintype.card_fin]
  have htot : (∑ i ∈ J_K, (1 + b[i])) + ∑ i ∈ J_U_in, (1 + k_in i) ≤ K_star.card := by
    calc (∑ i ∈ J_K, (1 + b[i])) + ∑ i ∈ J_U_in, (1 + k_in i)
        = (∑ i ∈ J_K, (V_K i).card) + ∑ i ∈ J_U_in, (V_K i).card := by
            congr 1
            · exact Finset.sum_congr rfl (fun i hi => by rw [hVcard i, hJK_kin i hi])
            · exact Finset.sum_congr rfl (fun i _ => (hVcard i).symm)
      _ = ∑ i ∈ J_K ∪ J_U_in, (V_K i).card := (Finset.sum_union hdisj_KU).symm
      _ = ((J_K ∪ J_U_in).biUnion V_K).card := (Finset.card_biUnion hVdisj).symm
      _ ≤ K_star.card := Finset.card_le_card hVsub
  have hJK_2 : 2 * J_K.card + ∑ i ∈ J_K, (b[i] - 1) = ∑ i ∈ J_K, (1 + b[i]) := by
    calc 2 * J_K.card + ∑ i ∈ J_K, (b[i] - 1)
        = (∑ _i ∈ J_K, 2) + ∑ i ∈ J_K, (b[i] - 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ i ∈ J_K, (2 + (b[i] - 1)) := Finset.sum_add_distrib.symm
      _ = ∑ i ∈ J_K, (1 + b[i]) := Finset.sum_congr rfl (fun i _ => by have := isValidSeq_pos hb i; omega)
  have hJU_le2 : ∑ i ∈ J_U_in, k_in i ≤ ∑ i ∈ J_U_in, (1 + k_in i) :=
    Finset.sum_le_sum (fun _ _ => by omega)
  omega
theorem zero_bstar_mega_bound {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)} {r : ℕ} (hr : 2 ≤ r)
    (ha'_pos : 1 ≤ (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (hb'_pos : 1 ≤ (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hb'_notfit : K_star.card < excessSum (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) +
      2 * (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    let Sb_r := ∑ h ∈ Finset.Icc 1 r, countGe b' h
    let M_def := ∑ h ∈ Finset.Icc 2 r, (countGe b' h - tauAB H 0 (h - 1))
    2 * Sb_r + 2 * a'.length ≤ 2 * H.edgeSet.ncard + 2 * (K_star.card / 2) + M_def + 3 := by
  intro W₁ W₂ a' b' H Sb_r M_def
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  set m_sum := ∑ h ∈ Finset.Icc 2 r, tauAB H 0 (h - 1)
  have ha'_p : 1 ≤ a'.length := ha'_pos
  have hb'_p : 1 ≤ b'.length := hb'_pos
  have hb'_nf : K_star.card < excessSum b' + 2 * b'.length := hb'_notfit
  have ha'_val : IsValidSeq a' := isValidSeq_drop ha W₁ (by rw [List.length_drop] at ha'_p; omega)
  have hb'_val : IsValidSeq b' := isValidSeq_drop hb (W₂ + X.card) (by rw [List.length_drop] at hb'_p; omega)
  have hSb_split : Sb_r = b'.length + ∑ h ∈ Finset.Icc 2 r, countGe b' h := by
    have hI : Finset.Icc 1 r = insert 1 (Finset.Icc 2 r) := by
      ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    dsimp only [Sb_r]; rw [hI, Finset.sum_insert (by simp)]
    congr 1; rw [countGe_eq_card_fin]
    have hall : Finset.univ.filter (fun i : Fin b'.length => 1 ≤ b'[i]) = Finset.univ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact isValidSeq_pos hb'_val i
    rw [hall, Finset.card_univ, Fintype.card_fin]
  have hSb_le_m : ∑ h ∈ Finset.Icc 2 r, countGe b' h ≤ M_def + m_sum := by
    dsimp only [M_def, m_sum]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun h _ => by omega)
  have hMdef_le_K : M_def ≤ K_star.card := by
    let R_u : SimpleGraph (Fin N) :=
      { Adj := fun x y => G.Adj x y ∧
          ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (deleteVertsEdges H Finset.univ).Adj x y)
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨C, hC, hx, hy⟩ => Or.inl ⟨C, hC, hy, hx⟩) (fun h => Or.inr h.symm)⟩⟩
        loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
    rcases hArr R_u (fun _ _ h => h.1) with hred | hblue
    · obtain ⟨c⟩ := hred
      exfalso
      let RK₁ := subGraphK R_u Ks₁
      have hall : (Finset.univ : Finset (Fin a.length)) ⊆
          Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin a[i], RK₁.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩)) := by
        intro i _
        have hRadj : R_u.Adj (c ⟨i, 0⟩) (c ⟨i, ⟨1, by have := isValidSeq_pos ha i; omega⟩⟩) :=
          c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun s => a[s]) i ⟨0, isValidSeq_pos ha i⟩)
        rcases hRadj.2 with hK1 | hU
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, isValidSeq_pos ha i⟩, hRadj, hK1⟩
        · exact absurd (Finset.mem_univ _) hU.2.1
      have hle : (Finset.univ : Finset (Fin a.length)).card ≤ W₁ :=
        le_trans (Finset.card_le_card hall) (by convert star_absorb_le_half_sum (R_K := RK₁) c (fun _ _ h => h.2))
      rw [Finset.card_univ, Fintype.card_fin] at hle
      have ha'_len : a'.length = a.length - W₁ := List.length_drop ..
      omega
    · obtain ⟨c⟩ := hblue
      have hpack : 2 * (b'.length - (Finset.univ : Finset (Fin N)).card) + M_def ≤ K_star.card :=
        zero_bstar_mega_blue_pack hb hK hKs₁ (X := X) (U_B := Finset.univ) (r := r) (R := R_u)
          (fun x y => Iff.rfl) c
      omega
  set j_max := (K_star.card - M_def) / 2
  have hj_le : 2 * j_max + M_def ≤ K_star.card := by dsimp only [j_max]; omega
  by_cases hq0 : b'.length ≤ j_max
  · have hnu_ge : a'.length ≤ matchingNum H := by
      by_contra hlt; push Not at hlt
      let R0 : SimpleGraph (Fin N) :=
        { Adj := fun x y => G.Adj x y ∧ ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ H.Adj x y)
          symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨C, hC, hx, hy⟩ => Or.inl ⟨C, hC, hy, hx⟩) (fun h => Or.inr h.symm)⟩⟩
          loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
      rcases hArr R0 (fun _ _ h => h.1) with hred | hblue
      · obtain ⟨c⟩ := hred
        let RK₁ := subGraphK R0 Ks₁
        let I_K₁ := Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin a[i], RK₁.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
        have hIK₁_le : I_K₁.card ≤ W₁ := by convert star_absorb_le_half_sum (R_K := RK₁) c (fun _ _ h => h.2)
        let J := Finset.univ \ I_K₁
        have hJ_card : a'.length ≤ J.card := by
          have h2 : J.card + I_K₁.card = a.length := by
            simpa [J] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I_K₁)
          rw [List.length_drop]; omega
        obtain ⟨ca'⟩ := isContained_drop_of_good_stars ha c W₁ J hJ_card (fun i hi l => by
          have hRadj : R0.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
            c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun s => a[s]) i l)
          rcases hRadj.2 with hK1 | hH
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hRadj, hK1⟩) (Finset.mem_sdiff.mp hi).2
          · exact hH)
        have := length_le_matchingNum_of_copy ha'_val ca'
        omega
      · obtain ⟨c⟩ := hblue
        let B := G \ R0
        let BK₂ : SimpleGraph (Fin N) :=
          { Adj := fun x y => B.Adj x y ∧ ∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K
            symm := ⟨fun _ _ ⟨h1, C, hC, hx, hy⟩ => ⟨h1.symm, C, hC, hy, hx⟩⟩
            loopless := ⟨fun x h => B.loopless.irrefl x h.1⟩ }
        let I_K₂ := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin b[i], BK₂.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
        let I_X := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ X)
        have hIK₂_le : I_K₂.card ≤ W₂ := by convert star_absorb_le_half_sum (R_K := BK₂) c (fun _ _ h => h.2)
        have hIX_le : I_X.card ≤ X.card := stars_touching_le_card c X
        let J := Finset.univ \ (I_K₂ ∪ I_X)
        have hJ_card : b'.length ≤ J.card := by
          have h1 : (I_K₂ ∪ I_X).card ≤ W₂ + X.card := le_trans (Finset.card_union_le _ _) (by omega)
          have h2 : J.card + (I_K₂ ∪ I_X).card = b.length := by
            simpa [J] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (I_K₂ ∪ I_X))
          rw [List.length_drop]; omega
        obtain ⟨cb'⟩ := isContained_drop_of_good_stars (H := inducedOn G K_star) hb c (W₂ + X.card) J hJ_card (fun i hi l => by
          have hnotK₂ : i ∉ I_K₂ := fun h1 => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ h1)
          have hnotX : i ∉ I_X := fun h1 => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ h1)
          have hBadj : B.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
            c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun s => b[s]) i l)
          rcases gapSplit_edge_cover hK hKs₁ hBadj.1 with h1 | h2 | h3 | h4 | h5
          · exact absurd ⟨hBadj.1, Or.inl h1⟩ hBadj.2
          · exact ⟨h2.1, h2.2, hBadj.1⟩
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hBadj, h3⟩) hnotK₂
          · rcases h4 with hx | hy
            · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, hx⟩) hnotX
            · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, hy⟩) hnotX
          · exact absurd ⟨hBadj.1, Or.inr h5⟩ hBadj.2)
        have h := (red_Kstar_HR_edge_bounds (R := inducedOn G K_star) (H_R := ⊥) (Ks₁ := ∅) (K_star := K_star)
          (fun x y hxy => Or.inr (Or.inl ⟨hxy.1, hxy.2.1⟩)) hb'_val cb').2 (fun v => by simp)
        have hb0 : bdryEdgeCount (⊥ : SimpleGraph (Fin N)) K_star = 0 := by unfold bdryEdgeCount; simp
        have he0 : (⊥ : SimpleGraph (Fin N)).edgeSet.ncard = 0 := by simp
        simp only [Finset.sum_empty, List.drop_zero, hb0, he0, mul_zero, add_zero, Nat.sub_zero] at h
        omega
    have hpeel := simultaneous_nu_tauAB_peel H r (fun _ => 0) (fun h => h - 1) (fun h _ => by omega)
    omega
  ·
    push Not at hq0
    set q := b'.length - 1 - j_max
    set q' := min N q
    obtain ⟨U_B, ds, hUB_card, hds_len, hH_edge, hds_deg, hds_tau⟩ := greedy_maxDeg_peel H q' (Nat.min_le_left N q)
    set H_R := deleteVertsEdges H U_B
    let R : SimpleGraph (Fin N) :=
      { Adj := fun x y => G.Adj x y ∧ ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ H_R.Adj x y)
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨C, hC, hx, hy⟩ => Or.inl ⟨C, hC, hy, hx⟩) (fun h => Or.inr h.symm)⟩⟩
        loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
    rcases hArr R (fun _ _ h => h.1) with hred | hblue
    · obtain ⟨c⟩ := hred
      let RK₁ := subGraphK R Ks₁
      let I_K₁ := Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin a[i], RK₁.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
      have hIK₁_le : I_K₁.card ≤ W₁ := by convert star_absorb_le_half_sum (R_K := RK₁) c (fun _ _ h => h.2)
      let J_a := Finset.univ \ I_K₁
      have hJa_card : a'.length ≤ J_a.card := by
        have h2 : J_a.card + I_K₁.card = a.length := by
          simpa [J_a] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I_K₁)
        rw [List.length_drop]; omega
      obtain ⟨ca'⟩ := isContained_drop_of_good_stars ha c W₁ J_a hJa_card (fun i hi l => by
        have hRadj : R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
          c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun s => a[s]) i l)
        rcases hRadj.2 with hK1 | hHR
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hRadj, hK1⟩) (Finset.mem_sdiff.mp hi).2
        · exact hHR)
      have hnu_HR : a'.length ≤ matchingNum H_R := length_le_matchingNum_of_copy ha'_val ca'
      have hHR_deg_pos : ∃ v : Fin N, 1 ≤ H_R.degree v ∧ v ∉ U_B := by
        have h0 : 0 < a'.length := by omega
        have h1 : 0 < a'[0] := isValidSeq_pos ha'_val ⟨0, h0⟩
        have hadj : H_R.Adj (ca' ⟨⟨0, h0⟩, 0⟩) (ca' ⟨⟨0, h0⟩, (⟨0, h1⟩ : Fin a'[0]).succ⟩) :=
          ca'.toHom.map_rel (starForest_adj_center_leaf (s := a'.length) (n := fun s => a'[s]) ⟨0, h0⟩ ⟨0, h1⟩)
        refine ⟨ca' ⟨⟨0, h0⟩, 0⟩, ?_, hadj.2.1⟩
        rw [← H_R.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨_, (mem_neighborFinset ..).mpr hadj⟩
      obtain ⟨v₀, hv₀_deg, hv₀_notU⟩ := hHR_deg_pos
      have hq'_lt_N : q' < N := by
        have : U_B.card < (Finset.univ : Finset (Fin N)).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun hEq =>
            hv₀_notU (hEq ▸ Finset.mem_univ v₀)⟩)
        rw [Finset.card_univ, Fintype.card_fin] at this; omega
      have hq'_eq : q' = q := by dsimp only [q'] at hq'_lt_N ⊢; omega
      have hds_pos : ∀ d ∈ ds, 1 ≤ d := fun d hd => le_trans hv₀_deg (hds_deg d hd v₀)
      have hds_sum_ge : q' + ∑ h ∈ Finset.Icc 2 r, ds.countP (fun d => h ≤ d) ≤ ds.sum := by
        have haux : ∀ (L : List ℕ), (∀ d ∈ L, 1 ≤ d) →
            L.length + ∑ h ∈ Finset.Icc 2 r, L.countP (fun d => h ≤ d) ≤ L.sum := by
          intro L; induction L with
          | nil => intro _; simp
          | cons d L' ihL =>
            intro hpos
            have hd1 : 1 ≤ d := hpos d (List.mem_cons_self ..)
            have hih := ihL (fun x hx => hpos x (List.mem_cons_of_mem _ hx))
            have hcnt : ∑ h ∈ Finset.Icc 2 r, (d :: L').countP (fun x => h ≤ x) =
                (∑ h ∈ Finset.Icc 2 r, if h ≤ d then 1 else 0) + ∑ h ∈ Finset.Icc 2 r, L'.countP (fun x => h ≤ x) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl (fun h _ => ?_)
              rw [List.countP_cons]; by_cases hhd : h ≤ d <;> simp [hhd, add_comm]
            have hbd : ∑ h ∈ Finset.Icc 2 r, (if h ≤ d then 1 else 0) ≤ d - 1 := by
              rw [Finset.sum_boole, Nat.cast_id]
              have hsub : (Finset.Icc 2 r).filter (fun h => h ≤ d) ⊆ Finset.Icc 2 d := fun h hh => by
                simp only [Finset.mem_filter, Finset.mem_Icc] at hh ⊢; exact ⟨hh.1.1, hh.2⟩
              calc ((Finset.Icc 2 r).filter (fun h => h ≤ d)).card ≤ (Finset.Icc 2 d).card := Finset.card_le_card hsub
                _ = d - 1 := by rw [Nat.card_Icc]; omega
            simp only [List.length_cons, List.sum_cons]
            omega
        rw [← hds_len]; exact haux ds hds_pos
      have hpeel_HR := simultaneous_nu_tauAB_peel H_R r (fun _ => 0) (fun h => h - 1) (fun h _ => by omega)
      have htau_sum : m_sum ≤ (∑ h ∈ Finset.Icc 2 r, ds.countP (fun d => h ≤ d)) +
          ∑ h ∈ Finset.Icc 2 r, tauAB H_R 0 (h - 1) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum (fun h hh => hds_tau h (Finset.mem_Icc.mp hh).1)
      omega
    · obtain ⟨c⟩ := hblue
      exfalso
      have hpack : 2 * (b'.length - U_B.card) + M_def ≤ K_star.card :=
        zero_bstar_mega_blue_pack hb hK hKs₁ (X := X) (U_B := U_B) (r := r) (R := R)
          (fun x y => Iff.rfl) c
      have hq'le : U_B.card ≤ q := by rw [hUB_card]; exact Nat.min_le_right N q
      dsimp only [j_max, q] at hq0 hq'le
      omega
theorem super_isolation_sib {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (ha'_pos : 1 ≤ (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (hfit : excessSum (a.drop (∑ K ∈ Ks₁, K.card / 2)) + 2 * (a.drop (∑ K ∈ Ks₁, K.card / 2)).length ≤ K_star.card) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    let p_a := K_star.card + 1 - (excessSum a' + 2 * a'.length)
    excessSum (b'.drop p_a) + (b'.drop p_a).length ≤ H.edgeSet.ncard := by
  intro W₁ W₂ a' b' H p_a
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  have hp_leK : p_a ≤ K_star.card := by dsimp only [p_a, a', W₁] at ha'_pos hfit ⊢; omega
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hp_leK
  set K' := K_star \ U
  have hK'card : K'.card = K_star.card - p_a := by rw [Finset.card_sdiff_of_subset hUsub, hUcard]
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => G.Adj x y ∧ ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K' ∧ y ∈ K'))
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨K, hK, hx, hy⟩ => Or.inl ⟨K, hK, hy, hx⟩) (fun ⟨hx, hy⟩ => Or.inr ⟨hy, hx⟩)⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  have hRle : R ≤ G := fun _ _ h => h.1
  rcases hArr R hRle with hred | hblue
  · obtain ⟨c⟩ := hred
    exfalso
    have h := (red_Kstar_HR_edge_bounds (R := R) (H_R := ⊥) (Ks₁ := Ks₁) (K_star := K')
      (fun x y hxy => by rcases hxy.2 with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inl h2)) ha c).2
      (fun v => by simp)
    have hb0 : bdryEdgeCount (⊥ : SimpleGraph (Fin N)) K' = 0 := by unfold bdryEdgeCount; simp
    have he0 : (⊥ : SimpleGraph (Fin N)).edgeSet.ncard = 0 := by simp
    simp only [hb0, he0, mul_zero, add_zero, Nat.sub_zero] at h
    have h' : excessSum a' + 2 * a'.length ≤ K'.card := h
    dsimp only [p_a] at hK'card; omega
  · obtain ⟨c⟩ := hblue
    by_cases hlen0 : (b'.drop p_a).length = 0
    · have hnil : b'.drop p_a = [] := List.eq_nil_of_length_eq_zero hlen0
      rw [hnil]; simp [excessSum]
    · let B := G \ R
      let BK₂ : SimpleGraph (Fin N) :=
        { Adj := fun x y => B.Adj x y ∧ ∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K
          symm := ⟨fun _ _ ⟨h1, K, hK, hx, hy⟩ => ⟨h1.symm, K, hK, hy, hx⟩⟩
          loopless := ⟨fun x h => B.loopless.irrefl x h.1⟩ }
      let I_K₂ := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin b[i], BK₂.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
      let I_XU := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ X ∪ U)
      have hIK₂_le : I_K₂.card ≤ W₂ := by convert star_absorb_le_half_sum (R_K := BK₂) c (fun _ _ h => h.2)
      have hIXU_le : I_XU.card ≤ X.card + p_a := by
        calc I_XU.card ≤ (X ∪ U).card := stars_touching_le_card c (X ∪ U)
          _ ≤ X.card + U.card := Finset.card_union_le X U
          _ = X.card + p_a := by rw [hUcard]
      let J := Finset.univ \ (I_K₂ ∪ I_XU)
      have hJ_card : (b.drop (W₂ + X.card + p_a)).length ≤ J.card := by
        have h1 : (I_K₂ ∪ I_XU).card ≤ W₂ + X.card + p_a := le_trans (Finset.card_union_le _ _) (by omega)
        have h2 : J.card + (I_K₂ ∪ I_XU).card = b.length := by
          simpa [J] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (I_K₂ ∪ I_XU))
        rw [List.length_drop]; omega
      have hJ_in_H : ∀ i ∈ J, ∀ l : Fin b[i], H.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := by
        intro i hi l
        have hnotK₂ : i ∉ I_K₂ := fun h1 => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ h1)
        have hnotXU : i ∉ I_XU := fun h1 => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ h1)
        have hBadj : B.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
          c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
        rcases gapSplit_edge_cover hK hKs₁ hBadj.1 with h1 | h2 | h3 | h4 | h5
        · exact absurd ⟨hBadj.1, Or.inl h1⟩ hBadj.2
        · have hxNotU : c ⟨i, 0⟩ ∉ U := fun hx => hnotXU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, Finset.mem_union_right _ hx⟩)
          have hyNotU : c ⟨i, l.succ⟩ ∉ U := fun hy => hnotXU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, Finset.mem_union_right _ hy⟩)
          exact absurd ⟨hBadj.1, Or.inr ⟨Finset.mem_sdiff.mpr ⟨h2.1, hxNotU⟩, Finset.mem_sdiff.mpr ⟨h2.2, hyNotU⟩⟩⟩ hBadj.2
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hBadj, h3⟩) hnotK₂
        · rcases h4 with hx | hy
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, Finset.mem_union_left _ hx⟩) hnotXU
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, Finset.mem_union_left _ hy⟩) hnotXU
        · exact h5
      obtain ⟨cb''⟩ := isContained_drop_of_good_stars hb c (W₂ + X.card + p_a) J hJ_card hJ_in_H
      have hdrop_eq : b'.drop p_a = b.drop (W₂ + X.card + p_a) := by dsimp only [b']; rw [List.drop_drop]
      rw [hdrop_eq] at hlen0 ⊢
      have hb''_val : IsValidSeq (b.drop (W₂ + X.card + p_a)) :=
        isValidSeq_drop hb (W₂ + X.card + p_a) (by rw [List.length_drop] at hlen0; omega)
      have h1 := starForestL_edgeCount hb''_val
      have h2 : (starForestL (b.drop (W₂ + X.card + p_a))).edgeSet.ncard ≤ H.edgeSet.ncard := by
        rw [← SimpleGraph.coe_edgeFinset, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, Set.ncard_coe_finset]
        let mapE : Sym2 _ → Sym2 (Fin N) := Sym2.map cb''
        have hinj : Function.Injective mapE := Sym2.map.injective cb''.injective
        have hsub : (starForestL (b.drop (W₂ + X.card + p_a))).edgeFinset.image mapE ⊆ H.edgeFinset := by
          intro e he; rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
          induction e' using Sym2.ind with
          | _ u v => rw [SimpleGraph.mem_edgeFinset] at he' ⊢; exact cb''.toHom.map_rel he'
        have hc := Finset.card_le_card hsub
        rwa [Finset.card_image_of_injective _ hinj] at hc
      omega
end Erdos561
end Mod89
section Mod90
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
def starPackCapGe (a : List ℕ) (u V : ℕ) : ℕ :=
  starPackCap (a.filter (fun x => decide (u ≤ x))) V
lemma filter_ge_length (a : List ℕ) (u : ℕ) :
    (a.filter (fun x => decide (u ≤ x))).length = countGe a u := rfl
lemma filter_ge_eq_take {a : List ℕ} (ha : a.Pairwise (· ≥ ·)) (u : ℕ) :
    a.filter (fun x => decide (u ≤ x)) = a.take (countGe a u) := by
  induction a with
  | nil => simp [countGe]
  | cons x xs ih =>
    have hpx : xs.Pairwise (· ≥ ·) := (List.pairwise_cons.mp ha).2
    have hge_all : ∀ y ∈ xs, x ≥ y := (List.pairwise_cons.mp ha).1
    by_cases hux : u ≤ x
    · simp only [countGe, List.filter_cons, decide_eq_true_eq.mpr hux, ↓reduceIte,
        List.length_cons, List.take_succ_cons]
      congr 1; exact ih hpx
    · have hnil_f : xs.filter (fun y => decide (u ≤ y)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy; have := hge_all y hy; simp; omega
      simp [countGe, hux, hnil_f]
lemma starPackCapGe_le_countGe (a : List ℕ) (u V : ℕ) :
    starPackCapGe a u V ≤ countGe a u := by
  simpa [starPackCapGe, filter_ge_length] using
    (starPackCap_mem_spec (a.filter (fun x => decide (u ≤ x))) V).1
lemma starPackCapGe_le_gap2Q {a : List ℕ} (u w bstar : ℕ) :
    starPackCapGe a u (2 * w + 1 + bstar) ≤ gap2Q w bstar u := by
  let fl := a.filter (fun x => decide (u ≤ x))
  let m := starPackCap fl (2 * w + 1 + bstar)
  have ⟨hmle, hmsum⟩ := starPackCap_mem_spec fl (2 * w + 1 + bstar)
  have hge_u : ∀ x ∈ fl.drop (fl.length - m), u ≤ x := fun x hx =>
    of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_drop hx)).2
  have hlen : (fl.drop (fl.length - m)).length = m := by simp; omega
  have hsum_ge : u * m ≤ (fl.drop (fl.length - m)).sum := by
    have h1 : ∀ l : List ℕ, (∀ x ∈ l, u ≤ x) → u * l.length ≤ l.sum := by
      intro l; induction l with
      | nil => simp
      | cons x xs ih =>
        intro h
        have hx := h x (List.mem_cons_self ..)
        have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
        simp [Nat.mul_succ]; omega
    have h2 := h1 (fl.drop (fl.length - m)) hge_u
    rwa [hlen] at h2
  unfold gap2Q starPackCapGe
  change m ≤ (2 * w + 1 + bstar) / (u + 1)
  rw [Nat.le_div_iff_mul_le (by omega)]
  have hmul : m * (u + 1) = u * m + m := by ring
  have hmsum' : (fl.drop (fl.length - m)).sum + m ≤ 2 * w + 1 + bstar := hmsum
  omega
lemma card_le_starPackCapGe_of_sum_le {a : List ℕ} (ha : a.Pairwise (· ≥ ·))
    {u V : ℕ} {J : Finset (Fin a.length)}
    (hJu : ∀ i ∈ J, u ≤ a[i])
    (hsum : ∑ i ∈ J, (a[i] + 1) ≤ V) :
    J.card ≤ starPackCapGe a u V := by
  let fl := a.filter (fun x => decide (u ≤ x))
  have hfl_eq : fl = a.take (countGe a u) := filter_ge_eq_take ha u
  have hfl_len : fl.length = countGe a u := rfl
  have hfl_le_a : fl.length ≤ a.length := List.length_filter_le ..
  have hJ_lt : ∀ i ∈ J, i.val < countGe a u := by
    intro i hi
    have hux : u ≤ a[i.val]'i.isLt := hJu i hi
    by_contra hge; push Not at hge
    have hsub : (Finset.univ.filter (fun j : Fin a.length => j.val ≤ i.val)) ⊆
        (Finset.univ.filter (fun j : Fin a.length => u ≤ a[j])) := by
      intro j hj
      have hjle := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_cases heq : j.val = i.val
      · have : j = i := Fin.ext heq; subst this; exact hux
      · have hlt : j.val < i.val := by omega
        have hpw : a[j.val]'j.isLt ≥ a[i.val]'i.isLt :=
          List.pairwise_iff_getElem.mp ha j.val i.val j.isLt i.isLt hlt
        change u ≤ a[j.val]'j.isLt; omega
    have hc := Finset.card_le_card hsub
    rw [← countGe_eq_card_fin] at hc
    have hc1 : i.val + 1 ≤ (Finset.univ.filter (fun j : Fin a.length => j.val ≤ i.val)).card := by
      let f : Fin (i.val + 1) → Fin a.length := fun t => ⟨t.val, by omega⟩
      have hinj : Function.Injective f := fun _ _ h => Fin.ext (by simpa [f] using congrArg Fin.val h)
      have hsub2 : (Finset.univ : Finset (Fin (i.val + 1))).image f ⊆
          Finset.univ.filter (fun j : Fin a.length => j.val ≤ i.val) := by
        intro j hj; rcases Finset.mem_image.mp hj with ⟨t, _, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [f]; omega⟩
      have hc2 := Finset.card_le_card hsub2
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hc2
      exact hc2
    omega
  have hJ_le : J.card ≤ fl.length := by
    have hsub : J ⊆ Finset.univ.filter (fun i : Fin a.length => u ≤ a[i]) :=
      fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJu i hi⟩
    have := Finset.card_le_card hsub
    rw [← countGe_eq_card_fin] at this
    omega
  have hdrop_le : (fl.drop (fl.length - J.card)).sum ≤ ∑ i ∈ J, a[i] := by
    let k := J.card
    let e := J.orderEmbOfFin (rfl : J.card = k)
    have hmono : ∀ (r s : Fin k), r.val ≤ s.val → (e r).val + (s.val - r.val) ≤ (e s).val := by
      intro r s hrs
      obtain ⟨d, hd⟩ : ∃ d, s.val = r.val + d := ⟨s.val - r.val, by omega⟩
      induction d generalizing s with
      | zero =>
        have : s = r := Fin.ext (by omega); subst this; omega
      | succ d ih =>
        have hs' : r.val + d < k := by omega
        let s' : Fin k := ⟨r.val + d, hs'⟩
        have h1 := ih s' (by dsimp [s']; omega) rfl
        have hlt : e s' < e s := e.strictMono (show s' < s by simp [Fin.lt_def, s']; omega)
        have hlt' : (e s').val < (e s).val := hlt
        change (e r).val + (s'.val - r.val) ≤ (e s').val at h1
        have hs'val : s'.val = r.val + d := rfl
        omega
    have he_bound : ∀ r : Fin k, (e r).val + (k - 1 - r.val) < fl.length := by
      intro r
      have hkpos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
      let last : Fin k := ⟨k - 1, by omega⟩
      have h1 := hmono r last (by dsimp [last]; omega)
      have hmem_last : e last ∈ J := Finset.orderEmbOfFin_mem J rfl last
      have h2 : (e last).val < fl.length := by rw [hfl_len]; exact hJ_lt (e last) hmem_last
      have hlast_val : last.val = k - 1 := rfl
      omega
    have hsum_J : ∑ i ∈ J, a[i] = ∑ r : Fin k, a[e r] := by
      rw [← Finset.sum_image (f := fun i : Fin a.length => a[i]) (g := fun r : Fin k => e r)
        (fun _ _ _ _ h => e.injective h)]
      congr 1; ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hi
        have hrg : i ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hi
        exact hrg
      · rintro ⟨r, rfl⟩; exact Finset.orderEmbOfFin_mem J rfl r
    have hdrop_sum : (fl.drop (fl.length - k)).sum =
        ∑ r : Fin k, (fl.drop (fl.length - k))[r.val]'(by simp; omega) := by
      have hdl : (fl.drop (fl.length - k)).length = k := by simp; omega
      have hof := List.ofFn_getElem (xs := fl.drop (fl.length - k))
      conv_lhs => rw [← hof]
      rw [List.sum_ofFn]
      refine Finset.sum_bij (fun (i : Fin (fl.drop (fl.length - k)).length) _ => ⟨i.val, by omega⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun r _ => ⟨⟨r.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
    rw [hsum_J, hdrop_sum]
    refine Finset.sum_le_sum (fun r _ => ?_)
    have hidx_lt : fl.length - k + r.val < fl.length := by omega
    have hidx : (fl.drop (fl.length - k))[r.val]'(by simp; omega) =
        a[fl.length - k + r.val]'(by omega) := by
      rw [List.getElem_drop]
      have htake : fl[fl.length - k + r.val]'hidx_lt =
          (a.take (countGe a u))[fl.length - k + r.val]'(by rw [← hfl_eq]; exact hidx_lt) := by
        simp only [hfl_eq]
      rw [htake, List.getElem_take]
    rw [hidx]
    have hle_idx : (e r).val ≤ fl.length - k + r.val := by have := he_bound r; omega
    by_cases heq : (e r).val = fl.length - k + r.val
    · simp [heq]
    · exact List.pairwise_iff_getElem.mp ha (e r).val (fl.length - k + r.val) (e r).isLt
        (by omega) (by omega)
  have hsum_split : ∑ i ∈ J, (a[i] + 1) = (∑ i ∈ J, a[i]) + J.card := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  exact starPackCap_ge_of_le (b' := fl) hJ_le (by omega)
lemma starPackCapGe_le_of_drop {a : List ℕ} (ha : a.Pairwise (· ≥ ·)) {W u V : ℕ}
    (hlt : starPackCapGe (a.drop W) u V < countGe (a.drop W) u) :
    starPackCapGe a u V ≤ starPackCapGe (a.drop W) u V := by
  let a' := a.drop W
  let fl := a.filter (fun x => decide (u ≤ x))
  let fl' := a'.filter (fun x => decide (u ≤ x))
  let mR := starPackCap fl' V
  let k0 := starPackCap fl V
  have hcg_a' : countGe a' u = countGe a u - W := ns_countGe_drop_antitone ha W u
  have hfl_drop : fl' = fl.drop W := by
    dsimp only [fl', fl, a']
    rw [filter_ge_eq_take (List.Pairwise.drop ha) u, filter_ge_eq_take ha u, hcg_a', List.drop_take]
  have ⟨hk0_le, hk0_sum⟩ := starPackCap_mem_spec fl V
  have hfl'_len : fl'.length = countGe a' u := rfl
  have hfl_len : fl.length = countGe a u := rfl
  by_contra hgt; push Not at hgt
  have hgt_mk : mR < k0 := hgt
  have hm1_le : mR + 1 ≤ fl'.length := by rw [hfl'_len]; exact hlt
  have hdrop_eq : fl'.drop (fl'.length - (mR + 1)) = fl.drop (fl.length - (mR + 1)) := by
    rw [hfl_drop, List.drop_drop, List.length_drop]
    congr 1; rw [hfl'_len] at hm1_le; omega
  have hdrop_le2 : (fl.drop (fl.length - (mR + 1))).sum ≤ (fl.drop (fl.length - k0)).sum := by
    have : fl.drop (fl.length - (mR + 1)) =
        (fl.drop (fl.length - k0)).drop ((fl.length - (mR + 1)) - (fl.length - k0)) := by
      rw [List.drop_drop]; congr 1; omega
    rw [this]
    exact List.Sublist.sum_le_sum (List.drop_sublist ..) (fun _ _ => Nat.zero_le _)
  have hk0_sum' : (fl.drop (fl.length - k0)).sum + k0 ≤ V := hk0_sum
  have hsub_sum : (fl'.drop (fl'.length - (mR + 1))).sum + (mR + 1) ≤ V := by
    rw [hdrop_eq]; omega
  have hge_m1 : mR + 1 ≤ mR := starPackCap_ge_of_le (b' := fl') hm1_le hsub_sum
  omega
end Erdos561
end Mod90
