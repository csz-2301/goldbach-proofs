import Mathlib.Order.Lattice.Nat
import Conjectures.Erdos.P561.M04
import Conjectures.Erdos.P561.M10
import Conjectures.Erdos.P561.M15
import Conjectures.Erdos.P561.M17
/- Adapted from github.com/rleshner/erdos-561 (1abd4cd12c3782d22916dbf41f4dfaf26c8f4cbc), MIT License, Copyright (c) 2026 Robert Leshner. -/
section Mod97
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
theorem domNumOn_oddDegDComp_le_half {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)}
    {K : Finset (Fin N)} (_hK : OddDegDComp G D K) (hb : 3 * bdryDef G D K ≤ D - 1) :
    domNumOn G K ≤ K.card / 2 := by
  apply domNumOn_le_div_two G K
  intro v hv
  have hdef : D - degIn G K v ≤ bdryDef G D K :=
    Finset.single_le_sum (f := fun x => D - degIn G K x) (fun _ _ => Nat.zero_le _) hv
  have hpos : 0 < (nbrIn G K v).card := by rw [← degIn_eq_card_nbrIn]; omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
  exact ⟨u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩
theorem domNumOn_oddDegDComp_D6 {N : ℕ} {G : SimpleGraph (Fin N)} {K : Finset (Fin N)}
    (hK : OddDegDComp G 6 K) (hb : bdryDef G 6 K ≤ 1) :
    1000 * domNumOn G K ≤ 736 * (K.card / 2) + 368 + 45 * bdryDef G 6 K := by
  set w := K.card / 2
  set b := bdryDef G 6 K
  have hcard : K.card = 2 * w + 1 := by have := oddDegDComp_card_eq hK; omega
  have hKge : 7 ≤ K.card := hK.hge
  have hdeg_le : ∀ v ∈ K, degIn G K v ≤ 6 := fun v hv => by
    have h1 : degIn G K v ≤ G.degree v := by
      rw [degIn_eq_card_nbrIn, ← G.card_neighborFinset_eq_degree]
      exact Finset.card_le_card (fun u hu => (mem_neighborFinset ..).mpr (Finset.mem_filter.mp hu).2)
    have := hK.hdeg_G v hv; omega
  have hdeg_ge5 : ∀ v ∈ K, 5 ≤ degIn G K v := fun v hv => by
    have hdef : 6 - degIn G K v ≤ b :=
      Finset.single_le_sum (f := fun x => 6 - degIn G K x) (fun _ _ => Nat.zero_le _) hv
    omega
  have hnbr_ex : ∀ v : {v // v ∈ K}, ∃ u ∈ K, G.Adj v.1 u := fun v => by
    have hpos : 0 < (nbrIn G K v.1).card := by
      rw [← degIn_eq_card_nbrIn]; have := hdeg_ge5 v.1 v.2; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    exact ⟨u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩
  choose nb hnbK hnbAdj using hnbr_ex
  let Ncl : Fin N → Finset (Fin N) := fun v => insert v (nbrIn G K v)
  have hNcl_sub : ∀ v ∈ K, Ncl v ⊆ K := fun v hv => Finset.insert_subset hv (nbrIn_subset G K v)
  have hNcl_card : ∀ v ∈ K, (Ncl v).card = degIn G K v + 1 := fun v _ => by
    rw [Finset.card_insert_of_notMem (notMem_nbrIn_self G K v)]; rfl
  let Pair : Fin N → Finset (Fin N) := fun v =>
    if hv : v ∈ K then Ncl v ∪ Ncl (nb ⟨v, hv⟩) else ∅
  have hPair_sub : ∀ v ∈ K, Pair v ⊆ K := fun v hv => by
    dsimp only [Pair]; rw [dif_pos hv]
    exact Finset.union_subset (hNcl_sub v hv) (hNcl_sub _ (hnbK ⟨v, hv⟩))
  have hPair_card : ∀ v ∈ K, (Pair v).card ≤ 12 := fun v hv => by
    dsimp only [Pair]; rw [dif_pos hv]
    have h1 := Finset.card_union_add_card_inter (Ncl v) (Ncl (nb ⟨v, hv⟩))
    have hne : v ≠ nb ⟨v, hv⟩ := G.ne_of_adj (hnbAdj ⟨v, hv⟩)
    have hsub2 : ({v, nb ⟨v, hv⟩} : Finset (Fin N)) ⊆ Ncl v ∩ Ncl (nb ⟨v, hv⟩) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with hxv | hx2
      · rw [hxv]
        exact Finset.mem_inter.mpr ⟨Finset.mem_insert_self ..,
          Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hv, (hnbAdj ⟨v, hv⟩).symm⟩)⟩
      · rw [Finset.mem_singleton.mp hx2]
        exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨hnbK ⟨v, hv⟩, hnbAdj ⟨v, hv⟩⟩), Finset.mem_insert_self ..⟩
    have hc2 : 2 ≤ (Ncl v ∩ Ncl (nb ⟨v, hv⟩)).card := by
      have := Finset.card_le_card hsub2; rwa [Finset.card_pair hne] at this
    have hcA := hNcl_card v hv; have hdv := hdeg_le v hv
    have hcB := hNcl_card (nb ⟨v, hv⟩) (hnbK ⟨v, hv⟩); have hdu := hdeg_le _ (hnbK ⟨v, hv⟩)
    omega
  have hpoint : ∀ A ∈ K.powerset,
      2 * domNumOn G K + (K.filter (fun v => Disjoint A (Pair v))).card ≤
        2 * A.card + 2 * (K.filter (fun v => Disjoint A (Ncl v))).card := by
    intro A hA
    have hAK : A ⊆ K := Finset.mem_powerset.mp hA
    set U := K.filter (fun v => Disjoint A (Ncl v))
    set Iso := U.filter (fun v => ∀ u ∈ U, ¬ G.Adj v u)
    set NonIso := U \ Iso
    have hNonIso_noIso : ∀ v ∈ NonIso, ∃ u ∈ NonIso, G.Adj v u := by
      intro v hv
      have hvU : v ∈ U := (Finset.mem_sdiff.mp hv).1
      have hvNot : ¬ ∀ u ∈ U, ¬ G.Adj v u := fun h =>
        (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨hvU, h⟩)
      push Not at hvNot
      obtain ⟨u, huU, hvu⟩ := hvNot
      exact ⟨u, Finset.mem_sdiff.mpr ⟨huU, fun h => (Finset.mem_filter.mp h).2 v hvU hvu.symm⟩, hvu⟩
    have hore : 2 * domNumOn G NonIso ≤ NonIso.card := ore_domination_le_half G NonIso hNonIso_noIso
    obtain ⟨Q, hQ, hQc⟩ := exists_min_domSet G NonIso
    have hdom : IsDomSet G K (A ∪ (Iso ∪ Q)) := by
      refine ⟨Finset.union_subset hAK (Finset.union_subset
        (Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        (Finset.Subset.trans hQ.1 (Finset.Subset.trans Finset.sdiff_subset (Finset.filter_subset _ _)))),
        fun v hvK => ?_⟩
      by_cases hdisj : Disjoint A (Ncl v)
      · have hvU : v ∈ U := Finset.mem_filter.mpr ⟨hvK, hdisj⟩
        by_cases hvI : v ∈ Iso
        · exact Or.inl (Finset.mem_union_right _ (Finset.mem_union_left _ hvI))
        · rcases hQ.2 v (Finset.mem_sdiff.mpr ⟨hvU, hvI⟩) with hvQ | ⟨u, huQ, huv⟩
          · exact Or.inl (Finset.mem_union_right _ (Finset.mem_union_right _ hvQ))
          · exact Or.inr ⟨u, Finset.mem_union_right _ (Finset.mem_union_right _ huQ), huv⟩
      · rw [Finset.not_disjoint_iff] at hdisj
        rcases hdisj with ⟨u, huA, huN⟩
        rcases Finset.mem_insert.mp huN with rfl | huNbr
        · exact Or.inl (Finset.mem_union_left _ huA)
        · exact Or.inr ⟨u, Finset.mem_union_left _ huA, (Finset.mem_filter.mp huNbr).2.symm⟩
    have hdom_le : domNumOn G K ≤ A.card + Iso.card + domNumOn G NonIso := by
      have h1 := domNumOn_le_of_isDomSet G hdom
      have h2 := Finset.card_union_le A (Iso ∪ Q)
      have h3 := Finset.card_union_le Iso Q
      omega
    have hU_eq : NonIso.card + Iso.card = U.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have hPair_sub_NonIso : K.filter (fun v => Disjoint A (Pair v)) ⊆ NonIso := by
      intro v hv
      have hvK : v ∈ K := (Finset.mem_filter.mp hv).1
      have hdp : Disjoint A (Ncl v ∪ Ncl (nb ⟨v, hvK⟩)) := by
        have h := (Finset.mem_filter.mp hv).2; dsimp only [Pair] at h; rwa [dif_pos hvK] at h
      have hdv : Disjoint A (Ncl v) := (Finset.disjoint_union_right.mp hdp).1
      have hdu : Disjoint A (Ncl (nb ⟨v, hvK⟩)) := (Finset.disjoint_union_right.mp hdp).2
      have hvU : v ∈ U := Finset.mem_filter.mpr ⟨hvK, hdv⟩
      have huU : nb ⟨v, hvK⟩ ∈ U := Finset.mem_filter.mpr ⟨hnbK ⟨v, hvK⟩, hdu⟩
      exact Finset.mem_sdiff.mpr ⟨hvU, fun hI => (Finset.mem_filter.mp hI).2 _ huU (hnbAdj ⟨v, hvK⟩)⟩
    have hc_pair : (K.filter (fun v => Disjoint A (Pair v))).card ≤ NonIso.card :=
      Finset.card_le_card hPair_sub_NonIso
    omega
  let W : Finset (Fin N) → ℕ := fun A => 1 ^ A.card * 3 ^ (K.card - A.card)
  have hsum : (∑ A ∈ K.powerset, 2 * domNumOn G K * W A) +
      (∑ A ∈ K.powerset, (K.filter (fun v => Disjoint A (Pair v))).card * W A) ≤
      (∑ A ∈ K.powerset, 2 * A.card * W A) +
      (∑ A ∈ K.powerset, 2 * (K.filter (fun v => Disjoint A (Ncl v))).card * W A) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun A hA => by
      have hp := hpoint A hA
      have := Nat.mul_le_mul_right (W A) hp
      linarith)
  have hL1 : ∑ A ∈ K.powerset, 2 * domNumOn G K * W A = 2 * domNumOn G K * 4 ^ K.card := by
    rw [← Finset.mul_sum]; have := sum_powerset_weight K 1 3; simpa [W] using congrArg (2 * domNumOn G K * ·) this
  have hR1 : ∑ A ∈ K.powerset, 2 * A.card * W A = 2 * K.card * 4 ^ (K.card - 1) := by
    have h1 : ∑ A ∈ K.powerset, A.card * W A = K.card * 4 ^ (K.card - 1) := by
      have ha : ∑ A ∈ K.powerset, A.card * W A = ∑ A ∈ K.powerset, ∑ v ∈ K, if v ∈ A then W A else 0 :=
        Finset.sum_congr rfl (fun A hA => by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
          have hflt : K.filter (fun v => v ∈ A) = A := by
            ext v; simp only [Finset.mem_filter]
            exact ⟨And.right, fun hv => ⟨Finset.mem_powerset.mp hA hv, hv⟩⟩
          rw [hflt])
      rw [ha, Finset.sum_comm]
      calc ∑ v ∈ K, ∑ A ∈ K.powerset, (if v ∈ A then W A else 0)
          = ∑ v ∈ K, ∑ A ∈ K.powerset.filter (fun A => v ∈ A), W A :=
            Finset.sum_congr rfl (fun v _ => (Finset.sum_filter _ _).symm)
        _ = ∑ _v ∈ K, 4 ^ (K.card - 1) :=
            Finset.sum_congr rfl (fun v hv => by simpa [W] using sum_powerset_weight_mem hv 1 3)
        _ = K.card * 4 ^ (K.card - 1) := by simp
    have h2 : ∑ A ∈ K.powerset, 2 * A.card * W A = 2 * ∑ A ∈ K.powerset, A.card * W A := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [h2, h1]; ring
  have hFsum : ∀ (F : Fin N → Finset (Fin N)), (∀ v ∈ K, F v ⊆ K) →
      ∑ A ∈ K.powerset, (K.filter (fun v => Disjoint A (F v))).card * W A =
        ∑ v ∈ K, 3 ^ (F v).card * 4 ^ (K.card - (F v).card) := fun F hF => by
    have h1 : ∑ A ∈ K.powerset, (K.filter (fun v => Disjoint A (F v))).card * W A =
        ∑ A ∈ K.powerset, ∑ v ∈ K, if Disjoint A (F v) then W A else 0 :=
      Finset.sum_congr rfl (fun A _ => by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul])
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    rw [← Finset.sum_filter]; simpa [W] using sum_powerset_weight_disjoint (hF v hv) 1 3
  have hL2 := hFsum Pair hPair_sub
  have hR2 : ∑ A ∈ K.powerset, 2 * (K.filter (fun v => Disjoint A (Ncl v))).card * W A =
      2 * ∑ v ∈ K, 3 ^ (degIn G K v + 1) * 4 ^ (K.card - (degIn G K v + 1)) := by
    calc ∑ A ∈ K.powerset, 2 * (K.filter (fun v => Disjoint A (Ncl v))).card * W A
        = 2 * ∑ A ∈ K.powerset, (K.filter (fun v => Disjoint A (Ncl v))).card * W A := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
      _ = 2 * ∑ v ∈ K, 3 ^ (Ncl v).card * 4 ^ (K.card - (Ncl v).card) := by rw [hFsum Ncl hNcl_sub]
      _ = 2 * ∑ v ∈ K, 3 ^ (degIn G K v + 1) * 4 ^ (K.card - (degIn G K v + 1)) := by
          congr 1; exact Finset.sum_congr rfl (fun v hv => by rw [hNcl_card v hv])
  rw [hL1, hL2, hR1, hR2] at hsum
  have hmul : 2 * domNumOn G K * 4 ^ 12 + K.card * 3 ^ 12 ≤
      2 * K.card * 4 ^ 11 + 2 * ∑ v ∈ K, 3 ^ (degIn G K v + 1) * 4 ^ (11 - degIn G K v) := by
    have h4pos : 0 < 4 ^ K.card := pow_pos (by norm_num) K.card
    refine Nat.le_of_mul_le_mul_left ?_ h4pos
    have h1 := Nat.mul_le_mul_left (4 ^ 12) hsum
    have hL2_ge : 4 ^ K.card * (K.card * 3 ^ 12) ≤
        4 ^ 12 * ∑ v ∈ K, 3 ^ (Pair v).card * 4 ^ (K.card - (Pair v).card) := by
      rw [Finset.mul_sum]
      calc 4 ^ K.card * (K.card * 3 ^ 12)
          = ∑ _v ∈ K, 4 ^ K.card * 3 ^ 12 := by simp [Nat.mul_left_comm]
        _ ≤ ∑ v ∈ K, 4 ^ 12 * (3 ^ (Pair v).card * 4 ^ (K.card - (Pair v).card)) := by
            refine Finset.sum_le_sum (fun v hv => ?_)
            have hp12 : (Pair v).card ≤ 12 := hPair_card v hv
            have hpK : (Pair v).card ≤ K.card := Finset.card_le_card (hPair_sub v hv)
            have h34 : 3 ^ (12 - (Pair v).card) ≤ 4 ^ (12 - (Pair v).card) := Nat.pow_le_pow_left (by omega) _
            have hpow3 : 3 ^ 12 = 3 ^ (Pair v).card * 3 ^ (12 - (Pair v).card) := by
              rw [← pow_add]; congr 1; omega
            have hpow4 : 4 ^ 12 * 4 ^ (K.card - (Pair v).card) = 4 ^ K.card * 4 ^ (12 - (Pair v).card) := by
              rw [← pow_add, ← pow_add]; congr 1; omega
            calc 4 ^ K.card * 3 ^ 12
                = 4 ^ K.card * 3 ^ (Pair v).card * 3 ^ (12 - (Pair v).card) := by rw [hpow3]; ring
              _ ≤ 4 ^ K.card * 3 ^ (Pair v).card * 4 ^ (12 - (Pair v).card) :=
                  Nat.mul_le_mul_left _ h34
              _ = 3 ^ (Pair v).card * (4 ^ K.card * 4 ^ (12 - (Pair v).card)) := by ring
              _ = 3 ^ (Pair v).card * (4 ^ 12 * 4 ^ (K.card - (Pair v).card)) := by rw [hpow4]
              _ = 4 ^ 12 * (3 ^ (Pair v).card * 4 ^ (K.card - (Pair v).card)) := by ring
    have hR1_eq : 4 ^ 12 * (2 * K.card * 4 ^ (K.card - 1)) = 4 ^ K.card * (2 * K.card * 4 ^ 11) := by
      have hp : 4 ^ 12 * 4 ^ (K.card - 1) = 4 ^ K.card * 4 ^ 11 := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      calc 4 ^ 12 * (2 * K.card * 4 ^ (K.card - 1))
          = 2 * K.card * (4 ^ 12 * 4 ^ (K.card - 1)) := by ring
        _ = 2 * K.card * (4 ^ K.card * 4 ^ 11) := by rw [hp]
        _ = 4 ^ K.card * (2 * K.card * 4 ^ 11) := by ring
    have hR2_eq : 4 ^ 12 * (2 * ∑ v ∈ K, 3 ^ (degIn G K v + 1) * 4 ^ (K.card - (degIn G K v + 1))) =
        4 ^ K.card * (2 * ∑ v ∈ K, 3 ^ (degIn G K v + 1) * 4 ^ (11 - degIn G K v)) := by
      have hterm : ∑ v ∈ K, 4 ^ 12 * (3 ^ (degIn G K v + 1) * 4 ^ (K.card - (degIn G K v + 1))) =
          ∑ v ∈ K, 4 ^ K.card * (3 ^ (degIn G K v + 1) * 4 ^ (11 - degIn G K v)) := by
        refine Finset.sum_congr rfl (fun v hv => ?_)
        have hdv := hdeg_le v hv
        have hpow : 4 ^ 12 * 4 ^ (K.card - (degIn G K v + 1)) = 4 ^ K.card * 4 ^ (11 - degIn G K v) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        calc 4 ^ 12 * (3 ^ (degIn G K v + 1) * 4 ^ (K.card - (degIn G K v + 1)))
            = 3 ^ (degIn G K v + 1) * (4 ^ 12 * 4 ^ (K.card - (degIn G K v + 1))) := by ring
          _ = 3 ^ (degIn G K v + 1) * (4 ^ K.card * 4 ^ (11 - degIn G K v)) := by rw [hpow]
          _ = 4 ^ K.card * (3 ^ (degIn G K v + 1) * 4 ^ (11 - degIn G K v)) := by ring
      calc 4 ^ 12 * (2 * ∑ v ∈ K, 3 ^ (degIn G K v + 1) * 4 ^ (K.card - (degIn G K v + 1)))
          = 2 * (4 ^ 12 * ∑ v ∈ K, 3 ^ (degIn G K v + 1) * 4 ^ (K.card - (degIn G K v + 1))) := by ring
        _ = 2 * ∑ v ∈ K, 4 ^ 12 * (3 ^ (degIn G K v + 1) * 4 ^ (K.card - (degIn G K v + 1))) := by rw [Finset.mul_sum]
        _ = 2 * ∑ v ∈ K, 4 ^ K.card * (3 ^ (degIn G K v + 1) * 4 ^ (11 - degIn G K v)) := by rw [hterm]
        _ = 2 * (4 ^ K.card * ∑ v ∈ K, 3 ^ (degIn G K v + 1) * 4 ^ (11 - degIn G K v)) := by rw [← Finset.mul_sum]
        _ = 4 ^ K.card * (2 * ∑ v ∈ K, 3 ^ (degIn G K v + 1) * 4 ^ (11 - degIn G K v)) := by ring
    have hL1_eq : 4 ^ 12 * (2 * domNumOn G K * 4 ^ K.card) = 4 ^ K.card * (2 * domNumOn G K * 4 ^ 12) := by ring
    rw [Nat.mul_add, Nat.mul_add, hL1_eq, hR1_eq, hR2_eq] at h1
    rw [Nat.mul_add, Nat.mul_add]; linarith
  set K_bdry := K.filter (fun v => degIn G K v < 6)
  have hKb_le : K_bdry.card ≤ b := by
    calc K_bdry.card = ∑ _v ∈ K_bdry, 1 := by simp
      _ ≤ ∑ v ∈ K_bdry, (6 - degIn G K v) := Finset.sum_le_sum (fun v hv => by
          have := (Finset.mem_filter.mp hv).2; omega)
      _ ≤ ∑ v ∈ K, (6 - degIn G K v) := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = b := rfl
  have hsum_deg : ∑ v ∈ K, 3 ^ (degIn G K v + 1) * 4 ^ (11 - degIn G K v) ≤
      K.card * (3 ^ 7 * 4 ^ 5) + b * (3 ^ 6 * 4 ^ 6 - 3 ^ 7 * 4 ^ 5) := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not K (fun v => degIn G K v < 6)
      (fun v => 3 ^ (degIn G K v + 1) * 4 ^ (11 - degIn G K v))).symm
    have h1 : ∑ v ∈ K_bdry, 3 ^ (degIn G K v + 1) * 4 ^ (11 - degIn G K v) = K_bdry.card * (3 ^ 6 * 4 ^ 6) := by
      calc ∑ v ∈ K_bdry, 3 ^ (degIn G K v + 1) * 4 ^ (11 - degIn G K v)
          = ∑ _v ∈ K_bdry, (3 ^ 6 * 4 ^ 6) := Finset.sum_congr rfl (fun v hv => by
              have hlt := (Finset.mem_filter.mp hv).2
              have hge := hdeg_ge5 v (Finset.mem_filter.mp hv).1
              have hEq : degIn G K v = 5 := by omega
              rw [hEq])
        _ = K_bdry.card * (3 ^ 6 * 4 ^ 6) := by simp
    have h2 : ∑ v ∈ K.filter (fun v => ¬ degIn G K v < 6), 3 ^ (degIn G K v + 1) * 4 ^ (11 - degIn G K v) =
        (K.filter (fun v => ¬ degIn G K v < 6)).card * (3 ^ 7 * 4 ^ 5) := by
      calc ∑ v ∈ K.filter (fun v => ¬ degIn G K v < 6), 3 ^ (degIn G K v + 1) * 4 ^ (11 - degIn G K v)
          = ∑ _v ∈ K.filter (fun v => ¬ degIn G K v < 6), (3 ^ 7 * 4 ^ 5) := Finset.sum_congr rfl (fun v hv => by
              have hge := (Finset.mem_filter.mp hv).2
              have hle := hdeg_le v (Finset.mem_filter.mp hv).1
              have hEq : degIn G K v = 6 := by omega
              rw [hEq])
        _ = _ := by simp
    have hcard_split : K_bdry.card + (K.filter (fun v => ¬ degIn G K v < 6)).card = K.card := by
      have h := Finset.sum_filter_add_sum_filter_not K (fun v => degIn G K v < 6) (fun _ => (1 : ℕ))
      simpa [K_bdry] using h
    rw [hsplit, h1, h2]
    have hA : (3 : ℕ) ^ 7 * 4 ^ 5 = 2239488 := by norm_num
    have hB : (3 : ℕ) ^ 6 * 4 ^ 6 = 2985984 := by norm_num
    rw [hA, hB]; nlinarith
  have h4_12 : (4 : ℕ) ^ 12 = 16777216 := by norm_num
  have h4_11 : (4 : ℕ) ^ 11 = 4194304 := by norm_num
  have h3_12 : (3 : ℕ) ^ 12 = 531441 := by norm_num
  have hA : (3 : ℕ) ^ 7 * 4 ^ 5 = 2239488 := by norm_num
  have hB : (3 : ℕ) ^ 6 * 4 ^ 6 = 2985984 := by norm_num
  rw [h4_12, h4_11, h3_12] at hmul
  rw [hA, hB] at hsum_deg
  omega
theorem arrows_dom_ax_upper {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)}
    {ax bx : List ℕ} (hax : IsValidSeq ax) (hbx : IsValidSeq bx)
    (hArr : Arrows G (starForestL ax) (starForestL bx))
    (hbxD : 1 ≤ countGe bx D)
    {Ks : List (Finset (Fin N))} (_hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hbdry_le : ∀ K ∈ Ks, 3 * bdryDef G D K ≤ D - 1)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hH_deg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    ax.length ≤ W₁ + W₂ + X.card + domNumOn G K_star := by
  intro W₁ W₂
  set Ks_dom := Ks.toFinset \ Ks₁
  have hKs₁_sub : Ks₁ ⊆ Ks.toFinset := Finset.Subset.trans hKs₁ (Finset.erase_subset _ _)
  have hex_dom : ∀ K : {K // K ∈ Ks_dom}, ∃ Q, IsDomSet G K.1 Q ∧ Q.card = domNumOn G K.1 :=
    fun K => exists_min_domSet G K.1
  choose fQ hfQ_dom hfQ_card using hex_dom
  let R : SimpleGraph (Fin N) :=
    { Adj := fun u v => G.Adj u v ∧
        ((∃ K ∈ Ks₁, u ∈ K ∧ v ∈ K) ∨
         (u ∈ X ∨ v ∈ X) ∨
         (∃ K : {K // K ∈ Ks_dom}, u ∈ K.1 ∧ v ∈ K.1 ∧ (u ∈ fQ K ∨ v ∈ fQ K)))
      symm := ⟨fun _ _ h => ⟨h.1.symm, by
        rcases h.2 with ⟨K, hK1, hu, hv⟩ | (hu | hv) | ⟨K, hu, hv, huq | hvq⟩
        · exact Or.inl ⟨K, hK1, hv, hu⟩
        · exact Or.inr (Or.inl (Or.inr hu))
        · exact Or.inr (Or.inl (Or.inl hv))
        · exact Or.inr (Or.inr ⟨K, hv, hu, Or.inr huq⟩)
        · exact Or.inr (Or.inr ⟨K, hv, hu, Or.inl hvq⟩)⟩⟩
      loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩ }
  let B : SimpleGraph (Fin N) := G \ R
  rcases hArr R (fun _ _ h => h.1) with hc | hc
  · obtain ⟨c⟩ := hc
    set I_X := Finset.univ.filter (fun i : Fin ax.length => ∃ l : Fin (ax[i] + 1), c ⟨i, l⟩ ∈ X)
    set I_dom := Finset.univ.filter (fun i : Fin ax.length =>
      ∃ l : Fin (ax[i] + 1), c ⟨i, l⟩ ∈ Ks_dom.attach.biUnion fQ)
    have hIX_le : I_X.card ≤ X.card := stars_touching_le_card c X
    have hIdom_le : I_dom.card ≤ ∑ K ∈ Ks_dom, domNumOn G K := by
      calc I_dom.card ≤ (Ks_dom.attach.biUnion fQ).card := stars_touching_le_card c _
        _ ≤ ∑ K ∈ Ks_dom.attach, (fQ K).card := Finset.card_biUnion_le
        _ = ∑ K ∈ Ks_dom.attach, domNumOn G K.1 := Finset.sum_congr rfl (fun K _ => hfQ_card K)
        _ = ∑ K ∈ Ks_dom, domNumOn G K := Finset.sum_attach Ks_dom (fun K => domNumOn G K)
    set I_rem := (Finset.univ \ I_X) \ I_dom
    have hrem_in : ∀ i ∈ I_rem, ∃ K ∈ Ks₁, c ⟨i, 0⟩ ∈ K ∧ c ⟨i, ⟨1, by have := isValidSeq_pos hax i; omega⟩⟩ ∈ K := by
      intro i hi
      have hpos : 1 ≤ ax[i] := isValidSeq_pos hax i
      have hRadj : R.Adj (c ⟨i, 0⟩) (c ⟨i, ⟨1, by omega⟩⟩) :=
        c.toHom.map_rel (starForest_adj_center_leaf (s := ax.length) (n := fun r => ax[r]) i ⟨0, by omega⟩)
      rcases hRadj.2 with ⟨K, hK1, hu, hv⟩ | (hu | hv) | ⟨K, _, _, huq | hvq⟩
      · exact ⟨K, hK1, hu, hv⟩
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, hu⟩) (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).2
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, by omega⟩, hv⟩) (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).2
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0,
          Finset.mem_biUnion.mpr ⟨K, Finset.mem_attach .., huq⟩⟩) (Finset.mem_sdiff.mp hi).2
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, by omega⟩,
          Finset.mem_biUnion.mpr ⟨K, Finset.mem_attach .., hvq⟩⟩) (Finset.mem_sdiff.mp hi).2
    have hrem_le : I_rem.card ≤ W₁ := by
      have hsub_u : I_rem ⊆ Ks₁.biUnion (fun K =>
          I_rem.filter (fun i => c ⟨i, 0⟩ ∈ K ∧ c ⟨i, ⟨1, by have := isValidSeq_pos hax i; omega⟩⟩ ∈ K)) := by
        intro i hi; obtain ⟨K, hK1, hu, hv⟩ := hrem_in i hi
        exact Finset.mem_biUnion.mpr ⟨K, hK1, Finset.mem_filter.mpr ⟨hi, hu, hv⟩⟩
      refine le_trans (Finset.card_le_card hsub_u) (le_trans Finset.card_biUnion_le (Finset.sum_le_sum (fun K _ => ?_)))
      set S_K := I_rem.filter (fun i => c ⟨i, 0⟩ ∈ K ∧ c ⟨i, ⟨1, by have := isValidSeq_pos hax i; omega⟩⟩ ∈ K)
      set img0 := S_K.image (fun i => c ⟨i, 0⟩)
      set img1 := S_K.image (fun i => c ⟨i, ⟨1, by have := isValidSeq_pos hax i; omega⟩⟩)
      have hinj0 : Function.Injective (fun i : Fin ax.length => c ⟨i, 0⟩) :=
        fun _ _ h => congrArg Sigma.fst (c.injective h)
      have hinj1 : Function.Injective (fun i : Fin ax.length => c ⟨i, ⟨1, by have := isValidSeq_pos hax i; omega⟩⟩) :=
        fun _ _ h => congrArg Sigma.fst (c.injective h)
      have hdisj01 : Disjoint img0 img1 := Finset.disjoint_left.mpr (fun v h0 h1 => by
        rcases Finset.mem_image.mp h0 with ⟨i0, _, rfl⟩
        rcases Finset.mem_image.mp h1 with ⟨i1, _, hEq⟩
        have hsig := c.injective hEq
        have hi : i1 = i0 := congrArg Sigma.fst hsig
        subst hi; have h2 := eq_of_heq (Sigma.ext_iff.mp hsig).2; simp [Fin.ext_iff] at h2)
      have hsubK : img0 ∪ img1 ⊆ K := Finset.union_subset
        (fun _ hv => by rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩; exact (Finset.mem_filter.mp hi).2.1)
        (fun _ hv => by rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩; exact (Finset.mem_filter.mp hi).2.2)
      have hc := Finset.card_le_card hsubK
      rw [Finset.card_union_of_disjoint hdisj01, Finset.card_image_of_injective _ hinj0,
          Finset.card_image_of_injective _ hinj1] at hc
      omega
    have hax_le : ax.length ≤ W₁ + X.card + ∑ K ∈ Ks_dom, domNumOn G K := by
      have h1 : (Finset.univ : Finset (Fin ax.length)).card ≤ I_rem.card + I_X.card + I_dom.card := by
        have hs1 := Finset.card_sdiff_add_card_inter (Finset.univ \ I_X) I_dom
        have hs2 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin ax.length)) I_X
        have hi1 : ((Finset.univ \ I_X) ∩ I_dom).card ≤ I_dom.card := Finset.card_le_card Finset.inter_subset_right
        have hi2 : ((Finset.univ : Finset (Fin ax.length)) ∩ I_X).card ≤ I_X.card := Finset.card_le_card Finset.inter_subset_right
        dsimp only [I_rem]; omega
      rw [Finset.card_univ, Fintype.card_fin] at h1; omega
    have hKs_dom_eq : Ks_dom = insert K_star ((Ks.toFinset.erase K_star) \ Ks₁) := by
      ext K; simp only [Ks_dom, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      constructor
      · intro ⟨hKf, hnot⟩
        by_cases hEq : K = K_star; exact Or.inl hEq; exact Or.inr ⟨⟨hEq, hKf⟩, hnot⟩
      · rintro (hEq | ⟨⟨_, hKf⟩, hnot⟩)
        · rw [hEq]; exact ⟨List.mem_toFinset.mpr hK, fun h => (Finset.notMem_erase K_star Ks.toFinset) (hKs₁ h)⟩
        · exact ⟨hKf, hnot⟩
    have hK_not2 : K_star ∉ (Ks.toFinset.erase K_star) \ Ks₁ := fun h =>
      (Finset.notMem_erase K_star Ks.toFinset) (Finset.mem_sdiff.mp h).1
    rw [hKs_dom_eq, Finset.sum_insert hK_not2] at hax_le
    have hsum2 : ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, domNumOn G K ≤ W₂ :=
      Finset.sum_le_sum (fun K hK2 => by
        have hKl : K ∈ Ks := List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hK2).1)
        exact domNumOn_oddDegDComp_le_half hD (hcomp K hKl) (hbdry_le K hKl))
    omega
  · obtain ⟨c⟩ := hc
    exfalso
    have hbx_pos : 0 < bx.length := isValidSeq_length_pos hbx
    have hbx0 : D ≤ bx[0]'hbx_pos := (getElem_ge_iff_lt_countGe hbx.2.2 hbx_pos D).mpr (by omega)
    set i0 : Fin bx.length := ⟨0, hbx_pos⟩
    have hdegB : D ≤ B.degree (c ⟨i0, 0⟩) := by
      rw [← B.card_neighborFinset_eq_degree]
      have hsub : (Finset.univ : Finset (Fin bx[i0])).image (fun l => c ⟨i0, l.succ⟩) ⊆
          B.neighborFinset (c ⟨i0, 0⟩) := fun w hw => by
        rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
        exact (mem_neighborFinset ..).mpr (c.toHom.map_rel (starForest_adj_center_leaf (s := bx.length) (n := fun r => bx[r]) i0 l))
      have hinj : Function.Injective (fun l : Fin bx[i0] => c ⟨i0, l.succ⟩) := fun _ _ h =>
        Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hc; exact le_trans hbx0 hc
    have hnotX : ∀ l : Fin (bx[i0] + 1), c ⟨i0, l⟩ ∉ X := fun l hl => by
      by_cases hl0 : l = 0
      · subst hl0
        have hBadj : B.Adj (c ⟨i0, 0⟩) (c ⟨i0, ⟨1, by change 1 < bx[0] + 1; omega⟩⟩) :=
          c.toHom.map_rel (starForest_adj_center_leaf (s := bx.length) (n := fun r => bx[r]) i0 ⟨0, by change 0 < bx[0]; omega⟩)
        exact hBadj.2 ⟨hBadj.1, Or.inr (Or.inl (Or.inl hl))⟩
      · have hlp : 0 < l.val := Fin.pos_of_ne_zero hl0
        have hl' : l = (⟨l.val - 1, by have := l.isLt; omega⟩ : Fin bx[i0]).succ := Fin.ext (by simp; omega)
        have hBadj : B.Adj (c ⟨i0, 0⟩) (c ⟨i0, l⟩) := by
          rw [hl']; exact c.toHom.map_rel (starForest_adj_center_leaf (s := bx.length) (n := fun r => bx[r]) i0 ⟨l.val - 1, by have := l.isLt; omega⟩)
        exact hBadj.2 ⟨hBadj.1, Or.inr (Or.inl (Or.inr hl))⟩
    have hnotK : ∀ K ∈ Ks, c ⟨i0, 0⟩ ∉ K := fun K hKm hc0 => by
      have hKb := hbdry_le K hKm
      have hdv : 1 ≤ degIn G K (c ⟨i0, 0⟩) := by
        have hdef : D - degIn G K (c ⟨i0, 0⟩) ≤ bdryDef G D K :=
          Finset.single_le_sum (f := fun x => D - degIn G K x) (fun _ _ => Nat.zero_le _) hc0
        omega
      have hexR : ∃ u : Fin N, R.Adj (c ⟨i0, 0⟩) u := by
        by_cases hK1 : K ∈ Ks₁
        · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [← degIn_eq_card_nbrIn]; omega : 0 < (nbrIn G K (c ⟨i0, 0⟩)).card)
          exact ⟨u, (Finset.mem_filter.mp hu).2, Or.inl ⟨K, hK1, hc0, (Finset.mem_filter.mp hu).1⟩⟩
        · have hKd : K ∈ Ks_dom := Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hKm, hK1⟩
          rcases (hfQ_dom ⟨K, hKd⟩).2 _ hc0 with hvQ | ⟨u, huQ, huv⟩
          · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [← degIn_eq_card_nbrIn]; omega : 0 < (nbrIn G K (c ⟨i0, 0⟩)).card)
            exact ⟨u, (Finset.mem_filter.mp hu).2, Or.inr (Or.inr ⟨⟨K, hKd⟩, hc0, (Finset.mem_filter.mp hu).1, Or.inl hvQ⟩)⟩
          · exact ⟨u, huv.symm, Or.inr (Or.inr ⟨⟨K, hKd⟩, hc0, (hfQ_dom ⟨K, hKd⟩).1 huQ, Or.inr huQ⟩)⟩
      obtain ⟨u, huR⟩ := hexR
      have hGdeg : G.degree (c ⟨i0, 0⟩) = D := (hcomp K hKm).hdeg_G _ hc0
      have hsub : B.neighborFinset (c ⟨i0, 0⟩) ⊆ (G.neighborFinset (c ⟨i0, 0⟩)).erase u := fun w hw => by
        have hBadj := (mem_neighborFinset ..).mp hw
        exact Finset.mem_erase.mpr ⟨fun hEq => hBadj.2 (hEq ▸ huR), (mem_neighborFinset ..).mpr hBadj.1⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem ((mem_neighborFinset ..).mpr huR.1),
          B.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hc
      omega
    set H := deleteVertsEdges (delIntEdgesList G Ks) X
    have hsubH : (Finset.univ : Finset (Fin bx[i0])).image (fun l => c ⟨i0, l.succ⟩) ⊆ H.neighborFinset (c ⟨i0, 0⟩) := by
      intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
      rw [mem_neighborFinset]
      have hBadj : B.Adj (c ⟨i0, 0⟩) (c ⟨i0, l.succ⟩) :=
        c.toHom.map_rel (starForest_adj_center_leaf (s := bx.length) (n := fun r => bx[r]) i0 l)
      exact ⟨(delIntEdgesList_adj_iff G Ks _ _).mpr ⟨hBadj.1, fun K hKm ⟨hc0, _⟩ => hnotK K hKm hc0⟩,
             hnotX 0, hnotX l.succ⟩
    have hinj : Function.Injective (fun l : Fin bx[i0] => c ⟨i0, l.succ⟩) := fun _ _ h =>
      Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
    have hc := Finset.card_le_card hsubH
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
        H.card_neighborFinset_eq_degree] at hc
    have hH := hH_deg (c ⟨i0, 0⟩)
    have hbx_eq : bx[i0] = bx[0] := rfl
    omega
private lemma star6_count_on_subset {N : ℕ} {G B : SimpleGraph (Fin N)} (hBG : B ≤ G)
    {bx : List ℕ} (c : (starForestL bx).Copy B)
    {Ks : List (Finset (Fin N))} (hdisj : Ks.Pairwise Disjoint)
    {K U : Finset (Fin N)} (hKl : K ∈ Ks) (hUK : U ⊆ K)
    (hbdry_deg : ∑ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G 6 K)
    (JK : Finset (Fin bx.length))
    (hJK_deg : ∀ i ∈ JK, 6 ≤ bx[i])
    (hJK_ctr : ∀ i ∈ JK, c ⟨i, 0⟩ ∈ U)
    (hJK_leaf : ∀ i ∈ JK, ∀ l : Fin bx[i], c ⟨i, l.succ⟩ ∈ K → c ⟨i, l.succ⟩ ∈ U) :
    7 * JK.card ≤ U.card + bdryDef G 6 K := by
  let V_in : Fin bx.length → Finset (Fin N) := fun i =>
    ((Finset.univ : Finset (Fin (bx[i] + 1))).image (fun l => c ⟨i, l⟩)).filter (· ∈ U)
  let E_out : Fin bx.length → Finset (Fin N) := fun i =>
    ((Finset.univ : Finset (Fin bx[i])).image (fun l => c ⟨i, l.succ⟩)).filter (· ∉ K)
  have hdisj_V : Set.PairwiseDisjoint (↑JK : Set (Fin bx.length)) V_in := fun i₁ _ i₂ _ hne =>
    Finset.disjoint_left.mpr (fun _ h1 h2 => by
      rcases Finset.mem_image.mp (Finset.mem_filter.mp h1).1 with ⟨l1, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp h2).1 with ⟨l2, _, hEq⟩
      exact hne (congrArg Sigma.fst (c.injective hEq)).symm)
  have hper : ∀ i ∈ JK, 7 ≤ (V_in i).card + (E_out i).card := fun i hi => by
    have hbi := hJK_deg i hi
    have hall : (Finset.univ : Finset (Fin (bx[i] + 1))).image (fun l => c ⟨i, l⟩) ⊆ V_in i ∪ E_out i := fun _ hv => by
      rcases Finset.mem_image.mp hv with ⟨l, _, rfl⟩
      by_cases hl0 : l = 0
      · subst hl0
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hJK_ctr i hi⟩)
      · have hlp : 0 < l.val := Fin.pos_of_ne_zero hl0
        have hl' : l = (⟨l.val - 1, by have := l.isLt; omega⟩ : Fin bx[i]).succ := Fin.ext (by simp; omega)
        by_cases hvK : c ⟨i, l⟩ ∈ K
        · have hvU : c ⟨i, l⟩ ∈ U := by rw [hl'] at hvK ⊢; exact hJK_leaf i hi _ hvK
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hvU⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨by rw [hl']; exact Finset.mem_image_of_mem _ (Finset.mem_univ _), hvK⟩)
    have hinj : Function.Injective (fun l : Fin (bx[i] + 1) => c ⟨i, l⟩) := fun _ _ h =>
      eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2
    have hc := le_trans (Finset.card_le_card hall) (Finset.card_union_le _ _)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hc; omega
  have hV_sum : ∑ i ∈ JK, (V_in i).card ≤ U.card := by
    rw [← Finset.card_biUnion hdisj_V]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ _ hv => (Finset.mem_filter.mp hv).2))
  have hdisj_mem : ∀ K' ∈ Ks, K' ≠ K → Disjoint K' K := fun K' hK' hne => by
    have haux : ∀ L : List (Finset (Fin N)), L.Pairwise Disjoint →
        ∀ A ∈ L, ∀ C ∈ L, A ≠ C → Disjoint A C := by
      intro L hL; induction hL with
      | nil => intro _ h; cases h
      | @cons X xs hX _ ih =>
        intro A hA C hC hneAC
        rcases List.mem_cons.mp hA with rfl | hA'
        · rcases List.mem_cons.mp hC with rfl | hC'
          · exact absurd rfl hneAC
          · exact hX C hC'
        · rcases List.mem_cons.mp hC with rfl | hC'
          · exact (hX A hA').symm
          · exact ih A hA' C hC' hneAC
    exact haux Ks hdisj K' hK' K hKl hne
  have hE_sum : ∑ i ∈ JK, (E_out i).card ≤ bdryDef G 6 K := by
    have hper_e : ∀ i ∈ JK, (E_out i).card ≤ (delIntEdgesList G Ks).degree (c ⟨i, 0⟩) := fun i hi => by
      rw [← (delIntEdgesList G Ks).card_neighborFinset_eq_degree]
      refine Finset.card_le_card (fun v hv => ?_)
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hv).1 with ⟨l, _, rfl⟩
      have hvNotK : c ⟨i, l.succ⟩ ∉ K := (Finset.mem_filter.mp hv).2
      have hBadj : B.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
        c.toHom.map_rel (starForest_adj_center_leaf (s := bx.length) (n := fun r => bx[r]) i l)
      exact (mem_neighborFinset ..).mpr ((delIntEdgesList_adj_iff G Ks _ _).mpr ⟨hBG hBadj, fun K' hK' ⟨h0, h1⟩ => by
        by_cases hEq' : K' = K
        · exact hvNotK (hEq' ▸ h1)
        · exact Finset.disjoint_left.mp (hdisj_mem K' hK' hEq') h0 (hUK (hJK_ctr i hi))⟩)
    have hinj0 : Function.Injective (fun i : Fin bx.length => c ⟨i, 0⟩) := fun _ _ h => congrArg Sigma.fst (c.injective h)
    calc ∑ i ∈ JK, (E_out i).card
        ≤ ∑ i ∈ JK, (delIntEdgesList G Ks).degree (c ⟨i, 0⟩) := Finset.sum_le_sum hper_e
      _ = ∑ v ∈ JK.image (fun i => c ⟨i, 0⟩), (delIntEdgesList G Ks).degree v := by
            rw [Finset.sum_image (fun _ _ _ _ h => hinj0 h)]
      _ ≤ ∑ v ∈ K, (delIntEdgesList G Ks).degree v :=
            Finset.sum_le_sum_of_subset (fun _ hv => by
              rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩; exact hUK (hJK_ctr i hi))
      _ ≤ bdryDef G 6 K := hbdry_deg
  have htot := Finset.sum_le_sum hper
  rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib] at htot; omega
theorem shiftFam_k0_D_Cb_D6_small_ax {N w : ℕ} {G : SimpleGraph (Fin N)}
    {ax bx : List ℕ} (hax : IsValidSeq ax) (_hbx : IsValidSeq bx)
    (hArr : Arrows G (starForestL ax) (starForestL bx))
    {Ks : List (Finset (Fin N))} (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G 6 K)
    (hbdry6 : ∀ K ∈ Ks, bdryDef G 6 K ≤ 1)
    (hbdry_deg : ∀ K ∈ Ks, ∑ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G 6 K)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks) (hw_eq : K_star.card / 2 = w)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hH_deg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ 5)
    (hax_le_W1 : ax.length ≤ ∑ K ∈ Ks₁, K.card / 2) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    ax.length + countGe bx 6 - 1 ≤ W₁ + W₂ + X.card + gap2Q w (bdryDef G 6 K_star) 6 - 1 := by
  intro W₁ W₂
  have hK_mem : K_star ∈ Ks.toFinset := List.mem_toFinset.mpr hK
  have hKs₁_sub : Ks₁ ⊆ Ks.toFinset := Finset.Subset.trans hKs₁ (Finset.erase_subset _ _)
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
  have hK₀_l : K₀ ∈ Ks := List.mem_toFinset.mp hK₀_f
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
  have hq_le_half : ∀ K ∈ Ks.toFinset, gap2Q (K.card / 2) (bdryDef G 6 K) 6 ≤ K.card / 2 := fun K hKf => by
    have hKl := List.mem_toFinset.mp hKf
    have hb1 := hbdry6 K hKl
    have hge := (hcomp K hKl).hge
    unfold gap2Q; omega
  have hRest_q : ∑ K ∈ Rest, gap2Q (K.card / 2) (bdryDef G 6 K) 6 ≤ ∑ K ∈ Rest, K.card / 2 :=
    Finset.sum_le_sum (fun K hKR =>
      hq_le_half K (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hKR).2).2).1)
  set r := ax.length - ∑ K ∈ Ks₁', K.card / 2
  have hr_pos : 1 ≤ r := by omega
  have hr_le : r ≤ K₀.card / 2 := by omega
  have hcolor : ∀ (S0 : Finset (Fin N)), S0 ⊆ K₀ →
      (∑ K ∈ Ks₁', K.card / 2) + S0.card < ax.length →
      (IsDomSet G K₀ S0 ∨ True) →
      countGe bx 6 ≤ X.card +
        (if IsDomSet G K₀ S0 then 0 else ((K₀ \ S0).card + bdryDef G 6 K₀) / 7) +
        gap2Q w (bdryDef G 6 K_star) 6 + ∑ K ∈ Rest, gap2Q (K.card / 2) (bdryDef G 6 K) 6 := by
    intro S0 hS0K hS0_lt _
    let R : SimpleGraph (Fin N) :=
      { Adj := fun u v => G.Adj u v ∧
          ((∃ K ∈ Ks₁', u ∈ K ∧ v ∈ K) ∨ (u ∈ K₀ ∧ v ∈ K₀ ∧ (u ∈ S0 ∨ v ∈ S0)))
        symm := ⟨fun _ _ h => ⟨h.1.symm, by
          rcases h.2 with ⟨K, hK1, hu, hv⟩ | ⟨hu, hv, huS | hvS⟩
          · exact Or.inl ⟨K, hK1, hv, hu⟩
          · exact Or.inr ⟨hv, hu, Or.inr huS⟩
          · exact Or.inr ⟨hv, hu, Or.inl hvS⟩⟩⟩
        loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩ }
    let B : SimpleGraph (Fin N) := G \ R
    rcases hArr R (fun _ _ h => h.1) with hc | hc
    · obtain ⟨c⟩ := hc
      exfalso
      set I_S := Finset.univ.filter (fun i : Fin ax.length => ∃ l : Fin (ax[i] + 1), c ⟨i, l⟩ ∈ S0)
      have hIS_le : I_S.card ≤ S0.card := stars_touching_le_card c S0
      set I_rem := Finset.univ \ I_S
      have hrem_in : ∀ i ∈ I_rem, ∃ K ∈ Ks₁', c ⟨i, 0⟩ ∈ K ∧ c ⟨i, ⟨1, by have := isValidSeq_pos hax i; omega⟩⟩ ∈ K := by
        intro i hi
        have hpos : 1 ≤ ax[i] := isValidSeq_pos hax i
        have hRadj : R.Adj (c ⟨i, 0⟩) (c ⟨i, ⟨1, by omega⟩⟩) :=
          c.toHom.map_rel (starForest_adj_center_leaf (s := ax.length) (n := fun r => ax[r]) i ⟨0, by omega⟩)
        rcases hRadj.2 with ⟨K, hK1, hu, hv⟩ | ⟨_, _, huS | hvS⟩
        · exact ⟨K, hK1, hu, hv⟩
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, huS⟩) (Finset.mem_sdiff.mp hi).2
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, by omega⟩, hvS⟩) (Finset.mem_sdiff.mp hi).2
      have hrem_le : I_rem.card ≤ ∑ K ∈ Ks₁', K.card / 2 := by
        have hsub_u : I_rem ⊆ Ks₁'.biUnion (fun K =>
            I_rem.filter (fun i => c ⟨i, 0⟩ ∈ K ∧ c ⟨i, ⟨1, by have := isValidSeq_pos hax i; omega⟩⟩ ∈ K)) := fun i hi => by
          obtain ⟨K, hK1, hu, hv⟩ := hrem_in i hi
          exact Finset.mem_biUnion.mpr ⟨K, hK1, Finset.mem_filter.mpr ⟨hi, hu, hv⟩⟩
        refine le_trans (Finset.card_le_card hsub_u) (le_trans Finset.card_biUnion_le (Finset.sum_le_sum (fun K _ => ?_)))
        set S_K := I_rem.filter (fun i => c ⟨i, 0⟩ ∈ K ∧ c ⟨i, ⟨1, by have := isValidSeq_pos hax i; omega⟩⟩ ∈ K)
        have hinj0 : Function.Injective (fun i : Fin ax.length => c ⟨i, 0⟩) := fun _ _ h => congrArg Sigma.fst (c.injective h)
        have hinj1 : Function.Injective (fun i : Fin ax.length => c ⟨i, ⟨1, by have := isValidSeq_pos hax i; omega⟩⟩) := fun _ _ h => congrArg Sigma.fst (c.injective h)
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
      have hpart := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin ax.length)) I_S
      have hi : ((Finset.univ : Finset (Fin ax.length)) ∩ I_S).card ≤ I_S.card := Finset.card_le_card Finset.inter_subset_right
      rw [Finset.card_univ, Fintype.card_fin] at hpart
      dsimp only [I_rem] at hrem_le; omega
    · obtain ⟨c⟩ := hc
      set Big := (Finset.univ : Finset (Fin bx.length)).filter (fun i => 6 ≤ bx[i])
      set I_X := Finset.univ.filter (fun i : Fin bx.length => ∃ l : Fin (bx[i] + 1), c ⟨i, l⟩ ∈ X)
      have hIX_le : I_X.card ≤ X.card := stars_touching_le_card c X
      set J := Big \ I_X
      have hdegB_lt : ∀ v : Fin N, (∃ K ∈ Ks₁', v ∈ K) ∨ v ∈ S0 ∨ (IsDomSet G K₀ S0 ∧ v ∈ K₀) → B.degree v ≤ 5 := by
        intro v hv
        have hexR : ∃ K ∈ Ks, v ∈ K ∧ ∃ u, R.Adj v u := by
          rcases hv with ⟨K, hK1', hvK⟩ | hvS | ⟨hdom, hvK0⟩
          · have hKl := List.mem_toFinset.mp (hKs₁'_f hK1')
            have hb1 := hbdry6 K hKl
            have hdv : 1 ≤ degIn G K v := by
              have hdef : 6 - degIn G K v ≤ bdryDef G 6 K :=
                Finset.single_le_sum (f := fun x => 6 - degIn G K x) (fun _ _ => Nat.zero_le _) hvK
              omega
            obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [← degIn_eq_card_nbrIn]; omega : 0 < (nbrIn G K v).card)
            exact ⟨K, hKl, hvK, u, (Finset.mem_filter.mp hu).2, Or.inl ⟨K, hK1', hvK, (Finset.mem_filter.mp hu).1⟩⟩
          · have hvK0 := hS0K hvS
            have hb1 := hbdry6 K₀ hK₀_l
            have hdv : 1 ≤ degIn G K₀ v := by
              have hdef : 6 - degIn G K₀ v ≤ bdryDef G 6 K₀ :=
                Finset.single_le_sum (f := fun x => 6 - degIn G K₀ x) (fun _ _ => Nat.zero_le _) hvK0
              omega
            obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [← degIn_eq_card_nbrIn]; omega : 0 < (nbrIn G K₀ v).card)
            exact ⟨K₀, hK₀_l, hvK0, u, (Finset.mem_filter.mp hu).2, Or.inr ⟨hvK0, (Finset.mem_filter.mp hu).1, Or.inl hvS⟩⟩
          · rcases hdom.2 v hvK0 with hvS | ⟨u, huS, huv⟩
            · have hb1 := hbdry6 K₀ hK₀_l
              have hdv : 1 ≤ degIn G K₀ v := by
                have hdef : 6 - degIn G K₀ v ≤ bdryDef G 6 K₀ :=
                  Finset.single_le_sum (f := fun x => 6 - degIn G K₀ x) (fun _ _ => Nat.zero_le _) hvK0
                omega
              obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [← degIn_eq_card_nbrIn]; omega : 0 < (nbrIn G K₀ v).card)
              exact ⟨K₀, hK₀_l, hvK0, u, (Finset.mem_filter.mp hu).2, Or.inr ⟨hvK0, (Finset.mem_filter.mp hu).1, Or.inl hvS⟩⟩
            · exact ⟨K₀, hK₀_l, hvK0, u, huv.symm, Or.inr ⟨hvK0, hS0K huS, Or.inr huS⟩⟩
        obtain ⟨K, hKl, hvK, u, huR⟩ := hexR
        have hGdeg : G.degree v = 6 := (hcomp K hKl).hdeg_G v hvK
        have hsub : B.neighborFinset v ⊆ (G.neighborFinset v).erase u := fun w hw => by
          have hBadj := (mem_neighborFinset ..).mp hw
          exact Finset.mem_erase.mpr ⟨fun hEq => hBadj.2 (hEq ▸ huR), (mem_neighborFinset ..).mpr hBadj.1⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem ((mem_neighborFinset ..).mpr huR.1),
            B.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hc; omega
      have hJ_ctr : ∀ i ∈ J, ∃ K ∈ Ks.toFinset \ Ks₁', c ⟨i, 0⟩ ∈ K := fun i hi => by
        have hbi : 6 ≤ bx[i] := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
        have hnotX : ∀ l : Fin (bx[i] + 1), c ⟨i, l⟩ ∉ X := fun l hl =>
          (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hl⟩)
        have hdegB : 6 ≤ B.degree (c ⟨i, 0⟩) := by
          rw [← B.card_neighborFinset_eq_degree]
          have hsub : (Finset.univ : Finset (Fin bx[i])).image (fun l => c ⟨i, l.succ⟩) ⊆ B.neighborFinset (c ⟨i, 0⟩) := fun _ hw => by
            rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
            exact (mem_neighborFinset ..).mpr (c.toHom.map_rel (starForest_adj_center_leaf (s := bx.length) (n := fun r => bx[r]) i l))
          have hinj : Function.Injective (fun l : Fin bx[i] => c ⟨i, l.succ⟩) := fun _ _ h =>
            Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
          have hc := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hc; omega
        by_contra hno; push Not at hno
        have hnotK : ∀ K ∈ Ks, c ⟨i, 0⟩ ∉ K := fun K hKm hc0 => by
          by_cases h1 : K ∈ Ks₁'
          · have := hdegB_lt _ (Or.inl ⟨K, h1, hc0⟩); omega
          · exact hno K (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hKm, h1⟩) hc0
        set H := deleteVertsEdges (delIntEdgesList G Ks) X
        have hsubH : (Finset.univ : Finset (Fin bx[i])).image (fun l => c ⟨i, l.succ⟩) ⊆ H.neighborFinset (c ⟨i, 0⟩) := fun _ hw => by
          rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
          rw [mem_neighborFinset]
          have hBadj : B.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
            c.toHom.map_rel (starForest_adj_center_leaf (s := bx.length) (n := fun r => bx[r]) i l)
          exact ⟨(delIntEdgesList_adj_iff G Ks _ _).mpr ⟨hBadj.1, fun K hKm ⟨hc0, _⟩ => hnotK K hKm hc0⟩,
                 hnotX 0, hnotX l.succ⟩
        have hinj : Function.Injective (fun l : Fin bx[i] => c ⟨i, l.succ⟩) := fun _ _ h =>
          Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
        have hc := Finset.card_le_card hsubH
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, H.card_neighborFinset_eq_degree] at hc
        have := hH_deg (c ⟨i, 0⟩); omega
      have hperK : ∀ K ∈ Ks.toFinset \ Ks₁',
          (J.filter (fun i => c ⟨i, 0⟩ ∈ K)).card ≤
            if K = K₀ then (if IsDomSet G K₀ S0 then 0 else ((K₀ \ S0).card + bdryDef G 6 K₀) / 7)
            else gap2Q (K.card / 2) (bdryDef G 6 K) 6 := by
        intro K hKm
        have hKl : K ∈ Ks := List.mem_toFinset.mp (Finset.mem_sdiff.mp hKm).1
        set JK := J.filter (fun i => c ⟨i, 0⟩ ∈ K)
        by_cases hEq0 : K = K₀
        · rw [if_pos hEq0]
          have hJK_K0 : ∀ i ∈ JK, c ⟨i, 0⟩ ∈ K₀ := fun i hi => hEq0 ▸ (Finset.mem_filter.mp hi).2
          split_ifs with hdom
          · apply Nat.le_zero.mpr; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro i hi
            have hc0 : c ⟨i, 0⟩ ∈ K₀ := hJK_K0 i hi
            have hbi : 6 ≤ bx[i] := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).1).2
            have hdegB : 6 ≤ B.degree (c ⟨i, 0⟩) := by
              rw [← B.card_neighborFinset_eq_degree]
              have hsub : (Finset.univ : Finset (Fin bx[i])).image (fun l => c ⟨i, l.succ⟩) ⊆ B.neighborFinset (c ⟨i, 0⟩) := fun _ hw => by
                rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
                exact (mem_neighborFinset ..).mpr (c.toHom.map_rel (starForest_adj_center_leaf (s := bx.length) (n := fun r => bx[r]) i l))
              have hinj : Function.Injective (fun l : Fin bx[i] => c ⟨i, l.succ⟩) := fun _ _ h =>
                Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
              have hc := Finset.card_le_card hsub
              rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hc; omega
            have := hdegB_lt _ (Or.inr (Or.inr ⟨hdom, hc0⟩)); omega
          ·
            have h7 : 7 * JK.card ≤ (K₀ \ S0).card + bdryDef G 6 K₀ :=
              star6_count_on_subset (B := B) (fun _ _ h => h.1) c hdisj hK₀_l Finset.sdiff_subset (hbdry_deg K₀ hK₀_l) JK
                (fun i hi => (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).1).2)
                (fun i hi => Finset.mem_sdiff.mpr ⟨hJK_K0 i hi, fun hS => by
                  have hbi : 6 ≤ bx[i] := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).1).2
                  have hdegB : 6 ≤ B.degree (c ⟨i, 0⟩) := by
                    rw [← B.card_neighborFinset_eq_degree]
                    have hsub : (Finset.univ : Finset (Fin bx[i])).image (fun l => c ⟨i, l.succ⟩) ⊆ B.neighborFinset (c ⟨i, 0⟩) := fun _ hw => by
                      rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
                      exact (mem_neighborFinset ..).mpr (c.toHom.map_rel (starForest_adj_center_leaf (s := bx.length) (n := fun r => bx[r]) i l))
                    have hinj : Function.Injective (fun l : Fin bx[i] => c ⟨i, l.succ⟩) := fun _ _ h =>
                      Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
                    have hc := Finset.card_le_card hsub
                    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hc; omega
                  have := hdegB_lt _ (Or.inr (Or.inl hS)); omega⟩)
                (fun i hi l hvK => Finset.mem_sdiff.mpr ⟨hvK, fun hvS => by
                  have hBadj : B.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
                    c.toHom.map_rel (starForest_adj_center_leaf (s := bx.length) (n := fun r => bx[r]) i l)
                  exact hBadj.2 ⟨hBadj.1, Or.inr ⟨hJK_K0 i hi, hvK, Or.inr hvS⟩⟩⟩)
            omega
        · rw [if_neg hEq0]
          have h7 : 7 * JK.card ≤ K.card + bdryDef G 6 K :=
            star6_count_on_subset (B := B) (fun _ _ h => h.1) c hdisj hKl Finset.Subset.rfl (hbdry_deg K hKl) JK
              (fun i hi => (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).1).2)
              (fun i hi => (Finset.mem_filter.mp hi).2)
              (fun _ _ _ hvK => hvK)
          have hcardK : K.card = 2 * (K.card / 2) + 1 := by have := oddDegDComp_card_eq (hcomp K hKl); omega
          unfold gap2Q; omega
      have hJ_le : J.card ≤ (if IsDomSet G K₀ S0 then 0 else ((K₀ \ S0).card + bdryDef G 6 K₀) / 7) +
          gap2Q w (bdryDef G 6 K_star) 6 + ∑ K ∈ Rest, gap2Q (K.card / 2) (bdryDef G 6 K) 6 := by
        have hsub : J ⊆ (Ks.toFinset \ Ks₁').biUnion (fun K => J.filter (fun i => c ⟨i, 0⟩ ∈ K)) := fun i hi => by
          obtain ⟨K, hKm, hc0⟩ := hJ_ctr i hi
          exact Finset.mem_biUnion.mpr ⟨K, hKm, Finset.mem_filter.mpr ⟨hi, hc0⟩⟩
        have hsum_K := le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le (Finset.sum_le_sum hperK))
        have hK₀_in : K₀ ∈ Ks.toFinset \ Ks₁' := Finset.mem_sdiff.mpr ⟨hK₀_f, hK₀_not⟩
        have hKstar_in : K_star ∈ (Ks.toFinset \ Ks₁').erase K₀ :=
          Finset.mem_erase.mpr ⟨hK₀_ne.symm, Finset.mem_sdiff.mpr ⟨hK_mem, hKstar_not1'⟩⟩
        rw [← Finset.add_sum_erase _ _ hK₀_in, if_pos rfl, ← Finset.add_sum_erase _ _ hKstar_in,
            if_neg hK₀_ne.symm, hw_eq] at hsum_K
        have hRest_eq : ∑ K ∈ Rest, (if K = K₀ then (if IsDomSet G K₀ S0 then 0 else ((K₀ \ S0).card + bdryDef G 6 K₀) / 7)
            else gap2Q (K.card / 2) (bdryDef G 6 K) 6) = ∑ K ∈ Rest, gap2Q (K.card / 2) (bdryDef G 6 K) 6 :=
          Finset.sum_congr rfl (fun K hKR => if_neg (Finset.mem_erase.mp (Finset.mem_erase.mp hKR).2).1)
        rw [hRest_eq] at hsum_K; omega
      have hBig_eq : Big.card = countGe bx 6 := (countGe_eq_card_fin bx 6).symm
      have hpart := Finset.card_sdiff_add_card_inter Big I_X
      have hi : (Big ∩ I_X).card ≤ I_X.card := Finset.card_le_card Finset.inter_subset_right
      dsimp only [J] at hJ_le; omega
  by_cases hdom0 : r ≤ domNumOn G K₀
  · have hr_lt_K0 : r - 1 ≤ K₀.card := by have := (hcomp K₀ hK₀_l).hge; omega
    obtain ⟨S0, hS0K, hS0c⟩ := Finset.exists_subset_card_eq hr_lt_K0
    have hc := hcolor S0 hS0K (by omega) (Or.inr trivial)
    have hK₀_odd : K₀.card = 2 * (K₀.card / 2) + 1 := by have := oddDegDComp_card_eq (hcomp K₀ hK₀_l); omega
    have hS0_sdiff : (K₀ \ S0).card = K₀.card - S0.card := Finset.card_sdiff_of_subset hS0K
    have hd6 := domNumOn_oddDegDComp_D6 (hcomp K₀ hK₀_l) (hbdry6 K₀ hK₀_l)
    have hb0 := hbdry6 K₀ hK₀_l
    split_ifs at hc
    · omega
    · omega
  · obtain ⟨Q0, hQ0_dom, hQ0_card⟩ := exists_min_domSet G K₀
    have hc := hcolor Q0 hQ0_dom.1 (by omega) (Or.inl hQ0_dom)
    rw [if_pos hQ0_dom] at hc
    omega
end Erdos561
end Mod97
section Mod98
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
theorem shiftFam_k0_layer_cases {D a₁ b₁ : ℕ} (_ha₁ : 3 ≤ a₁) (_hb₁ : 3 ≤ b₁)
    (hab : a₁ + b₁ = D + 2)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (ha_head : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = a₁)
    (hb_head : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = b₁) :
    let F := shiftFam n m d S 0
    layerW F 1 = a_top.length + b_top.length - 1 ∧
    ∀ h ∈ Finset.Icc 1 D,
      (∃ u v, 1 ≤ u ∧ u ≤ a₁ ∧ 1 ≤ v ∧ v ≤ b₁ ∧ u + v = h + 1 ∧
        layerW F h = countGe a_top u + countGe b_top v - 1) ∨
      (∃ x ∈ S, ∃ u v,
        let ax := n.drop x
        let bx := m.drop (d - x)
        (ax, bx) ∈ F ∧ b₁ < h ∧ 1 ≤ u ∧ 1 ≤ v ∧ b₁ < v ∧ u + v = h + 1 ∧
        1 ≤ countGe ax u ∧ 1 ≤ countGe bx v ∧
        layerW F h = countGe ax u + countGe bx v - 1 ∧
        layerW F h ≤ countGe a_top u - 1 ∧
        layerW F h ≤ a_top.length - 1) ∨
      (∃ x ∈ S, ∃ u v,
        let ax := n.drop x
        let bx := m.drop (d - x)
        (ax, bx) ∈ F ∧ a₁ < h ∧ 1 ≤ u ∧ 1 ≤ v ∧ a₁ < u ∧ u + v = h + 1 ∧
        1 ≤ countGe ax u ∧ 1 ≤ countGe bx v ∧
        layerW F h = countGe ax u + countGe bx v - 1 ∧
        layerW F h ≤ countGe b_top v - 1 ∧
        layerW F h ≤ b_top.length - 1) := by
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
  have hcg_n_gt : ∀ u, u ≤ a₁ → x0 < countGe n u := fun u hu => by
    have h1 : 0 < countGe a_top u := (getElem_ge_iff_lt_countGe ha_val.2.2
      (isValidSeq_length_pos ha_val) u).mp (by omega)
    have h2 := hcg_a_eq u; omega
  have hcg_m_gt : ∀ v, v ≤ b₁ → d - x0 < countGe m v := fun v hv => by
    have h1 : 0 < countGe b_top v := (getElem_ge_iff_lt_countGe hb_val.2.2
      (isValidSeq_length_pos hb_val) v).mp (by omega)
    have h2 := hcg_b_eq v; omega
  have hcg_n_le : ∀ u, a₁ < u → countGe n u ≤ x0 := fun u hu => by
    have h0 : countGe a_top u = 0 := by
      by_contra hne
      have := (getElem_ge_iff_lt_countGe ha_val.2.2 (isValidSeq_length_pos ha_val) u).mpr (by omega)
      omega
    have h2 := hcg_a_eq u; omega
  have hcg_m_le : ∀ v, b₁ < v → countGe m v ≤ d - x0 := fun v hv => by
    have h0 : countGe b_top v = 0 := by
      by_contra hne
      have := (getElem_ge_iff_lt_countGe hb_val.2.2 (isValidSeq_length_pos hb_val) v).mpr (by omega)
      omega
    have h2 := hcg_b_eq v; omega
  have hF_ne : F.Nonempty := ⟨(a_top, b_top), hmem⟩
  have hW1 : layerW F 1 = a_top.length + b_top.length - 1 := by
    have hlen_const : ∀ p ∈ F, p.1.length + p.2.length = a_top.length + b_top.length := fun p hp => by
      obtain ⟨_, x, hxS, c, hc, hpx, hpy⟩ := mem_shiftFam_iff.mp hp
      have hcz : c = 0 := by omega
      subst hcz
      rw [dropSeqIter_zero (fun y hy => hn.2.1 y (List.mem_of_mem_drop hy))] at hpx
      rw [Nat.sub_zero, dropSeqIter_zero (fun y hy => hm.2.1 y (List.mem_of_mem_drop hy))] at hpy
      have hxle := hS x hxS
      have h1 := isValidSeq_length_pos (hF_val p hp).1; have h2 := isValidSeq_length_pos (hF_val p hp).2
      have hl1 : p.1.length = n.length - x := by rw [hpx, List.length_drop]
      have hl2 : p.2.length = m.length - (d - x) := by rw [hpy, List.length_drop]
      omega
    have hlenF : lenFam F = a_top.length + b_top.length - 1 := by
      unfold lenFam
      apply le_antisymm
      · exact Finset.sup_le (fun p hp => by have := hlen_const p hp; omega)
      · exact Finset.le_sup (f := fun p : List ℕ × List ℕ => p.1.length + p.2.length - 1) hmem
    unfold layerW
    have hall : (Finset.Icc 2 (lenFam F + 1)).filter (fun j => 1 ≤ ellFam F j) = Finset.Icc 2 (lenFam F + 1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Icc, and_iff_left_iff_imp]
      intro ⟨hj2, hj_hi⟩
      have h1 : 1 ≤ ellPair a_top b_top j := by
        set i0 := min (a_top.length - 1) (j - 2)
        set k0 := j - 2 - i0
        have ha_pos := isValidSeq_length_pos ha_val; have hb_pos := isValidSeq_length_pos hb_val
        have hi0 : i0 < a_top.length := by omega
        have hk0 : k0 < b_top.length := by omega
        have hpos1 := isValidSeq_pos ha_val ⟨i0, hi0⟩
        have hpos2 := isValidSeq_pos hb_val ⟨k0, hk0⟩
        have hle := le_ell_of_add (n := fun r => a_top[r]) (m := fun r => b_top[r]) (k := j) ⟨i0, hi0⟩ ⟨k0, hk0⟩ (by simp; omega)
        change a_top[i0]'hi0 + b_top[k0]'hk0 - 1 ≤ ellPair a_top b_top j at hle
        have h1' : 1 ≤ a_top[i0]'hi0 := hpos1
        have h2' : 1 ≤ b_top[k0]'hk0 := hpos2
        omega
      exact le_trans h1 (Finset.le_sup (f := fun q : List ℕ × List ℕ => ellPair q.1 q.2 j) hmem)
    rw [hall, Nat.card_Icc, hlenF]
    have ha_pos := isValidSeq_length_pos ha_val; have hb_pos := isValidSeq_length_pos hb_val
    omega
  refine ⟨hW1, fun h hh => ?_⟩
  have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
  have hhD : h ≤ D := (Finset.mem_Icc.mp hh).2
  obtain ⟨p, hp, hpmax⟩ := Finset.exists_mem_eq_sup F hF_ne
    (fun q => layerW ({q} : Finset (List ℕ × List ℕ)) h)
  have hWh_eq : layerW F h = layerW ({p} : Finset (List ℕ × List ℕ)) h := by
    rw [layerW_eq_sup_singleton hF_val h (by omega), hpmax]
  have hWh_pos : 1 ≤ layerW ({p} : Finset (List ℕ × List ℕ)) h := by
    rw [← hWh_eq]
    have hle := Finset.le_sup (f := fun q : List ℕ × List ℕ => layerW ({q} : Finset (List ℕ × List ℕ)) h) hmem
    have hge_top : 1 ≤ layerW ({(a_top, b_top)} : Finset (List ℕ × List ℕ)) h := by
      have ha1_pos := isValidSeq_length_pos ha_val
      have hb1_pos := isValidSeq_length_pos hb_val
      have hell2 : D + 1 ≤ ellPair a_top b_top 2 := by
        have h0 := le_ell_of_add (n := fun i => a_top[i]) (m := fun j => b_top[j]) ⟨0, ha1_pos⟩ ⟨0, hb1_pos⟩ rfl
        change a_top[0]'ha1_pos + b_top[0]'hb1_pos - 1 ≤ ellPair a_top b_top 2 at h0
        omega
      unfold layerW
      have hlen : 1 ≤ lenFam ({(a_top, b_top)} : Finset (List ℕ × List ℕ)) := by
        have := Finset.le_sup (f := fun r : List ℕ × List ℕ => r.1.length + r.2.length - 1)
          (Finset.mem_singleton_self (a_top, b_top))
        change a_top.length + b_top.length - 1 ≤ lenFam {(a_top, b_top)} at this
        omega
      exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by
        unfold ellFam; simp only [Finset.sup_singleton]; omega⟩⟩
    rw [layerW_eq_sup_singleton hF_val h (by omega)]
    exact le_trans hge_top hle
  obtain ⟨u, v, hu1, hv1, huv, hAu, hBv, hWeq⟩ :=
    layerW_singleton_achieved (hF_val p hp).1 (hF_val p hp).2 (by omega) hWh_pos
  obtain ⟨_, x, hxS, c, hc, hpx, hpy⟩ := mem_shiftFam_iff.mp hp
  have hcz : c = 0 := by omega
  subst hcz
  rw [dropSeqIter_zero (fun y hy => hn.2.1 y (List.mem_of_mem_drop hy))] at hpx
  rw [Nat.sub_zero, dropSeqIter_zero (fun y hy => hm.2.1 y (List.mem_of_mem_drop hy))] at hpy
  have hxle := hS x hxS
  have hcg_px : countGe p.1 u = countGe n u - x := by rw [hpx]; exact ns_countGe_drop_antitone hn.2.2 x u
  have hcg_py : countGe p.2 v = countGe m v - (d - x) := by rw [hpy]; exact ns_countGe_drop_antitone hm.2.2 (d - x) v
  have hsum_eq : countGe p.1 u + countGe p.2 v - 1 = countGe n u + countGe m v - d - 1 := by omega
  by_cases huv_in : u ≤ a₁ ∧ v ≤ b₁
  · left
    have h1 := hcg_n_gt u huv_in.1
    have h2 := hcg_m_gt v huv_in.2
    have h3 := hcg_a_eq u
    have h4 := hcg_b_eq v
    refine ⟨u, v, hu1, huv_in.1, hv1, huv_in.2, huv, ?_⟩
    rw [hWh_eq, hWeq, hsum_eq]; omega
  · by_cases hv_gt : b₁ < v
    · right; left
      have hm_le := hcg_m_le v hv_gt
      have h_a_ge : countGe a_top u ≤ a_top.length := by
        rw [countGe_eq_card_fin]; simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin a_top.length => u ≤ a_top[i]))
      have h_ax_eq : p.1 = n.drop x := hpx
      have h_bx_eq : p.2 = m.drop (d - x) := hpy
      have hmem_x : (n.drop x, m.drop (d - x)) ∈ F := by rw [← h_ax_eq, ← h_bx_eq]; exact hp
      have h_le_a : countGe n u + countGe m v - d - 1 ≤ countGe a_top u - 1 := by
        have := hcg_a_eq u; omega
      refine ⟨x, hxS, u, v, hmem_x, by omega, hu1, hv1, hv_gt, huv,
        by rw [← h_ax_eq]; exact hAu, by rw [← h_bx_eq]; exact hBv,
        by rw [← h_ax_eq, ← h_bx_eq, hWh_eq, hWeq],
        by rw [hWh_eq, hWeq, hsum_eq]; exact h_le_a,
        by rw [hWh_eq, hWeq, hsum_eq]; omega⟩
    · right; right
      have hu_gt : a₁ < u := by omega
      have hn_le := hcg_n_le u hu_gt
      have h_b_ge : countGe b_top v ≤ b_top.length := by
        rw [countGe_eq_card_fin]; simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin b_top.length => v ≤ b_top[i]))
      have h_ax_eq : p.1 = n.drop x := hpx
      have h_bx_eq : p.2 = m.drop (d - x) := hpy
      have hmem_x : (n.drop x, m.drop (d - x)) ∈ F := by rw [← h_ax_eq, ← h_bx_eq]; exact hp
      have h_le_b : countGe n u + countGe m v - d - 1 ≤ countGe b_top v - 1 := by
        have := hcg_b_eq v; omega
      refine ⟨x, hxS, u, v, hmem_x, by omega, hu1, hv1, hu_gt, huv,
        by rw [← h_ax_eq]; exact hAu, by rw [← h_bx_eq]; exact hBv,
        by rw [← h_ax_eq, ← h_bx_eq, hWh_eq, hWeq],
        by rw [hWh_eq, hWeq, hsum_eq]; exact h_le_b,
        by rw [hWh_eq, hWeq, hsum_eq]; omega⟩
theorem countGe_D_le_sum_qD {N D : ℕ} (hD : 1 ≤ D) {G : SimpleGraph (Fin N)}
    {ax bx : List ℕ} (hax : IsValidSeq ax) (_hbx : IsValidSeq bx)
    (hArr : Arrows G (starForestL ax) (starForestL bx))
    {Ks : List (Finset (Fin N))} (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hbdry : ∀ K ∈ Ks, ∑ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K)
    {X : Finset (Fin N)}
    (hH_deg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1) :
    countGe bx D ≤ X.card + ∑ K ∈ Ks.toFinset, gap2Q (K.card / 2) (bdryDef G D K) D := by
  have hblue : (starForestL bx).IsContained G := by
    rcases hArr ⊥ bot_le with hred | hb
    · exfalso
      obtain ⟨c⟩ := hred
      have h0 : 0 < ax.length := isValidSeq_length_pos hax
      have hpos : 0 < ax[0]'h0 := isValidSeq_pos hax ⟨0, h0⟩
      exact c.toHom.map_rel (starForest_adj_center_leaf (s := ax.length) (n := fun r => ax[r]) ⟨0, h0⟩ ⟨0, hpos⟩)
    · simpa using hb
  obtain ⟨c⟩ := hblue
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set Big := (Finset.univ : Finset (Fin bx.length)).filter (fun i => D ≤ bx[i])
  set I_X := Finset.univ.filter (fun i : Fin bx.length => ∃ l : Fin (bx[i] + 1), c ⟨i, l⟩ ∈ X)
  have hIX_le : I_X.card ≤ X.card := stars_touching_le_card c X
  set J := Big \ I_X
  have hJ_ctr : ∀ i ∈ J, ∃ K ∈ Ks.toFinset, c ⟨i, 0⟩ ∈ K := by
    intro i hi
    have hbi : D ≤ bx[i] := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
    have hnotX : ∀ l : Fin (bx[i] + 1), c ⟨i, l⟩ ∉ X := fun l hl =>
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hl⟩)
    by_contra hno; push Not at hno
    have hsub : (Finset.univ : Finset (Fin bx[i])).image (fun l => c ⟨i, l.succ⟩) ⊆
        H.neighborFinset (c ⟨i, 0⟩) := by
      intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
      rw [mem_neighborFinset]
      have hGadj : G.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
        c.toHom.map_rel (starForest_adj_center_leaf (s := bx.length) (n := fun r => bx[r]) i l)
      refine ⟨(delIntEdgesList_adj_iff G Ks _ _).mpr ⟨hGadj, fun K hK ⟨hc0, _⟩ =>
        hno K (List.mem_toFinset.mpr hK) hc0⟩, hnotX 0, hnotX l.succ⟩
    have hc := Finset.card_le_card hsub
    have hinj : Function.Injective (fun l : Fin bx[i] => c ⟨i, l.succ⟩) := fun _ _ heq =>
      Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective heq)).2)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
        H.card_neighborFinset_eq_degree] at hc
    have := hH_deg (c ⟨i, 0⟩); omega
  let J_K : Finset (Fin N) → Finset (Fin bx.length) := fun K => J.filter (fun i => c ⟨i, 0⟩ ∈ K)
  have hJ_sub : J ⊆ Ks.toFinset.biUnion J_K := fun i hi => by
    obtain ⟨K, hK, hmem⟩ := hJ_ctr i hi
    exact Finset.mem_biUnion.mpr ⟨K, hK, Finset.mem_filter.mpr ⟨hi, hmem⟩⟩
  have hJK_le : ∀ K ∈ Ks.toFinset, (J_K K).card ≤ gap2Q (K.card / 2) (bdryDef G D K) D := by
    intro K hK
    have hKlist : K ∈ Ks := List.mem_toFinset.mp hK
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
      refine ⟨c.toHom.map_rel (starForest_adj_center_leaf (s := bx.length) (n := fun r => bx[r]) i l),
        fun C hC ⟨hc0, hcl⟩ => ?_⟩
      have hc0K : c ⟨i, 0⟩ ∈ K := (Finset.mem_filter.mp hi).2
      have hnotK : c ⟨i, l.succ⟩ ∉ K := (Finset.mem_filter.mp hl).2
      have hneKC : K ≠ C := fun hEq => hnotK (hEq ▸ hcl)
      have hpd : Disjoint K C := by
        have haux : ∀ L : List (Finset (Fin N)), L.Pairwise Disjoint →
            ∀ A ∈ L, ∀ B ∈ L, A ≠ B → Disjoint A B := by
          intro L; induction L with
          | nil => intro _ _ h; cases h
          | cons A' L' ihL =>
            intro hP A hA B hB hne'
            rw [List.pairwise_cons] at hP
            rcases List.mem_cons.mp hA with rfl | hA' <;> rcases List.mem_cons.mp hB with rfl | hB'
            · exact absurd rfl hne'
            · exact hP.1 B hB'
            · exact (hP.1 A hA').symm
            · exact ihL hP.2 A hA' B hB' hne'
        exact haux Ks hdisj K hKlist C hC hneKC
      exact Finset.disjoint_left.mp hpd hc0K hc0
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
        _ ≤ bdryDef G D K := hbdry K hKlist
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
      rw [Finset.card_univ, Fintype.card_fin] at hpart
      omega
    have hmul : (D + 1) * (J_K K).card ≤ K.card + bdryDef G D K := by
      calc (D + 1) * (J_K K).card = ∑ _i ∈ J_K K, (D + 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ i ∈ J_K K, ((V_in i).card + (E_out i).card) := Finset.sum_le_sum hper
        _ = (∑ i ∈ J_K K, (V_in i).card) + ∑ i ∈ J_K K, (E_out i).card := Finset.sum_add_distrib
        _ ≤ K.card + bdryDef G D K := Nat.add_le_add hsum_in hsum_out
    unfold gap2Q
    rw [Nat.le_div_iff_mul_le (by omega : 0 < D + 1)]
    have hcomm : (J_K K).card * (D + 1) = (D + 1) * (J_K K).card := mul_comm _ _
    omega
  have hJ_le : J.card ≤ ∑ K ∈ Ks.toFinset, gap2Q (K.card / 2) (bdryDef G D K) D :=
    le_trans (Finset.card_le_card hJ_sub) (le_trans Finset.card_biUnion_le (Finset.sum_le_sum hJK_le))
  have hBig_sub : Big ⊆ J ∪ I_X := fun i hi => by
    by_cases h : i ∈ I_X; exact Finset.mem_union_right _ h; exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi, h⟩)
  have hBig_eq : Big.card = countGe bx D := (countGe_eq_card_fin bx D).symm
  have hle := le_trans (Finset.card_le_card hBig_sub) (Finset.card_union_le _ _)
  omega
theorem shiftFam_k0_D_Cb_1D_bound {N D w : ℕ} (hD : 5 ≤ D) (hw : D + 1 ≤ w)
    {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (_hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hbdry_le : ∀ K ∈ Ks, 3 * bdryDef G D K ≤ D - 1)
    (hbdry_deg : ∀ K ∈ Ks, ∑ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks) (hw_eq : K_star.card / 2 = w)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hH_deg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    (hWD1 : layerW (shiftFam n m d S 0) (D + 1) ≤ (Ks.map (fun K => max 1 (bdryDef G D K))).sum)
    {a_top b_top : List ℕ} (hmem0 : (a_top, b_top) ∈ shiftFam n m d S 0)
    (hx2_pos : 1 ≤ countGe (a_top.drop (∑ K ∈ Ks₁, K.card / 2)) 2)
    {x : ℕ} (_hxS : x ∈ S)
    (hmem_x : (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0)
    (hbxD : 1 ≤ countGe (m.drop (d - x)) D)
    (hWD_eq : layerW (shiftFam n m d S 0) D = (n.drop x).length + countGe (m.drop (d - x)) D - 1) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let Δ' := W₁ + W₂ + X.card
    let a' := a_top.drop W₁
    layerW (shiftFam n m d S 0) D ≤ Δ' + (a'.length - countGe a' 2) + (w - 2) / 3 := by
  intro W₁ W₂ Δ' a'
  set F := shiftFam n m d S 0
  set ax := n.drop x
  set bx := m.drop (d - x)
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha0_val : IsValidSeq a_top := (hF_val _ hmem0).1
  have hax_val : IsValidSeq ax := (hF_val _ hmem_x).1
  have hbx_val : IsValidSeq bx := (hF_val _ hmem_x).2
  obtain ⟨_, x0, hx0S, c0, hc0, hx0_a, _⟩ := mem_shiftFam_iff.mp hmem0
  have hc0z : c0 = 0 := by omega
  subst hc0z; dsimp only at hx0_a
  rw [dropSeqIter_zero (fun y hy => hn.2.1 y (List.mem_of_mem_drop hy))] at hx0_a
  have hcg_a'2 : countGe a' 2 = countGe a_top 2 - W₁ := ns_countGe_drop_antitone ha0_val.2.2 W₁ 2
  have ha'_len : a'.length = a_top.length - W₁ := List.length_drop ..
  have hcg_a0_2 : countGe a_top 2 = countGe n 2 - x0 := by rw [hx0_a]; exact ns_countGe_drop_antitone hn.2.2 x0 2
  have ha0_len : a_top.length = n.length - x0 := by rw [hx0_a, List.length_drop]
  have hax_len : ax.length = n.length - x := List.length_drop ..
  have hcg_ax_2 : countGe ax 2 = countGe n 2 - x := ns_countGe_drop_antitone hn.2.2 x 2
  have hW1_W2 : W₁ + W₂ = ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 := by
    dsimp only [W₁, W₂]; rw [add_comm, Finset.sum_sdiff hKs₁]
  have hK_mem_fin : K_star ∈ Ks.toFinset := List.mem_toFinset.mpr hK
  have hqD_le_wK : ∀ K ∈ Ks.toFinset, gap2Q (K.card / 2) (bdryDef G D K) D ≤ K.card / 2 := fun K hKm => by
    have hKl := List.mem_toFinset.mp hKm
    have hKc := hcomp K hKl; have hKb := hbdry_le K hKl
    have hwK : D ≤ 2 * (K.card / 2) := by have := hKc.hge; have := oddDegDComp_card_eq hKc; omega
    unfold gap2Q
    rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < D + 1)]
    have hmul : 6 * (K.card / 2) ≤ (D + 1) * (K.card / 2) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hmax_le_wK : ∀ K ∈ Ks.toFinset, max 1 (bdryDef G D K) ≤ K.card / 2 := fun K hKm => by
    have hKl := List.mem_toFinset.mp hKm
    have hKc := hcomp K hKl; have hKb := hbdry_le K hKl
    have hwK : D ≤ 2 * (K.card / 2) := by have := hKc.hge; have := oddDegDComp_card_eq hKc; omega
    omega
  have hK_b := hbdry_le K_star hK
  have hqD_Kstar : gap2Q w (bdryDef G D K_star) D - 1 ≤ (w - 2) / 3 := by
    unfold gap2Q
    have h1 : (2 * w + 1 + bdryDef G D K_star) / (D + 1) ≤ (w - 2) / 3 + 1 := by
      rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < D + 1)]
      have h3 : w - 1 ≤ 3 * ((w - 2) / 3 + 1) := by omega
      have hmul1 : (D + 1) * (w - 1) ≤ (D + 1) * (3 * ((w - 2) / 3 + 1)) := Nat.mul_le_mul_left _ h3
      have hmul2 : 6 * (w - 1) ≤ (D + 1) * (w - 1) := Nat.mul_le_mul_right _ (by omega)
      have hcomm : (D + 1) * (3 * ((w - 2) / 3 + 1)) = 3 * ((D + 1) * ((w - 2) / 3 + 1)) := by ring
      omega
    omega
  have hmax_Kstar : max 1 (bdryDef G D K_star) ≤ (w - 2) / 3 := by omega
  have hx2_p : 1 ≤ countGe a' 2 := hx2_pos
  by_cases hax2 : countGe ax 2 = 0
  · have hax_le : ax.length ≤ a'.length - countGe a' 2 := by
      clear hG hcomp hbdry_le hbdry_deg hH_deg hWD1 hqD_le_wK hmax_le_wK hqD_Kstar hmax_Kstar hK_b hW1_W2
      omega
    have hbx_le := countGe_D_le_sum_qD (by omega) hax_val hbx_val (hG _ hmem_x) hdisj hcomp hbdry_deg hH_deg
    have hsum_split : ∑ K ∈ Ks.toFinset, gap2Q (K.card / 2) (bdryDef G D K) D =
        gap2Q w (bdryDef G D K_star) D + ∑ K ∈ Ks.toFinset.erase K_star, gap2Q (K.card / 2) (bdryDef G D K) D := by
      rw [← hw_eq, ← Finset.add_sum_erase _ (fun K => gap2Q (K.card / 2) (bdryDef G D K) D) hK_mem_fin]
    have herase_le : ∑ K ∈ Ks.toFinset.erase K_star, gap2Q (K.card / 2) (bdryDef G D K) D ≤ W₁ + W₂ := by
      rw [hW1_W2]; exact Finset.sum_le_sum (fun K hKe => hqD_le_wK K (Finset.mem_of_mem_erase hKe))
    clear hG hcomp hbdry_le hbdry_deg hH_deg hWD1 hqD_le_wK hmax_le_wK hmax_Kstar hK_b hW1_W2 hF_val ha0_val hax_val hbx_val
    omega
  ·
    have hdiff_eq : ax.length - countGe ax 2 = a'.length - countGe a' 2 := by omega
    have hWD1_ge : countGe ax 2 + countGe bx D - 1 ≤ layerW F (D + 1) := by
      have hle := Finset.le_sup (f := fun q : List ℕ × List ℕ => layerW ({q} : Finset (List ℕ × List ℕ)) (D + 1)) hmem_x
      rw [layerW_eq_sup_singleton hF_val (D + 1) (by omega)]
      have hge1 : countGe ax 2 + countGe bx D - 1 ≤ layerW ({(ax, bx)} : Finset (List ℕ × List ℕ)) (D + 1) := by
        have hpos_sum : 1 ≤ countGe ax 2 + countGe bx D - 1 := by omega
        unfold layerW
        have hsub : Finset.Icc 2 (countGe ax 2 + countGe bx D) ⊆
            (Finset.Icc 2 (lenFam ({(ax, bx)} : Finset (List ℕ × List ℕ)) + 1)).filter
              (fun j => D + 1 ≤ ellFam ({(ax, bx)} : Finset (List ℕ × List ℕ)) j) := by
          intro j hj
          have hj2 := (Finset.mem_Icc.mp hj).1; have hj_hi := (Finset.mem_Icc.mp hj).2
          have hax_ge : countGe ax 2 ≤ ax.length := by
            rw [countGe_eq_card_fin]; simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin ax.length => 2 ≤ ax[i]))
          have hbx_ge : countGe bx D ≤ bx.length := by
            rw [countGe_eq_card_fin]; simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin bx.length => D ≤ bx[i]))
          have hlen_eq : lenFam ({(ax, bx)} : Finset (List ℕ × List ℕ)) = ax.length + bx.length - 1 := by
            unfold lenFam; simp
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj2, by omega⟩, ?_⟩
          unfold ellFam; simp only [Finset.sup_singleton]
          set i0 := min (countGe ax 2 - 1) (j - 2)
          set k0 := j - 2 - i0
          have hi0 : i0 < ax.length := by omega
          have hk0 : k0 < bx.length := by omega
          have ha_i0 : 2 ≤ ax[i0]'hi0 := (getElem_ge_iff_lt_countGe hax_val.2.2 hi0 2).mpr (by omega)
          have hb_k0 : D ≤ bx[k0]'hk0 := (getElem_ge_iff_lt_countGe hbx_val.2.2 hk0 D).mpr (by omega)
          have hle_ell := le_ell_of_add (n := fun r => ax[r]) (m := fun r => bx[r]) (k := j) ⟨i0, hi0⟩ ⟨k0, hk0⟩ (by simp; omega)
          change ax[i0]'hi0 + bx[k0]'hk0 - 1 ≤ ellPair ax bx j at hle_ell
          omega
        calc countGe ax 2 + countGe bx D - 1 = (Finset.Icc 2 (countGe ax 2 + countGe bx D)).card := by rw [Nat.card_Icc]; omega
          _ ≤ _ := Finset.card_le_card hsub
      exact le_trans hge1 hle
    have hsum_fin : (Ks.map (fun K => max 1 (bdryDef G D K))).sum =
        ∑ K ∈ Ks.toFinset, max 1 (bdryDef G D K) := (List.sum_toFinset _ hnd).symm
    have hsum_split : ∑ K ∈ Ks.toFinset, max 1 (bdryDef G D K) =
        max 1 (bdryDef G D K_star) + ∑ K ∈ Ks.toFinset.erase K_star, max 1 (bdryDef G D K) :=
      (Finset.add_sum_erase _ _ hK_mem_fin).symm
    have herase_le : ∑ K ∈ Ks.toFinset.erase K_star, max 1 (bdryDef G D K) ≤ W₁ + W₂ := by
      rw [hW1_W2]; exact Finset.sum_le_sum (fun K hKe => hmax_le_wK K (Finset.mem_of_mem_erase hKe))
    clear hG hcomp hbdry_le hbdry_deg hH_deg hqD_le_wK hmax_le_wK hqD_Kstar hK_b hW1_W2 hF_val ha0_val hax_val hbx_val
    omega
lemma matchingNum_add_star_excess_le {N : ℕ} {H : SimpleGraph (Fin N)}
    {ι : Type*} [DecidableEq ι] (S_H : Finset ι)
    (ctr : ι → Fin N) (deg : ι → ℕ) (lf : (i : ι) → Fin (deg i) → Fin N)
    (hE : ∀ i ∈ S_H, ∀ l : Fin (deg i), H.Adj (ctr i) (lf i l))
    (hlf_inj : ∀ i ∈ S_H, Function.Injective (lf i))
    (hdisj : ∀ i₁ ∈ S_H, ∀ i₂ ∈ S_H, i₁ ≠ i₂ →
      ∀ l₁ : Fin (deg i₁), ∀ l₂ : Fin (deg i₂),
        s(ctr i₁, lf i₁ l₁) ≠ s(ctr i₂, lf i₂ l₂)) :
    matchingNum H + ∑ i ∈ S_H, (deg i - 1) ≤ H.edgeSet.ncard := by
  obtain ⟨M, hMle, hMdeg, hMcard⟩ := hasMatchingOfSize_matchingNum H
  let E : ι → Finset (Sym2 (Fin N)) := fun i =>
    (Finset.univ : Finset (Fin (deg i))).image (fun l => s(ctr i, lf i l))
  have hE_card : ∀ i ∈ S_H, (E i).card = deg i := fun i hi => by
    have hinj : Function.Injective (fun l : Fin (deg i) => s(ctr i, lf i l)) := fun l₁ l₂ h => by
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hlf_inj i hi h2
      · exact absurd h1 (H.ne_of_adj (hE i hi l₂))
    dsimp only [E]; rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hE_sub : ∀ i ∈ S_H, E i ⊆ H.edgeFinset := fun i hi e he => by
    rcases Finset.mem_image.mp he with ⟨l, _, rfl⟩
    rw [SimpleGraph.mem_edgeFinset]; exact hE i hi l
  have hE_disj : (S_H : Set ι).PairwiseDisjoint E := by
    intro i₁ hi₁ i₂ hi₂ hne; change Disjoint (E i₁) (E i₂); rw [Finset.disjoint_left]
    intro e h1 h2
    rcases Finset.mem_image.mp h1 with ⟨l₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨l₂, _, hEq⟩
    exact hdisj i₁ hi₁ i₂ hi₂ hne l₁ l₂ hEq.symm
  have hEM_le1 : ∀ i ∈ S_H, (E i ∩ M.edgeFinset).card ≤ 1 := fun i hi => by
    rw [Finset.card_le_one]
    intro e₁ he₁ e₂ he₂
    rcases Finset.mem_image.mp (Finset.mem_inter.mp he₁).1 with ⟨l₁, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_inter.mp he₂).1 with ⟨l₂, _, rfl⟩
    have hm₁ : M.Adj (ctr i) (lf i l₁) := SimpleGraph.mem_edgeFinset.mp (Finset.mem_inter.mp he₁).2
    have hm₂ : M.Adj (ctr i) (lf i l₂) := SimpleGraph.mem_edgeFinset.mp (Finset.mem_inter.mp he₂).2
    have hdeg1 := hMdeg (ctr i)
    rw [← M.card_neighborFinset_eq_degree, Finset.card_le_one] at hdeg1
    have hlfEq : lf i l₁ = lf i l₂ :=
      hdeg1 _ ((mem_neighborFinset ..).mpr hm₁) _ ((mem_neighborFinset ..).mpr hm₂)
    rw [hlfEq]
  let E' : ι → Finset (Sym2 (Fin N)) := fun i => E i \ M.edgeFinset
  have hE'_ge : ∀ i ∈ S_H, deg i - 1 ≤ (E' i).card := fun i hi => by
    have h1 := Finset.card_sdiff_add_card_inter (E i) M.edgeFinset
    have h2 := hE_card i hi
    have h3 := hEM_le1 i hi
    dsimp only [E']; omega
  have hE'_disj : (S_H : Set ι).PairwiseDisjoint E' := fun i₁ hi₁ i₂ hi₂ hne =>
    Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset (hE_disj hi₁ hi₂ hne)
  have hM_disj : Disjoint M.edgeFinset (S_H.biUnion E') := by
    rw [Finset.disjoint_left]; intro e heM heU
    rcases Finset.mem_biUnion.mp heU with ⟨i, _, hei⟩
    exact (Finset.mem_sdiff.mp hei).2 heM
  have hunion_sub : M.edgeFinset ∪ S_H.biUnion E' ⊆ H.edgeFinset := by
    intro e he; rcases Finset.mem_union.mp he with hM | hU
    · rw [SimpleGraph.mem_edgeFinset] at hM ⊢; exact SimpleGraph.edgeSet_mono hMle hM
    · rcases Finset.mem_biUnion.mp hU with ⟨i, hi, hei⟩
      exact hE_sub i hi (Finset.mem_sdiff.mp hei).1
  have hM_eq : M.edgeFinset.card = matchingNum H := by
    rw [← Set.ncard_coe_finset, M.coe_edgeFinset, hMcard]
  rw [← H.coe_edgeFinset, Set.ncard_coe_finset]
  calc matchingNum H + ∑ i ∈ S_H, (deg i - 1)
      ≤ M.edgeFinset.card + ∑ i ∈ S_H, (E' i).card := by rw [hM_eq]; exact Nat.add_le_add_left (Finset.sum_le_sum hE'_ge) _
    _ = M.edgeFinset.card + (S_H.biUnion E').card := by rw [Finset.card_biUnion hE'_disj]
    _ = (M.edgeFinset ∪ S_H.biUnion E').card := (Finset.card_union_of_disjoint hM_disj).symm
    _ ≤ H.edgeFinset.card := Finset.card_le_card hunion_sub
theorem super_isolation_k0_p2z {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (ha3 : 3 ≤ a[0]'(isValidSeq_length_pos ha))
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} (hdisj : Ks.Pairwise Disjoint)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    (hK_odd : K_star.card = 2 * (K_star.card / 2) + 1)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    (hKs₁_odd : ∀ K ∈ Ks₁, K.card = 2 * (K.card / 2) + 1)
    {X : Finset (Fin N)} {z : ℕ}
    (hs_pos : 1 ≤ (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (hs_eq : (a.drop (∑ K ∈ Ks₁, K.card / 2)).length = K_star.card / 2 - z)
    (hz_le : z ≤ K_star.card / 2) :
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    excessSum (b'.drop (2 * z)) + (b'.drop (2 * z)).length ≤ H.edgeSet.ncard ∧
    matchingNum H + excessSum (b'.drop (2 * z)) ≤ H.edgeSet.ncard ∧
    (0 < (b'.drop (2 * z)).length → Nonempty ((starForestL (b'.drop (2 * z))).Copy H)) := by
  intro W₂ b' H
  set W₁ := ∑ K ∈ Ks₁, K.card / 2
  set w := K_star.card / 2
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  by_cases hdrop0 : (b'.drop (2 * z)).length = 0
  · have hnil : b'.drop (2 * z) = [] := List.eq_nil_of_length_eq_zero hdrop0
    rw [hnil]
    have hnu_e : matchingNum H ≤ H.edgeSet.ncard := by
      obtain ⟨M, hMle, _, hMcard⟩ := hasMatchingOfSize_matchingNum H
      rw [← hMcard, ← M.coe_edgeFinset, ← H.coe_edgeFinset, Set.ncard_coe_finset, Set.ncard_coe_finset]
      exact Finset.card_le_card (fun e he => by
        rw [SimpleGraph.mem_edgeFinset] at he ⊢; exact SimpleGraph.edgeSet_mono hMle he)
    exact ⟨by simp [excessSum], by simp [excessSum]; exact hnu_e, fun h => by simp at h⟩
  have h2z_le : 2 * z ≤ K_star.card := by omega
  obtain ⟨U, hU_sub, hU_card⟩ := Finset.exists_subset_card_eq h2z_le
  set K' := K_star \ U
  have hK'_card : K'.card = 2 * (w - z) + 1 := by
    rw [Finset.card_sdiff_of_subset hU_sub, hU_card]; omega
  have hpw_disj : ∀ A ∈ Ks, ∀ B ∈ Ks, A ≠ B → Disjoint A B := by
    have haux : ∀ L : List (Finset (Fin N)), L.Pairwise Disjoint →
        ∀ A ∈ L, ∀ B ∈ L, A ≠ B → Disjoint A B := by
      intro L; induction L with
      | nil => intro _ _ h; cases h
      | cons A' L' ihL =>
        intro hP A hA B hB hne'
        rw [List.pairwise_cons] at hP
        rcases List.mem_cons.mp hA with rfl | hA' <;> rcases List.mem_cons.mp hB with rfl | hB'
        · exact absurd rfl hne'
        · exact hP.1 B hB'
        · exact (hP.1 A hA').symm
        · exact ihL hP.2 A hA' B hB' hne'
    exact haux Ks hdisj
  have hK'_disj : ∀ K ∈ Ks₁, Disjoint K' K := fun K hK1 => by
    have hK_mem : K ∈ Ks := List.mem_toFinset.mp (Finset.mem_of_mem_erase (hKs₁ hK1))
    have hK_ne : K_star ≠ K := (Finset.ne_of_mem_erase (hKs₁ hK1)).symm
    exact Finset.disjoint_of_subset_left Finset.sdiff_subset (hpw_disj K_star hK K hK_mem hK_ne)
  have hK'_not : K' ∉ Ks₁ := fun hmem => by
    have hd := hK'_disj K' hmem
    have hne : K'.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, hv⟩ := hne
    exact Finset.disjoint_left.mp hd hv hv
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => G.Adj x y ∧ ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K' ∧ y ∈ K'))
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨C, hC, hx, hy⟩ => Or.inl ⟨C, hC, hy, hx⟩) (fun ⟨hx, hy⟩ => Or.inr ⟨hy, hx⟩)⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  rcases hArr R (fun _ _ h => h.1) with hred | hblue
  · exfalso
    obtain ⟨c⟩ := hred
    set Comps : Finset (Finset (Fin N)) := insert K' Ks₁
    have hComps_odd : ∀ C ∈ Comps, C.card = 2 * (C.card / 2) + 1 := fun C hC => by
      rcases Finset.mem_insert.mp hC with rfl | hC1
      · omega
      · exact hKs₁_odd C hC1
    have hComps_disj : ∀ C₁ ∈ Comps, ∀ C₂ ∈ Comps, C₁ ≠ C₂ → Disjoint C₁ C₂ := by
      intro C₁ h1 C₂ h2 hne
      rcases Finset.mem_insert.mp h1 with rfl | h1' <;> rcases Finset.mem_insert.mp h2 with rfl | h2'
      · exact absurd rfl hne
      · exact hK'_disj C₂ h2'
      · exact (hK'_disj C₁ h1').symm
      · exact hpw_disj C₁ (List.mem_toFinset.mp (Finset.mem_of_mem_erase (hKs₁ h1')))
          C₂ (List.mem_toFinset.mp (Finset.mem_of_mem_erase (hKs₁ h2'))) hne
    let inComp : Finset (Fin N) → Finset (Fin a.length) := fun C =>
      Finset.univ.filter (fun i => ∀ l : Fin (a[i] + 1), c ⟨i, l⟩ ∈ C)
    have hcover : ∀ i : Fin a.length, ∃ C ∈ Comps, i ∈ inComp C := by
      intro i
      have hpos : 0 < a[i] := isValidSeq_pos ha i
      have h0 := (c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i ⟨0, hpos⟩)).2
      have hmemC : ∃ C ∈ Comps, c ⟨i, 0⟩ ∈ C := by
        rcases h0 with ⟨K, hK1, hc0, _⟩ | ⟨hc0, _⟩
        · exact ⟨K, Finset.mem_insert_of_mem hK1, hc0⟩
        · exact ⟨K', Finset.mem_insert_self .., hc0⟩
      obtain ⟨C, hC, hc0C⟩ := hmemC
      refine ⟨C, hC, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun l => ?_⟩⟩
      by_cases hl0 : l = 0
      · subst hl0; exact hc0C
      · have hlp : 0 < l.val := Fin.pos_of_ne_zero hl0
        have hl' : l = (⟨l.val - 1, by have := l.isLt; omega⟩ : Fin a[i]).succ := Fin.ext (by simp; omega)
        rw [hl']
        have hadj := (c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i ⟨l.val - 1, by have := l.isLt; omega⟩)).2
        rcases hadj with ⟨K, hK1, hc0K, hclK⟩ | ⟨hc0K', hclK'⟩
        · have hEq : C = K := by
            by_contra hne
            exact Finset.disjoint_left.mp (hComps_disj C hC K (Finset.mem_insert_of_mem hK1) hne) hc0C hc0K
          exact hEq ▸ hclK
        · have hEq : C = K' := by
            by_contra hne
            exact Finset.disjoint_left.mp (hComps_disj C hC K' (Finset.mem_insert_self ..) hne) hc0C hc0K'
          exact hEq ▸ hclK'
    have hverts_le : ∀ C ∈ Comps, ∑ i ∈ inComp C, (a[i] + 1) ≤ C.card := by
      intro C _
      let V : Fin a.length → Finset (Fin N) := fun i => Finset.univ.image (fun l : Fin (a[i] + 1) => c ⟨i, l⟩)
      have hVsub : (inComp C).biUnion V ⊆ C := by
        intro v hv; rcases Finset.mem_biUnion.mp hv with ⟨i, hi, hvi⟩
        rcases Finset.mem_image.mp hvi with ⟨l, _, rfl⟩
        exact (Finset.mem_filter.mp hi).2 l
      have hVdisj : ((inComp C : Finset (Fin a.length)) : Set (Fin a.length)).PairwiseDisjoint V := by
        intro i₁ _ i₂ _ hne; change Disjoint (V i₁) (V i₂); rw [Finset.disjoint_left]
        intro v h1 h2
        rcases Finset.mem_image.mp h1 with ⟨l₁, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨l₂, _, hEq⟩
        exact hne (congrArg Sigma.fst (c.injective hEq.symm))
      have hVcard : ∀ i, (V i).card = a[i] + 1 := fun i => by
        have hinj : Function.Injective (fun l : Fin (a[i] + 1) => c ⟨i, l⟩) := fun _ _ h =>
          eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      calc ∑ i ∈ inComp C, (a[i] + 1) = ∑ i ∈ inComp C, (V i).card := Finset.sum_congr rfl (fun i _ => (hVcard i).symm)
        _ = ((inComp C).biUnion V).card := (Finset.card_biUnion hVdisj).symm
        _ ≤ C.card := Finset.card_le_card hVsub
    have hcard_le : ∀ C ∈ Comps, (inComp C).card ≤ C.card / 2 := fun C hC => by
      have h1 : 2 * (inComp C).card ≤ ∑ i ∈ inComp C, (a[i] + 1) := by
        calc 2 * (inComp C).card = ∑ _i ∈ inComp C, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ i ∈ inComp C, (a[i] + 1) := Finset.sum_le_sum (fun i _ => by have := isValidSeq_pos ha i; omega)
      have h2 := hverts_le C hC
      have h3 := hComps_odd C hC
      omega
    let i0 : Fin a.length := ⟨0, isValidSeq_length_pos ha⟩
    obtain ⟨C0, hC0, hi0C0⟩ := hcover i0
    have hC0_strict : (inComp C0).card + 1 ≤ C0.card / 2 := by
      have h1 : 2 * (inComp C0).card + 2 ≤ ∑ i ∈ inComp C0, (a[i] + 1) := by
        rw [← Finset.add_sum_erase _ _ hi0C0]
        have hrest : 2 * ((inComp C0).erase i0).card ≤ ∑ i ∈ (inComp C0).erase i0, (a[i] + 1) := by
          calc 2 * ((inComp C0).erase i0).card = ∑ _i ∈ (inComp C0).erase i0, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ i ∈ (inComp C0).erase i0, (a[i] + 1) := Finset.sum_le_sum (fun i _ => by have := isValidSeq_pos ha i; omega)
        have her := Finset.card_erase_of_mem hi0C0
        have hpos_card : 1 ≤ (inComp C0).card := Finset.card_pos.mpr ⟨i0, hi0C0⟩
        have ha0 : 3 ≤ a[i0] := ha3
        omega
      have h2 := hverts_le C0 hC0
      have h3 := hComps_odd C0 hC0
      omega
    have htot_le : a.length + 1 ≤ ∑ C ∈ Comps, C.card / 2 := by
      have huniv : (Finset.univ : Finset (Fin a.length)) ⊆ Comps.biUnion inComp := fun i _ => by
        obtain ⟨C, hC, hiC⟩ := hcover i; exact Finset.mem_biUnion.mpr ⟨C, hC, hiC⟩
      have h1 : a.length ≤ ∑ C ∈ Comps, (inComp C).card := by
        calc a.length = (Finset.univ : Finset (Fin a.length)).card := by simp
          _ ≤ (Comps.biUnion inComp).card := Finset.card_le_card huniv
          _ ≤ ∑ C ∈ Comps, (inComp C).card := Finset.card_biUnion_le
      have h2 : (∑ C ∈ Comps, (inComp C).card) + 1 ≤ ∑ C ∈ Comps, C.card / 2 := by
        rw [← Finset.add_sum_erase _ (fun C => (inComp C).card) hC0,
            ← Finset.add_sum_erase _ (fun C => C.card / 2) hC0]
        have hrest : ∑ C ∈ Comps.erase C0, (inComp C).card ≤ ∑ C ∈ Comps.erase C0, C.card / 2 :=
          Finset.sum_le_sum (fun C hCe => hcard_le C (Finset.mem_of_mem_erase hCe))
        omega
      omega
    have hComps_sum : ∑ C ∈ Comps, C.card / 2 = (w - z) + W₁ := by
      dsimp only [Comps]; rw [Finset.sum_insert hK'_not]; omega
    have hlen_a : a.length - W₁ = w - z := by simpa [W₁, w, List.length_drop] using hs_eq
    have hpos_a' : 1 ≤ a.length - W₁ := by simpa [W₁, List.length_drop] using hs_pos
    omega
  · obtain ⟨c⟩ := hblue
    let B := G \ R
    let BK₂ : SimpleGraph (Fin N) :=
      { Adj := fun x y => B.Adj x y ∧ ∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K
        symm := ⟨fun _ _ ⟨h1, C, hC, hx, hy⟩ => ⟨h1.symm, C, hC, hy, hx⟩⟩
        loopless := ⟨fun x h => B.loopless.irrefl x h.1⟩ }
    let I_K₂ := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin b[i], BK₂.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    let I_XU := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ X ∪ U)
    have hIK₂_le : I_K₂.card ≤ W₂ := by
      convert star_absorb_le_half_sum (R_K := BK₂) c (fun _ _ h => h.2)
    have hIXU_le : I_XU.card ≤ X.card + 2 * z :=
      le_trans (stars_touching_le_card c (X ∪ U)) (le_trans (Finset.card_union_le X U) (by omega))
    let J := Finset.univ \ (I_K₂ ∪ I_XU)
    have hJ_card : (b.drop (W₂ + X.card + 2 * z)).length ≤ J.card := by
      have h1 : (I_K₂ ∪ I_XU).card ≤ W₂ + X.card + 2 * z := le_trans (Finset.card_union_le _ _) (by omega)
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
      · have h0notU : c ⟨i, 0⟩ ∉ U := fun hm =>
          hnotXU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, Finset.mem_union_right _ hm⟩)
        have hlnotU : c ⟨i, l.succ⟩ ∉ U := fun hm =>
          hnotXU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, Finset.mem_union_right _ hm⟩)
        exact absurd ⟨hBadj.1, Or.inr ⟨Finset.mem_sdiff.mpr ⟨h2.1, h0notU⟩, Finset.mem_sdiff.mpr ⟨h2.2, hlnotU⟩⟩⟩ hBadj.2
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hBadj, h3⟩) hnotK₂
      · rcases h4 with hx | hy
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, Finset.mem_union_left _ hx⟩) hnotXU
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, Finset.mem_union_left _ hy⟩) hnotXU
      · exact h5
    have hdrop_eq : b'.drop (2 * z) = b.drop (W₂ + X.card + 2 * z) := by
      dsimp only [b']; rw [List.drop_drop]
    have hval : IsValidSeq (b.drop (W₂ + X.card + 2 * z)) := isValidSeq_drop hb _ (by
      rw [hdrop_eq, List.length_drop] at hdrop0; omega)
    obtain ⟨cb⟩ := isContained_drop_of_good_stars hb c (W₂ + X.card + 2 * z) J hJ_card hJ_in_H
    rw [hdrop_eq]
    have hcnt := starForestL_edgeCount hval
    have hmono : (starForestL (b.drop (W₂ + X.card + 2 * z))).edgeSet.ncard ≤ H.edgeSet.ncard := by
      rw [← SimpleGraph.coe_edgeFinset, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, Set.ncard_coe_finset]
      let mapE : Sym2 _ → Sym2 (Fin N) := Sym2.map cb
      have hinj : Function.Injective mapE := Sym2.map.injective cb.injective
      have hsub : (starForestL (b.drop (W₂ + X.card + 2 * z))).edgeFinset.image mapE ⊆ H.edgeFinset := by
        intro e he; rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
        induction e' using Sym2.ind with
        | _ u v => rw [SimpleGraph.mem_edgeFinset] at he' ⊢; exact cb.toHom.map_rel he'
      have hc := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injective _ hinj] at hc
    set bd := b.drop (W₂ + X.card + 2 * z)
    have hnu_ex : matchingNum H + excessSum bd ≤ H.edgeSet.ncard := by
      unfold excessSum
      exact matchingNum_add_star_excess_le (H := H) (Finset.univ : Finset (Fin bd.length))
        (fun i => cb ⟨i, 0⟩) (fun i => bd[i]) (fun i l => cb ⟨i, l.succ⟩)
        (fun i _ l => cb.toHom.map_rel (starForest_adj_center_leaf (s := bd.length) (n := fun r => bd[r]) i l))
        (fun i _ l₁ l₂ h => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cb.injective h)).2))
        (fun i₁ _ i₂ _ hne l₁ l₂ h => by
          rcases Sym2.eq_iff.mp h with ⟨hc, _⟩ | ⟨hc, _⟩
          · exact hne (congrArg Sigma.fst (cb.injective hc))
          · exact hne (congrArg Sigma.fst (cb.injective hc)))
    exact ⟨by omega, hnu_ex, fun _ => ⟨cb⟩⟩
end Erdos561
end Mod98
section Mod99
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma exists_maxCut_half {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N)) :
    ∃ A ⊆ K, A.card ≤ K.card / 2 ∧ ∀ v ∈ K \ A, 2 * degIn G (K \ A) v ≤ degIn G K v := by
  obtain ⟨A, hA, size, half⟩ := exists_maxCut_half_both G K
  refine ⟨A, hA, size, fun v hv => ?_⟩
  have ⟨hvK, hvA⟩ := Finset.mem_sdiff.mp hv
  simpa only [if_neg hvA] using half v hvK
lemma exists_inj_drop_ge {b : List ℕ} (hb : b.Pairwise (· ≥ ·)) (W : ℕ)
    (J : Finset (Fin b.length)) (hJ : (b.drop W).length ≤ J.card) :
    ∃ f : Fin (b.drop W).length → Fin b.length,
      Function.Injective f ∧ (∀ j, f j ∈ J) ∧ (∀ j, (b.drop W)[j] ≤ b[f j]) := by
  set L := J.sort (· ≤ ·)
  have hLlen : L.length = J.card := J.length_sort (· ≤ ·)
  have hLstrict : L.Pairwise (· < ·) := by
    have hP := J.pairwise_sort (· ≤ ·)
    have hnd := List.nodup_iff_pairwise_ne.mp (J.sort_nodup (· ≤ ·))
    rw [List.pairwise_iff_getElem] at hP hnd ⊢
    intro p q hp hq hpq; exact lt_of_le_of_ne (hP p q hp hq hpq) (hnd p q hp hq hpq)
  let f : Fin (b.drop W).length → Fin b.length := fun j => L[j.val]'(by omega)
  have hfinj : Function.Injective f := fun j₁ j₂ h => by
    rcases lt_trichotomy j₁.val j₂.val with hlt | hEq | hgt
    · exact absurd h (ne_of_lt (List.pairwise_iff_getElem.mp hLstrict j₁.val j₂.val (by omega) (by omega) hlt))
    · exact Fin.ext hEq
    · exact absurd h.symm (ne_of_lt (List.pairwise_iff_getElem.mp hLstrict j₂.val j₁.val (by omega) (by omega) hgt))
  have hfmem : ∀ j, f j ∈ J := fun j => (J.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  have hcompl : (Finset.univ \ J).card ≤ W := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ J), Finset.card_univ, Fintype.card_fin]
    have := List.length_drop (i := W) (l := b)
    omega
  refine ⟨f, hfinj, hfmem, fun j => ?_⟩
  have hlt_J : (J.filter (fun x : Fin b.length => x.val < (f j).val)).card = j.val := by
    have hEq : J.filter (fun x : Fin b.length => x.val < (f j).val) =
        (Finset.range j.val).attach.image (fun k => L[k.1]'(by have := Finset.mem_range.mp k.2; omega)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨hxJ, hxlt⟩
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ((J.mem_sort (· ≤ ·)).mpr hxJ)
        have hkj : k < j.val := by
          by_contra hge; push Not at hge
          rcases eq_or_lt_of_le hge with rfl | hgt
          · exact lt_irrefl _ hxlt
          · have h1 := List.pairwise_iff_getElem.mp hLstrict j.val k (by omega) hk hgt
            exact absurd (lt_trans hxlt h1) (lt_irrefl _)
        exact ⟨k, Finset.mem_range.mpr hkj, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        have hkj := Finset.mem_range.mp hk
        exact ⟨(J.mem_sort (· ≤ ·)).mp (List.getElem_mem _),
          List.pairwise_iff_getElem.mp hLstrict k j.val (by omega) (by omega) hkj⟩
    rw [hEq, Finset.card_image_of_injective]
    · simp
    · intro k₁ k₂ h
      have h1 := Finset.mem_range.mp k₁.2; have h2 := Finset.mem_range.mp k₂.2
      rcases lt_trichotomy k₁.1 k₂.1 with hlt | hEq | hgt
      · exact absurd h (ne_of_lt (List.pairwise_iff_getElem.mp hLstrict k₁.1 k₂.1 (by omega) (by omega) hlt))
      · exact Subtype.ext hEq
      · exact absurd h.symm (ne_of_lt (List.pairwise_iff_getElem.mp hLstrict k₂.1 k₁.1 (by omega) (by omega) hgt))
  have hall : (Finset.univ.filter (fun x : Fin b.length => x.val < (f j).val)).card = (f j).val := by
    have hEq : Finset.univ.filter (fun x : Fin b.length => x.val < (f j).val) =
        (Finset.range (f j).val).attach.image
          (fun k => ⟨k.1, lt_trans (Finset.mem_range.mp k.2) (f j).isLt⟩) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, Subtype.exists]
      exact ⟨fun hx => ⟨x.val, Finset.mem_range.mpr hx, Fin.ext rfl⟩,
        fun ⟨k, hk, hx⟩ => by rw [← hx]; exact Finset.mem_range.mp hk⟩
    rw [hEq, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h))]; simp
  have hsub : Finset.univ.filter (fun x : Fin b.length => x.val < (f j).val) ⊆
      (J.filter (fun x : Fin b.length => x.val < (f j).val)) ∪ (Finset.univ \ J) := fun x hx => by
    by_cases hxJ : x ∈ J
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxJ, (Finset.mem_filter.mp hx).2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxJ⟩)
  have hidx_le : (f j).val ≤ W + j.val := by
    have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _); omega
  have hblen : (b.drop W).length = b.length - W := List.length_drop ..
  have hjlt : W + j.val < b.length := by have := j.isLt; omega
  have heq : (b.drop W)[j] = b[W + j.val]'hjlt := by simp
  rw [heq]
  by_cases hE : (f j).val = W + j.val
  · simp [hE]
  · exact List.pairwise_iff_getElem.mp hb _ _ (f j).isLt hjlt (by omega)
lemma matchingNum_add_two_starForests_le {N T_half : ℕ} (hTh : 2 ≤ T_half)
    {B H : SimpleGraph (Fin N)} {bd b b' : List ℕ} (hbd_pos : ∀ x ∈ bd, 1 ≤ x)
    (c₁ : (starForestL bd).Copy H)
    (c : (starForestL b).Copy B)
    (f : Fin b'.length → Fin b.length) (hfinj : Function.Injective f)
    (hge : ∀ j, b'[j] ≤ b[f j]) (J₂ : Finset (Fin b'.length))
    (hJ₂ : ∀ j ∈ J₂, ∀ l : Fin b[f j], H.Adj (c ⟨f j, 0⟩) (c ⟨f j, l.succ⟩)) :
    matchingNum H + excessSum bd + ∑ j ∈ J₂, (b'[j] - T_half) ≤
      H.edgeSet.ncard + ∑ i : Fin bd.length, (bd[i] - T_half) := by
  obtain ⟨M, hMle, hMdeg, hMcard⟩ := hasMatchingOfSize_matchingNum H
  let E₁ : Fin bd.length → Finset (Sym2 (Fin N)) := fun i =>
    (Finset.univ : Finset (Fin bd[i])).image (fun l => s(c₁ ⟨i, 0⟩, c₁ ⟨i, l.succ⟩))
  let E₁_all : Finset (Sym2 (Fin N)) := (Finset.univ : Finset (Fin bd.length)).biUnion E₁
  let E₂ : Fin b'.length → Finset (Sym2 (Fin N)) := fun j =>
    (Finset.univ : Finset (Fin b'[j])).image (fun l =>
      s(c ⟨f j, 0⟩, c ⟨f j, ⟨l.val + 1, by have := hge j; omega⟩⟩))
  have hE₁_card : ∀ i, (E₁ i).card = bd[i] := fun i => by
    have hinj : Function.Injective (fun l : Fin bd[i] => s(c₁ ⟨i, 0⟩, c₁ ⟨i, l.succ⟩)) := fun l₁ l₂ h => by
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c₁.injective h2)).2)
      · have h2 := eq_of_heq (Sigma.ext_iff.mp (c₁.injective h1)).2; simp [Fin.ext_iff] at h2
    dsimp only [E₁]; rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hE₂_card : ∀ j, (E₂ j).card = b'[j] := fun j => by
    have hinj : Function.Injective (fun l : Fin b'[j] =>
        s(c ⟨f j, 0⟩, c ⟨f j, ⟨l.val + 1, by have := hge j; omega⟩⟩)) := fun l₁ l₂ h => by
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · have h3 := eq_of_heq (Sigma.ext_iff.mp (c.injective h2)).2
        exact Fin.ext (by have := congrArg Fin.val h3; dsimp only at this; omega)
      · have h3 := eq_of_heq (Sigma.ext_iff.mp (c.injective h1)).2; simp [Fin.ext_iff] at h3
    dsimp only [E₂]; rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hE₁_disj : ((Finset.univ : Finset (Fin bd.length)) : Set (Fin bd.length)).PairwiseDisjoint E₁ := by
    intro i₁ _ i₂ _ hne; change Disjoint (E₁ i₁) (E₁ i₂); rw [Finset.disjoint_left]
    intro e h1 h2
    rcases Finset.mem_image.mp h1 with ⟨l₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨l₂, _, hEq⟩
    rcases Sym2.eq_iff.mp hEq with ⟨hc, _⟩ | ⟨hc, _⟩ <;>
      exact hne (congrArg Sigma.fst (c₁.injective hc.symm))
  have hE₂_disj : (J₂ : Set (Fin b'.length)).PairwiseDisjoint E₂ := by
    intro j₁ _ j₂ _ hne; change Disjoint (E₂ j₁) (E₂ j₂); rw [Finset.disjoint_left]
    intro e h1 h2
    rcases Finset.mem_image.mp h1 with ⟨l₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨l₂, _, hEq⟩
    rcases Sym2.eq_iff.mp hEq with ⟨hc, _⟩ | ⟨hc, _⟩ <;>
      exact hne (hfinj (congrArg Sigma.fst (c.injective hc.symm)))
  have hE₁_sub : ∀ i, E₁ i ⊆ H.edgeFinset := fun i e he => by
    rcases Finset.mem_image.mp he with ⟨l, _, rfl⟩
    rw [SimpleGraph.mem_edgeFinset]
    exact c₁.toHom.map_rel (starForest_adj_center_leaf (s := bd.length) (n := fun r => bd[r]) i l)
  have hE₂_sub : ∀ j ∈ J₂, E₂ j ⊆ H.edgeFinset := fun j hj e he => by
    rcases Finset.mem_image.mp he with ⟨l, _, rfl⟩
    rw [SimpleGraph.mem_edgeFinset]; exact hJ₂ j hj ⟨l.val, lt_of_lt_of_le l.isLt (hge j)⟩
  let E₁' : Fin bd.length → Finset (Sym2 (Fin N)) := fun i => E₁ i \ M.edgeFinset
  let E₂' : Fin b'.length → Finset (Sym2 (Fin N)) := fun j => E₂ j \ (E₁_all ∪ M.edgeFinset)
  have hE₁'_disj : ((Finset.univ : Finset (Fin bd.length)) : Set (Fin bd.length)).PairwiseDisjoint E₁' :=
    fun i₁ h1 i₂ h2 hne => Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset (hE₁_disj h1 h2 hne)
  have hE₂'_disj : (J₂ : Set (Fin b'.length)).PairwiseDisjoint E₂' :=
    fun j₁ h1 j₂ h2 hne => Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset (hE₂_disj h1 h2 hne)
  have hdisj_M1 : Disjoint M.edgeFinset (Finset.univ.biUnion E₁') := by
    rw [Finset.disjoint_left]; intro e hM hU
    rcases Finset.mem_biUnion.mp hU with ⟨i, _, hi⟩; exact (Finset.mem_sdiff.mp hi).2 hM
  have hdisj_12 : Disjoint (M.edgeFinset ∪ Finset.univ.biUnion E₁') (J₂.biUnion E₂') := by
    rw [Finset.disjoint_left]; intro e h1 h2
    rcases Finset.mem_biUnion.mp h2 with ⟨j, _, hj⟩
    have hnot := (Finset.mem_sdiff.mp hj).2
    rcases Finset.mem_union.mp h1 with hM | hU
    · exact hnot (Finset.mem_union_right _ hM)
    · rcases Finset.mem_biUnion.mp hU with ⟨i, _, hi⟩
      exact hnot (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (Finset.mem_sdiff.mp hi).1⟩))
  have hunion_sub : (M.edgeFinset ∪ Finset.univ.biUnion E₁') ∪ J₂.biUnion E₂' ⊆ H.edgeFinset := by
    intro e he; rcases Finset.mem_union.mp he with h1 | h2
    · rcases Finset.mem_union.mp h1 with hM | hU
      · rw [SimpleGraph.mem_edgeFinset] at hM ⊢; exact SimpleGraph.edgeSet_mono hMle hM
      · rcases Finset.mem_biUnion.mp hU with ⟨i, _, hi⟩; exact hE₁_sub i (Finset.mem_sdiff.mp hi).1
    · rcases Finset.mem_biUnion.mp h2 with ⟨j, hj, hje⟩; exact hE₂_sub j hj (Finset.mem_sdiff.mp hje).1
  have hM_eq : M.edgeFinset.card = matchingNum H := by
    rw [← Set.ncard_coe_finset, M.coe_edgeFinset, hMcard]
  have htot_H : matchingNum H + (∑ i : Fin bd.length, (E₁' i).card) + ∑ j ∈ J₂, (E₂' j).card ≤ H.edgeSet.ncard := by
    rw [← H.coe_edgeFinset, Set.ncard_coe_finset, ← hM_eq,
        ← Finset.card_biUnion hE₁'_disj, ← Finset.card_union_of_disjoint hdisj_M1,
        ← Finset.card_biUnion hE₂'_disj, ← Finset.card_union_of_disjoint hdisj_12]
    exact Finset.card_le_card hunion_sub
  have hM_star : ∀ (u : Fin N) (S : Finset (Sym2 (Fin N))),
      (∀ e ∈ S, ∃ v, e = s(u, v)) → (S ∩ M.edgeFinset).card ≤ 1 := fun u S hS => by
    rw [Finset.card_le_one]
    intro e₁ h1 e₂ h2
    obtain ⟨v₁, rfl⟩ := hS e₁ (Finset.mem_inter.mp h1).1
    obtain ⟨v₂, rfl⟩ := hS e₂ (Finset.mem_inter.mp h2).1
    have hm₁ : M.Adj u v₁ := SimpleGraph.mem_edgeFinset.mp (Finset.mem_inter.mp h1).2
    have hm₂ : M.Adj u v₂ := SimpleGraph.mem_edgeFinset.mp (Finset.mem_inter.mp h2).2
    have hdeg1 := hMdeg u
    rw [← M.card_neighborFinset_eq_degree, Finset.card_le_one] at hdeg1
    rw [hdeg1 _ ((mem_neighborFinset ..).mpr hm₁) _ ((mem_neighborFinset ..).mpr hm₂)]
  have hE₁'_ge : ∀ i, bd[i] - 1 ≤ (E₁' i).card := fun i => by
    have h1 := Finset.card_sdiff_add_card_inter (E₁ i) M.edgeFinset
    have h2 := hE₁_card i
    have h3 := hM_star (c₁ ⟨i, 0⟩) (E₁ i) (fun e he => by
      rcases Finset.mem_image.mp he with ⟨l, _, rfl⟩; exact ⟨c₁ ⟨i, l.succ⟩, rfl⟩)
    dsimp only [E₁']; omega
  set J₂_hit := J₂.filter (fun j => ∃ i : Fin bd.length, c ⟨f j, 0⟩ = c₁ ⟨i, 0⟩)
  set J₂_miss := J₂.filter (fun j => ¬ ∃ i : Fin bd.length, c ⟨f j, 0⟩ = c₁ ⟨i, 0⟩)
  have hmiss_ge : ∀ j ∈ J₂_miss, b'[j] - T_half ≤ (E₂' j).card := fun j hj => by
    have hnot_ctr : ∀ i : Fin bd.length, c ⟨f j, 0⟩ ≠ c₁ ⟨i, 0⟩ := fun i hEq =>
      (Finset.mem_filter.mp hj).2 ⟨i, hEq⟩
    have hE₁_inter_le1 : (E₂ j ∩ E₁_all).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro e₁ h1 e₂ h2
      rcases Finset.mem_image.mp (Finset.mem_inter.mp h1).1 with ⟨l₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_inter.mp h2).1 with ⟨l₂, _, rfl⟩
      rcases Finset.mem_biUnion.mp (Finset.mem_inter.mp h1).2 with ⟨i₁, _, hi₁⟩
      rcases Finset.mem_biUnion.mp (Finset.mem_inter.mp h2).2 with ⟨i₂, _, hi₂⟩
      rcases Finset.mem_image.mp hi₁ with ⟨k₁, _, heq₁⟩
      rcases Finset.mem_image.mp hi₂ with ⟨k₂, _, heq₂⟩
      have hleaf : ∀ {i : Fin bd.length} {k : Fin bd[i]} {l : Fin b'[j]},
          s(c₁ ⟨i, 0⟩, c₁ ⟨i, k.succ⟩) = s(c ⟨f j, 0⟩, c ⟨f j, ⟨l.val + 1, by have := hge j; omega⟩⟩) →
          c₁ ⟨i, k.succ⟩ = c ⟨f j, 0⟩ ∧ c₁ ⟨i, 0⟩ = c ⟨f j, ⟨l.val + 1, by have := hge j; omega⟩⟩ := by
        intro i k l hEq
        rcases Sym2.eq_iff.mp hEq with ⟨h0, _⟩ | ⟨h0, h1'⟩
        · exact absurd h0.symm (hnot_ctr i)
        · exact ⟨h1', h0⟩
      obtain ⟨ha1, hb1⟩ := hleaf heq₁
      obtain ⟨ha2, hb2⟩ := hleaf heq₂
      have heq_sig := c₁.injective (ha1.trans ha2.symm)
      have hi_eq : i₁ = i₂ := congrArg Sigma.fst heq_sig
      subst hi_eq
      rw [← hb1, ← hb2]
    have hM_inter_le1 := hM_star (c ⟨f j, 0⟩) (E₂ j) (fun e he => by
      rcases Finset.mem_image.mp he with ⟨l, _, rfl⟩; exact ⟨_, rfl⟩)
    have hsub : E₂ j ∩ (E₁_all ∪ M.edgeFinset) ⊆ (E₂ j ∩ E₁_all) ∪ (E₂ j ∩ M.edgeFinset) := by
      intro e he; simp only [Finset.mem_inter, Finset.mem_union] at he ⊢
      rcases he.2 with h1 | h2; exact Or.inl ⟨he.1, h1⟩; exact Or.inr ⟨he.1, h2⟩
    have hc_inter : (E₂ j ∩ (E₁_all ∪ M.edgeFinset)).card ≤ 2 :=
      le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (by omega))
    have hpart := Finset.card_sdiff_add_card_inter (E₂ j) (E₁_all ∪ M.edgeFinset)
    have h2 := hE₂_card j
    dsimp only [E₂']; omega
  have hhit_ex : ∀ j : {j // j ∈ J₂_hit}, ∃ i : Fin bd.length, c ⟨f j.1, 0⟩ = c₁ ⟨i, 0⟩ :=
    fun j => (Finset.mem_filter.mp j.2).2
  choose g hg using hhit_ex
  have hginj : Function.Injective g := fun j₁ j₂ h => by
    have hc : c ⟨f j₁.1, 0⟩ = c ⟨f j₂.1, 0⟩ := by rw [hg j₁, h, ← hg j₂]
    exact Subtype.ext (hfinj (congrArg Sigma.fst (c.injective hc)))
  have hpair_ge : ∀ j : {j // j ∈ J₂_hit},
      (bd[g j] - 1) + (b'[j.1] - T_half) ≤ (E₁' (g j)).card + (E₂' j.1).card + (bd[g j] - T_half) := fun j => by
    set i := g j
    change (bd[i] - 1) + (b'[j.1] - T_half) ≤ (E₁' i).card + (E₂' j.1).card + (bd[i] - T_half)
    have hctr : c ⟨f j.1, 0⟩ = c₁ ⟨i, 0⟩ := hg j
    have hbd_i : 1 ≤ bd[i] := hbd_pos _ (List.getElem_mem _)
    have hE₁_at_u : E₂ j.1 ∩ E₁_all ⊆ E₁ i := by
      intro e he
      rcases Finset.mem_image.mp (Finset.mem_inter.mp he).1 with ⟨l, _, rfl⟩
      rcases Finset.mem_biUnion.mp (Finset.mem_inter.mp he).2 with ⟨i', _, hi'⟩
      rcases Finset.mem_image.mp hi' with ⟨k, _, hEq⟩
      rcases Sym2.eq_iff.mp hEq with ⟨h0, _⟩ | ⟨_, h1'⟩
      · have hi_eq : i' = i := congrArg Sigma.fst (c₁.injective (h0.trans hctr))
        subst hi_eq; exact hi'
      · have hsig := c₁.injective (h1'.trans hctr)
        have hi_eq : i' = i := congrArg Sigma.fst hsig
        subst hi_eq
        have h2 := eq_of_heq (Sigma.ext_iff.mp hsig).2; simp [Fin.ext_iff] at h2
    have hpart2 := Finset.card_sdiff_add_card_inter (E₂ j.1) (E₁_all ∪ M.edgeFinset)
    have h2c := hE₂_card j.1
    by_cases hMhit : (E₁ i ∩ M.edgeFinset).Nonempty
    · obtain ⟨e0, he0⟩ := hMhit
      rcases Finset.mem_image.mp (Finset.mem_inter.mp he0).1 with ⟨k0, _, rfl⟩
      have hm0 : M.Adj (c₁ ⟨i, 0⟩) (c₁ ⟨i, k0.succ⟩) := SimpleGraph.mem_edgeFinset.mp (Finset.mem_inter.mp he0).2
      have hsub_all : E₂ j.1 ∩ (E₁_all ∪ M.edgeFinset) ⊆ E₁ i := by
        intro e he
        rcases Finset.mem_union.mp (Finset.mem_inter.mp he).2 with h1 | hM
        · exact hE₁_at_u (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp he).1, h1⟩)
        · rcases Finset.mem_image.mp (Finset.mem_inter.mp he).1 with ⟨l, _, rfl⟩
          have hm1 : M.Adj (c₁ ⟨i, 0⟩) (c ⟨f j.1, ⟨l.val + 1, by have := hge j.1; omega⟩⟩) := by
            rw [← hctr]; exact SimpleGraph.mem_edgeFinset.mp hM
          have hdeg1 := hMdeg (c₁ ⟨i, 0⟩)
          rw [← M.card_neighborFinset_eq_degree, Finset.card_le_one] at hdeg1
          have hvEq := hdeg1 _ ((mem_neighborFinset ..).mpr hm1) _ ((mem_neighborFinset ..).mpr hm0)
          rw [hctr, hvEq]; exact (Finset.mem_inter.mp he0).1
      have hc_le : (E₂ j.1 ∩ (E₁_all ∪ M.edgeFinset)).card ≤ bd[i] := by
        rw [← hE₁_card i]; exact Finset.card_le_card hsub_all
      have h1g := hE₁'_ge i
      dsimp only [E₂']; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hMhit
      have hE₁'_full : (E₁' i).card = bd[i] := by
        have h1 := Finset.card_sdiff_add_card_inter (E₁ i) M.edgeFinset
        rw [hMhit, Finset.card_empty, add_zero, hE₁_card i] at h1; exact h1
      have hM_le1 := hM_star (c ⟨f j.1, 0⟩) (E₂ j.1) (fun e he => by
        rcases Finset.mem_image.mp he with ⟨l, _, rfl⟩; exact ⟨_, rfl⟩)
      have hsub : E₂ j.1 ∩ (E₁_all ∪ M.edgeFinset) ⊆ E₁ i ∪ (E₂ j.1 ∩ M.edgeFinset) := by
        intro e he; rcases Finset.mem_union.mp (Finset.mem_inter.mp he).2 with h1 | hM
        · exact Finset.mem_union_left _ (hE₁_at_u (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp he).1, h1⟩))
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp he).1, hM⟩)
      have hc_le : (E₂ j.1 ∩ (E₁_all ∪ M.edgeFinset)).card ≤ bd[i] + 1 := by
        have h1 := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        rw [hE₁_card i] at h1; omega
      dsimp only [E₂']; omega
  set I_hit := J₂_hit.attach.image g
  have hsum_J₂ : ∑ j ∈ J₂, (b'[j] - T_half) =
      (∑ j ∈ J₂_hit, (b'[j] - T_half)) + ∑ j ∈ J₂_miss, (b'[j] - T_half) :=
    (Finset.sum_filter_add_sum_filter_not J₂ _ _).symm
  have hsum_E₂' : ∑ j ∈ J₂, (E₂' j).card =
      (∑ j ∈ J₂_hit, (E₂' j).card) + ∑ j ∈ J₂_miss, (E₂' j).card :=
    (Finset.sum_filter_add_sum_filter_not J₂ _ _).symm
  have hsum_bd_split : ∀ F : Fin bd.length → ℕ,
      ∑ i : Fin bd.length, F i = (∑ i ∈ I_hit, F i) + ∑ i ∈ Finset.univ \ I_hit, F i := fun F => by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr (fun i h1 h2 => (Finset.mem_sdiff.mp h2).2 h1))]
    congr 1; ext i; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
  have hsum_img : ∀ F : Fin bd.length → ℕ,
      ∑ i ∈ I_hit, F i = ∑ j ∈ J₂_hit.attach, F (g j) := fun F =>
    Finset.sum_image (f := F) (g := g) (fun _ _ _ _ h => hginj h)
  have hsum_hit : (∑ i ∈ I_hit, (bd[i] - 1)) + ∑ j ∈ J₂_hit, (b'[j] - T_half) ≤
      (∑ i ∈ I_hit, (E₁' i).card) + (∑ j ∈ J₂_hit, (E₂' j).card) + ∑ i ∈ I_hit, (bd[i] - T_half) := by
    rw [hsum_img, hsum_img, hsum_img,
        ← Finset.sum_attach J₂_hit (fun j => b'[j] - T_half),
        ← Finset.sum_attach J₂_hit (fun j => (E₂' j).card),
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun j _ => hpair_ge j)
  have hsum_rem : ∑ i ∈ Finset.univ \ I_hit, (bd[i] - 1) ≤ ∑ i ∈ Finset.univ \ I_hit, (E₁' i).card :=
    Finset.sum_le_sum (fun i _ => hE₁'_ge i)
  have hsum_miss : ∑ j ∈ J₂_miss, (b'[j] - T_half) ≤ ∑ j ∈ J₂_miss, (E₂' j).card :=
    Finset.sum_le_sum hmiss_ge
  have hbd_ex : excessSum bd = ∑ i : Fin bd.length, (bd[i] - 1) := rfl
  have h1 := hsum_bd_split (fun i => bd[i] - 1)
  have h2 := hsum_bd_split (fun i => (E₁' i).card)
  have h3 := hsum_bd_split (fun i => bd[i] - T_half)
  omega
private lemma exists_maxCut_exact_A' {N w z : ℕ} (G : SimpleGraph (Fin N)) {K_star : Finset (Fin N)}
    (hK_odd : K_star.card = 2 * w + 1) (hz_lt : z < w) :
    ∃ A A' : Finset (Fin N), A ⊆ K_star ∧ A' ⊆ K_star ∧ A'.card = w - z - 1 ∧
      (A \ A').card ≤ z + 1 ∧
      (∀ v ∈ K_star \ A, 2 * degIn G (K_star \ A) v ≤ degIn G K_star v) := by
  obtain ⟨A, hA_sub, hA_card, hA_cut⟩ := exists_maxCut_half G K_star
  by_cases hle : w - z - 1 ≤ A.card
  · obtain ⟨A', hA'_sub, hA'_card⟩ := Finset.exists_subset_card_eq hle
    refine ⟨A, A', hA_sub, Finset.Subset.trans hA'_sub hA_sub, hA'_card, ?_, hA_cut⟩
    rw [Finset.card_sdiff_of_subset hA'_sub, hA'_card]; omega
  · push Not at hle
    have hneed : w - z - 1 - A.card ≤ (K_star \ A).card := by
      rw [Finset.card_sdiff_of_subset hA_sub]; omega
    obtain ⟨E, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq hneed
    have hdisj : Disjoint A E := Finset.disjoint_of_subset_right hE_sub Finset.disjoint_sdiff
    refine ⟨A, A ∪ E, hA_sub, Finset.union_subset hA_sub (Finset.Subset.trans hE_sub Finset.sdiff_subset), ?_, ?_, hA_cut⟩
    · rw [Finset.card_union_of_disjoint hdisj, hE_card]; omega
    · have hempty : A \ (A ∪ E) = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr Finset.subset_union_left
      rw [hempty, Finset.card_empty]; omega
private lemma maxCut_ineq1_aggregate {N D bstar b_max z : ℕ} (hD : 5 ≤ D)
    {B H : SimpleGraph (Fin N)} {b b' : List ℕ}
    (hb'_val : ∀ x ∈ b', 1 ≤ x ∧ x ≤ b_max)
    (c : (starForestL b).Copy B)
    (f : Fin b'.length → Fin b.length) (hfinj : Function.Injective f)
    (hge_size : ∀ j, b'[j] ≤ b[f j])
    (S_U S_Bbdry : Finset (Fin b'.length))
    (hSU_le : S_U.card ≤ z + 1)
    (hSB_sum : ∑ j ∈ S_Bbdry, (b'[j] - D / 2) ≤ bstar)
    (hJ₂_in_H : ∀ j ∈ (((Finset.univ : Finset (Fin b'.length)).filter (fun j => D / 2 < b'[j])) \ S_U) \ S_Bbdry,
      ∀ l : Fin b[f j], H.Adj (c ⟨f j, 0⟩) (c ⟨f j, l.succ⟩))
    (hcopy : 0 < (b'.drop (2 * z)).length → Nonempty ((starForestL (b'.drop (2 * z))).Copy H)) :
    let T_half := D / 2
    matchingNum H + excessSum b' ≤ H.edgeSet.ncard + 2 * z * (T_half - 1) +
      (z + 1) * (b_max - 1 - T_half) + countGe b' b_max + bstar := by
  intro T_half
  have hTh2 : 2 ≤ T_half := by omega
  set S_half := (Finset.univ : Finset (Fin b'.length)).filter (fun j => T_half < b'[j])
  set J₂ := (S_half \ S_U) \ S_Bbdry
  have hsum_split : ∀ (g : Fin b'.length → ℕ) (S T : Finset (Fin b'.length)),
      ∑ j ∈ S ∩ T, g j + ∑ j ∈ S \ T, g j = ∑ j ∈ S, g j := fun g S T => by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr (fun j h1 h2 =>
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)), Finset.union_comm, Finset.sdiff_union_inter]
  have hSU_diff : ∀ S : Finset (Fin b'.length), S ⊆ S_U →
      ∑ j ∈ S, (b'[j] - T_half) ≤ (z + 1) * (b_max - 1 - T_half) + countGe b' b_max := fun S hS => by
    have hstep : ∀ j ∈ S, b'[j] - T_half ≤ (b_max - 1 - T_half) + (if b_max ≤ b'[j] then 1 else 0) := fun j _ => by
      have hle := (hb'_val b'[j] (List.getElem_mem _)).2; split_ifs <;> omega
    have hcg : (S.filter (fun j => b_max ≤ b'[j])).card ≤ countGe b' b_max := by
      rw [countGe_eq_card_fin b' b_max]
      exact Finset.card_le_card (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
    calc ∑ j ∈ S, (b'[j] - T_half)
        ≤ ∑ j ∈ S, ((b_max - 1 - T_half) + (if b_max ≤ b'[j] then 1 else 0)) := Finset.sum_le_sum hstep
      _ = S.card * (b_max - 1 - T_half) + (S.filter (fun j => b_max ≤ b'[j])).card := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_boole, Nat.cast_id]
      _ ≤ (z + 1) * (b_max - 1 - T_half) + countGe b' b_max :=
            Nat.add_le_add (Nat.mul_le_mul_right _ (le_trans (Finset.card_le_card hS) hSU_le)) hcg
  have hcomb : matchingNum H + excessSum (b'.drop (2 * z)) + ∑ j ∈ J₂, (b'[j] - T_half) ≤
      H.edgeSet.ncard + ∑ i : Fin (b'.drop (2 * z)).length, ((b'.drop (2 * z))[i] - T_half) := by
    by_cases hlen0 : (b'.drop (2 * z)).length = 0
    · have hnil : b'.drop (2 * z) = [] := List.eq_nil_of_length_eq_zero hlen0
      have hex0 : excessSum (b'.drop (2 * z)) = 0 := by rw [hnil]; simp [excessSum]
      have hsum0 : ∑ i : Fin (b'.drop (2 * z)).length, ((b'.drop (2 * z))[i] - T_half) = 0 :=
        Finset.sum_eq_zero (fun i _ => absurd i.isLt (by omega))
      have hstep : ∑ j ∈ J₂, (b'[j] - T_half) ≤ ∑ j ∈ J₂, (b'[j] - 1) :=
        Finset.sum_le_sum (fun j _ => by omega)
      have hstar := matchingNum_add_star_excess_le (H := H) J₂
        (fun j => c ⟨f j, 0⟩) (fun j => b'[j])
        (fun j l => c ⟨f j, ⟨l.val + 1, by have := hge_size j; omega⟩⟩)
        (fun j hj l => hJ₂_in_H j hj ⟨l.val, lt_of_lt_of_le l.isLt (hge_size j)⟩)
        (fun j _ l₁ l₂ h => by
          have h2 := eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2
          exact Fin.ext (by have := congrArg Fin.val h2; dsimp only at this; omega))
        (fun j₁ _ j₂ _ hne l₁ l₂ h => by
          rcases Sym2.eq_iff.mp h with ⟨hc, _⟩ | ⟨hc, _⟩ <;>
            exact hne (hfinj (congrArg Sigma.fst (c.injective hc))))
      omega
    · obtain ⟨cb⟩ := hcopy (by omega)
      exact matchingNum_add_two_starForests_le hTh2
        (fun x hx => (hb'_val x (List.mem_of_mem_drop hx)).1) cb c f hfinj hge_size J₂ hJ₂_in_H
  set Top := (Finset.univ : Finset (Fin b'.length)).filter (fun j => j.val < 2 * z)
  set Bot := (Finset.univ : Finset (Fin b'.length)).filter (fun j => ¬ j.val < 2 * z)
  have hbot_bij : ∀ F : ℕ → ℕ, ∑ i : Fin (b'.drop (2 * z)).length, F ((b'.drop (2 * z))[i]) =
      ∑ j ∈ Bot, F (b'[j]) := fun F => by
    have hlen : (b'.drop (2 * z)).length = b'.length - 2 * z := List.length_drop ..
    refine Finset.sum_bij (fun i _ => ⟨2 * z + i.val, by have := i.isLt; omega⟩) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
    · intro i₁ _ i₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
    · intro j hj
      have hjge : 2 * z ≤ j.val := by have := (Finset.mem_filter.mp hj).2; omega
      exact ⟨⟨j.val - 2 * z, by have := j.isLt; omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
    · intro i _; simp
  have hex_split : excessSum b' = (∑ j ∈ Top, (b'[j] - 1)) + excessSum (b'.drop (2 * z)) := by
    unfold excessSum
    rw [hbot_bij (fun x => x - 1)]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin b'.length => j.val < 2 * z) (fun j => b'[j] - 1)).symm
  have hdiff_split : ∑ j : Fin b'.length, (b'[j] - T_half) =
      (∑ j ∈ Top, (b'[j] - T_half)) + ∑ i : Fin (b'.drop (2 * z)).length, ((b'.drop (2 * z))[i] - T_half) := by
    rw [hbot_bij (fun x => x - T_half)]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin b'.length => j.val < 2 * z) (fun j => b'[j] - T_half)).symm
  have hdiff_half : ∑ j : Fin b'.length, (b'[j] - T_half) = ∑ j ∈ S_half, (b'[j] - T_half) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin b'.length => T_half < b'[j]) (fun j => b'[j] - T_half)]
    have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin b'.length => ¬ T_half < b'[j]), (b'[j] - T_half) = 0 :=
      Finset.sum_eq_zero (fun j hj => by have := (Finset.mem_filter.mp hj).2; omega)
    rw [h0, add_zero]
  have hp1 := hsum_split (fun j => b'[j] - T_half) S_half S_U
  have hp2 : ∑ j ∈ (S_half \ S_U) ∩ S_Bbdry, (b'[j] - T_half) + ∑ j ∈ J₂, (b'[j] - T_half) =
      ∑ j ∈ S_half \ S_U, (b'[j] - T_half) := hsum_split (fun j => b'[j] - T_half) (S_half \ S_U) S_Bbdry
  have hSU_bd := hSU_diff (S_half ∩ S_U) Finset.inter_subset_right
  have hSB_bd : ∑ j ∈ (S_half \ S_U) ∩ S_Bbdry, (b'[j] - T_half) ≤ bstar :=
    le_trans (Finset.sum_le_sum_of_subset Finset.inter_subset_right) hSB_sum
  have hTop_card : Top.card ≤ 2 * z := by
    have hsub : Top.image (fun j : Fin b'.length => j.val) ⊆ Finset.range (2 * z) := fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at hc; exact hc
  have hTop_bd : ∑ j ∈ Top, (b'[j] - 1) ≤ 2 * z * (T_half - 1) + ∑ j ∈ Top, (b'[j] - T_half) := by
    calc ∑ j ∈ Top, (b'[j] - 1)
        ≤ ∑ j ∈ Top, ((T_half - 1) + (b'[j] - T_half)) := Finset.sum_le_sum (fun j _ => by omega)
      _ = Top.card * (T_half - 1) + ∑ j ∈ Top, (b'[j] - T_half) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      _ ≤ 2 * z * (T_half - 1) + ∑ j ∈ Top, (b'[j] - T_half) :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ hTop_card) _
  omega
private lemma maxCut_Jin_cap_le {N w bstar z : ℕ}
    {G B H : SimpleGraph (Fin N)} {Ks : List (Finset (Fin N))} {K_star A' : Finset (Fin N)}
    (hK_bdry : ∑ v ∈ K_star, (delIntEdgesList G Ks).degree v ≤ bstar)
    (hKA'_card : (K_star \ A').card = w + z + 2)
    {b b' : List ℕ} (c : (starForestL b).Copy B)
    (f : Fin b'.length → Fin b.length) (hfinj : Function.Injective f)
    (hge_size : ∀ j, b'[j] ≤ b[f j])
    (hH_le : ∀ {x y}, H.Adj x y → (delIntEdgesList G Ks).Adj x y)
    (hJrem_edge : ∀ j : Fin b'.length, ∀ l : Fin b[f j],
      (c ⟨f j, 0⟩ ∈ K_star \ A' ∧ c ⟨f j, l.succ⟩ ∈ K_star \ A') ∨ H.Adj (c ⟨f j, 0⟩) (c ⟨f j, l.succ⟩)) :
    ∑ j ∈ (Finset.univ : Finset (Fin b'.length)).filter (fun j => c ⟨f j, 0⟩ ∈ K_star \ A'), (b'[j] + 1) ≤
      w + z + 2 + bstar := by
  set J_in := (Finset.univ : Finset (Fin b'.length)).filter (fun j => c ⟨f j, 0⟩ ∈ K_star \ A')
  let V_in : Fin b'.length → Finset (Fin N) := fun j =>
    insert (c ⟨f j, 0⟩) (((Finset.univ : Finset (Fin b[f j])).filter (fun l => c ⟨f j, l.succ⟩ ∈ K_star \ A')).image (fun l => c ⟨f j, l.succ⟩))
  let E_out : Fin b'.length → Finset (Fin N) := fun j =>
    ((Finset.univ : Finset (Fin b[f j])).filter (fun l => c ⟨f j, l.succ⟩ ∉ K_star \ A')).image (fun l => c ⟨f j, l.succ⟩)
  have hinj_lf : ∀ j, Function.Injective (fun l : Fin b[f j] => c ⟨f j, l.succ⟩) := fun j _ _ h =>
    Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
  have hVin_sub : J_in.biUnion V_in ⊆ K_star \ A' := by
    intro v hv; rcases Finset.mem_biUnion.mp hv with ⟨j, hj, hvj⟩
    rcases Finset.mem_insert.mp hvj with rfl | h2
    · exact (Finset.mem_filter.mp hj).2
    · rcases Finset.mem_image.mp h2 with ⟨l, hl, rfl⟩; exact (Finset.mem_filter.mp hl).2
  have hVin_disj : (J_in : Set (Fin b'.length)).PairwiseDisjoint V_in := by
    intro j₁ _ j₂ _ hne; change Disjoint (V_in j₁) (V_in j₂); rw [Finset.disjoint_left]
    intro v h1 h2
    have hg : ∀ j, v ∈ V_in j → ∃ l : Fin (b[f j] + 1), c ⟨f j, l⟩ = v := fun j hv => by
      rcases Finset.mem_insert.mp hv with rfl | h'
      · exact ⟨0, rfl⟩
      · rcases Finset.mem_image.mp h' with ⟨l, _, rfl⟩; exact ⟨l.succ, rfl⟩
    obtain ⟨l₁, hl₁⟩ := hg j₁ h1; obtain ⟨l₂, hl₂⟩ := hg j₂ h2
    exact hne (hfinj (congrArg Sigma.fst (c.injective (hl₁.trans hl₂.symm))))
  have hsum_in : ∑ j ∈ J_in, (V_in j).card ≤ w + z + 2 := by
    rw [← hKA'_card, ← Finset.card_biUnion hVin_disj]; exact Finset.card_le_card hVin_sub
  have hEout_le : ∀ j ∈ J_in, (E_out j).card ≤ (delIntEdgesList G Ks).degree (c ⟨f j, 0⟩) := fun j _ => by
    rw [← (delIntEdgesList G Ks).card_neighborFinset_eq_degree]
    refine Finset.card_le_card (fun w' hw' => ?_)
    rcases Finset.mem_image.mp hw' with ⟨l, hl, rfl⟩
    rw [mem_neighborFinset]
    rcases hJrem_edge j l with ⟨_, hcl⟩ | hH
    · exact absurd hcl (Finset.mem_filter.mp hl).2
    · exact hH_le hH
  have hsum_out : ∑ j ∈ J_in, (E_out j).card ≤ bstar := by
    have hinj_c : Function.Injective (fun j : Fin b'.length => c ⟨f j, 0⟩) :=
      fun j₁ j₂ h => hfinj (congrArg Sigma.fst (c.injective h))
    calc ∑ j ∈ J_in, (E_out j).card
        ≤ ∑ j ∈ J_in, (delIntEdgesList G Ks).degree (c ⟨f j, 0⟩) := Finset.sum_le_sum hEout_le
      _ = ∑ v ∈ J_in.image (fun j => c ⟨f j, 0⟩), (delIntEdgesList G Ks).degree v := by
            rw [Finset.sum_image (f := fun v => (delIntEdgesList G Ks).degree v)
              (g := fun j : Fin b'.length => c ⟨f j, 0⟩) (fun _ _ _ _ h => hinj_c h)]
      _ ≤ ∑ v ∈ K_star, (delIntEdgesList G Ks).degree v :=
            Finset.sum_le_sum_of_subset (fun v hv => by
              rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩; exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj).2).1)
      _ ≤ bstar := hK_bdry
  have hper : ∀ j ∈ J_in, b'[j] + 1 ≤ (V_in j).card + (E_out j).card := fun j _ => by
    have hnot0 : c ⟨f j, 0⟩ ∉ ((Finset.univ : Finset (Fin b[f j])).filter (fun l => c ⟨f j, l.succ⟩ ∈ K_star \ A')).image (fun l => c ⟨f j, l.succ⟩) := by
      intro hm; rcases Finset.mem_image.mp hm with ⟨l, _, heq⟩
      have h2 := eq_of_heq (Sigma.ext_iff.mp (c.injective heq)).2; simp [Fin.ext_iff] at h2
    have hVc : (V_in j).card = 1 + ((Finset.univ : Finset (Fin b[f j])).filter (fun l => c ⟨f j, l.succ⟩ ∈ K_star \ A')).card := by
      dsimp only [V_in]; rw [Finset.card_insert_of_notMem hnot0, Finset.card_image_of_injective _ (hinj_lf j)]; omega
    have hEc : (E_out j).card = ((Finset.univ : Finset (Fin b[f j])).filter (fun l => c ⟨f j, l.succ⟩ ∉ K_star \ A')).card := by
      dsimp only [E_out]; rw [Finset.card_image_of_injective _ (hinj_lf j)]
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin b[f j])))
      (p := fun l => c ⟨f j, l.succ⟩ ∈ K_star \ A')
    rw [Finset.card_univ, Fintype.card_fin] at hpart
    have hge := hge_size j; omega
  calc ∑ j ∈ J_in, (b'[j] + 1) ≤ ∑ j ∈ J_in, ((V_in j).card + (E_out j).card) := Finset.sum_le_sum hper
    _ = (∑ j ∈ J_in, (V_in j).card) + ∑ j ∈ J_in, (E_out j).card := Finset.sum_add_distrib
    _ ≤ w + z + 2 + bstar := Nat.add_le_add hsum_in hsum_out
private lemma maxCut_ineq2_aggregate {N D w bstar b_max z : ℕ} (hD : 5 ≤ D)
    {G B H : SimpleGraph (Fin N)} {Ks : List (Finset (Fin N))} {K_star A' : Finset (Fin N)}
    (hK_bdry : ∑ v ∈ K_star, (delIntEdgesList G Ks).degree v ≤ bstar)
    (hKA'_card : (K_star \ A').card = w + z + 2)
    {b b' : List ℕ} (hb'_val : ∀ x ∈ b', 1 ≤ x ∧ x ≤ b_max)
    (c : (starForestL b).Copy B)
    (f : Fin b'.length → Fin b.length) (hfinj : Function.Injective f)
    (hge_size : ∀ j, b'[j] ≤ b[f j])
    (hH_le : ∀ {x y}, H.Adj x y → (delIntEdgesList G Ks).Adj x y)
    (hJrem_edge : ∀ j : Fin b'.length, ∀ l : Fin b[f j],
      (c ⟨f j, 0⟩ ∈ K_star \ A' ∧ c ⟨f j, l.succ⟩ ∈ K_star \ A') ∨ H.Adj (c ⟨f j, 0⟩) (c ⟨f j, l.succ⟩))
    (S_U S_Bbdry : Finset (Fin b'.length))
    (hSU_le : S_U.card ≤ z + 1)
    (hSB_sum : ∑ j ∈ S_Bbdry, (b'[j] - D / 2) ≤ bstar)
    (hJ₂_in_H : ∀ j ∈ (((Finset.univ : Finset (Fin b'.length)).filter (fun j => D / 2 < b'[j])) \ S_U) \ S_Bbdry,
      ∀ l : Fin b[f j], H.Adj (c ⟨f j, 0⟩) (c ⟨f j, l.succ⟩)) :
    let T_half := D / 2
    (T_half + 1) * (matchingNum H + excessSum b') ≤ (T_half + 1) * H.edgeSet.ncard +
      2 * (z + 1) * (b_max - 1 - T_half) + 2 * countGe b' b_max +
      2 * bstar + (T_half - 1) * (w + z + 2 + bstar) := by
  intro T_half
  set S_half := (Finset.univ : Finset (Fin b'.length)).filter (fun j => T_half < b'[j])
  set J₂ := (S_half \ S_U) \ S_Bbdry
  set J_in := (Finset.univ : Finset (Fin b'.length)).filter (fun j => c ⟨f j, 0⟩ ∈ K_star \ A')
  set J_out := (Finset.univ : Finset (Fin b'.length)).filter (fun j => c ⟨f j, 0⟩ ∉ K_star \ A')
  have hsum_split : ∀ (g : Fin b'.length → ℕ) (S T : Finset (Fin b'.length)),
      ∑ j ∈ S ∩ T, g j + ∑ j ∈ S \ T, g j = ∑ j ∈ S, g j := fun g S T => by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr (fun j h1 h2 =>
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)), Finset.union_comm, Finset.sdiff_union_inter]
  have hSU_diff : ∀ S : Finset (Fin b'.length), S ⊆ S_U →
      ∑ j ∈ S, (b'[j] - T_half) ≤ (z + 1) * (b_max - 1 - T_half) + countGe b' b_max := fun S hS => by
    have hstep : ∀ j ∈ S, b'[j] - T_half ≤ (b_max - 1 - T_half) + (if b_max ≤ b'[j] then 1 else 0) := fun j _ => by
      have hle := (hb'_val b'[j] (List.getElem_mem _)).2; split_ifs <;> omega
    have hcg : (S.filter (fun j => b_max ≤ b'[j])).card ≤ countGe b' b_max := by
      rw [countGe_eq_card_fin b' b_max]
      exact Finset.card_le_card (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
    calc ∑ j ∈ S, (b'[j] - T_half)
        ≤ ∑ j ∈ S, ((b_max - 1 - T_half) + (if b_max ≤ b'[j] then 1 else 0)) := Finset.sum_le_sum hstep
      _ = S.card * (b_max - 1 - T_half) + (S.filter (fun j => b_max ≤ b'[j])).card := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_boole, Nat.cast_id]
      _ ≤ (z + 1) * (b_max - 1 - T_half) + countGe b' b_max :=
            Nat.add_le_add (Nat.mul_le_mul_right _ (le_trans (Finset.card_le_card hS) hSU_le)) hcg
  have hJin_cap : ∑ j ∈ J_in, (b'[j] + 1) ≤ w + z + 2 + bstar :=
    maxCut_Jin_cap_le hK_bdry hKA'_card c f hfinj hge_size hH_le hJrem_edge
  set J_in_H := ((J_in \ S_U) \ S_Bbdry) ∩ S_half
  set J_H := J_out ∪ J_in_H
  set J_K := J_in \ J_in_H
  have hJH_H : matchingNum H + ∑ j ∈ J_H, (b'[j] - 1) ≤ H.edgeSet.ncard :=
    matchingNum_add_star_excess_le (H := H) J_H
      (fun j => c ⟨f j, 0⟩) (fun j => b'[j])
      (fun j l => c ⟨f j, ⟨l.val + 1, by have := hge_size j; omega⟩⟩)
      (fun j hj l => by
        rcases Finset.mem_union.mp hj with ho | hi
        · have hnot : c ⟨f j, 0⟩ ∉ K_star \ A' := (Finset.mem_filter.mp ho).2
          rcases hJrem_edge j ⟨l.val, lt_of_lt_of_le l.isLt (hge_size j)⟩ with ⟨hc0, _⟩ | hH
          · exact absurd hc0 hnot
          · exact hH
        · have hj2 : j ∈ J₂ := Finset.mem_sdiff.mpr
            ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hi).2, (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hi).1).1).2⟩,
             (Finset.mem_sdiff.mp (Finset.mem_inter.mp hi).1).2⟩
          exact hJ₂_in_H j hj2 ⟨l.val, lt_of_lt_of_le l.isLt (hge_size j)⟩)
      (fun j _ l₁ l₂ h => by
        have h2 := eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2
        exact Fin.ext (by have := congrArg Fin.val h2; dsimp only at this; omega))
      (fun j₁ _ j₂ _ hne l₁ l₂ h => by
        rcases Sym2.eq_iff.mp h with ⟨hc, _⟩ | ⟨hc, _⟩ <;>
          exact hne (hfinj (congrArg Sigma.fst (c.injective hc))))
  have hex_JK_JH : excessSum b' = (∑ j ∈ J_K, (b'[j] - 1)) + ∑ j ∈ J_H, (b'[j] - 1) := by
    unfold excessSum
    rw [← Finset.sum_union (Finset.disjoint_left.mpr (fun j h1 h2 => by
      rcases Finset.mem_union.mp h2 with ho | hi
      · exact (Finset.mem_filter.mp ho).2 (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2
      · exact (Finset.mem_sdiff.mp h1).2 hi))]
    congr 1; ext j
    simp only [Finset.mem_univ, true_iff, Finset.mem_union]
    by_cases h1 : c ⟨f j, 0⟩ ∈ K_star \ A'
    · by_cases h2 : j ∈ J_in_H
      · exact Or.inr (Finset.mem_union_right _ h2)
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, h2⟩)
    · exact Or.inr (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
  have hJK_cap : ∑ j ∈ J_K, (b'[j] + 1) ≤ w + z + 2 + bstar :=
    le_trans (Finset.sum_le_sum_of_subset Finset.sdiff_subset) hJin_cap
  have hJK_step : (T_half + 1) * ∑ j ∈ J_K, (b'[j] - 1) ≤
      (T_half - 1) * (∑ j ∈ J_K, (b'[j] + 1)) + 2 * ∑ j ∈ J_K, (b'[j] - T_half) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun j _ => by
      have hpos := (hb'_val b'[j] (List.getElem_mem _)).1
      nlinarith [Nat.sub_add_cancel (show 1 ≤ T_half by omega), Nat.sub_add_cancel hpos,
                 Nat.le_add_of_sub_le (le_refl (b'[j] - T_half))])
  have hJK_lo0 : ∑ j ∈ (J_K \ S_U) \ S_Bbdry, (b'[j] - T_half) = 0 :=
    Finset.sum_eq_zero (fun j hj => by
      by_contra hpos
      have hj_in : j ∈ J_in := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hj).1).1).1
      have hj_notH : j ∉ J_in_H := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hj).1).1).2
      have hj_notU : j ∉ S_U := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hj).1).2
      have hj_notB : j ∉ S_Bbdry := (Finset.mem_sdiff.mp hj).2
      exact hj_notH (Finset.mem_inter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hj_in, hj_notU⟩, hj_notB⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩))
  have hkp1 := hsum_split (fun j => b'[j] - T_half) J_K S_U
  have hkp2 := hsum_split (fun j => b'[j] - T_half) (J_K \ S_U) S_Bbdry
  have hJK_U := hSU_diff (J_K ∩ S_U) Finset.inter_subset_right
  have hJK_B : ∑ j ∈ (J_K \ S_U) ∩ S_Bbdry, (b'[j] - T_half) ≤ bstar :=
    le_trans (Finset.sum_le_sum_of_subset Finset.inter_subset_right) hSB_sum
  nlinarith
private lemma maxCut_combined_aggregate {N D w bstar b_max z : ℕ} (hD : 5 ≤ D)
    {G B H : SimpleGraph (Fin N)} {Ks : List (Finset (Fin N))} {K_star A A' : Finset (Fin N)}
    (hK_bdry : ∑ v ∈ K_star, (delIntEdgesList G Ks).degree v ≤ bstar)
    (hKA'_card : (K_star \ A').card = w + z + 2)
    {b b' : List ℕ} (hb'_val : ∀ x ∈ b', 1 ≤ x ∧ x ≤ b_max)
    (c : (starForestL b).Copy B)
    (f : Fin b'.length → Fin b.length) (hfinj : Function.Injective f)
    (hge_size : ∀ j, b'[j] ≤ b[f j])
    (hH_le : ∀ {x y}, H.Adj x y → (delIntEdgesList G Ks).Adj x y)
    (hJrem_edge : ∀ j : Fin b'.length, ∀ l : Fin b[f j],
      (c ⟨f j, 0⟩ ∈ K_star \ A' ∧ c ⟨f j, l.succ⟩ ∈ K_star \ A') ∨ H.Adj (c ⟨f j, 0⟩) (c ⟨f j, l.succ⟩))
    (J_U : Finset (Fin b.length)) (hJU_le : J_U.card ≤ z + 1)
    (hcenter_in_B : ∀ j : Fin b'.length, f j ∉ J_U →
        (∀ l : Fin b[f j], H.Adj (c ⟨f j, 0⟩) (c ⟨f j, l.succ⟩)) ∨
        (c ⟨f j, 0⟩ ∈ K_star \ A ∧ b[f j] ≤ (D + (delIntEdgesList G Ks).degree (c ⟨f j, 0⟩)) / 2)) :
    let T_half := D / 2
    ((0 < (b'.drop (2 * z)).length → Nonempty ((starForestL (b'.drop (2 * z))).Copy H)) →
      matchingNum H + excessSum b' ≤ H.edgeSet.ncard + 2 * z * (T_half - 1) +
      (z + 1) * (b_max - 1 - T_half) + countGe b' b_max + bstar) ∧
    ((T_half + 1) * (matchingNum H + excessSum b') ≤ (T_half + 1) * H.edgeSet.ncard +
      2 * (z + 1) * (b_max - 1 - T_half) + 2 * countGe b' b_max +
      2 * bstar + (T_half - 1) * (w + z + 2 + bstar)) := by
  intro T_half
  set S_U := (Finset.univ : Finset (Fin b'.length)).filter (fun j => f j ∈ J_U)
  have hSU_le : S_U.card ≤ z + 1 := by
    have hsub : S_U.image f ⊆ J_U := fun i hi => by
      rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩; exact (Finset.mem_filter.mp hj).2
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hfinj] at hc; omega
  set S_Bbdry := (Finset.univ : Finset (Fin b'.length)).filter (fun j =>
    f j ∉ J_U ∧ c ⟨f j, 0⟩ ∈ K_star \ A ∧
    1 ≤ (delIntEdgesList G Ks).degree (c ⟨f j, 0⟩))
  have hSB_per : ∀ j ∈ S_Bbdry, b'[j] - T_half ≤ (delIntEdgesList G Ks).degree (c ⟨f j, 0⟩) := fun j hj => by
    have hj_notU : f j ∉ J_U := (Finset.mem_filter.mp hj).2.1
    have hj_deg1 : 1 ≤ (delIntEdgesList G Ks).degree (c ⟨f j, 0⟩) := (Finset.mem_filter.mp hj).2.2.2
    have hge := hge_size j
    rcases hcenter_in_B j hj_notU with hH | ⟨_, hble⟩
    · have hle_deg : b[f j] ≤ (delIntEdgesList G Ks).degree (c ⟨f j, 0⟩) := by
        rw [← (delIntEdgesList G Ks).card_neighborFinset_eq_degree]
        have hinj : Function.Injective (fun l : Fin b[f j] => c ⟨f j, l.succ⟩) :=
          fun _ _ h => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
        have hsub : (Finset.univ : Finset (Fin b[f j])).image (fun l => c ⟨f j, l.succ⟩) ⊆
            (delIntEdgesList G Ks).neighborFinset (c ⟨f j, 0⟩) := fun w hw => by
          rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
          exact (mem_neighborFinset ..).mpr (hH_le (hH l))
        have hc := Finset.card_le_card hsub
        rwa [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hc
      omega
    · omega
  have hSB_sum : ∑ j ∈ S_Bbdry, (b'[j] - T_half) ≤ bstar := by
    have hinj_c : Function.Injective (fun j : Fin b'.length => c ⟨f j, 0⟩) :=
      fun j₁ j₂ h => hfinj (congrArg Sigma.fst (c.injective h))
    calc ∑ j ∈ S_Bbdry, (b'[j] - T_half)
        ≤ ∑ j ∈ S_Bbdry, (delIntEdgesList G Ks).degree (c ⟨f j, 0⟩) := Finset.sum_le_sum hSB_per
      _ = ∑ v ∈ S_Bbdry.image (fun j => c ⟨f j, 0⟩), (delIntEdgesList G Ks).degree v := by
            rw [Finset.sum_image (f := fun v => (delIntEdgesList G Ks).degree v)
              (g := fun j : Fin b'.length => c ⟨f j, 0⟩) (fun _ _ _ _ h => hinj_c h)]
      _ ≤ ∑ v ∈ K_star, (delIntEdgesList G Ks).degree v :=
            Finset.sum_le_sum_of_subset (fun v hv => by
              rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩; exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj).2.2.1).1)
      _ ≤ bstar := hK_bdry
  have hJ₂_in_H : ∀ j ∈ (((Finset.univ : Finset (Fin b'.length)).filter (fun j => T_half < b'[j])) \ S_U) \ S_Bbdry,
      ∀ l : Fin b[f j], H.Adj (c ⟨f j, 0⟩) (c ⟨f j, l.succ⟩) := fun j hj => by
    have hj_half := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hj).1).1).2
    have hj_notU : f j ∉ J_U := fun hm =>
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hj).1).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
    have hj_notB : j ∉ S_Bbdry := (Finset.mem_sdiff.mp hj).2
    rcases hcenter_in_B j hj_notU with hH | ⟨hc0B, hble⟩
    · exact hH
    · exfalso
      have hdeg0 : (delIntEdgesList G Ks).degree (c ⟨f j, 0⟩) = 0 := by
        by_contra hpos
        exact hj_notB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_notU, hc0B, by omega⟩)
      have hge := hge_size j
      rw [hdeg0, add_zero] at hble; omega
  exact ⟨fun hcopy => maxCut_ineq1_aggregate hD hb'_val c f hfinj hge_size S_U S_Bbdry hSU_le hSB_sum hJ₂_in_H hcopy,
         maxCut_ineq2_aggregate hD hK_bdry hKA'_card hb'_val c f hfinj hge_size hH_le hJrem_edge S_U S_Bbdry hSU_le hSB_sum hJ₂_in_H⟩
theorem maxCut_kstar_core {N D w bstar b_max z : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    (hK_odd : K_star.card = 2 * w + 1)
    (hK_deg : ∀ v ∈ K_star, G.degree v ≤ D)
    (hK_bdry : ∑ v ∈ K_star, (delIntEdgesList G Ks).degree v ≤ bstar)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hs_pos : 1 ≤ (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (hs_eq : (a.drop (∑ K ∈ Ks₁, K.card / 2)).length = w - z)
    (hz_lt : z < w)
    (hb_le : ∀ x ∈ b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card), x ≤ b_max) :
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    let T_half := D / 2
    ((0 < (b'.drop (2 * z)).length → Nonempty ((starForestL (b'.drop (2 * z))).Copy H)) →
      matchingNum H + excessSum b' ≤ H.edgeSet.ncard + 2 * z * (T_half - 1) +
      (z + 1) * (b_max - 1 - T_half) + countGe b' b_max + bstar) ∧
    ((T_half + 1) * (matchingNum H + excessSum b') ≤ (T_half + 1) * H.edgeSet.ncard +
      2 * (z + 1) * (b_max - 1 - T_half) + 2 * countGe b' b_max +
      2 * bstar + (T_half - 1) * (w + z + 2 + bstar)) := by
  intro W₂ b' H T_half
  set W₁ := ∑ K ∈ Ks₁, K.card / 2
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  obtain ⟨A, A', hA_sub, hA'_sub, hA'_card, hU_card, hA_cut⟩ := exists_maxCut_exact_A' G hK_odd hz_lt
  set U := A \ A'
  have hKA'_card : (K_star \ A').card = w + z + 2 := by
    rw [Finset.card_sdiff_of_subset hA'_sub, hK_odd, hA'_card]; omega
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => G.Adj x y ∧
        ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_star ∧ y ∈ K_star ∧ (x ∈ A' ∨ y ∈ A')))
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨C, hC, hx, hy⟩ => Or.inl ⟨C, hC, hy, hx⟩)
        (fun ⟨hx, hy, hA⟩ => Or.inr ⟨hy, hx, hA.symm⟩)⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  rcases hArr R (fun _ _ h => h.1) with hred | hblue
  · exfalso
    obtain ⟨c⟩ := hred
    let RK₁ : SimpleGraph (Fin N) :=
      { Adj := fun x y => R.Adj x y ∧ ∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K
        symm := ⟨fun _ _ ⟨h1, C, hC, hx, hy⟩ => ⟨h1.symm, C, hC, hy, hx⟩⟩
        loopless := ⟨fun x h => R.loopless.irrefl x h.1⟩ }
    let I_K₁ := Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin a[i], RK₁.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    let I_A' := Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin (a[i] + 1), c ⟨i, l⟩ ∈ A')
    have hIK₁_le : I_K₁.card ≤ W₁ := by convert star_absorb_le_half_sum (R_K := RK₁) c (fun _ _ h => h.2)
    have hIA'_le : I_A'.card ≤ A'.card := stars_touching_le_card c A'
    have hall : (Finset.univ : Finset (Fin a.length)) ⊆ I_K₁ ∪ I_A' := fun i _ => by
      have hpos : 0 < a[i] := isValidSeq_pos ha i
      have hRadj : R.Adj (c ⟨i, 0⟩) (c ⟨i, ⟨1, by omega⟩⟩) :=
        c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i ⟨0, hpos⟩)
      rcases hRadj.2 with hK1 | ⟨_, _, h0 | h1⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, hpos⟩, hRadj, hK1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h0⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, by omega⟩, h1⟩)
    have hc := le_trans (Finset.card_le_card hall) (Finset.card_union_le I_K₁ I_A')
    rw [Finset.card_univ, Fintype.card_fin] at hc
    have hlen_a : a.length - W₁ = w - z := by simpa [W₁, List.length_drop] using hs_eq
    have hpos_a' : 1 ≤ a.length - W₁ := by simpa [W₁, List.length_drop] using hs_pos
    omega
  · obtain ⟨c⟩ := hblue
    set B := G \ R
    let BK₂ : SimpleGraph (Fin N) :=
      { Adj := fun x y => B.Adj x y ∧ ∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K
        symm := ⟨fun _ _ ⟨h1, C, hC, hx, hy⟩ => ⟨h1.symm, C, hC, hy, hx⟩⟩
        loopless := ⟨fun x h => B.loopless.irrefl x h.1⟩ }
    let I_K₂ := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin b[i], BK₂.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    let I_X := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ X)
    have hIK₂_le : I_K₂.card ≤ W₂ := by convert star_absorb_le_half_sum (R_K := BK₂) c (fun _ _ h => h.2)
    have hIX_le : I_X.card ≤ X.card := stars_touching_le_card c X
    set J_rem := Finset.univ \ (I_K₂ ∪ I_X)
    have hJrem_card : b'.length ≤ J_rem.card := by
      have h1 : (I_K₂ ∪ I_X).card ≤ W₂ + X.card := le_trans (Finset.card_union_le _ _) (by omega)
      have h2 : J_rem.card + (I_K₂ ∪ I_X).card = b.length := by
        simpa [J_rem] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (I_K₂ ∪ I_X))
      rw [List.length_drop]; omega
    have hJrem_edge : ∀ i ∈ J_rem, ∀ l : Fin b[i],
        (c ⟨i, 0⟩ ∈ K_star \ A' ∧ c ⟨i, l.succ⟩ ∈ K_star \ A') ∨ H.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := by
      intro i hi l
      have hnotK₂ : i ∉ I_K₂ := fun h1 => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ h1)
      have hnotX : i ∉ I_X := fun h1 => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ h1)
      have hBadj : B.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
        c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
      rcases gapSplit_edge_cover hK hKs₁ hBadj.1 with h1 | h2 | h3 | h4 | h5
      · exact absurd ⟨hBadj.1, Or.inl h1⟩ hBadj.2
      · left
        have h0n : c ⟨i, 0⟩ ∉ A' := fun hm => hBadj.2 ⟨hBadj.1, Or.inr ⟨h2.1, h2.2, Or.inl hm⟩⟩
        have hln : c ⟨i, l.succ⟩ ∉ A' := fun hm => hBadj.2 ⟨hBadj.1, Or.inr ⟨h2.1, h2.2, Or.inr hm⟩⟩
        exact ⟨Finset.mem_sdiff.mpr ⟨h2.1, h0n⟩, Finset.mem_sdiff.mpr ⟨h2.2, hln⟩⟩
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hBadj, h3⟩) hnotK₂
      · rcases h4 with hx | hy
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, hx⟩) hnotX
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, hy⟩) hnotX
      · exact Or.inr h5
    set J_U := J_rem.filter (fun i => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ U)
    have hJU_le : J_U.card ≤ U.card := by
      have hsub : J_U ⊆ Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ U) :=
        fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      exact le_trans (Finset.card_le_card hsub) (stars_touching_le_card c U)
    have hcenter_in_B : ∀ i ∈ J_rem \ J_U,
        (∀ l : Fin b[i], H.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩)) ∨
        (c ⟨i, 0⟩ ∈ K_star \ A ∧ b[i] ≤ (D + (delIntEdgesList G Ks).degree (c ⟨i, 0⟩)) / 2) := by
      intro i hi
      have hi_rem := (Finset.mem_sdiff.mp hi).1
      have hnotU : ∀ l : Fin (b[i] + 1), c ⟨i, l⟩ ∉ U := fun l hl =>
        (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨hi_rem, l, hl⟩)
      by_cases hc0B : c ⟨i, 0⟩ ∈ K_star \ A
      · right
        refine ⟨hc0B, ?_⟩
        have hc0K : c ⟨i, 0⟩ ∈ K_star := (Finset.mem_sdiff.mp hc0B).1
        have hleaf_in : ((Finset.univ : Finset (Fin b[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K_star \ A)).card ≤
            degIn G (K_star \ A) (c ⟨i, 0⟩) := by
          unfold degIn
          have hinj : Function.Injective (fun l : Fin b[i] => c ⟨i, l.succ⟩) := fun _ _ h =>
            Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
          rw [← Finset.card_image_of_injective _ hinj]
          refine Finset.card_le_card (fun w hw => ?_)
          rcases Finset.mem_image.mp hw with ⟨l, hl, rfl⟩
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hl).2,
            (c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)).1⟩
        have hleaf_out : ((Finset.univ : Finset (Fin b[i])).filter (fun l => c ⟨i, l.succ⟩ ∉ K_star \ A)).card ≤
            (delIntEdgesList G Ks).degree (c ⟨i, 0⟩) := by
          rw [← (delIntEdgesList G Ks).card_neighborFinset_eq_degree]
          have hinj : Function.Injective (fun l : Fin b[i] => c ⟨i, l.succ⟩) := fun _ _ h =>
            Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
          rw [← Finset.card_image_of_injective _ hinj]
          refine Finset.card_le_card (fun w hw => ?_)
          rcases Finset.mem_image.mp hw with ⟨l, hl, rfl⟩
          rw [mem_neighborFinset]
          rcases hJrem_edge i hi_rem l with ⟨_, hcl⟩ | hH
          · exfalso
            have hclK : c ⟨i, l.succ⟩ ∈ K_star := (Finset.mem_sdiff.mp hcl).1
            have hclNotA' : c ⟨i, l.succ⟩ ∉ A' := (Finset.mem_sdiff.mp hcl).2
            have hclNotA : c ⟨i, l.succ⟩ ∉ A := fun hm => hnotU l.succ (Finset.mem_sdiff.mpr ⟨hm, hclNotA'⟩)
            exact (Finset.mem_filter.mp hl).2 (Finset.mem_sdiff.mpr ⟨hclK, hclNotA⟩)
          · exact (deleteVertsEdges_le _ _) hH
        have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin b[i])))
          (p := fun l => c ⟨i, l.succ⟩ ∈ K_star \ A)
        rw [Finset.card_univ, Fintype.card_fin] at hpart
        have hcut := hA_cut (c ⟨i, 0⟩) hc0B
        have hdeg_sum : degIn G K_star (c ⟨i, 0⟩) + (delIntEdgesList G Ks).degree (c ⟨i, 0⟩) ≤ D := by
          rw [degIn_eq_card_nbrIn, ← (delIntEdgesList G Ks).card_neighborFinset_eq_degree,
              ← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr (fun w h1 h2 => by
                have hwK := (Finset.mem_filter.mp h1).1
                have hadj := (delIntEdgesList_adj_iff G Ks _ _).mp ((mem_neighborFinset ..).mp h2)
                exact hadj.2 K_star hK ⟨hc0K, hwK⟩))]
          have hsub : nbrIn G K_star (c ⟨i, 0⟩) ∪ (delIntEdgesList G Ks).neighborFinset (c ⟨i, 0⟩) ⊆
              G.neighborFinset (c ⟨i, 0⟩) := fun w hw => by
            rcases Finset.mem_union.mp hw with h1 | h2
            · exact (mem_neighborFinset ..).mpr (Finset.mem_filter.mp h1).2
            · exact (mem_neighborFinset ..).mpr (delIntEdgesList_le G Ks ((mem_neighborFinset ..).mp h2))
          have hc := Finset.card_le_card hsub
          exact le_trans hc (by rw [G.card_neighborFinset_eq_degree]; exact hK_deg _ hc0K)
        omega
      · left; intro l
        rcases hJrem_edge i hi_rem l with ⟨hc0, _⟩ | hH
        · exfalso
          have hc0K := (Finset.mem_sdiff.mp hc0).1
          have hc0NotA' := (Finset.mem_sdiff.mp hc0).2
          have hc0NotA : c ⟨i, 0⟩ ∉ A := fun hm => hnotU 0 (Finset.mem_sdiff.mpr ⟨hm, hc0NotA'⟩)
          exact hc0B (Finset.mem_sdiff.mpr ⟨hc0K, hc0NotA⟩)
        · exact hH
    obtain ⟨f, hfinj, hfmem, hge_size⟩ : ∃ f : Fin b'.length → Fin b.length,
        Function.Injective f ∧ (∀ j, f j ∈ J_rem) ∧ (∀ j, b'[j] ≤ b[f j]) :=
      exists_inj_drop_ge hb.2.2 (W₂ + X.card) J_rem hJrem_card
    exact maxCut_combined_aggregate hD hK_bdry hKA'_card
      (fun x hx => ⟨hb.2.1 x (List.mem_of_mem_drop hx), hb_le x hx⟩)
      c f hfinj hge_size (fun h => (deleteVertsEdges_le _ _) h) (fun j l => hJrem_edge (f j) (hfmem j) l)
      J_U (le_trans hJU_le hU_card)
      (fun j hj => hcenter_in_B (f j) (Finset.mem_sdiff.mpr ⟨hfmem j, hj⟩))
theorem maxCut_kstar_combined_bounds {N D w bstar b_max z : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    (hK_odd : K_star.card = 2 * w + 1)
    (hK_deg : ∀ v ∈ K_star, G.degree v ≤ D)
    (hK_bdry : ∑ v ∈ K_star, (delIntEdgesList G Ks).degree v ≤ bstar)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hs_pos : 1 ≤ (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (hs_eq : (a.drop (∑ K ∈ Ks₁, K.card / 2)).length = w - z)
    (hz_lt : z < w)
    (hb_le : ∀ x ∈ b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card), x ≤ b_max)
    (hcopy : 0 < ((b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).drop (2 * z)).length →
      Nonempty ((starForestL ((b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).drop (2 * z))).Copy
        (deleteVertsEdges (delIntEdgesList G Ks) X))) :
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    let T_half := D / 2
    (matchingNum H + excessSum b' ≤ H.edgeSet.ncard + 2 * z * (T_half - 1) +
      (z + 1) * (b_max - 1 - T_half) + countGe b' b_max + bstar) ∧
    ((T_half + 1) * (matchingNum H + excessSum b') ≤ (T_half + 1) * H.edgeSet.ncard +
      2 * (z + 1) * (b_max - 1 - T_half) + 2 * countGe b' b_max +
      2 * bstar + (T_half - 1) * (w + z + 2 + bstar)) :=
  let h := maxCut_kstar_core hD ha hb hArr hK hK_odd hK_deg hK_bdry hKs₁ hs_pos hs_eq hz_lt hb_le
  ⟨h.1 hcopy, h.2⟩
end Erdos561
end Mod99
