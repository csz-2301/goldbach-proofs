import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Order.Interval.Finset.Fin
import Conjectures.Erdos.P561.M01
import Conjectures.Erdos.P561.M02
/- Adapted from github.com/rleshner/erdos-561 (1abd4cd12c3782d22916dbf41f4dfaf26c8f4cbc), MIT License, Copyright (c) 2026 Robert Leshner. -/
section Mod18
namespace Erdos561
open SimpleGraph Finset
section UniversalD2
open Classical
private lemma antitone_two_iff_lt {s : ℕ} {n : Fin s → ℕ} (hn : Antitone n)
    (hn2 : ∀ i, n i ≤ 2) :
    let p := (Finset.univ.filter (fun i : Fin s => n i = 2)).card
    ∀ i : Fin s, n i = 2 ↔ i.val < p := by
  intro p i
  by_cases eq : n i = 2
  · have sub : Finset.Iic i ⊆ Finset.univ.filter (fun j => n j = 2) := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm (hn2 j) (eq ▸ hn (Finset.mem_Iic.mp hj))⟩
    have count := Finset.card_le_card sub
    rw [Fin.card_Iic] at count
    exact iff_of_true eq count
  · have sub : Finset.univ.filter (fun j => n j = 2) ⊆ Finset.Iio i := by
      intro j hj
      refine Finset.mem_Iio.mpr (lt_of_not_ge fun le => eq ?_)
      exact le_antisymm (hn2 i) ((Finset.mem_filter.mp hj).2 ▸ hn le)
    have count := Finset.card_le_card sub
    rw [Fin.card_Iio] at count
    exact iff_of_false eq (Nat.not_lt_of_ge count)
theorem targetL_D2_formula {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (n : Fin s → ℕ) (m : Fin t → ℕ) (hn : Antitone n) (hm : Antitone m)
    (hn1 : ∀ i, 1 ≤ n i) (hm1 : ∀ j, 1 ≤ m j)
    (hn0 : n ⟨0, hs⟩ = 2) (hm0 : m ⟨0, ht⟩ = 2) :
    let p := (Finset.univ.filter (fun i : Fin s => n i = 2)).card
    let q := (Finset.univ.filter (fun j : Fin t => m j = 2)).card
    targetL s t n m 0 = s + t + p + q + max (p + t) (q + s) - 3 := by
  intro p q
  have hn2 : ∀ i, n i ≤ 2 := fun i => le_trans (hn (show (⟨0, hs⟩ : Fin s) ≤ i from Nat.zero_le _)) (le_of_eq hn0)
  have hm2 : ∀ j, m j ≤ 2 := fun j => le_trans (hm (show (⟨0, ht⟩ : Fin t) ≤ j from Nat.zero_le _)) (le_of_eq hm0)
  have hp_iff := antitone_two_iff_lt hn hn2
  have hq_iff := antitone_two_iff_lt hm hm2
  have hp1 : 1 ≤ p := Finset.card_pos.mpr ⟨⟨0, hs⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn0⟩⟩
  have hq1 : 1 ≤ q := Finset.card_pos.mpr ⟨⟨0, ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm0⟩⟩
  have hp_le : p ≤ s := le_trans (Finset.card_le_card (Finset.subset_univ _)) (by simp)
  have hq_le : q ≤ t := le_trans (Finset.card_le_card (Finset.subset_univ _)) (by simp)
  have hell : ∀ k ∈ Finset.Icc 2 (s + t),
      ell s t n m k = 1 + (if k ≤ p + q then 1 else 0) + (if k ≤ max (p + t) (q + s) then 1 else 0) := by
    intro k hk; rw [Finset.mem_Icc] at hk
    obtain ⟨i0, j0, hij0, heq0⟩ := ell_achieved hs ht (n := n) (m := m) hk.1 hk.2
    have hni0 := hn1 i0; have hni0' := hn2 i0; have hmj0 := hm1 j0; have hmj0' := hm2 j0
    by_cases hk1 : k ≤ p + q
    · have hk2 : k ≤ max (p + t) (q + s) := by omega
      rw [if_pos hk1, if_pos hk2]
      apply le_antisymm
      · omega
      · let a := min (p - 1) (k - 2)
        let b := k - 2 - a
        have ha : a < s := by omega
        have hb : b < t := by omega
        have hna : n ⟨a, ha⟩ = 2 := (hp_iff ⟨a, ha⟩).mpr (by dsimp [a]; omega)
        have hmb : m ⟨b, hb⟩ = 2 := (hq_iff ⟨b, hb⟩).mpr (by dsimp [a, b]; omega)
        have hle := le_ell_of_add (s := s) (t := t) (n := n) (m := m) (k := k) ⟨a, ha⟩ ⟨b, hb⟩ (by dsimp [a, b]; omega)
        omega
    · rw [if_neg hk1]
      by_cases hk2 : k ≤ max (p + t) (q + s)
      · rw [if_pos hk2]
        apply le_antisymm
        · by_contra hgt
          have h3 : n i0 = 2 ∧ m j0 = 2 := by omega
          have hi_lt := (hp_iff i0).mp h3.1
          have hj_lt := (hq_iff j0).mp h3.2
          omega
        · by_cases hpt : k ≤ p + t
          · let a := min (p - 1) (k - 2)
            let b := k - 2 - a
            have ha : a < s := by omega
            have hb : b < t := by omega
            have hna : n ⟨a, ha⟩ = 2 := (hp_iff ⟨a, ha⟩).mpr (by dsimp [a]; omega)
            have hmb : 1 ≤ m ⟨b, hb⟩ := hm1 ⟨b, hb⟩
            have hle := le_ell_of_add (s := s) (t := t) (n := n) (m := m) (k := k) ⟨a, ha⟩ ⟨b, hb⟩ (by dsimp [a, b]; omega)
            omega
          · have hqs : k ≤ q + s := by omega
            let b := min (q - 1) (k - 2)
            let a := k - 2 - b
            have ha : a < s := by omega
            have hb : b < t := by omega
            have hna : 1 ≤ n ⟨a, ha⟩ := hn1 ⟨a, ha⟩
            have hmb : m ⟨b, hb⟩ = 2 := (hq_iff ⟨b, hb⟩).mpr (by dsimp [b]; omega)
            have hle := le_ell_of_add (s := s) (t := t) (n := n) (m := m) (k := k) ⟨a, ha⟩ ⟨b, hb⟩ (by dsimp [a, b]; omega)
            omega
      · rw [if_neg hk2]
        apply le_antisymm
        · by_contra hgt
          have hge2 : n i0 = 2 ∨ m j0 = 2 := by omega
          rcases hge2 with hni | hmj
          · have hi_lt := (hp_iff i0).mp hni; have := j0.isLt; omega
          · have hj_lt := (hq_iff j0).mp hmj; have := i0.isLt; omega
        · omega
  unfold targetL
  rw [Finset.sum_congr rfl hell, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h1 : ∑ _k ∈ Finset.Icc 2 (s + t), 1 = s + t - 1 := by simp [Nat.card_Icc]
  have h2 : ∑ k ∈ Finset.Icc 2 (s + t), (if k ≤ p + q then 1 else 0) = p + q - 1 := by
    rw [Finset.sum_boole]
    have hEq : (Finset.Icc 2 (s + t)).filter (fun k => k ≤ p + q) = Finset.Icc 2 (p + q) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hEq]; simp [Nat.card_Icc]
  have h3 : ∑ k ∈ Finset.Icc 2 (s + t), (if k ≤ max (p + t) (q + s) then 1 else 0) = max (p + t) (q + s) - 1 := by
    rw [Finset.sum_boole]
    have hEq : (Finset.Icc 2 (s + t)).filter (fun k => k ≤ max (p + t) (q + s)) = Finset.Icc 2 (max (p + t) (q + s)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hEq]; simp [Nat.card_Icc]
  rw [h1, h2, h3]
  omega
def IsPathComp {N : ℕ} (G : SimpleGraph (Fin N)) (C : G.ConnectedComponent) : Prop :=
  ∃ f : Fin C.supp.ncard ≃ C.supp,
    ∀ i j : Fin C.supp.ncard, G.Adj (f i).1 (f j).1 ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val
def IsCycleComp {N : ℕ} (G : SimpleGraph (Fin N)) (C : G.ConnectedComponent) : Prop :=
  3 ≤ C.supp.ncard ∧ ∃ f : Fin C.supp.ncard ≃ C.supp,
    ∀ i j : Fin C.supp.ncard, G.Adj (f i).1 (f j).1 ↔
      (i.val + 1) % C.supp.ncard = j.val ∨ (j.val + 1) % C.supp.ncard = i.val
def IsSimplePathList {N : ℕ} (G : SimpleGraph (Fin N)) (C : G.ConnectedComponent)
    (l : List (Fin N)) : Prop :=
  l ≠ [] ∧ l.Nodup ∧ (∀ v ∈ l, v ∈ C.supp) ∧
    ∀ (i : ℕ) (h : i + 1 < l.length), G.Adj l[i] l[i + 1]
theorem deg_le_two_comp_path_or_cycle {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin N, G.degree v ≤ 2) (C : G.ConnectedComponent) :
    IsPathComp G C ∨ IsCycleComp G C := by
  have hlen_le : ∀ l : List (Fin N), IsSimplePathList G C l → l.length ≤ N := by
    intro l hl
    have h1 : l.toFinset.card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_card (Finset.subset_univ _)
    rw [List.toFinset_card_of_nodup hl.2.1, Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  obtain ⟨v0, hv0⟩ := C.exists_rep
  have hv0C : v0 ∈ C.supp := (ConnectedComponent.mem_supp_iff _ _).mpr hv0
  have hex_len : ∃ m : ℕ, ∃ l : List (Fin N), IsSimplePathList G C l ∧ l.length = m :=
    ⟨1, [v0], ⟨by simp, by simp, fun v hv => by simp at hv; exact hv ▸ hv0C, fun i hi => by simp at hi⟩, rfl⟩
  let S_len : Finset ℕ := (Finset.range (N + 1)).filter (fun m => ∃ l : List (Fin N), IsSimplePathList G C l ∧ l.length = m)
  have hS_ne : S_len.Nonempty := by
    obtain ⟨m, l, hl, rfl⟩ := hex_len
    exact ⟨l.length, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hlen_le l hl)), l, hl, rfl⟩⟩
  let M := S_len.max' hS_ne
  have hM_mem : M ∈ S_len := Finset.max'_mem S_len hS_ne
  obtain ⟨p, hp, hp_len⟩ := (Finset.mem_filter.mp hM_mem).2
  have hp_max : ∀ l : List (Fin N), IsSimplePathList G C l → l.length ≤ p.length := by
    intro l hl
    have hl_mem : l.length ∈ S_len := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hlen_le l hl)), l, hl, rfl⟩
    rw [hp_len]; exact Finset.le_max' S_len l.length hl_mem
  have hp_pos : 0 < p.length := List.length_pos_of_ne_nil hp.1
  have hclosed : ∀ (i : Fin p.length) (w : Fin N), G.Adj p[i.val] w → w ∈ p := by
    intro i w hadj
    by_contra hnot
    have hwC : w ∈ C.supp := by
      have hiC := hp.2.2.1 p[i.val] (List.getElem_mem _)
      rw [ConnectedComponent.mem_supp_iff] at hiC ⊢
      exact (ConnectedComponent.eq.mpr hadj.reachable.symm).trans hiC
    by_cases hi0 : i.val = 0
    ·
      have hne : w :: p ≠ [] := by simp
      have hnd : (w :: p).Nodup := List.nodup_cons.mpr ⟨hnot, hp.2.1⟩
      have hadj0 : G.Adj w p[0] := by simpa [hi0] using hadj.symm
      have hl : IsSimplePathList G C (w :: p) := ⟨hne, hnd,
        fun v hv => by rcases List.mem_cons.mp hv with rfl | hv'; exact hwC; exact hp.2.2.1 v hv',
        fun j hj => by
          cases j with
          | zero => exact hadj0
          | succ j' => exact hp.2.2.2 j' (by simp at hj; omega)⟩
      have := hp_max (w :: p) hl; simp at this
    · by_cases hi_last : i.val + 1 = p.length
      ·
        let p' := p ++ [w]
        have hnd : p'.Nodup := List.nodup_append.mpr ⟨hp.2.1, List.nodup_singleton w,
          fun a ha b hb => by simp at hb; subst hb; intro h; subst h; exact hnot ha⟩
        have hl : IsSimplePathList G C p' := ⟨by simp [p'], hnd,
          fun v hv => by rcases List.mem_append.mp hv with h1 | h2; exact hp.2.2.1 v h1; simp at h2; exact h2 ▸ hwC,
          fun j hj => by
            simp only [p', List.length_append, List.length_singleton] at hj
            by_cases hj' : j + 1 < p.length
            · simp only [p', List.getElem_append_left (by omega : j < p.length), List.getElem_append_left hj']
              exact hp.2.2.2 j hj'
            · have hjeq : j = p.length - 1 := by omega
              have h1 : p'[j] = p[i.val] := by
                simp only [p', List.getElem_append_left (by omega : j < p.length)]
                congr 1; omega
              have h2 : p'[j + 1] = w := by
                simp only [p', List.getElem_append_right (by omega : p.length ≤ j + 1)]
                have hidx : j + 1 - p.length = 0 := by omega
                simp [hidx]
              rw [h1, h2]; exact hadj⟩
        have := hp_max p' hl; simp [p'] at this
      ·
        have hi_lt : i.val + 1 < p.length := by omega
        have hprev : G.Adj p[i.val] p[i.val - 1] := by
          have := hp.2.2.2 (i.val - 1) (by omega)
          have hidx : i.val - 1 + 1 = i.val := by omega
          simp only [hidx] at this; exact this.symm
        have hnext : G.Adj p[i.val] p[i.val + 1] := hp.2.2.2 i.val hi_lt
        have hne12 : p[i.val - 1] ≠ p[i.val + 1] := fun h => by
          have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hp.2.1)
            (a₁ := ⟨i.val - 1, by omega⟩) (a₂ := ⟨i.val + 1, by omega⟩) h)
          simp at this
        have hne1w : p[i.val - 1] ≠ w := fun h => hnot (h ▸ List.getElem_mem _)
        have hne2w : p[i.val + 1] ≠ w := fun h => hnot (h ▸ List.getElem_mem _)
        have hsub : ({p[i.val - 1], p[i.val + 1], w} : Finset (Fin N)) ⊆ G.neighborFinset p[i.val] := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [mem_neighborFinset]
          rcases hx with rfl | rfl | rfl; exact hprev; exact hnext; exact hadj
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [hne12, hne1w]),
            Finset.card_insert_of_notMem (by simp [hne2w]), Finset.card_singleton,
            G.card_neighborFinset_eq_degree] at hcard
        have := hdeg p[i.val]; omega
  have hmem_all : ∀ v ∈ C.supp, v ∈ p := by
    intro v hv
    have hp0C := hp.2.2.1 p[0] (List.getElem_mem _)
    have hreach : G.Reachable p[0] v :=
      ConnectedComponent.eq.mp (((ConnectedComponent.mem_supp_iff _ _).mp hp0C).trans ((ConnectedComponent.mem_supp_iff _ _).mp hv).symm)
    obtain ⟨q⟩ := hreach
    have hwalk : ∀ {a b : Fin N} (w : G.Walk a b), a ∈ p → b ∈ p := by
      intro a b w; induction w with
      | nil => exact id
      | @cons a b c hab _ ihq =>
        intro ha
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ha
        exact ihq (hclosed ⟨idx, hidx⟩ b hab)
    exact hwalk q (List.getElem_mem _)
  have hlen_eq : p.length = C.supp.ncard := by
    have hEq : p.toFinset = C.supp.toFinset := by
      ext v; simp only [List.mem_toFinset, Set.mem_toFinset]
      exact ⟨hp.2.2.1 v, hmem_all v⟩
    rw [← List.toFinset_card_of_nodup hp.2.1, hEq, Set.ncard_eq_toFinset_card']
  let f : Fin C.supp.ncard ≃ C.supp :=
    Equiv.ofBijective (fun i => ⟨p[i.val]'(by omega), hp.2.2.1 _ (List.getElem_mem _)⟩)
      ⟨fun i j h => Fin.ext (by
          have hval : p[i.val]'(by omega) = p[j.val]'(by omega) := congrArg Subtype.val h
          have hEq := (List.nodup_iff_injective_getElem.mp hp.2.1)
            (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) hval
          exact congrArg (Fin.val : Fin p.length → ℕ) hEq),
       fun ⟨v, hv⟩ => by
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (hmem_all v hv)
          exact ⟨⟨idx, by omega⟩, rfl⟩⟩
  have hmid_adj : ∀ (i j : Fin C.supp.ncard), 0 < i.val → i.val + 1 < C.supp.ncard →
      G.Adj (f i).1 (f j).1 → j.val = i.val - 1 ∨ j.val = i.val + 1 := by
    intro i j hi0 hi1 hadj
    by_contra hnot; push Not at hnot
    have hprev : G.Adj (f i).1 (f ⟨i.val - 1, by omega⟩).1 := by
      have := hp.2.2.2 (i.val - 1) (by omega)
      have hidx : i.val - 1 + 1 = i.val := by omega
      change G.Adj p[i.val] p[i.val - 1]
      simpa [hidx] using this.symm
    have hnext : G.Adj (f i).1 (f ⟨i.val + 1, by omega⟩).1 := hp.2.2.2 i.val (by omega)
    have hne12 : (f ⟨i.val - 1, by omega⟩).1 ≠ (f ⟨i.val + 1, by omega⟩).1 := fun h => by
      have := congrArg Fin.val (f.injective (Subtype.ext h)); simp at this
    have hne1j : (f ⟨i.val - 1, by omega⟩).1 ≠ (f j).1 := fun h => by
      have := congrArg Fin.val (f.injective (Subtype.ext h)); simp at this; omega
    have hne2j : (f ⟨i.val + 1, by omega⟩).1 ≠ (f j).1 := fun h => by
      have := congrArg Fin.val (f.injective (Subtype.ext h)); simp at this; omega
    have hsub : ({(f ⟨i.val - 1, by omega⟩).1, (f ⟨i.val + 1, by omega⟩).1, (f j).1} : Finset (Fin N)) ⊆
        G.neighborFinset (f i).1 := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [mem_neighborFinset]
      rcases hx with rfl | rfl | rfl; exact hprev; exact hnext; exact hadj
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne12, hne1j⟩),
        Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact hne2j), Finset.card_singleton,
        G.card_neighborFinset_eq_degree] at hcard
    have := hdeg (f i).1; omega
  by_cases hcyc : 3 ≤ C.supp.ncard ∧ G.Adj (f ⟨0, by omega⟩).1 (f ⟨C.supp.ncard - 1, by omega⟩).1
  · right
    refine ⟨hcyc.1, f, fun i j => ?_⟩
    constructor
    · intro hadj
      have hne : i.val ≠ j.val := fun h => G.loopless.irrefl _ (by rwa [Fin.ext h] at hadj)
      by_cases hi : 0 < i.val ∧ i.val + 1 < C.supp.ncard
      · rcases hmid_adj i j hi.1 hi.2 hadj with h1 | h2
        · right; rw [h1, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]
        · left; rw [h2, Nat.mod_eq_of_lt hi.2]
      · by_cases hj : 0 < j.val ∧ j.val + 1 < C.supp.ncard
        · rcases hmid_adj j i hj.1 hj.2 hadj.symm with h1 | h2
          · left; rw [h1, show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt j.isLt]
          · right; rw [h2, Nat.mod_eq_of_lt hj.2]
        · have hi' : i.val = 0 ∨ i.val = C.supp.ncard - 1 := by omega
          have hj' : j.val = 0 ∨ j.val = C.supp.ncard - 1 := by omega
          rcases hi' with h1 | h1 <;> rcases hj' with h2 | h2
          · omega
          · right; rw [h1, h2, show C.supp.ncard - 1 + 1 = C.supp.ncard by omega, Nat.mod_self]
          · left; rw [h1, h2, show C.supp.ncard - 1 + 1 = C.supp.ncard by omega, Nat.mod_self]
          · omega
    · intro h
      rcases h with h1 | h2
      · by_cases hi : i.val + 1 < C.supp.ncard
        · rw [Nat.mod_eq_of_lt hi] at h1
          have := hp.2.2.2 i.val (by omega)
          change G.Adj p[i.val] p[j.val]; simpa [h1] using this
        · have hi' : i.val = C.supp.ncard - 1 := by omega
          have hmod : (i.val + 1) % C.supp.ncard = 0 := by
            rw [hi', show C.supp.ncard - 1 + 1 = C.supp.ncard by omega, Nat.mod_self]
          rw [hmod] at h1
          have hi_eq : (f i).1 = (f ⟨C.supp.ncard - 1, by omega⟩).1 := congrArg (fun x => (f x).1) (Fin.ext hi')
          have hj_eq : (f j).1 = (f ⟨0, by omega⟩).1 := congrArg (fun x => (f x).1) (Fin.ext h1.symm)
          rw [hi_eq, hj_eq]; exact hcyc.2.symm
      · by_cases hj : j.val + 1 < C.supp.ncard
        · rw [Nat.mod_eq_of_lt hj] at h2
          have := hp.2.2.2 j.val (by omega)
          change G.Adj p[i.val] p[j.val]; simpa [h2] using this.symm
        · have hj' : j.val = C.supp.ncard - 1 := by omega
          have hmod : (j.val + 1) % C.supp.ncard = 0 := by
            rw [hj', show C.supp.ncard - 1 + 1 = C.supp.ncard by omega, Nat.mod_self]
          rw [hmod] at h2
          have hj_eq : (f j).1 = (f ⟨C.supp.ncard - 1, by omega⟩).1 := congrArg (fun x => (f x).1) (Fin.ext hj')
          have hi_eq : (f i).1 = (f ⟨0, by omega⟩).1 := congrArg (fun x => (f x).1) (Fin.ext h2.symm)
          rw [hi_eq, hj_eq]; exact hcyc.2
  · left
    refine ⟨f, fun i j => ?_⟩
    constructor
    · intro hadj
      have hne : i.val ≠ j.val := fun h => G.loopless.irrefl _ (by rwa [Fin.ext h] at hadj)
      by_cases hi : 0 < i.val ∧ i.val + 1 < C.supp.ncard
      · rcases hmid_adj i j hi.1 hi.2 hadj with h1 | h2
        · right; omega
        · left; omega
      · by_cases hj : 0 < j.val ∧ j.val + 1 < C.supp.ncard
        · rcases hmid_adj j i hj.1 hj.2 hadj.symm with h1 | h2
          · left; omega
          · right; omega
        · have hi' : i.val = 0 ∨ i.val = C.supp.ncard - 1 := by omega
          have hj' : j.val = 0 ∨ j.val = C.supp.ncard - 1 := by omega
          by_cases hk3 : 3 ≤ C.supp.ncard
          · exfalso; apply hcyc; refine ⟨hk3, ?_⟩
            rcases hi' with h1 | h1 <;> rcases hj' with h2 | h2
            · omega
            · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext h1
              have hj_eq : j = ⟨C.supp.ncard - 1, by omega⟩ := Fin.ext h2
              rwa [hi_eq, hj_eq] at hadj
            · have hi_eq : i = ⟨C.supp.ncard - 1, by omega⟩ := Fin.ext h1
              have hj_eq : j = ⟨0, by omega⟩ := Fin.ext h2
              rw [hi_eq, hj_eq] at hadj; exact hadj.symm
            · omega
          · omega
    · intro h
      rcases h with h1 | h2
      · have := hp.2.2.2 i.val (by omega); change G.Adj p[i.val] p[j.val]; simpa [h1] using this
      · have := hp.2.2.2 j.val (by omega); change G.Adj p[i.val] p[j.val]; simpa [h2] using this.symm
lemma compEdgeFinset_card_of_path {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (C : G.ConnectedComponent) (hP : IsPathComp G C) :
    (compEdgeFinset G C).card = C.supp.ncard - 1 := by
  obtain ⟨f, hf⟩ := hP
  let k := C.supp.ncard
  let edgeOf : Fin (k - 1) → Sym2 (Fin N) := fun i => s((f ⟨i.val, by omega⟩).1, (f ⟨i.val + 1, by omega⟩).1)
  have hinj : Function.Injective edgeOf := by
    intro i j h; simp only [edgeOf, Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
    · have := congrArg Fin.val (f.injective (Subtype.ext h1)); exact Fin.ext (by simpa using this)
    · have h1' := congrArg Fin.val (f.injective (Subtype.ext h1))
      have h2' := congrArg Fin.val (f.injective (Subtype.ext h2))
      simp at h1' h2'; omega
  have him : (Finset.univ : Finset (Fin (k - 1))).image edgeOf = compEdgeFinset G C := by
    ext e; induction e using Sym2.ind with | _ u v =>
    simp only [Finset.mem_image, Finset.mem_univ, true_and, compEdgeFinset, Finset.mem_filter, mem_edgeFinset, mem_edgeSet]
    constructor
    · rintro ⟨i, heq⟩
      have hadj : G.Adj (f ⟨i.val, by omega⟩).1 (f ⟨i.val + 1, by omega⟩).1 := (hf _ _).mpr (Or.inl rfl)
      simp only [edgeOf, Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hadj, _, (f _).2, Sym2.mem_mk_left _ _⟩
      · exact ⟨hadj.symm, _, (f _).2, Sym2.mem_mk_right _ _⟩
    · rintro ⟨hadj, w, hwC, hwmem⟩
      rw [Sym2.mem_iff] at hwmem
      have ⟨huC, hvC⟩ : u ∈ C.supp ∧ v ∈ C.supp := by
        rcases hwmem with rfl | rfl
        · exact ⟨hwC, by rw [ConnectedComponent.mem_supp_iff] at hwC ⊢; exact (ConnectedComponent.eq.mpr hadj.reachable.symm).trans hwC⟩
        · exact ⟨by rw [ConnectedComponent.mem_supp_iff] at hwC ⊢; exact (ConnectedComponent.eq.mpr hadj.reachable).trans hwC, hwC⟩
      let i := f.symm ⟨u, huC⟩; let j := f.symm ⟨v, hvC⟩
      have hadj' : G.Adj (f i).1 (f j).1 := by
        dsimp only [i, j]; rw [f.apply_symm_apply, f.apply_symm_apply]; exact hadj
      rcases (hf i j).mp hadj' with h1 | h2
      · refine ⟨⟨i.val, by omega⟩, ?_⟩
        simp only [edgeOf, Sym2.eq_iff]; left
        have hi : (f ⟨i.val, by omega⟩).1 = u := by
          change (f i).1 = u; dsimp only [i]; rw [f.apply_symm_apply]
        have hj : (f ⟨i.val + 1, by omega⟩).1 = v := by
          have : (⟨i.val + 1, by omega⟩ : Fin k) = j := Fin.ext h1
          rw [this]; dsimp only [j]; rw [f.apply_symm_apply]
        exact ⟨hi, hj⟩
      · refine ⟨⟨j.val, by omega⟩, ?_⟩
        simp only [edgeOf, Sym2.eq_iff]; right
        have hj : (f ⟨j.val, by omega⟩).1 = v := by
          change (f j).1 = v; dsimp only [j]; rw [f.apply_symm_apply]
        have hi : (f ⟨j.val + 1, by omega⟩).1 = u := by
          have : (⟨j.val + 1, by omega⟩ : Fin k) = i := Fin.ext h2
          rw [this]; dsimp only [i]; rw [f.apply_symm_apply]
        exact ⟨hj, hi⟩
  rw [← him, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
lemma cycle_comp_deg_two {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (C : G.ConnectedComponent) (hC : IsCycleComp G C) :
    ∀ v ∈ C.supp, G.degree v = 2 := by
  obtain ⟨hk, f, adj⟩ := hC
  let k := C.supp.ncard
  obtain ⟨t, size⟩ : ∃ t, k = t + 3 := ⟨k - 3, by change 3 ≤ k at hk; omega⟩
  let e : Fin (t + 3) ≃ C.supp := (finCongr size.symm).trans f
  let iso : cycleGraph (t + 3) ≃g G.induce C.supp :=
    { toEquiv := e
      map_rel_iff' := by
        intro i j
        change G.Adj (f _) (f _) ↔ _
        rw [adj, cycleGraph_adj, sub_eq_iff_eq_add, sub_eq_iff_eq_add]
        simp only [Fin.ext_iff, Fin.val_add, Fin.val_one]
        change ((i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val) ↔ _
        rw [size, Nat.add_comm 1 j.val, Nat.add_comm 1 i.val]
        exact or_comm.trans (or_congr eq_comm eq_comm) }
  intro v hv
  let i := e.symm ⟨v, hv⟩
  have eq : iso i = ⟨v, hv⟩ := e.apply_symm_apply _
  have deg := iso.degree_eq i
  rw [eq, degree_induce_component] at deg
  exact deg.trans cycleGraph_degree_three_le
lemma compEdgeFinset_card_of_cycle {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (C : G.ConnectedComponent) (hC : IsCycleComp G C) :
    (compEdgeFinset G C).card = C.supp.ncard := by
  have count := compEdgeFinset_twice_card_of_regular G 2 C (cycle_comp_deg_two G C hC)
  omega
lemma not_path_and_cycle {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (C : G.ConnectedComponent) (hP : IsPathComp G C) (hC : IsCycleComp G C) : False := by
  have h1 := compEdgeFinset_card_of_path G C hP
  have h2 := compEdgeFinset_card_of_cycle G C hC
  have := hC.1; omega
lemma isOddDRegComp_two_iff {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin N, G.degree v ≤ 2) (C : G.ConnectedComponent) :
    IsOddDRegComp G 2 C ↔ IsCycleComp G C ∧ Odd C.supp.ncard := by
  constructor
  · intro hC
    rcases deg_le_two_comp_path_or_cycle G hdeg C with hP | hCyc
    · exfalso
      have h2e := compEdgeFinset_twice_card_of_oddDRegComp G 2 C hC
      have he := compEdgeFinset_card_of_path G C hP
      have hge := oddDRegComp_card_ge G 2 C hC
      omega
    · exact ⟨hCyc, hC.1⟩
  · rintro ⟨hCyc, hodd⟩
    exact ⟨hodd, cycle_comp_deg_two G C hCyc⟩
lemma comp_edge_nu_identity {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin N, G.degree v ≤ 2) (C : G.ConnectedComponent) :
    (compEdgeFinset G C).card + (if IsPathComp G C ∧ Even C.supp.ncard then 1 else 0) =
      2 * (C.supp.ncard / 2) + (if IsCycleComp G C ∧ Odd C.supp.ncard then 1 else 0) := by
  have hpos : 1 ≤ C.supp.ncard := by
    obtain ⟨v, hv⟩ := C.exists_rep
    have hvC : v ∈ C.supp := (ConnectedComponent.mem_supp_iff _ _).mpr hv
    exact Set.ncard_pos (Set.toFinite _) |>.mpr ⟨v, hvC⟩
  rcases deg_le_two_comp_path_or_cycle G hdeg C with hP | hCyc
  · have hnotC : ¬ IsCycleComp G C := fun h => not_path_and_cycle G C hP h
    have he := compEdgeFinset_card_of_path G C hP
    simp only [hP, hnotC, true_and, false_and, ↓reduceIte, add_zero]
    by_cases hev : Even C.supp.ncard
    · rw [if_pos hev]; rcases hev with ⟨m, hm⟩; omega
    · rw [if_neg hev]; rcases Nat.not_even_iff_odd.mp hev with ⟨m, hm⟩; omega
  · have hnotP : ¬ IsPathComp G C := fun h => not_path_and_cycle G C h hCyc
    have he := compEdgeFinset_card_of_cycle G C hCyc
    simp only [hCyc, hnotP, true_and, false_and, ↓reduceIte, add_zero]
    by_cases hodd : Odd C.supp.ncard
    · rw [if_pos hodd]; rcases hodd with ⟨m, hm⟩; omega
    · rw [if_neg hodd]; rcases Nat.not_odd_iff_even.mp hodd with ⟨m, hm⟩; omega
private lemma coloring_outside_odd_cycles {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin N, G.degree v ≤ 2) :
    HasABColoring (compSubgraph G (Finset.univ \ Finset.univ.filter (IsOddDRegComp G 2))) 1 1 :=
  (even_D_peel_decomposition G 1 1 (by decide) (by decide) ⟨0, rfl⟩ ⟨0, rfl⟩ hdeg).resolve_right
    (fun h => h.1 rfl)
theorem deg_le_two_oddCycles_ge {N s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (G : SimpleGraph (Fin N))
    (n : Fin s → ℕ) (m : Fin t → ℕ)
    (hn0 : n ⟨0, hs⟩ = 2) (hm0 : m ⟨0, ht⟩ = 2)
    (hdeg : ∀ v : Fin N, G.degree v ≤ 2)
    (hArr : Arrows G (starForest s n) (starForest t m)) :
    (Finset.univ.filter (fun i : Fin s => n i = 2)).card +
      (Finset.univ.filter (fun j : Fin t => m j = 2)).card - 1 ≤
      (Finset.univ.filter (fun C : G.ConnectedComponent => IsOddDRegComp G 2 C)).card := by
  let IsoC := Finset.univ.filter (fun C : G.ConnectedComponent => IsOddDRegComp G 2 C)
  let p := (Finset.univ.filter (fun i : Fin s => n i = 2)).card
  let q := (Finset.univ.filter (fun j : Fin t => m j = 2)).card
  by_contra hlt; push Not at hlt
  have hHcol := coloring_outside_odd_cycles G hdeg
  have hk_le : min IsoC.card (p - 1) ≤ IsoC.card := min_le_left _ _
  obtain ⟨I, hI_sub, hI_card⟩ := Finset.exists_subset_card_eq hk_le
  have hp1 : 1 ≤ p := Finset.card_pos.mpr ⟨⟨0, hs⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn0⟩⟩
  have hq1 : 1 ≤ q := Finset.card_pos.mpr ⟨⟨0, ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm0⟩⟩
  have hpeel : ∀ C ∈ IsoC, ∃ U : Finset (Fin N), U ⊆ C.supp.toFinset ∧ U.card = 1 ∧
      HasABColoring (deleteVertsEdges (compSubgraph G {C}) U) 1 1 := fun C hC =>
    exists_peel_coloring_of_oddDRegComp G 1 1 1 (by decide) (by decide) ⟨0, rfl⟩ ⟨0, rfl⟩
      C (Finset.mem_filter.mp hC).2 (by decide)
      (le_trans (by decide : 1 ≤ 3) (oddDRegComp_card_ge G 2 C (Finset.mem_filter.mp hC).2)) (Or.inl rfl)
  have hn0' : n ⟨0, hs⟩ - 1 = 1 := by omega
  have hm0' : m ⟨0, ht⟩ - 1 = 1 := by omega
  have hHcol' : HasABColoring (compSubgraph G (Finset.univ \ IsoC)) (n ⟨0, hs⟩ - 1) (m ⟨0, ht⟩ - 1) := by
    rw [hn0', hm0']; exact hHcol
  have hpeel' : ∀ C ∈ IsoC, ∃ U : Finset (Fin N), U ⊆ C.supp.toFinset ∧ U.card = 1 ∧
      HasABColoring (deleteVertsEdges (compSubgraph G {C}) U) (n ⟨0, hs⟩ - 1) (m ⟨0, ht⟩ - 1) := fun C hC => by
    rw [hn0', hm0']; exact hpeel C hC
  have hnoArr := even_D_peel_strategy1_contradiction hs ht G n m (by omega) (by omega)
    IsoC I hI_sub hHcol' (fun _ => 1) (fun _ => 1)
    (fun C hCI => Or.inr (hpeel' C (hI_sub hCI)))
    (fun C hCJ => Or.inr (hpeel' C (Finset.mem_sdiff.mp hCJ).1))
    (by simp only [Finset.sum_const, smul_eq_mul, mul_one, hn0, hI_card]; change min IsoC.card (p - 1) < p; omega)
    (by simp only [Finset.sum_const, smul_eq_mul, mul_one, hm0]
        have hsd := Finset.card_sdiff_add_card_eq_card hI_sub
        rw [hI_card] at hsd; change IsoC.card < p + q - 1 at hlt; change (IsoC \ I).card < q; omega)
  exact hnoArr hArr
private lemma oddCycle_p5_blue_coloring {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (C : G.ConnectedComponent) (hC : IsCycleComp G C) (hodd : Odd C.supp.ncard) :
    ∃ R_C : SimpleGraph (Fin N), R_C ≤ compSubgraph G {C} ∧
      (∀ v : Fin N, R_C.degree v ≤ 1) ∧
      (Finset.univ.filter (fun v : Fin N => 1 ≤ R_C.degree v)).card ≤ C.supp.ncard - 3 ∧
      ∀ (t : ℕ) (m : Fin t → ℕ), (starForest t m).Copy (compSubgraph G {C} \ R_C) →
        (Finset.univ.filter (fun j : Fin t => m j = 2)).card ≤ 1 := by
  obtain ⟨hk3, f, hf⟩ := hC
  let k := C.supp.ncard
  let R_C : SimpleGraph (Fin N) :=
    { Adj := fun u v => ∃ (i : ℕ) (hi : i + 1 < k), 3 ≤ i ∧ Odd i ∧
        ((u = (f ⟨i, by omega⟩).1 ∧ v = (f ⟨i + 1, hi⟩).1) ∨ (v = (f ⟨i, by omega⟩).1 ∧ u = (f ⟨i + 1, hi⟩).1))
      symm := ⟨fun _ _ ⟨i, hi, h3, hodd_i, h⟩ => ⟨i, hi, h3, hodd_i, h.symm⟩⟩
      loopless := ⟨fun x ⟨i, hi, _, _, h⟩ => by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have := congrArg Fin.val (f.injective (Subtype.ext (h1.symm.trans h2))); simp at this
        · have := congrArg Fin.val (f.injective (Subtype.ext (h2.symm.trans h1))); simp at this⟩ }
  have hRC_le : R_C ≤ compSubgraph G {C} := by
    intro u v ⟨i, hi, _, _, h⟩
    have hadj : G.Adj (f ⟨i, by omega⟩).1 (f ⟨i + 1, hi⟩).1 :=
      (hf _ _).mpr (Or.inl (Nat.mod_eq_of_lt hi))
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hadj, Finset.mem_singleton.mpr ((ConnectedComponent.mem_supp_iff _ _).mp (f _).2)⟩
    · exact ⟨hadj.symm, Finset.mem_singleton.mpr ((ConnectedComponent.mem_supp_iff _ _).mp (f _).2)⟩
  have hRC_deg : ∀ v : Fin N, R_C.degree v ≤ 1 := by
    intro v
    rw [← R_C.card_neighborFinset_eq_degree]
    by_contra hgt; push Not at hgt
    obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.mp hgt
    obtain ⟨i₁, hi₁, _, hodd₁, h1⟩ := (mem_neighborFinset _ _ _).mp hw₁
    obtain ⟨i₂, hi₂, _, hodd₂, h2⟩ := (mem_neighborFinset _ _ _).mp hw₂
    have heq : i₁ = i₂ := by
      rcases h1 with ⟨ha, _⟩ | ⟨_, ha⟩ <;> rcases h2 with ⟨hb, _⟩ | ⟨_, hb⟩
      · have := congrArg Fin.val (f.injective (Subtype.ext (ha.symm.trans hb))); simpa using this
      · have := congrArg Fin.val (f.injective (Subtype.ext (ha.symm.trans hb))); simp at this
        rcases hodd₁ with ⟨a, rfl⟩; rcases hodd₂ with ⟨b, rfl⟩; omega
      · have := congrArg Fin.val (f.injective (Subtype.ext (ha.symm.trans hb))); simp at this
        rcases hodd₁ with ⟨a, rfl⟩; rcases hodd₂ with ⟨b, rfl⟩; omega
      · have := congrArg Fin.val (f.injective (Subtype.ext (ha.symm.trans hb))); simp at this; omega
    subst heq
    rcases h1 with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;> rcases h2 with ⟨hc, hd⟩ | ⟨hd, hc⟩
    · exact hne (hb.trans hd.symm)
    · have := congrArg Fin.val (f.injective (Subtype.ext (ha.symm.trans hc))); simp at this
    · have := congrArg Fin.val (f.injective (Subtype.ext (ha.symm.trans hc))); simp at this
    · exact hne (hb.trans hd.symm)
  have hRC_noniso : (Finset.univ.filter (fun v : Fin N => 1 ≤ R_C.degree v)).card ≤ k - 3 := by
    have hsub : Finset.univ.filter (fun v : Fin N => 1 ≤ R_C.degree v) ⊆
        (Finset.univ.filter (fun j : Fin k => 3 ≤ j.val)).image (fun j => (f j).1) := by
      intro v hv; have hpos := (Finset.mem_filter.mp hv).2
      rw [← R_C.card_neighborFinset_eq_degree] at hpos
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      obtain ⟨i, hi, h3, _, h⟩ := (mem_neighborFinset _ _ _).mp hw
      rcases h with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact Finset.mem_image.mpr ⟨⟨i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨⟨i + 1, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
    have h1 := Finset.card_le_card hsub
    have h2 : ((Finset.univ.filter (fun j : Fin k => 3 ≤ j.val)).image (fun j => (f j).1)).card ≤
        (Finset.univ.filter (fun j : Fin k => 3 ≤ j.val)).card := Finset.card_image_le
    have h3 : (Finset.univ.filter (fun j : Fin k => 3 ≤ j.val)).card = k - 3 := by
      have him : (Finset.univ.filter (fun j : Fin k => 3 ≤ j.val)).image Fin.val = Finset.Ico 3 k := by
        ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
        exact ⟨fun ⟨j, hj, hjeq⟩ => ⟨hjeq ▸ hj, hjeq ▸ j.isLt⟩, fun ⟨h1, h2⟩ => ⟨⟨x, h2⟩, h1, rfl⟩⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, him, Nat.card_Ico]
    omega
  refine ⟨R_C, hRC_le, hRC_deg, hRC_noniso, ?_⟩
  intro t m c
  let Top := Finset.univ.filter (fun j : Fin t => m j = 2)
  let B := compSubgraph G {C} \ R_C
  have hB_deg_mid : ∀ idx : Fin k, 3 ≤ idx.val → idx.val + 1 < k → B.degree (f idx).1 ≤ 1 := by
    intro idx h3 hlt
    have hR1 : 1 ≤ R_C.degree (f idx).1 := by
      rw [← R_C.card_neighborFinset_eq_degree]
      by_cases hodd_i : Odd idx.val
      · exact Finset.card_pos.mpr ⟨(f ⟨idx.val + 1, hlt⟩).1,
          (mem_neighborFinset _ _ _).mpr ⟨idx.val, hlt, h3, hodd_i, Or.inl ⟨rfl, rfl⟩⟩⟩
      · have hodd_prev : Odd (idx.val - 1) := by rcases Nat.not_odd_iff_even.mp hodd_i with ⟨a, ha⟩; exact ⟨a - 1, by omega⟩
        have h3' : 3 ≤ idx.val - 1 := by
          rcases Nat.not_odd_iff_even.mp hodd_i with ⟨a, ha⟩; omega
        exact Finset.card_pos.mpr ⟨(f ⟨idx.val - 1, by omega⟩).1,
          (mem_neighborFinset _ _ _).mpr ⟨idx.val - 1, by omega, h3', hodd_prev, Or.inr ⟨rfl, congrArg (fun x => (f x).1) (Fin.ext (by dsimp; omega))⟩⟩⟩
    have hG2 : G.degree (f idx).1 = 2 := cycle_comp_deg_two G C ⟨hk3, f, hf⟩ (f idx).1 (f idx).2
    have hdisj : Disjoint (B.neighborFinset (f idx).1) (R_C.neighborFinset (f idx).1) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      exact ((mem_neighborFinset _ _ _).mp h1).2 ((mem_neighborFinset _ _ _).mp h2)
    have hsub : B.neighborFinset (f idx).1 ∪ R_C.neighborFinset (f idx).1 ⊆ G.neighborFinset (f idx).1 := by
      intro w hw; rw [mem_neighborFinset]
      rcases Finset.mem_union.mp hw with h1 | h2
      · exact ((mem_neighborFinset _ _ _).mp h1).1.1
      · exact (hRC_le ((mem_neighborFinset _ _ _).mp h2)).1
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, B.card_neighborFinset_eq_degree,
        R_C.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree, hG2] at hcard
    omega
  let GoodIdx : Finset (Fin k) := Finset.univ.filter (fun x : Fin k => x.val ≤ 3 ∨ x.val = k - 1)
  have hGood_card : GoodIdx.card ≤ 5 := by
    have hsub : GoodIdx.image Fin.val ⊆ {0, 1, 2, 3, k - 1} := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      have := (Finset.mem_filter.mp hj).2
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    calc GoodIdx.card = (GoodIdx.image Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ ≤ ({0, 1, 2, 3, k - 1} : Finset ℕ).card := Finset.card_le_card hsub
      _ ≤ 5 := by
        calc ({0, 1, 2, 3, k - 1} : Finset ℕ).card ≤ ({1, 2, 3, k - 1} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({2, 3, k - 1} : Finset ℕ).card + 1 + 1 := by have := Finset.card_insert_le 1 {2, 3, k - 1}; omega
          _ ≤ ({3, k - 1} : Finset ℕ).card + 1 + 1 + 1 := by have := Finset.card_insert_le 2 {3, k - 1}; omega
          _ ≤ ({k - 1} : Finset ℕ).card + 1 + 1 + 1 + 1 := by have := Finset.card_insert_le 3 {k - 1}; omega
          _ = 5 := by simp
  let Dom : Finset (Σ j : Fin t, Fin (m j + 1)) := Top.sigma (fun _ => Finset.univ)
  have hDom_sub : Dom.image c ⊆ GoodIdx.image (fun x => (f x).1) := by
    intro v hv; rcases Finset.mem_image.mp hv with ⟨⟨j, l⟩, hx, rfl⟩
    have hjTop : j ∈ Top := (Finset.mem_sigma.mp hx).1
    have hmj : m j = 2 := (Finset.mem_filter.mp hjTop).2
    have hdeg_c0 : 2 ≤ B.degree (c ⟨j, 0⟩) := by
      have hsub : (Finset.univ : Finset (Fin (m j))).image (fun a => c ⟨j, a.succ⟩) ⊆ B.neighborFinset (c ⟨j, 0⟩) := by
        intro w hw; rcases Finset.mem_image.mp hw with ⟨a, _, rfl⟩
        exact (mem_neighborFinset _ _ _).mpr (c.toHom.map_rel (starForest_adj_center_leaf j a))
      have h1 := Finset.card_le_card hsub
      have hinj_a : Function.Injective (fun a : Fin (m j) => c ⟨j, a.succ⟩) := fun a₁ a₂ h =>
        Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
      rw [Finset.card_image_of_injective _ hinj_a,
          Finset.card_univ, Fintype.card_fin, B.card_neighborFinset_eq_degree] at h1
      omega
    have hc0_in : c ⟨j, 0⟩ ∈ C.supp := by
      have hB_adj := c.toHom.map_rel (starForest_adj_center_leaf j ⟨0, by omega⟩)
      exact (ConnectedComponent.mem_supp_iff _ _).mpr (Finset.mem_singleton.mp hB_adj.1.2)
    let i0 := f.symm ⟨c ⟨j, 0⟩, hc0_in⟩
    have hi0_eq : (f i0).1 = c ⟨j, 0⟩ := congrArg Subtype.val (f.apply_symm_apply ⟨c ⟨j, 0⟩, hc0_in⟩)
    have hi0_good : i0.val ≤ 2 ∨ i0.val = k - 1 := by
      by_contra hbad; push Not at hbad
      have := hB_deg_mid i0 (by omega) (by omega); rw [hi0_eq] at this; omega
    by_cases hl0 : l.val = 0
    · have hl_eq : l = 0 := Fin.ext hl0; subst hl_eq
      exact Finset.mem_image.mpr ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hi0_eq⟩
    · have hB_adj := c.toHom.map_rel (starForest_adj_center_leaf j ⟨l.val - 1, by have := l.isLt; omega⟩)
      have hsucc : (⟨l.val - 1, by have := l.isLt; omega⟩ : Fin (m j)).succ = l := Fin.ext (by dsimp; omega)
      rw [hsucc] at hB_adj
      have hcl_in : c ⟨j, l⟩ ∈ C.supp := by
        rw [ConnectedComponent.mem_supp_iff] at hc0_in ⊢
        exact (ConnectedComponent.eq.mpr hB_adj.1.1.reachable.symm).trans hc0_in
      let il := f.symm ⟨c ⟨j, l⟩, hcl_in⟩
      have hil_eq : (f il).1 = c ⟨j, l⟩ := congrArg Subtype.val (f.apply_symm_apply ⟨c ⟨j, l⟩, hcl_in⟩)
      have hG_adj : G.Adj (f i0).1 (f il).1 := by rw [hi0_eq, hil_eq]; exact hB_adj.1.1
      have hil_good : il.val ≤ 3 ∨ il.val = k - 1 := by
        rcases (hf i0 il).mp hG_adj with h1 | h2
        ·
          rcases hi0_good with hle2 | heqk
          · by_cases hlt : i0.val + 1 < k
            · rw [Nat.mod_eq_of_lt hlt] at h1; omega
            · omega
          · have hmod : (i0.val + 1) % k = 0 := by rw [heqk, show k - 1 + 1 = k by omega, Nat.mod_self]
            rw [hmod] at h1; omega
        ·
          by_cases hlt : il.val + 1 < k
          · rw [Nat.mod_eq_of_lt hlt] at h2
            rcases hi0_good with hle2 | heqk
            · omega
            · by_cases hk5 : k ≤ 5
              · left; omega
              · exfalso
                have hnotR : ¬ R_C.Adj (f i0).1 (f il).1 := by rw [hi0_eq, hil_eq]; exact hB_adj.2
                apply hnotR
                have hodd_il : Odd il.val := by rcases hodd with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
                exact ⟨il.val, by omega, by omega, hodd_il, Or.inr ⟨rfl, congrArg (fun x => (f x).1) (Fin.ext (by dsimp; omega))⟩⟩
          · omega
      exact Finset.mem_image.mpr ⟨il, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hil_good⟩, hil_eq⟩
  have h1 := Finset.card_le_card hDom_sub
  have hinj : Function.Injective (fun x : Σ j : Fin t, Fin (m j + 1) => c x) := fun x y h => c.injective h
  rw [Finset.card_image_of_injective _ hinj, Finset.card_sigma] at h1
  have hsum : ∑ j ∈ Top, (Finset.univ : Finset (Fin (m j + 1))).card = Top.card * 3 := by
    calc ∑ j ∈ Top, (Finset.univ : Finset (Fin (m j + 1))).card
        = ∑ j ∈ Top, (m j + 1) := by simp
      _ = ∑ _j ∈ Top, 3 := Finset.sum_congr rfl (fun j hj => by have := (Finset.mem_filter.mp hj).2; omega)
      _ = Top.card * 3 := by simp
  have h2 : (GoodIdx.image (fun x => (f x).1)).card ≤ GoodIdx.card := Finset.card_image_le
  rw [hsum] at h1; change Top.card ≤ 1; omega
private lemma bip_comp_alt_coloring {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin N, G.degree v ≤ 2) (C : G.ConnectedComponent)
    (hnotOddCyc : ¬ (IsCycleComp G C ∧ Odd C.supp.ncard)) :
    ∃ R_C : SimpleGraph (Fin N), R_C ≤ compSubgraph G {C} ∧
      (∀ v : Fin N, R_C.degree v ≤ 1) ∧
      (∀ v : Fin N, (compSubgraph G {C} \ R_C).degree v ≤ 1) ∧
      (Finset.univ.filter (fun v : Fin N => 1 ≤ R_C.degree v)).card +
        (if IsPathComp G C ∧ Even C.supp.ncard then 1 else 0) ≤ (compEdgeFinset G C).card := by
  let H := compSubgraph G {C}
  let oddCycles := Finset.univ.filter (IsOddDRegComp G 2)
  have outside : H ≤ compSubgraph G (Finset.univ \ oddCycles) := by
    intro x y h
    have hx := Finset.mem_singleton.mp h.2
    exact ⟨h.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm =>
      hnotOddCyc ((isOddDRegComp_two_iff G hdeg C).mp (hx ▸ (Finset.mem_filter.mp hm).2))⟩⟩
  obtain ⟨R, hR, red, blue⟩ := hasABColoring_mono outside (coloring_outside_odd_cycles G hdeg)
  have small : ∃ M : SimpleGraph (Fin N), M ≤ H ∧ (∀ [DecidableRel M.Adj] (v : Fin N), M.degree v ≤ 1) ∧
      (∀ [DecidableRel (H \ M).Adj] (v : Fin N), (H \ M).degree v ≤ 1) ∧ 2 * M.edgeSet.ncard ≤ H.edgeSet.ncard := by
    have partition := edgeSet_ncard_add_sdiff hR
    by_cases fewer : R.edgeSet.ncard ≤ (H \ R).edgeSet.ncard
    · exact ⟨R, hR, @red, @blue, by omega⟩
    · refine ⟨H \ R, sdiff_le, @blue, ?_, by omega⟩
      rw [sdiff_sdiff_eq_self hR]
      exact @red
  obtain ⟨M, sub, hred, hblue, budget⟩ := small
  refine ⟨M, sub, hred, hblue, ?_⟩
  have support : (Finset.univ.filter (fun v => 1 ≤ M.degree v)).card ≤ 2 * M.edgeSet.ncard := by
    rw [Finset.card_filter, ← M.coe_edgeFinset, Set.ncard_coe_finset, ← M.sum_degrees_eq_twice_card_edges]
    exact Finset.sum_le_sum (fun v _ => by split <;> omega)
  have size : H.edgeSet.ncard = (compEdgeFinset G C).card := by simp [H, compSubgraph_edgeSet_ncard]
  split
  · rename_i path
    obtain ⟨v, hv⟩ := C.exists_rep
    have positive := (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, (ConnectedComponent.mem_supp_iff _ _).mpr hv⟩
    obtain ⟨k, hk⟩ := path.2
    have edges := compEdgeFinset_card_of_path G C path.1
    omega
  · omega
theorem deg_le_two_p5_blue_bound {N s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (n : Fin s → ℕ) (m : Fin t → ℕ) (hn : Antitone n) (hn1 : ∀ i, 1 ≤ n i)
    (hn0 : n ⟨0, hs⟩ = 2) (hm0 : m ⟨0, ht⟩ = 2)
    (hdeg : ∀ v : Fin N, G.degree v ≤ 2)
    (hArr : Arrows G (starForest s n) (starForest t m)) :
    let p := (Finset.univ.filter (fun i : Fin s => n i = 2)).card
    let q := (Finset.univ.filter (fun j : Fin t => m j = 2)).card
    let OddPaths := Finset.univ.filter (fun C : G.ConnectedComponent => IsPathComp G C ∧ Even C.supp.ncard)
    2 * s + p + 3 * (q - 1) + OddPaths.card ≤ G.edgeSet.ncard := by
  intro p q OddPaths
  let OddCyc := Finset.univ.filter (fun C : G.ConnectedComponent => IsOddDRegComp G 2 C)
  have hOddCyc_ge : p + q - 1 ≤ OddCyc.card := by
    convert deg_le_two_oddCycles_ge hs ht G n m hn0 hm0 (fun v => by convert hdeg v) hArr
  have hp1 : 1 ≤ p := Finset.card_pos.mpr ⟨⟨0, hs⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn0⟩⟩
  have hq1 : 1 ≤ q := Finset.card_pos.mpr ⟨⟨0, ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm0⟩⟩
  have hT_le : q - 1 ≤ OddCyc.card := by omega
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hT_le
  have hcomp_col : ∀ C : G.ConnectedComponent,
      ∃ R_C : SimpleGraph (Fin N), R_C ≤ compSubgraph G {C} ∧
        (Finset.univ.filter (fun v : Fin N => 1 ≤ R_C.degree v)).card +
          (if C ∈ T then 3 else 0) + (if IsPathComp G C ∧ Even C.supp.ncard then 1 else 0) ≤
            (compEdgeFinset G C).card ∧
        ∀ (r : ℕ) (c : (starForest r (fun _ => 2)).Copy (compSubgraph G {C} \ R_C)),
          r ≤ (if C ∈ T then 1 else 0) := by
    intro C
    by_cases hCT : C ∈ T
    · have hCodd := (isOddDRegComp_two_iff G hdeg C).mp (Finset.mem_filter.mp (hT_sub hCT)).2
      obtain ⟨R_C, hle, _, hni, hB1⟩ := oddCycle_p5_blue_coloring G C hCodd.1 hCodd.2
      refine ⟨R_C, hle, ?_, fun r c => by
        rw [if_pos hCT]; have h := hB1 r (fun _ => 2) c; simpa using h⟩
      rw [if_pos hCT, if_neg (fun h => not_path_and_cycle G C h.1 hCodd.1), add_zero,
          compEdgeFinset_card_of_cycle G C hCodd.1]
      have := hCodd.1.1; omega
    · by_cases hCO : C ∈ OddCyc
      · have hCodd := (isOddDRegComp_two_iff G hdeg C).mp (Finset.mem_filter.mp hCO).2
        refine ⟨compSubgraph G {C}, le_rfl, ?_, fun r c => ?_⟩
        · rw [if_neg hCT, add_zero, if_neg (fun h => not_path_and_cycle G C h.1 hCodd.1), add_zero,
              compEdgeFinset_card_of_cycle G C hCodd.1]
          have hsub : Finset.univ.filter (fun v : Fin N => 1 ≤ (compSubgraph G {C}).degree v) ⊆ C.supp.toFinset := by
            intro v hv; have hpos := (Finset.mem_filter.mp hv).2
            rw [← (compSubgraph G {C}).card_neighborFinset_eq_degree] at hpos
            obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
            exact Set.mem_toFinset.mpr ((ConnectedComponent.mem_supp_iff _ _).mpr (Finset.mem_singleton.mp ((mem_neighborFinset _ _ _).mp hw).2))
          have h1 := Finset.card_le_card hsub; rwa [← Set.ncard_eq_toFinset_card'] at h1
        · rw [if_neg hCT]
          by_cases hr : 1 ≤ r
          · have h0 : ∀ v : Fin N, (compSubgraph G {C} \ compSubgraph G {C}).degree v ≤ 1 := fun v => by
              rw [← (compSubgraph G {C} \ compSubgraph G {C}).card_neighborFinset_eq_degree, Finset.card_eq_zero.mpr (by ext w; simp)]
              omega
            exact absurd ⟨c⟩ (not_isContained_starForest_of_degree_le hr h0 (by decide))
          · omega
      · have hnot : ¬ (IsCycleComp G C ∧ Odd C.supp.ncard) := fun h =>
          hCO (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (isOddDRegComp_two_iff G hdeg C).mpr h⟩)
        obtain ⟨R_C, hle, _, hBdeg, hni⟩ := bip_comp_alt_coloring G hdeg C hnot
        refine ⟨R_C, hle, by rw [if_neg hCT, add_zero]; exact hni, fun r c => ?_⟩
        rw [if_neg hCT]
        by_cases hr : 1 ≤ r
        · exact absurd ⟨c⟩ (not_isContained_starForest_of_degree_le hr hBdeg (by decide))
        · omega
  choose RC hRC_le hRC_ni hRC_B using hcomp_col
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => (RC (G.connectedComponentMk x)).Adj x y
      symm := ⟨fun x y h => by
        have hG : G.Adj x y := (hRC_le _ h).1
        have hcomp : G.connectedComponentMk y = G.connectedComponentMk x := ConnectedComponent.eq.mpr hG.reachable.symm
        rw [hcomp]; exact (RC _).adj_symm h⟩
      loopless := ⟨fun x h => (RC _).loopless.irrefl x h⟩ }
  have hRle : R ≤ G := fun x y h => (hRC_le _ h).1
  rcases hArr R hRle with hred | hblue
  ·
    have h1 := starForest_noniso_card_le hn1 hred
    have hsum_n : ∑ i : Fin s, (n i + 1) = 2 * s + p := by
      have hn2 : ∀ i, n i ≤ 2 := fun i => le_trans (hn (show (⟨0, hs⟩ : Fin s) ≤ i from Nat.zero_le _)) (le_of_eq hn0)
      have hterm : ∀ i : Fin s, n i + 1 = 2 + (if n i = 2 then 1 else 0) := fun i => by
        have := hn1 i; have := hn2 i; split_ifs <;> omega
      rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib, Finset.sum_boole]
      simp [p, mul_comm]
    have hni_sum : (Finset.univ.filter (fun v : Fin N => 1 ≤ R.degree v)).card ≤
        ∑ C : G.ConnectedComponent, (Finset.univ.filter (fun v : Fin N => 1 ≤ (RC C).degree v)).card := by
      have hsub : Finset.univ.filter (fun v : Fin N => 1 ≤ R.degree v) ⊆
          Finset.univ.biUnion (fun C : G.ConnectedComponent => Finset.univ.filter (fun v : Fin N => 1 ≤ (RC C).degree v)) := by
        intro v hv; have hpos := (Finset.mem_filter.mp hv).2
        rw [← R.card_neighborFinset_eq_degree] at hpos
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        refine Finset.mem_biUnion.mpr ⟨G.connectedComponentMk v, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        rw [← (RC (G.connectedComponentMk v)).card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hw)⟩
      exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    have htot_sum : (∑ C : G.ConnectedComponent, (Finset.univ.filter (fun v : Fin N => 1 ≤ (RC C).degree v)).card) +
        3 * (q - 1) + OddPaths.card ≤ G.edgeSet.ncard := by
      have hG_edges : G.edgeSet.ncard = ∑ C : G.ConnectedComponent, (compEdgeFinset G C).card := by
        have hEq : (compSubgraph G Finset.univ).edgeSet = G.edgeSet := by
          ext e; induction e using Sym2.ind with | _ u v => simp [compSubgraph]
        rw [← hEq, compSubgraph_edgeSet_ncard]
      rw [hG_edges]
      have hT_sum : ∑ C : G.ConnectedComponent, (if C ∈ T then 3 else 0) = 3 * (q - 1) := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul]
        have : Finset.univ.filter (fun C => C ∈ T) = T := by ext C; simp
        rw [this, hT_card, mul_comm]
      have hO_sum : ∑ C : G.ConnectedComponent, (if IsPathComp G C ∧ Even C.supp.ncard then 1 else 0) = OddPaths.card := by
        simp [OddPaths]
      rw [← hT_sum, ← hO_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun C _ => hRC_ni C)
    omega
  ·
    exfalso
    obtain ⟨c⟩ := hblue
    let Top := Finset.univ.filter (fun j : Fin t => m j = 2)
    let compOf : Fin t → G.ConnectedComponent := fun j => G.connectedComponentMk (c ⟨j, 0⟩)
    have hcapC : ∀ C : G.ConnectedComponent, (Top.filter (fun j => compOf j = C)).card ≤ (if C ∈ T then 1 else 0) := by
      intro C
      let S_C := Top.filter (fun j => compOf j = C)
      by_cases hne : S_C.Nonempty
      · let e : Fin S_C.card ≃ S_C := (Fintype.equivFinOfCardEq (Fintype.card_coe S_C)).symm
        have hm2 : ∀ a : Fin S_C.card, m (e a).1 = 2 := fun a =>
          (Finset.mem_filter.mp (Finset.mem_filter.mp (e a).2).1).2
        have hcomp_eq : ∀ a : Fin S_C.card, G.connectedComponentMk (c ⟨(e a).1, 0⟩) = C := fun a =>
          (Finset.mem_filter.mp (e a).2).2
        let c' : (starForest S_C.card (fun _ => 2)).Copy (compSubgraph G {C} \ RC C) :=
          { toHom :=
              { toFun := fun p => c ⟨(e p.1).1, ⟨p.2.val, by rw [hm2 p.1]; exact p.2.isLt⟩⟩
                map_rel' := fun {p q} hpq => by
                  have hpq_c : (starForest t m).Adj ⟨(e p.1).1, ⟨p.2.val, by rw [hm2 p.1]; exact p.2.isLt⟩⟩
                      ⟨(e q.1).1, ⟨q.2.val, by rw [hm2 q.1]; exact q.2.isLt⟩⟩ := by
                    rcases hpq with ⟨hne, ⟨hfst, h0⟩ | ⟨hfst, h0⟩⟩
                    · refine ⟨fun h => hne (Sigma.ext (e.injective (Subtype.ext (congrArg Sigma.fst h)))
                        (heq_of_eq (Fin.ext (by simpa using congrArg (fun x : Σ j : Fin t, Fin (m j + 1) => x.2.val) h)))),
                        Or.inl ⟨congrArg (fun a => (e a).1) hfst, h0⟩⟩
                    · refine ⟨fun h => hne (Sigma.ext (e.injective (Subtype.ext (congrArg Sigma.fst h)))
                        (heq_of_eq (Fin.ext (by simpa using congrArg (fun x : Σ j : Fin t, Fin (m j + 1) => x.2.val) h)))),
                        Or.inr ⟨congrArg (fun a => (e a).1) hfst, h0⟩⟩
                  have hadj := c.toHom.map_rel hpq_c
                  have hcomp_p : G.connectedComponentMk (c ⟨(e p.1).1, ⟨p.2.val, by rw [hm2 p.1]; exact p.2.isLt⟩⟩) = C := by
                    by_cases hp0 : p.2.val = 0
                    · have hpeq : (⟨p.2.val, by rw [hm2 p.1]; exact p.2.isLt⟩ : Fin (m (e p.1).1 + 1)) = 0 := Fin.ext hp0
                      rw [hpeq]; exact hcomp_eq p.1
                    · have hadj0 : G.Adj (c ⟨(e p.1).1, 0⟩) (c ⟨(e p.1).1, ⟨p.2.val, by rw [hm2 p.1]; exact p.2.isLt⟩⟩) := by
                        have hsf : (starForest t m).Adj ⟨(e p.1).1, 0⟩ ⟨(e p.1).1, ⟨p.2.val, by rw [hm2 p.1]; exact p.2.isLt⟩⟩ :=
                          ⟨fun h => hp0 (by simpa using (congrArg (fun x : Σ j : Fin t, Fin (m j + 1) => x.2.val) h).symm), Or.inl ⟨rfl, Or.inl rfl⟩⟩
                        exact (c.toHom.map_rel hsf).1
                      exact (ConnectedComponent.eq.mpr hadj0.reachable.symm).trans (hcomp_eq p.1)
                  refine ⟨⟨hadj.1, Finset.mem_singleton.mpr hcomp_p⟩, fun hRC => hadj.2 ?_⟩
                  dsimp [R]; rwa [hcomp_p] }
            injective' := fun p q h => by
              have h1 := c.injective h
              have hfst : (e p.1).1 = (e q.1).1 := congrArg Sigma.fst h1
              have hp1 : p.1 = q.1 := e.injective (Subtype.ext hfst)
              have hval : p.2.val = q.2.val := congrArg (fun x : Σ j : Fin t, Fin (m j + 1) => x.2.val) h1
              exact Sigma.ext hp1 (heq_of_eq (Fin.ext hval)) }
        exact hRC_B C S_C.card c'
      · change S_C.card ≤ _; rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
    have hpart : Top.card = ∑ C : G.ConnectedComponent, (Top.filter (fun j => compOf j = C)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext j; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        exact ⟨fun hj => ⟨compOf j, hj, rfl⟩, fun ⟨_, hj, _⟩ => hj⟩
      · intro C₁ _ C₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro j h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hsum_le : Top.card ≤ T.card := by
      rw [hpart]
      calc ∑ C : G.ConnectedComponent, (Top.filter (fun j => compOf j = C)).card
          ≤ ∑ C : G.ConnectedComponent, (if C ∈ T then 1 else 0) := Finset.sum_le_sum (fun C _ => hcapC C)
        _ = T.card := by simp
    change q ≤ T.card at hsum_le; omega
private lemma comp_unified_split {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin N, G.degree v ≤ 2) (C : G.ConnectedComponent)
    (a : ℕ) (ha : a ≤ C.supp.ncard / 2) :
    ∃ R_C : SimpleGraph (Fin N), R_C ≤ compSubgraph G {C} ∧
      (Finset.univ.filter (fun v : Fin N => 1 ≤ R_C.degree v)).card ≤ 2 * a + 1 ∧
      (Finset.univ.filter (fun v : Fin N => 1 ≤ (compSubgraph G {C} \ R_C).degree v)).card ≤
        C.supp.ncard - 2 * a + (if IsCycleComp G C then 1 else 0) := by
  let k := C.supp.ncard
  rcases deg_le_two_comp_path_or_cycle G hdeg C with hP | hCyc
  · obtain ⟨f, hf⟩ := hP
    let R_C : SimpleGraph (Fin N) :=
      { Adj := fun u v => ∃ (i : ℕ) (hi : i + 1 < k), i < 2 * a ∧
          ((u = (f ⟨i, by omega⟩).1 ∧ v = (f ⟨i + 1, hi⟩).1) ∨ (v = (f ⟨i, by omega⟩).1 ∧ u = (f ⟨i + 1, hi⟩).1))
        symm := ⟨fun _ _ ⟨i, hi, hlt, h⟩ => ⟨i, hi, hlt, h.symm⟩⟩
        loopless := ⟨fun x ⟨i, hi, _, h⟩ => by
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have := congrArg Fin.val (f.injective (Subtype.ext (h1.symm.trans h2))); simp at this
          · have := congrArg Fin.val (f.injective (Subtype.ext (h2.symm.trans h1))); simp at this⟩ }
    have hRC_le : R_C ≤ compSubgraph G {C} := by
      intro u v ⟨i, hi, _, h⟩
      have hadj : G.Adj (f ⟨i, by omega⟩).1 (f ⟨i + 1, hi⟩).1 := (hf _ _).mpr (Or.inl rfl)
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hadj, Finset.mem_singleton.mpr ((ConnectedComponent.mem_supp_iff _ _).mp (f _).2)⟩
      · exact ⟨hadj.symm, Finset.mem_singleton.mpr ((ConnectedComponent.mem_supp_iff _ _).mp (f _).2)⟩
    refine ⟨R_C, hRC_le, ?_, ?_⟩
    · have hsub : Finset.univ.filter (fun v : Fin N => 1 ≤ R_C.degree v) ⊆
          (Finset.univ.filter (fun j : Fin k => j.val ≤ 2 * a)).image (fun j => (f j).1) := by
        intro v hv; have hpos := (Finset.mem_filter.mp hv).2
        rw [← R_C.card_neighborFinset_eq_degree] at hpos
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        obtain ⟨i, hi, hlt, h⟩ := (mem_neighborFinset _ _ _).mp hw
        rcases h with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact Finset.mem_image.mpr ⟨⟨i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
        · exact Finset.mem_image.mpr ⟨⟨i + 1, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
      have h1 := le_trans (Finset.card_le_card hsub) Finset.card_image_le
      have h2 : (Finset.univ.filter (fun j : Fin k => j.val ≤ 2 * a)).card ≤ 2 * a + 1 := by
        have him : (Finset.univ.filter (fun j : Fin k => j.val ≤ 2 * a)).image Fin.val ⊆ Finset.range (2 * a + 1) := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
          rw [Finset.mem_range]; have := (Finset.mem_filter.mp hj).2; omega
        have hc := Finset.card_le_card him
        rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at hc; exact hc
      omega
    · rw [if_neg (fun h => not_path_and_cycle G C ⟨f, hf⟩ h), add_zero]
      have hsub : Finset.univ.filter (fun v : Fin N => 1 ≤ (compSubgraph G {C} \ R_C).degree v) ⊆
          (Finset.univ.filter (fun j : Fin k => 2 * a ≤ j.val)).image (fun j => (f j).1) := by
        intro v hv; have hpos := (Finset.mem_filter.mp hv).2
        rw [← (compSubgraph G {C} \ R_C).card_neighborFinset_eq_degree] at hpos
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        have hadj := (mem_neighborFinset _ _ _).mp hw
        have hvC : v ∈ C.supp := (ConnectedComponent.mem_supp_iff _ _).mpr (Finset.mem_singleton.mp hadj.1.2)
        have hwC : w ∈ C.supp := by
          rw [ConnectedComponent.mem_supp_iff] at hvC ⊢
          exact (ConnectedComponent.eq.mpr hadj.1.1.reachable.symm).trans hvC
        let i := f.symm ⟨v, hvC⟩; let j := f.symm ⟨w, hwC⟩
        have hvi : (f i).1 = v := congrArg Subtype.val (f.apply_symm_apply ⟨v, hvC⟩)
        have hwj : (f j).1 = w := congrArg Subtype.val (f.apply_symm_apply ⟨w, hwC⟩)
        have hG' : G.Adj (f i).1 (f j).1 := by rw [hvi, hwj]; exact hadj.1.1
        have hi_ge : 2 * a ≤ i.val := by
          rcases (hf i j).mp hG' with h1 | h2
          · by_contra hlt; exact hadj.2 ⟨i.val, by omega, by omega, Or.inl ⟨hvi.symm, hwj.symm.trans (congrArg (fun x => (f x).1) (Fin.ext h1.symm))⟩⟩
          · by_contra hlt; exact hadj.2 ⟨j.val, by omega, by omega, Or.inr ⟨hwj.symm, hvi.symm.trans (congrArg (fun x => (f x).1) (Fin.ext h2.symm))⟩⟩
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_ge⟩, hvi⟩
      have h1 := le_trans (Finset.card_le_card hsub) Finset.card_image_le
      have h2 : (Finset.univ.filter (fun j : Fin k => 2 * a ≤ j.val)).card ≤ k - 2 * a := by
        have him : (Finset.univ.filter (fun j : Fin k => 2 * a ≤ j.val)).image Fin.val ⊆ Finset.Ico (2 * a) k := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
          rw [Finset.mem_Ico]; exact ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩
        have hc := Finset.card_le_card him
        rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at hc; exact hc
      omega
  ·
    obtain ⟨hk3, f, hf⟩ := hCyc
    let R_C : SimpleGraph (Fin N) :=
      { Adj := fun u v => ∃ (i : Fin k), i.val < 2 * a ∧
          ((u = (f i).1 ∧ v = (f ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩).1) ∨
           (v = (f i).1 ∧ u = (f ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩).1))
        symm := ⟨fun _ _ ⟨i, hlt, h⟩ => ⟨i, hlt, h.symm⟩⟩
        loopless := ⟨fun x ⟨i, _, h⟩ => by
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have := congrArg Fin.val (f.injective (Subtype.ext (h1.symm.trans h2))); simp at this
            by_cases hi : i.val + 1 < k
            · rw [Nat.mod_eq_of_lt hi] at this; omega
            · have hmod : (i.val + 1) % k = 0 := by rw [show i.val + 1 = k by omega, Nat.mod_self]
              omega
          · have := congrArg Fin.val (f.injective (Subtype.ext (h2.symm.trans h1))); simp at this
            by_cases hi : i.val + 1 < k
            · rw [Nat.mod_eq_of_lt hi] at this; omega
            · have hmod : (i.val + 1) % k = 0 := by rw [show i.val + 1 = k by omega, Nat.mod_self]
              omega⟩ }
    have hRC_le : R_C ≤ compSubgraph G {C} := by
      intro u v ⟨i, _, h⟩
      have hadj : G.Adj (f i).1 (f ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩).1 := (hf _ _).mpr (Or.inl rfl)
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hadj, Finset.mem_singleton.mpr ((ConnectedComponent.mem_supp_iff _ _).mp (f _).2)⟩
      · exact ⟨hadj.symm, Finset.mem_singleton.mpr ((ConnectedComponent.mem_supp_iff _ _).mp (f _).2)⟩
    refine ⟨R_C, hRC_le, ?_, ?_⟩
    · have hsub : Finset.univ.filter (fun v : Fin N => 1 ≤ R_C.degree v) ⊆
          (Finset.univ.filter (fun j : Fin k => j.val ≤ 2 * a)).image (fun j => (f j).1) := by
        intro v hv; have hpos := (Finset.mem_filter.mp hv).2
        rw [← R_C.card_neighborFinset_eq_degree] at hpos
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        obtain ⟨i, hlt, h⟩ := (mem_neighborFinset _ _ _).mp hw
        rcases h with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩
        · refine Finset.mem_image.mpr ⟨⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          show (i.val + 1) % k ≤ 2 * a
          by_cases h1 : i.val + 1 < k
          · rw [Nat.mod_eq_of_lt h1]; omega
          · rw [show i.val + 1 = k by omega, Nat.mod_self]; omega
      have h1 := le_trans (Finset.card_le_card hsub) Finset.card_image_le
      have h2 : (Finset.univ.filter (fun j : Fin k => j.val ≤ 2 * a)).card ≤ 2 * a + 1 := by
        have him : (Finset.univ.filter (fun j : Fin k => j.val ≤ 2 * a)).image Fin.val ⊆ Finset.range (2 * a + 1) := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
          rw [Finset.mem_range]; have := (Finset.mem_filter.mp hj).2; omega
        have hc := Finset.card_le_card him
        rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at hc; exact hc
      have h3 := le_trans h1 h2
      refine le_trans (le_of_eq (congrArg Finset.card ?_)) h3
      ext v; rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, ← SimpleGraph.card_neighborFinset_eq_degree]
      exact iff_of_eq (congrArg (1 ≤ ·) (congrArg Finset.card (by ext w; rw [mem_neighborFinset, mem_neighborFinset])))
    · rw [if_pos ⟨hk3, f, hf⟩]
      have hsub : Finset.univ.filter (fun v : Fin N => 1 ≤ (compSubgraph G {C} \ R_C).degree v) ⊆
          (Finset.univ.filter (fun j : Fin k => 2 * a ≤ j.val ∨ j.val = 0)).image (fun j => (f j).1) := by
        intro v hv; have hpos := (Finset.mem_filter.mp hv).2
        rw [← (compSubgraph G {C} \ R_C).card_neighborFinset_eq_degree] at hpos
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        have hadj := (mem_neighborFinset _ _ _).mp hw
        have hvC : v ∈ C.supp := (ConnectedComponent.mem_supp_iff _ _).mpr (Finset.mem_singleton.mp hadj.1.2)
        have hwC : w ∈ C.supp := by
          rw [ConnectedComponent.mem_supp_iff] at hvC ⊢
          exact (ConnectedComponent.eq.mpr hadj.1.1.reachable.symm).trans hvC
        let i := f.symm ⟨v, hvC⟩; let j := f.symm ⟨w, hwC⟩
        have hvi : (f i).1 = v := congrArg Subtype.val (f.apply_symm_apply ⟨v, hvC⟩)
        have hwj : (f j).1 = w := congrArg Subtype.val (f.apply_symm_apply ⟨w, hwC⟩)
        have hG' : G.Adj (f i).1 (f j).1 := by rw [hvi, hwj]; exact hadj.1.1
        have hi_good : 2 * a ≤ i.val ∨ i.val = 0 := by
          by_contra hbad; push Not at hbad
          rcases (hf i j).mp hG' with h1 | h2
          · exact hadj.2 ⟨i, hbad.1, Or.inl ⟨hvi.symm, hwj.symm.trans (congrArg (fun x => (f x).1) (Fin.ext h1.symm))⟩⟩
          · by_cases hlt : j.val + 1 < k
            · rw [Nat.mod_eq_of_lt hlt] at h2
              exact hadj.2 ⟨j, by omega, Or.inr ⟨hwj.symm, hvi.symm.trans (congrArg (fun x => (f x).1) (Fin.ext (by show i.val = (j.val + 1) % k; rw [Nat.mod_eq_of_lt hlt]; exact h2.symm)))⟩⟩
            · have hmod : (j.val + 1) % k = 0 := by rw [show j.val + 1 = k by omega, Nat.mod_self]
              rw [hmod] at h2; omega
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_good⟩, hvi⟩
      have h1 := le_trans (Finset.card_le_card hsub) Finset.card_image_le
      have h2 : (Finset.univ.filter (fun j : Fin k => 2 * a ≤ j.val ∨ j.val = 0)).card ≤ k - 2 * a + 1 := by
        have him : (Finset.univ.filter (fun j : Fin k => 2 * a ≤ j.val ∨ j.val = 0)).image Fin.val ⊆
            insert 0 (Finset.Ico (2 * a) k) := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
          rcases (Finset.mem_filter.mp hj).2 with hge | h0
          · exact Finset.mem_insert_of_mem (Finset.mem_Ico.mpr ⟨hge, j.isLt⟩)
          · exact Finset.mem_insert.mpr (Or.inl h0)
        have hc := Finset.card_le_card him
        rw [Finset.card_image_of_injective _ Fin.val_injective] at hc
        have hi := Finset.card_insert_le 0 (Finset.Ico (2 * a) k)
        rw [Nat.card_Ico] at hi; omega
      have h3 := le_trans h1 h2
      refine le_trans (le_of_eq (congrArg Finset.card ?_)) h3
      ext v; rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, ← SimpleGraph.card_neighborFinset_eq_degree]
      exact iff_of_eq (congrArg (1 ≤ ·) (congrArg Finset.card (by ext w; rw [mem_neighborFinset, mem_neighborFinset])))
private lemma starForest_stars_le_sum_half_noniso {N s : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (F : SimpleGraph (Fin N)) (hFle : F ≤ G)
    (n : Fin s → ℕ) (hn1 : ∀ i, 1 ≤ n i)
    (hcont : (starForest s n).IsContained F) :
    s ≤ ∑ C : G.ConnectedComponent, (Finset.univ.filter (fun v : Fin N => v ∈ C.supp ∧ 1 ≤ F.degree v)).card / 2 := by
  obtain ⟨c⟩ := hcont
  let compOf : Fin s → G.ConnectedComponent := fun i => G.connectedComponentMk (c ⟨i, 0⟩)
  have hcap : ∀ C : G.ConnectedComponent,
      (Finset.univ.filter (fun i : Fin s => compOf i = C)).card ≤
        (Finset.univ.filter (fun v : Fin N => v ∈ C.supp ∧ 1 ≤ F.degree v)).card / 2 := by
    intro C
    let S_C := Finset.univ.filter (fun i : Fin s => compOf i = C)
    let Dom : Finset (Fin s × Fin 2) := S_C ×ˢ (Finset.univ : Finset (Fin 2))
    let φ : Fin s × Fin 2 → Fin N := fun p =>
      if p.2.val = 0 then c ⟨p.1, 0⟩ else c ⟨p.1, ⟨1, by have := hn1 p.1; omega⟩⟩
    have hinj : Function.Injective φ := by
      rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
      dsimp only [φ] at h
      by_cases hb1 : b₁.val = 0 <;> by_cases hb2 : b₂.val = 0
      · simp only [hb1, hb2, ↓reduceIte] at h
        have hc := c.injective h; have hi : i₁ = i₂ := congrArg Sigma.fst hc
        exact Prod.ext hi (Fin.ext (hb1.trans hb2.symm))
      · simp only [hb1, hb2, ↓reduceIte] at h
        have := congrArg (fun x : Σ i : Fin s, Fin (n i + 1) => x.2.val) (c.injective h); simp at this
      · simp only [hb1, hb2, ↓reduceIte] at h
        have := congrArg (fun x : Σ i : Fin s, Fin (n i + 1) => x.2.val) (c.injective h); simp at this
      · simp only [hb1, hb2, ↓reduceIte] at h
        have hc := c.injective h; have hi : i₁ = i₂ := congrArg Sigma.fst hc
        have h1 : b₁.val = 1 := by have := b₁.isLt; omega
        have h2 : b₂.val = 1 := by have := b₂.isLt; omega
        exact Prod.ext hi (Fin.ext (h1.trans h2.symm))
    have hsub : Dom.image φ ⊆ Finset.univ.filter (fun v : Fin N => v ∈ C.supp ∧ 1 ≤ F.degree v) := by
      intro v hv; rcases Finset.mem_image.mp hv with ⟨⟨i, b⟩, hx, rfl⟩
      have hiC : compOf i = C := (Finset.mem_filter.mp (Finset.mem_product.mp hx).1).2
      have hadj : F.Adj (c ⟨i, 0⟩) (c ⟨i, ⟨1, by have := hn1 i; omega⟩⟩) :=
        c.toHom.map_rel (starForest_adj_center_leaf i ⟨0, hn1 i⟩)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · by_cases hb : b.val = 0
        · have hv : φ (i, b) = c ⟨i, 0⟩ := by dsimp [φ]; rw [if_pos hb]
          rw [hv]; exact (ConnectedComponent.mem_supp_iff _ _).mpr hiC
        · have hv : φ (i, b) = c ⟨i, ⟨1, by have := hn1 i; omega⟩⟩ := by dsimp [φ]; rw [if_neg hb]
          rw [hv, ConnectedComponent.mem_supp_iff]
          exact (ConnectedComponent.eq.mpr (hFle hadj).reachable.symm).trans hiC
      · by_cases hb : b.val = 0
        · have hv : φ (i, b) = c ⟨i, 0⟩ := by dsimp [φ]; rw [if_pos hb]
          rw [hv, ← F.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨c ⟨i, ⟨1, by have := hn1 i; omega⟩⟩, (mem_neighborFinset _ _ _).mpr hadj⟩
        · have hv : φ (i, b) = c ⟨i, ⟨1, by have := hn1 i; omega⟩⟩ := by dsimp [φ]; rw [if_neg hb]
          rw [hv, ← F.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨c ⟨i, 0⟩, (mem_neighborFinset _ _ _).mpr hadj.symm⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj] at h1
    dsimp only [Dom] at h1
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h1
    exact (Nat.le_div_iff_mul_le (by decide)).mpr h1
  have hpart : s = ∑ C : G.ConnectedComponent, (Finset.univ.filter (fun i : Fin s => compOf i = C)).card := by
    rw [← Finset.card_biUnion]
    · have : Finset.univ.biUnion (fun C : G.ConnectedComponent => Finset.univ.filter (fun i : Fin s => compOf i = C)) = Finset.univ := by
        ext i; simp
      rw [this, Finset.card_univ, Fintype.card_fin]
    · intro C₁ _ C₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro i h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hpart]; exact Finset.sum_le_sum (fun C _ => hcap C)
set_option maxHeartbeats 800000 in
theorem deg_le_two_nu_bound {N s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (n : Fin s → ℕ) (m : Fin t → ℕ) (hm : Antitone m)
    (hn1 : ∀ i, 1 ≤ n i) (hm1 : ∀ j, 1 ≤ m j) (hm0 : m ⟨0, ht⟩ = 2)
    (hdeg : ∀ v : Fin N, G.degree v ≤ 2)
    (hArr : Arrows G (starForest s n) (starForest t m)) :
    let nuTot := ∑ C : G.ConnectedComponent, C.supp.ncard / 2
    let OddCyc := Finset.univ.filter (fun C : G.ConnectedComponent => IsCycleComp G C ∧ Odd C.supp.ncard)
    let EvenPaths := Finset.univ.filter (fun C : G.ConnectedComponent => IsPathComp G C ∧ Odd C.supp.ncard)
    let q := (Finset.univ.filter (fun j : Fin t => m j = 2)).card
    s + t - 2 ≤ nuTot ∧
      (nuTot = s + t - 2 → s + q ≤ ∑ C ∈ EvenPaths ∪ OddCyc, C.supp.ncard / 2) := by
  intro nuTot OddCyc EvenPaths q
  let Rest := Finset.univ \ (EvenPaths ∪ OddCyc)
  have hdisj_EO : Disjoint EvenPaths OddCyc := by
    rw [Finset.disjoint_left]; intro C h1 h2
    exact not_path_and_cycle G C (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
  let L : List G.ConnectedComponent := EvenPaths.toList ++ OddCyc.toList ++ Rest.toList
  have hL_nodup : L.Nodup := by
    rw [List.nodup_append]; refine ⟨?_, Finset.nodup_toList _, fun C hC1 C' hC2 heq => ?_⟩
    · rw [List.nodup_append]; refine ⟨Finset.nodup_toList _, Finset.nodup_toList _, fun C hC1 C' hC2 heq => ?_⟩
      subst heq; exact Finset.disjoint_left.mp hdisj_EO (Finset.mem_toList.mp hC1) (Finset.mem_toList.mp hC2)
    · subst heq
      have h1 : C ∈ EvenPaths ∪ OddCyc := by
        rcases List.mem_append.mp hC1 with h | h
        · exact Finset.mem_union_left _ (Finset.mem_toList.mp h)
        · exact Finset.mem_union_right _ (Finset.mem_toList.mp h)
      exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hC2)).2 h1
  have hL_mem : ∀ C : G.ConnectedComponent, C ∈ L := fun C => by
    by_cases h1 : C ∈ EvenPaths
    · exact List.mem_append_left _ (List.mem_append_left _ (Finset.mem_toList.mpr h1))
    · by_cases h2 : C ∈ OddCyc
      · exact List.mem_append_left _ (List.mem_append_right _ (Finset.mem_toList.mpr h2))
      · exact List.mem_append_right _ (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          fun h => (Finset.mem_union.mp h).elim h1 h2⟩))
  have hlist_sum_eq : ∀ (xs : List G.ConnectedComponent) (g : G.ConnectedComponent → ℕ), xs.Nodup →
      ∑ C ∈ xs.toFinset, g C = (xs.map g).sum := by
    intro xs g hnd; induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      have hxnot : x ∉ xs.toFinset := by simpa [List.mem_toFinset] using hnd.1
      rw [List.toFinset_cons, Finset.sum_insert hxnot, List.map_cons, List.sum_cons, ih hnd.2]
  have hlist_map_le : ∀ (xs : List G.ConnectedComponent) (f g : G.ConnectedComponent → ℕ),
      (∀ C ∈ xs, f C ≤ g C) → (xs.map f).sum ≤ (xs.map g).sum := by
    intro xs f g hle; induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 := hle x List.mem_cons_self
      have h2 := ih (fun y hy => hle y (List.mem_cons_of_mem _ hy)); omega
  have hL_sum : (L.map (fun C => C.supp.ncard / 2)).sum = nuTot := by
    have htoF : L.toFinset = Finset.univ := by ext C; simp [hL_mem C]
    rw [← hlist_sum_eq L _ hL_nodup, htoF]
  have hsplit_color : ∀ (k : ℕ) (hk : k ≤ L.length) (a : ℕ)
      (ha : ∀ hlt : k < L.length, a ≤ L[k].supp.ncard / 2),
      ∃ R : SimpleGraph (Fin N), R ≤ G ∧
        (∑ C : G.ConnectedComponent, (Finset.univ.filter (fun v : Fin N => v ∈ C.supp ∧ 1 ≤ R.degree v)).card / 2) ≤
          ((L.take k).map (fun C => C.supp.ncard / 2)).sum + a ∧
        (∀ hlt : k < L.length, ¬ (IsCycleComp G L[k] ∧ Odd L[k].supp.ncard) →
          (∑ C : G.ConnectedComponent, (Finset.univ.filter (fun v : Fin N => v ∈ C.supp ∧ 1 ≤ (G \ R).degree v)).card / 2) ≤
            nuTot - (((L.take k).map (fun C => C.supp.ncard / 2)).sum + a)) ∧
        (∀ hlt : k < L.length,
          (∑ C : G.ConnectedComponent, (Finset.univ.filter (fun v : Fin N => v ∈ C.supp ∧ 1 ≤ (G \ R).degree v)).card / 2) ≤
            nuTot - (((L.take k).map (fun C => C.supp.ncard / 2)).sum + a) + 1) ∧
        (∀ hlt : k < L.length,
          (Finset.univ.filter (fun v : Fin N => 1 ≤ (G \ R).degree v)).card ≤
            2 * (nuTot - (((L.take k).map (fun C => C.supp.ncard / 2)).sum + a)) + 2 +
              ((L.drop (k + 1)).filter (fun C => C ∈ EvenPaths ∪ OddCyc)).length) := by
    intro k hk a ha
    have hcomp_R : ∀ C : G.ConnectedComponent,
        ∃ R_C : SimpleGraph (Fin N), R_C ≤ compSubgraph G {C} ∧
          (C ∈ L.take k → R_C = compSubgraph G {C}) ∧
          (∀ hlt : k < L.length, C = L[k] →
            (Finset.univ.filter (fun v : Fin N => 1 ≤ R_C.degree v)).card ≤ 2 * a + 1 ∧
            (Finset.univ.filter (fun v : Fin N => 1 ≤ (compSubgraph G {C} \ R_C).degree v)).card ≤
              C.supp.ncard - 2 * a + (if IsCycleComp G C then 1 else 0)) ∧
          (C ∈ L.drop (k + 1) → R_C = ⊥) := by
      intro C
      by_cases h1 : C ∈ L.take k
      · refine ⟨compSubgraph G {C}, le_rfl, fun _ => rfl, ?_, ?_⟩
        · intro hlt heq; exfalso
          obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem h1
          have h1' : L[i]'(by simp at hi; omega) = L[k] := by simpa [List.getElem_take] using hi_eq.trans heq
          have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hL_nodup)
            (a₁ := ⟨i, by simp at hi; omega⟩) (a₂ := ⟨k, hlt⟩) h1')
          simp at hi this; omega
        · intro h2; exfalso
          obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem h1
          obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem h2
          simp only [List.length_take, List.getElem_take] at hi hi_eq
          simp only [List.length_drop, List.getElem_drop] at hj hj_eq
          have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hL_nodup)
            (a₁ := ⟨i, by omega⟩) (a₂ := ⟨k + 1 + j, by omega⟩) (hi_eq.trans hj_eq.symm))
          simp at this; omega
      · by_cases h2 : ∃ hlt : k < L.length, C = L[k]
        · obtain ⟨hlt, rfl⟩ := h2
          obtain ⟨R_C, hle, hRni, hBni⟩ := comp_unified_split G hdeg L[k] a (ha hlt)
          refine ⟨R_C, hle, fun h => absurd h h1, fun _ _ => ⟨hRni, hBni⟩, fun h3 => ?_⟩
          exfalso; obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem h3
          simp only [List.length_drop, List.getElem_drop] at hj hj_eq
          have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hL_nodup)
            (a₁ := ⟨k + 1 + j, by omega⟩) (a₂ := ⟨k, hlt⟩) hj_eq)
          simp at this; omega
        · refine ⟨⊥, bot_le, fun h => absurd h h1, fun hlt heq => absurd ⟨hlt, heq⟩ h2, fun _ => rfl⟩
    choose RC hRC_le hRC_pre hRC_mid hRC_post using hcomp_R
    let R : SimpleGraph (Fin N) :=
      { Adj := fun x y => (RC (G.connectedComponentMk x)).Adj x y
        symm := ⟨fun x y h => by
          have hG : G.Adj x y := (hRC_le _ h).1
          have hcomp : G.connectedComponentMk y = G.connectedComponentMk x := ConnectedComponent.eq.mpr hG.reachable.symm
          rw [hcomp]; exact (RC _).adj_symm h⟩
        loopless := ⟨fun x h => (RC _).loopless.irrefl x h⟩ }
    have hRle : R ≤ G := fun x y h => (hRC_le _ h).1
    have hR_comp : ∀ C : G.ConnectedComponent,
        (Finset.univ.filter (fun v : Fin N => v ∈ C.supp ∧ 1 ≤ R.degree v)).card =
          (Finset.univ.filter (fun v : Fin N => 1 ≤ (RC C).degree v)).card := by
      intro C; congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hvC, hpos⟩
        rw [← R.card_neighborFinset_eq_degree] at hpos; rw [← (RC C).card_neighborFinset_eq_degree]
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        have hw' : (RC C).Adj v w := by
          have := (mem_neighborFinset _ _ _).mp hw
          dsimp [R] at this; rwa [(ConnectedComponent.mem_supp_iff _ _).mp hvC] at this
        exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset _ _ _).mpr hw'⟩
      · intro hpos
        rw [← (RC C).card_neighborFinset_eq_degree] at hpos
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        have hadj := (mem_neighborFinset _ _ _).mp hw
        have hvC : v ∈ C.supp := (ConnectedComponent.mem_supp_iff _ _).mpr (Finset.mem_singleton.mp (hRC_le C hadj).2)
        refine ⟨hvC, ?_⟩
        rw [← R.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset _ _ _).mpr (by dsimp [R]; rwa [(ConnectedComponent.mem_supp_iff _ _).mp hvC])⟩
    have hB_comp : ∀ C : G.ConnectedComponent,
        (Finset.univ.filter (fun v : Fin N => v ∈ C.supp ∧ 1 ≤ (G \ R).degree v)).card =
          (Finset.univ.filter (fun v : Fin N => 1 ≤ (compSubgraph G {C} \ RC C).degree v)).card := by
      intro C; congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hvC, hpos⟩
        rw [← (G \ R).card_neighborFinset_eq_degree] at hpos; rw [← (compSubgraph G {C} \ RC C).card_neighborFinset_eq_degree]
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        have hadj := (mem_neighborFinset _ _ _).mp hw
        have hvC' := (ConnectedComponent.mem_supp_iff _ _).mp hvC
        exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset _ _ _).mpr
          ⟨⟨hadj.1, Finset.mem_singleton.mpr hvC'⟩, fun h => hadj.2 (by dsimp [R]; rwa [hvC'])⟩⟩
      · intro hpos
        rw [← (compSubgraph G {C} \ RC C).card_neighborFinset_eq_degree] at hpos
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        have hadj := (mem_neighborFinset _ _ _).mp hw
        have hvC' : G.connectedComponentMk v = C := Finset.mem_singleton.mp hadj.1.2
        refine ⟨(ConnectedComponent.mem_supp_iff _ _).mpr hvC', ?_⟩
        rw [← (G \ R).card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset _ _ _).mpr ⟨hadj.1.1, fun h => hadj.2 (by dsimp [R] at h; rwa [hvC'] at h)⟩⟩
    have hsum_L : ∀ (g : G.ConnectedComponent → ℕ), ∑ C : G.ConnectedComponent, g C = (L.map g).sum := by
      intro g; have htoF : L.toFinset = Finset.univ := by ext C; simp [hL_mem C]
      rw [← htoF, hlist_sum_eq L g hL_nodup]
    have hni_le_card : ∀ (F : SimpleGraph (Fin N)) [DecidableRel F.Adj] (C : G.ConnectedComponent), F ≤ compSubgraph G {C} →
        (Finset.univ.filter (fun v : Fin N => 1 ≤ F.degree v)).card ≤ C.supp.ncard := by
      intro F _ C hFle
      have hsub : Finset.univ.filter (fun v : Fin N => 1 ≤ F.degree v) ⊆ C.supp.toFinset := by
        intro v hv; have hpos := (Finset.mem_filter.mp hv).2
        rw [← F.card_neighborFinset_eq_degree] at hpos
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        exact Set.mem_toFinset.mpr ((ConnectedComponent.mem_supp_iff _ _).mpr
          (Finset.mem_singleton.mp (hFle ((mem_neighborFinset _ _ _).mp hw)).2))
      have h1 := Finset.card_le_card hsub; rwa [← Set.ncard_eq_toFinset_card'] at h1
    have hR_le_nu : ∀ C : G.ConnectedComponent,
        (Finset.univ.filter (fun v : Fin N => v ∈ C.supp ∧ 1 ≤ R.degree v)).card / 2 ≤ C.supp.ncard / 2 :=
      fun C => by rw [hR_comp]; exact Nat.div_le_div_right (hni_le_card _ _ (hRC_le _))
    have hB_le_nu : ∀ C : G.ConnectedComponent,
        (Finset.univ.filter (fun v : Fin N => v ∈ C.supp ∧ 1 ≤ (G \ R).degree v)).card / 2 ≤ C.supp.ncard / 2 :=
      fun C => by rw [hB_comp]; exact Nat.div_le_div_right (hni_le_card _ _ sdiff_le)
    have hB_zero_pre : ∀ C ∈ L.take k,
        (Finset.univ.filter (fun v : Fin N => v ∈ C.supp ∧ 1 ≤ (G \ R).degree v)).card = 0 := by
      intro C hC; rw [hB_comp, hRC_pre C hC, Finset.card_eq_zero]
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rw [← (compSubgraph G {C} \ compSubgraph G {C}).card_neighborFinset_eq_degree,
          Finset.card_eq_zero.mpr (by ext w; simp)]; omega
    refine ⟨R, hRle, ?_, ?_, ?_, ?_⟩
    ·
      rw [hsum_L]
      by_cases hlt : k < L.length
      · have hL_split : L = L.take k ++ L[k] :: L.drop (k + 1) := by
          conv_lhs => rw [← List.take_append_drop k L, List.drop_eq_getElem_cons hlt]
        conv_lhs => rw [hL_split, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
        have h1 := hlist_map_le (L.take k) _ _ (fun C _ => hR_le_nu C)
        have h2 : (Finset.univ.filter (fun v : Fin N => v ∈ L[k].supp ∧ 1 ≤ R.degree v)).card / 2 ≤ a := by
          rw [hR_comp]; have := (hRC_mid L[k] hlt rfl).1; omega
        have h3 : ((L.drop (k + 1)).map (fun C => (Finset.univ.filter (fun v : Fin N => v ∈ C.supp ∧ 1 ≤ R.degree v)).card / 2)).sum = 0 := by
          refine List.sum_eq_zero (fun x hx => ?_)
          rcases List.mem_map.mp hx with ⟨C, hC, rfl⟩
          rw [hR_comp, hRC_post C hC]
          refine Nat.div_eq_of_lt ?_
          rw [Finset.card_eq_zero.mpr (by ext v; simp)]
          decide
        omega
      · have htake : L.take k = L := List.take_of_length_le (by omega)
        rw [htake]
        have h1 := hlist_map_le L _ _ (fun C _ => hR_le_nu C)
        omega
    ·
      intro hlt hnotOdd
      rw [hsum_L]
      have hL_split : L = L.take k ++ L[k] :: L.drop (k + 1) := by
        conv_lhs => rw [← List.take_append_drop k L, List.drop_eq_getElem_cons hlt]
      have hnu_split : nuTot = ((L.take k).map (fun C => C.supp.ncard / 2)).sum + L[k].supp.ncard / 2 +
          ((L.drop (k + 1)).map (fun C => C.supp.ncard / 2)).sum := by
        rw [← hL_sum]; conv_lhs => rw [hL_split, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
        omega
      conv_lhs => rw [hL_split, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      have h1 : ((L.take k).map (fun C => (Finset.univ.filter (fun v : Fin N => v ∈ C.supp ∧ 1 ≤ (G \ R).degree v)).card / 2)).sum = 0 := by
        refine List.sum_eq_zero (fun x hx => ?_)
        rcases List.mem_map.mp hx with ⟨C, hC, rfl⟩
        rw [hB_zero_pre C hC]; rfl
      have h2 : (Finset.univ.filter (fun v : Fin N => v ∈ L[k].supp ∧ 1 ≤ (G \ R).degree v)).card / 2 ≤
          L[k].supp.ncard / 2 - a := by
        rw [hB_comp]; have hB := (hRC_mid L[k] hlt rfl).2
        by_cases hCyc : IsCycleComp G L[k]
        · have hev : Even L[k].supp.ncard := Nat.not_odd_iff_even.mp (fun ho => hnotOdd ⟨hCyc, ho⟩)
          rw [if_pos hCyc] at hB; rcases hev with ⟨m, hm⟩; have := ha hlt; omega
        · rw [if_neg hCyc, add_zero] at hB; have := ha hlt; omega
      have h3 := hlist_map_le (L.drop (k + 1)) _ _ (fun C _ => hB_le_nu C)
      have := ha hlt; omega
    ·
      intro hlt
      rw [hsum_L]
      have hL_split : L = L.take k ++ L[k] :: L.drop (k + 1) := by
        conv_lhs => rw [← List.take_append_drop k L, List.drop_eq_getElem_cons hlt]
      have hnu_split : nuTot = ((L.take k).map (fun C => C.supp.ncard / 2)).sum + L[k].supp.ncard / 2 +
          ((L.drop (k + 1)).map (fun C => C.supp.ncard / 2)).sum := by
        rw [← hL_sum]; conv_lhs => rw [hL_split, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
        omega
      conv_lhs => rw [hL_split, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      have h1 : ((L.take k).map (fun C => (Finset.univ.filter (fun v : Fin N => v ∈ C.supp ∧ 1 ≤ (G \ R).degree v)).card / 2)).sum = 0 := by
        refine List.sum_eq_zero (fun x hx => ?_)
        rcases List.mem_map.mp hx with ⟨C, hC, rfl⟩
        rw [hB_zero_pre C hC]; rfl
      have h2 : (Finset.univ.filter (fun v : Fin N => v ∈ L[k].supp ∧ 1 ≤ (G \ R).degree v)).card / 2 ≤
          L[k].supp.ncard / 2 - a + 1 := by
        rw [hB_comp]; have hB := (hRC_mid L[k] hlt rfl).2; have := ha hlt; split_ifs at hB <;> omega
      have h3 := hlist_map_le (L.drop (k + 1)) _ _ (fun C _ => hB_le_nu C)
      have := ha hlt; omega
    ·
      intro hlt
      have hni_part : (Finset.univ.filter (fun v : Fin N => 1 ≤ (G \ R).degree v)).card ≤
          ∑ C : G.ConnectedComponent, (Finset.univ.filter (fun v : Fin N => v ∈ C.supp ∧ 1 ≤ (G \ R).degree v)).card := by
        have hsub : Finset.univ.filter (fun v : Fin N => 1 ≤ (G \ R).degree v) ⊆
            Finset.univ.biUnion (fun C : G.ConnectedComponent => Finset.univ.filter (fun v : Fin N => v ∈ C.supp ∧ 1 ≤ (G \ R).degree v)) := by
          intro v hv; exact Finset.mem_biUnion.mpr ⟨G.connectedComponentMk v, Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ConnectedComponent.mem_supp_iff _ _).mpr rfl, (Finset.mem_filter.mp hv).2⟩⟩
        exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
      refine le_trans hni_part ?_
      rw [hsum_L]
      have hL_split : L = L.take k ++ L[k] :: L.drop (k + 1) := by
        conv_lhs => rw [← List.take_append_drop k L, List.drop_eq_getElem_cons hlt]
      have hnu_split : nuTot = ((L.take k).map (fun C => C.supp.ncard / 2)).sum + L[k].supp.ncard / 2 +
          ((L.drop (k + 1)).map (fun C => C.supp.ncard / 2)).sum := by
        rw [← hL_sum]; conv_lhs => rw [hL_split, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
        omega
      conv_lhs => rw [hL_split, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      have h1 : ((L.take k).map (fun C => (Finset.univ.filter (fun v : Fin N => v ∈ C.supp ∧ 1 ≤ (G \ R).degree v)).card)).sum = 0 := by
        refine List.sum_eq_zero (fun x hx => ?_)
        rcases List.mem_map.mp hx with ⟨C, hC, rfl⟩
        rw [hB_comp, hRC_pre C hC]
        have h0 : (Finset.univ.filter (fun v : Fin N => 1 ≤ (compSubgraph G {C} \ compSubgraph G {C}).degree v)).card = 0 := by
          rw [Finset.card_eq_zero]; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rw [← (compSubgraph G {C} \ compSubgraph G {C}).card_neighborFinset_eq_degree, Finset.card_eq_zero.mpr (by ext w; simp)]; omega
        exact h0
      have h2 : (Finset.univ.filter (fun v : Fin N => v ∈ L[k].supp ∧ 1 ≤ (G \ R).degree v)).card ≤
          2 * (L[k].supp.ncard / 2 - a) + 2 := by
        rw [hB_comp]; have hB := (hRC_mid L[k] hlt rfl).2; have := ha hlt; split_ifs at hB <;> omega
      have h3 : ((L.drop (k + 1)).map (fun C => (Finset.univ.filter (fun v : Fin N => v ∈ C.supp ∧ 1 ≤ (G \ R).degree v)).card)).sum ≤
          2 * ((L.drop (k + 1)).map (fun C => C.supp.ncard / 2)).sum +
            ((L.drop (k + 1)).filter (fun C => C ∈ EvenPaths ∪ OddCyc)).length := by
        have hcard_le : ∀ C : G.ConnectedComponent, C.supp.ncard ≤ 2 * (C.supp.ncard / 2) + (if C ∈ EvenPaths ∪ OddCyc then 1 else 0) := by
          intro C
          by_cases hodd : Odd C.supp.ncard
          · have hmem : C ∈ EvenPaths ∪ OddCyc := by
              rcases deg_le_two_comp_path_or_cycle G hdeg C with hP | hCyc
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP, hodd⟩)
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCyc, hodd⟩)
            rw [if_pos hmem]; omega
          · have hev := Nat.not_odd_iff_even.mp hodd; rcases hev with ⟨r, hr⟩; omega
        have hsum_step : ∀ (xs : List G.ConnectedComponent),
            (xs.map (fun C => (Finset.univ.filter (fun v : Fin N => v ∈ C.supp ∧ 1 ≤ (G \ R).degree v)).card)).sum ≤
              2 * (xs.map (fun C => C.supp.ncard / 2)).sum + (xs.filter (fun C => decide (C ∈ EvenPaths ∪ OddCyc))).length := by
          intro xs; induction xs with
          | nil => simp
          | cons C xs ih =>
            simp only [List.map_cons, List.sum_cons, List.filter_cons]
            have hC1 : (Finset.univ.filter (fun v : Fin N => v ∈ C.supp ∧ 1 ≤ (G \ R).degree v)).card ≤ C.supp.ncard := by
              rw [hB_comp]; exact hni_le_card _ _ sdiff_le
            have hC2 := hcard_le C
            by_cases hmem : C ∈ EvenPaths ∪ OddCyc
            · rw [if_pos hmem] at hC2; rw [decide_eq_true hmem]; simp only [↓reduceIte, List.length_cons]; omega
            · rw [if_neg hmem] at hC2; rw [decide_eq_false hmem]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
        exact hsum_step (L.drop (k + 1))
      have := ha hlt; omega
  have hex_k : ∃ k : ℕ, k ≤ L.length ∧
      ((L.take k).map (fun C => C.supp.ncard / 2)).sum ≤ s - 1 ∧
      (∀ hlt : k < L.length, s ≤ ((L.take k).map (fun C => C.supp.ncard / 2)).sum + L[k].supp.ncard / 2) := by
    let P_idx := (Finset.range (L.length + 1)).filter (fun k => ((L.take k).map (fun C => C.supp.ncard / 2)).sum ≤ s - 1)
    have hP_ne : P_idx.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp⟩⟩
    let k0 := P_idx.max' hP_ne
    have hk0_mem := Finset.max'_mem P_idx hP_ne
    have hk0_le : k0 ≤ L.length := by have := Finset.mem_range.mp (Finset.mem_filter.mp hk0_mem).1; omega
    refine ⟨k0, hk0_le, (Finset.mem_filter.mp hk0_mem).2, fun hlt => ?_⟩
    by_contra hle; push Not at hle
    have hsucc : k0 + 1 ∈ P_idx := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      rw [List.take_succ_eq_append_getElem hlt, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      omega
    have := Finset.le_max' P_idx (k0 + 1) hsucc; omega
  obtain ⟨k, hk_le, hpre_le, hpre_max⟩ := hex_k
  let preSum := ((L.take k).map (fun C => C.supp.ncard / 2)).sum
  let a := s - 1 - preSum
  have ha_le : ∀ hlt : k < L.length, a ≤ L[k].supp.ncard / 2 := fun hlt => by have := hpre_max hlt; omega
  obtain ⟨R, hRle, hR_stars, hB_bip, hB_gen, hB_verts⟩ := hsplit_color k hk_le a ha_le
  have hpre_a : preSum + a = s - 1 := by dsimp [a]; omega
  have hnoRed : ¬ (starForest s n).IsContained R := fun hred => by
    have h1 := starForest_stars_le_sum_half_noniso G R hRle n hn1 hred
    change _ ≤ preSum + a at hR_stars; omega
  have hblue : (starForest t m).IsContained (G \ R) := (hArr R hRle).resolve_left hnoRed
  have hB_stars_raw := starForest_stars_le_sum_half_noniso G (G \ R) sdiff_le m hm1 hblue
  have hB_stars : t ≤ ∑ C : G.ConnectedComponent, (Finset.univ.filter (fun v : Fin N => v ∈ C.supp ∧ 1 ≤ (G \ R).degree v)).card / 2 := by
    convert hB_stars_raw using 1
    refine Finset.sum_congr rfl (fun C _ => congrArg (· / 2) (by
      congr 1; ext v; rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, ← SimpleGraph.card_neighborFinset_eq_degree]
      exact and_congr_right fun _ => iff_of_eq (congrArg (1 ≤ ·) (congrArg Finset.card (by ext w; rw [mem_neighborFinset, mem_neighborFinset])))))
  have hB_ni := starForest_noniso_card_le hm1 hblue
  have hsum_m : ∑ j : Fin t, (m j + 1) = 2 * t + q := by
    have hm2 : ∀ j, m j ≤ 2 := fun j => le_trans (hm (show (⟨0, ht⟩ : Fin t) ≤ j from Nat.zero_le _)) (le_of_eq hm0)
    have hterm : ∀ j : Fin t, m j + 1 = 2 + (if m j = 2 then 1 else 0) := fun j => by
      have := hm1 j; have := hm2 j; split_ifs <;> omega
    rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib, Finset.sum_boole]
    simp [q, mul_comm]
  have hk_lt : k < L.length := by
    by_contra hge
    have hk_eq : k = L.length := by omega
    have hpre_eq : preSum = nuTot := by change (List.map (fun C => C.supp.ncard / 2) (List.take k L)).sum = nuTot; rw [hk_eq, List.take_length, hL_sum]
    rcases hArr G le_rfl with hredG | hblueG
    · have h1_raw := starForest_stars_le_sum_half_noniso G G le_rfl n hn1 hredG
      have h1 : s ≤ ∑ C : G.ConnectedComponent, (Finset.univ.filter (fun v : Fin N => v ∈ C.supp ∧ 1 ≤ G.degree v)).card / 2 := by
        convert h1_raw using 1
        refine Finset.sum_congr rfl (fun C _ => congrArg (· / 2) (by
          congr 1; ext v; rw [Finset.mem_filter, Finset.mem_filter]
          simp only [Finset.mem_univ, true_and, ← SimpleGraph.card_neighborFinset_eq_degree]
          exact and_congr_right fun _ => iff_of_eq (congrArg (1 ≤ ·) (congrArg Finset.card (by ext w; rw [mem_neighborFinset, mem_neighborFinset])))))
      have h2 : ∑ C : G.ConnectedComponent, (Finset.univ.filter (fun v : Fin N => v ∈ C.supp ∧ 1 ≤ G.degree v)).card / 2 ≤ nuTot := by
        refine Finset.sum_le_sum (fun C _ => Nat.div_le_div_right ?_)
        have hsub : Finset.univ.filter (fun v : Fin N => v ∈ C.supp ∧ 1 ≤ G.degree v) ⊆ C.supp.toFinset := fun v hv =>
          Set.mem_toFinset.mpr (Finset.mem_filter.mp hv).2.1
        have hc := Finset.card_le_card hsub; rwa [← Set.ncard_eq_toFinset_card'] at hc
      change preSum ≤ s - 1 at hpre_le; omega
    · have h0 : ∀ v : Fin N, (G \ G).degree v ≤ 0 := fun v => by
        rw [← (G \ G).card_neighborFinset_eq_degree, Finset.card_eq_zero.mpr (by ext w; simp)]
      exact not_isContained_starForest_of_degree_le ht h0 (by omega) hblueG
  have hnu_ge_s : s ≤ nuTot := by
    have hL_split : L = L.take k ++ L[k] :: L.drop (k + 1) := by
      conv_lhs => rw [← List.take_append_drop k L, List.drop_eq_getElem_cons hk_lt]
    have hnu_split : nuTot = preSum + L[k].supp.ncard / 2 + ((L.drop (k + 1)).map (fun C => C.supp.ncard / 2)).sum := by
      rw [← hL_sum]; dsimp [preSum]; conv_lhs => rw [hL_split, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      omega
    have hLk := hpre_max hk_lt; change s ≤ preSum + L[k].supp.ncard / 2 at hLk; omega
  constructor
  · have hbg := hB_gen hk_lt; change _ ≤ nuTot - (preSum + a) + 1 at hbg; omega
  · intro hnu_eq
    have hLk_odd : IsCycleComp G L[k] ∧ Odd L[k].supp.ncard := by
      by_contra hnot; have hbb := hB_bip hk_lt hnot; change _ ≤ nuTot - (preSum + a) at hbb; omega
    have hq_le_drop : q ≤ ((L.drop (k + 1)).filter (fun C => C ∈ EvenPaths ∪ OddCyc)).length := by
      have hbv := hB_verts hk_lt; change _ ≤ 2 * (nuTot - (preSum + a)) + 2 + _ at hbv; omega
    let EO := EvenPaths.toList ++ OddCyc.toList
    have hEO_len : EO.length = EvenPaths.toList.length + OddCyc.toList.length := List.length_append
    have hL_eq : L = EO ++ Rest.toList := rfl
    have hL_len : L.length = EO.length + Rest.toList.length := by rw [hL_eq, List.length_append]
    have hEO_sum : (EO.map (fun C => C.supp.ncard / 2)).sum = ∑ C ∈ EvenPaths ∪ OddCyc, C.supp.ncard / 2 := by
      have hEO_nd : EO.Nodup := List.nodup_append.mpr ⟨Finset.nodup_toList _, Finset.nodup_toList _,
        fun C h1 C' h2 heq => by subst heq; exact Finset.disjoint_left.mp hdisj_EO (Finset.mem_toList.mp h1) (Finset.mem_toList.mp h2)⟩
      have hEO_toF : EO.toFinset = EvenPaths ∪ OddCyc := by ext C; simp [EO]
      rw [← hEO_toF, hlist_sum_eq EO _ hEO_nd]
    have hk_lt_EO : k < EO.length := by
      by_contra hge
      have hmem_R : L[k] ∈ Rest.toList := by
        have : L[k] = Rest.toList[k - EO.length]'(by omega) := by
          simp only [hL_eq]; rw [List.getElem_append_right (by omega)]
        rw [this]; exact List.getElem_mem _
      exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hmem_R)).2
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLk_odd⟩))
    have htake_eq : L.take k = EO.take k := by
      rw [hL_eq, List.take_append_of_le_length (by omega)]
    have hdrop_filter : (L.drop (k + 1)).filter (fun C => C ∈ EvenPaths ∪ OddCyc) = EO.drop (k + 1) := by
      rw [hL_eq, List.drop_append_of_le_length (by omega), List.filter_append]
      have h1 : (EO.drop (k + 1)).filter (fun C => decide (C ∈ EvenPaths ∪ OddCyc)) = EO.drop (k + 1) := by
        refine List.filter_eq_self.mpr (fun C hC => decide_eq_true ?_)
        rcases List.mem_append.mp (List.mem_of_mem_drop hC) with h | h
        · exact Finset.mem_union_left _ (Finset.mem_toList.mp h)
        · exact Finset.mem_union_right _ (Finset.mem_toList.mp h)
      have h2 : Rest.toList.filter (fun C => decide (C ∈ EvenPaths ∪ OddCyc)) = [] := by
        refine List.filter_eq_nil_iff.mpr (fun C hC => ?_)
        simp [(Finset.mem_sdiff.mp (Finset.mem_toList.mp hC)).2]
      rw [h1, h2, List.append_nil]
    have hEO_split : EO = EO.take k ++ L[k] :: EO.drop (k + 1) := by
      have hLk_eq : L[k] = EO[k]'hk_lt_EO := by simp only [hL_eq]; rw [List.getElem_append_left hk_lt_EO]
      rw [hLk_eq]; conv_lhs => rw [← List.take_append_drop k EO, List.drop_eq_getElem_cons hk_lt_EO]
    have hdrop_ge : (EO.drop (k + 1)).length ≤ ((EO.drop (k + 1)).map (fun C => C.supp.ncard / 2)).sum := by
      have hall_odd : ∀ C ∈ EO.drop (k + 1), 1 ≤ C.supp.ncard / 2 := by
        intro C hC
        have hLk_in_O : L[k] ∈ OddCyc.toList := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLk_odd⟩)
        have hk_ge_E : EvenPaths.toList.length ≤ k := by
          by_contra hltE
          have hmemE : L[k] ∈ EvenPaths.toList := by
            have : L[k] = EvenPaths.toList[k]'(by omega) := by
              simp only [hL_eq, EO]; rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
            rw [this]; exact List.getElem_mem _
          exact Finset.disjoint_left.mp hdisj_EO (Finset.mem_toList.mp hmemE) (Finset.mem_toList.mp hLk_in_O)
        have hC_in_O : C ∈ OddCyc.toList := by
          have : EO.drop (k + 1) = OddCyc.toList.drop (k + 1 - EvenPaths.toList.length) := by
            dsimp [EO]; rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
          rw [this] at hC; exact List.mem_of_mem_drop hC
        have hCyc := (Finset.mem_filter.mp (Finset.mem_toList.mp hC_in_O)).2.1
        have := hCyc.1; omega
      have hlen : ∀ (xs : List G.ConnectedComponent), (∀ C ∈ xs, 1 ≤ C.supp.ncard / 2) →
          xs.length ≤ (xs.map (fun C => C.supp.ncard / 2)).sum := by
        intro xs; induction xs with
        | nil => intro _; simp
        | cons x xs ih => intro h; simp only [List.length_cons, List.map_cons, List.sum_cons]
                          have h1 := h x List.mem_cons_self; have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)); omega
      exact hlen _ hall_odd
    rw [← hEO_sum]; conv_rhs => rw [hEO_split, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    rw [hdrop_filter] at hq_le_drop
    have hpre_eq : ((EO.take k).map (fun C => C.supp.ncard / 2)).sum = preSum := by dsimp [preSum]; rw [htake_eq]
    have hLk_ge := hpre_max hk_lt
    change s ≤ preSum + L[k].supp.ncard / 2 at hLk_ge
    omega
theorem erdos_561_universal_D2_deg_le_two {N s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (n : Fin s → ℕ) (m : Fin t → ℕ) (hn : Antitone n) (hm : Antitone m)
    (hn1 : ∀ i, 1 ≤ n i) (hm1 : ∀ j, 1 ≤ m j)
    (hn0 : n ⟨0, hs⟩ = 2) (hm0 : m ⟨0, ht⟩ = 2)
    (hdeg : ∀ v : Fin N, G.degree v ≤ 2)
    (hArr : Arrows G (starForest s n) (starForest t m)) :
    targetL s t n m 0 ≤ G.edgeSet.ncard := by
  suffices hWLOG : ∀ {s' t' : ℕ} (hs' : 1 ≤ s') (ht' : 1 ≤ t')
      (n' : Fin s' → ℕ) (m' : Fin t' → ℕ), Antitone n' → Antitone m' →
      (∀ i, 1 ≤ n' i) → (∀ j, 1 ≤ m' j) → n' ⟨0, hs'⟩ = 2 → m' ⟨0, ht'⟩ = 2 →
      (Finset.univ.filter (fun i : Fin s' => n' i = 2)).card + t' ≤
        (Finset.univ.filter (fun j : Fin t' => m' j = 2)).card + s' →
      Arrows G (starForest s' n') (starForest t' m') →
      targetL s' t' n' m' 0 ≤ G.edgeSet.ncard by
    by_cases hle : (Finset.univ.filter (fun i : Fin s => n i = 2)).card + t ≤
        (Finset.univ.filter (fun j : Fin t => m j = 2)).card + s
    · exact hWLOG hs ht n m hn hm hn1 hm1 hn0 hm0 hle hArr
    · rw [targetL_zero_swap hs ht n m]
      exact hWLOG ht hs m n hm hn hm1 hn1 hm0 hn0 (by omega) (arrows_symm hArr)
  intro s' t' hs' ht' n' m' hn' hm' hn1' hm1' hn0' hm0' hbal hArr'
  rw [targetL_D2_formula hs' ht' n' m' hn' hm' hn1' hm1' hn0' hm0']
  set p := (Finset.univ.filter (fun i : Fin s' => n' i = 2)).card
  set q := (Finset.univ.filter (fun j : Fin t' => m' j = 2)).card
  set OddCyc := Finset.univ.filter (fun C : G.ConnectedComponent => IsCycleComp G C ∧ Odd C.supp.ncard)
  set EvenPaths := Finset.univ.filter (fun C : G.ConnectedComponent => IsPathComp G C ∧ Odd C.supp.ncard)
  set OddPaths := Finset.univ.filter (fun C : G.ConnectedComponent => IsPathComp G C ∧ Even C.supp.ncard)
  set nuTot := ∑ C : G.ConnectedComponent, C.supp.ncard / 2
  have hp1 : 1 ≤ p := Finset.card_pos.mpr ⟨⟨0, hs'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn0'⟩⟩
  have hq1 : 1 ≤ q := Finset.card_pos.mpr ⟨⟨0, ht'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm0'⟩⟩
  have hOddCyc_eq : OddCyc = Finset.univ.filter (fun C : G.ConnectedComponent => IsOddDRegComp G 2 C) := by
    ext C; simp only [Finset.mem_filter, Finset.mem_univ, true_and, OddCyc]
    exact (isOddDRegComp_two_iff G hdeg C).symm
  have hr_ge : p + q - 1 ≤ OddCyc.card := by
    rw [hOddCyc_eq]; convert deg_le_two_oddCycles_ge hs' ht' G n' m' hn0' hm0' (fun v => by convert hdeg v) hArr'
  have hb2 : 2 * s' + p + 3 * (q - 1) + OddPaths.card ≤ G.edgeSet.ncard :=
    deg_le_two_p5_blue_bound hs' ht' G n' m' hn' hn1' hn0' hm0' hdeg hArr'
  obtain ⟨hnu_ge, hnu_eq_cond⟩ := deg_le_two_nu_bound hs' ht' G n' m' hm' hn1' hm1' hm0' hdeg hArr'
  have hident : G.edgeSet.ncard + OddPaths.card = 2 * nuTot + OddCyc.card := by
    have hG_edges : G.edgeSet.ncard = ∑ C : G.ConnectedComponent, (compEdgeFinset G C).card := by
      have hEq : (compSubgraph G Finset.univ).edgeSet = G.edgeSet := by
        ext e; induction e using Sym2.ind with | _ u v => simp [compSubgraph]
      rw [← hEq, compSubgraph_edgeSet_ncard]
    rw [hG_edges]
    have hO : OddPaths.card = ∑ C : G.ConnectedComponent, (if IsPathComp G C ∧ Even C.supp.ncard then 1 else 0) := by
      simp [OddPaths]
    have hR : OddCyc.card = ∑ C : G.ConnectedComponent, (if IsCycleComp G C ∧ Odd C.supp.ncard then 1 else 0) := by
      simp [OddCyc]
    rw [hO, hR, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun C _ => comp_edge_nu_identity G hdeg C)
  have hmax : max (p + t') (q + s') = q + s' := max_eq_right hbal
  rw [hmax]
  change s' + t' - 2 ≤ nuTot at hnu_ge
  by_cases hnu_gt : s' + t' - 1 ≤ nuTot
  · omega
  · have hnu_eq : nuTot = s' + t' - 2 := by omega
    have hEO_ge : s' + q ≤ ∑ C ∈ EvenPaths ∪ OddCyc, C.supp.ncard / 2 := hnu_eq_cond hnu_eq
    have hdisj : Disjoint OddPaths (EvenPaths ∪ OddCyc) := by
      rw [Finset.disjoint_left]; intro C h1 h2
      have hP := (Finset.mem_filter.mp h1).2
      rcases Finset.mem_union.mp h2 with hE | hO
      · exact (Nat.not_odd_iff_even.mpr hP.2) (Finset.mem_filter.mp hE).2.2
      · exact not_path_and_cycle G C hP.1 (Finset.mem_filter.mp hO).2.1
    have hO_nu : OddPaths.card ≤ ∑ C ∈ OddPaths, C.supp.ncard / 2 := by
      calc OddPaths.card = ∑ _C ∈ OddPaths, 1 := by simp
        _ ≤ ∑ C ∈ OddPaths, C.supp.ncard / 2 := Finset.sum_le_sum (fun C hC => by
            have hev := (Finset.mem_filter.mp hC).2.2
            obtain ⟨v, hv⟩ := C.exists_rep
            have hpos : 1 ≤ C.supp.ncard := Set.ncard_pos (Set.toFinite _) |>.mpr ⟨v, (ConnectedComponent.mem_supp_iff _ _).mpr hv⟩
            rcases hev with ⟨r, hr⟩; omega)
    have htot_le : (∑ C ∈ OddPaths, C.supp.ncard / 2) + (∑ C ∈ EvenPaths ∪ OddCyc, C.supp.ncard / 2) ≤ nuTot := by
      rw [← Finset.sum_union hdisj]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hp_le : p ≤ s' := le_trans (Finset.card_le_card (Finset.subset_univ _)) (by simp)
    have hq_le : q ≤ t' := le_trans (Finset.card_le_card (Finset.subset_univ _)) (by simp)
    omega
end UniversalD2
end Erdos561
end Mod18
section Mod19
namespace Erdos561
open SimpleGraph Finset
section UniversalMatching
lemma le_matchingNum_of_isContained_starForest {N s : ℕ} {R : SimpleGraph (Fin N)}
    {n : Fin s → ℕ} (hn1 : ∀ i, 1 ≤ n i) (h : (starForest s n).IsContained R) :
    s ≤ matchingNum R := by
  exact le_matchingNum_of_hasMatchingOfSize (exists_matching_of_isContained_starForest hn1 h)
lemma matchingNum_cover_union_comp_le {N : ℕ} (G R : SimpleGraph (Fin N))
    (A U : Finset (Fin N))
    (S : Finset ((⊤ : G.Subgraph).deleteVerts (A : Set (Fin N))).coe.ConnectedComponent)
    (hRle : R ≤ G)
    (hR_supp : ∀ u v : Fin N, R.Adj u v →
      u ∈ U ∨ v ∈ U ∨
      ∃ (hu : u ∉ A) (_hv : v ∉ A),
        ((⊤ : G.Subgraph).deleteVerts (A : Set (Fin N))).coe.connectedComponentMk
          ⟨u, ⟨Set.mem_univ _, hu⟩⟩ ∈ S) :
    matchingNum R ≤ U.card + ∑ C ∈ S, C.supp.ncard / 2 := by
  classical
  obtain ⟨M, hMR, deg, card⟩ := hasMatchingOfSize_matchingNum R
  rw [← card]
  exact matching_card_le_cover_add_components G M (hMR.trans hRle) deg A U S
    (fun u v edge => hR_supp u v (hMR edge))
lemma matchingNum_le_card_of_vertexCover {N : ℕ} (R : SimpleGraph (Fin N)) (S : Finset (Fin N))
    (hcov : ∀ u v : Fin N, R.Adj u v → u ∈ S ∨ v ∈ S) :
    matchingNum R ≤ S.card := by
  have h := matchingNum_cover_union_comp_le R R S S ∅ le_rfl (fun u v huv => (hcov u v huv).elim Or.inl (fun hv => Or.inr (Or.inl hv)))
  simpa using h
open Classical in
lemma matchingNum_sdiff_cover_le {N : ℕ} (G B : SimpleGraph (Fin N))
    (A A₁ : Finset (Fin N)) (hBle : B ≤ G)
    (havoid : ∀ u v : Fin N, B.Adj u v → u ∉ A₁ ∧ v ∉ A₁) :
    matchingNum B ≤ (A \ A₁).card +
      ∑ C : ((⊤ : G.Subgraph).deleteVerts (A : Set (Fin N))).coe.ConnectedComponent, C.supp.ncard / 2 := by
  refine matchingNum_cover_union_comp_le G B A (A \ A₁) Finset.univ hBle (fun u v huv => ?_)
  by_cases hu : u ∈ A
  · exact Or.inl (Finset.mem_sdiff.mpr ⟨hu, (havoid u v huv).1⟩)
  · by_cases hv : v ∈ A
    · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hv, (havoid u v huv).2⟩))
    · exact Or.inr (Or.inr ⟨hu, hv, Finset.mem_univ _⟩)
open Classical in
lemma arrows_component_split {N s t : ℕ} {G : SimpleGraph (Fin N)} {n : Fin s → ℕ} {m : Fin t → ℕ}
    (hn : ∀ i, 1 ≤ n i) (hm : ∀ j, 1 ≤ m j) (arrow : Arrows G (starForest s n) (starForest t m))
    (A U : Finset (Fin N)) (S : Finset ((⊤ : G.Subgraph).deleteVerts (A : Set _)).coe.ConnectedComponent) :
    s ≤ U.card + ∑ C ∈ S, C.supp.ncard / 2 ∨
    t ≤ (A \ U).card + ∑ C ∈ Finset.univ \ S, C.supp.ncard / 2 := by
  classical
  let H := ((⊤ : G.Subgraph).deleteVerts (A : Set _)).coe
  let selected (v : Fin N) := ∃ hv : v ∉ A, H.connectedComponentMk ⟨v, ⟨trivial, hv⟩⟩ ∈ S
  let R : SimpleGraph (Fin N) :=
    { Adj := fun u v => G.Adj u v ∧ (u ∈ U ∨ v ∈ U ∨ selected u ∧ selected v)
      symm := ⟨by
        rintro u v ⟨edge, hu | hv | hs⟩
        · exact ⟨edge.symm, Or.inr (Or.inl hu)⟩
        · exact ⟨edge.symm, Or.inl hv⟩
        · exact ⟨edge.symm, Or.inr (Or.inr hs.symm)⟩⟩
      loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩ }
  have sub : R ≤ G := fun _ _ h => h.1
  rcases arrow R sub with red | blue
  · left
    apply (le_matchingNum_of_isContained_starForest hn red).trans
    apply matchingNum_cover_union_comp_le G R A U S sub
    rintro u v ⟨_, hu | hv | ⟨⟨hu, hS⟩, ⟨hv, _⟩⟩⟩
    · exact Or.inl hu
    · exact Or.inr (Or.inl hv)
    · exact Or.inr (Or.inr ⟨hu, hv, hS⟩)
  · right
    apply (le_matchingNum_of_isContained_starForest hm blue).trans
    apply matchingNum_cover_union_comp_le G (G \ R) A (A \ U) (Finset.univ \ S) sdiff_le
    intro u v edge
    by_cases hu : u ∈ A
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨hu, fun h => edge.2 ⟨edge.1, Or.inl h⟩⟩)
    by_cases hv : v ∈ A
    · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hv, fun h => edge.2 ⟨edge.1, Or.inr (Or.inl h)⟩⟩))
    have adj : H.Adj ⟨u, ⟨trivial, hu⟩⟩ ⟨v, ⟨trivial, hv⟩⟩ := ⟨⟨trivial, hu⟩, ⟨trivial, hv⟩, edge.1⟩
    refine Or.inr (Or.inr ⟨hu, hv, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => ?_⟩⟩)
    exact edge.2 ⟨edge.1, Or.inr (Or.inr ⟨⟨hu, h⟩, ⟨hv, (ConnectedComponent.eq.mpr adj.reachable) ▸ h⟩⟩)⟩
theorem matchingNum_ge_of_arrows {N s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (G : SimpleGraph (Fin N)) (n : Fin s → ℕ) (m : Fin t → ℕ)
    (hn1 : ∀ i, 1 ≤ n i) (hm1 : ∀ j, 1 ≤ m j)
    (hsum : ∀ k' : ℕ, 1 ≤ k' → k' ≤ s - 1 → k' + t - 1 + (k' + t - 1) / (k' + 1) ≤ ∑ j : Fin t, m j)
    (hArr : Arrows G (starForest s n) (starForest t m)) :
    s + t - 1 ≤ matchingNum G := by
  classical
  by_contra hlt; push Not at hlt
  have hnu_le : matchingNum G ≤ s + t - 2 := by omega
  obtain ⟨A, hA⟩ := exists_tutte_berge_barrier G
  have htb := tutte_berge_component_sum G A hA
  let G_A := ((⊤ : G.Subgraph).deleteVerts (A : Set (Fin N))).coe
  by_cases hA_big : s - 1 ≤ A.card
  · obtain ⟨A₁, hA₁_sub, hA₁_card⟩ := Finset.exists_subset_card_eq hA_big
    have split := arrows_component_split hn1 hm1 hArr A A₁ ∅
    simp only [Finset.sum_empty, Nat.add_zero, Finset.sdiff_empty] at split
    change s ≤ A₁.card ∨ t ≤ (A \ A₁).card + ∑ C : G_A.ConnectedComponent, C.supp.ncard / 2 at split
    have count := Finset.card_sdiff_add_card_eq_card hA₁_sub
    change (∑ C : G_A.ConnectedComponent, C.supp.ncard / 2) + A.card = matchingNum G at htb
    omega
  push Not at hA_big
  let k : ℕ := s - 1 - A.card
  have hk_pos : 1 ≤ k := by omega
  let w : G_A.ConnectedComponent → ℕ := fun C => C.supp.ncard / 2
  let Cand : Finset (Finset G_A.ConnectedComponent) :=
    (Finset.univ : Finset G_A.ConnectedComponent).powerset.filter (fun S => ∑ C ∈ S, w C ≤ k)
  have hCand_ne : Cand.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp⟩⟩
  obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image Cand (fun S => ∑ C ∈ S, w C) hCand_ne
  have hSw_le : ∑ C ∈ S, w C ≤ k := (Finset.mem_filter.mp hS_mem).2
  let k' : ℕ := k - ∑ C ∈ S, w C
  have hsum_split : (∑ C ∈ Finset.univ \ S, w C) + (∑ C ∈ S, w C) = ∑ C : G_A.ConnectedComponent, w C :=
    Finset.sum_sdiff (Finset.subset_univ S)
  have outside : t ≤ ∑ C ∈ Finset.univ \ S, w C := by
    have split := arrows_component_split hn1 hm1 hArr A A S
    simp only [Finset.sdiff_self, Finset.card_empty, zero_add] at split
    change s ≤ A.card + ∑ C ∈ S, w C ∨ t ≤ ∑ C ∈ Finset.univ \ S, w C at split
    omega
  change (∑ C : G_A.ConnectedComponent, w C) + A.card = matchingNum G at htb
  have hk'_pos : 1 ≤ k' := by omega
  have hk'_le : k' ≤ s - 1 := by omega
  let Rem : Finset G_A.ConnectedComponent := (Finset.univ \ S).filter (fun C => 1 ≤ w C)
  have hRem_ge : ∀ C ∈ Rem, k' + 1 ≤ w C := by
    intro C hC
    have hC_notS : C ∉ S := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hC).1).2
    by_contra hlt'; push Not at hlt'
    have hins_mem : insert C S ∈ Cand := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      rw [Finset.sum_insert hC_notS]; omega
    have hmax := hS_max (insert C S) hins_mem
    rw [Finset.sum_insert hC_notS] at hmax
    have h1 := (Finset.mem_filter.mp hC).2
    omega
  have hRem_sum : ∑ C ∈ Rem, w C ≤ k' + t - 1 := by
    have h1 : ∑ C ∈ Rem, w C ≤ ∑ C ∈ Finset.univ \ S, w C :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    change (∑ C : G_A.ConnectedComponent, w C) + A.card = matchingNum G at htb
    omega
  have hRem_card : Rem.card ≤ (k' + t - 1) / (k' + 1) := by
    have hmul : Rem.card * (k' + 1) ≤ ∑ C ∈ Rem, w C := by
      calc Rem.card * (k' + 1) = ∑ _C ∈ Rem, (k' + 1) := by simp
        _ ≤ ∑ C ∈ Rem, w C := Finset.sum_le_sum hRem_ge
    exact Nat.le_div_iff_mul_le (by omega) |>.mpr (le_trans hmul hRem_sum)
  let V_rem : Finset (Fin N) := Rem.biUnion (fun C => C.supp.toFinset.image Subtype.val)
  have hVrem_card : V_rem.card ≤ 2 * (k' + t - 1) + Rem.card := by
    have h1 : V_rem.card ≤ ∑ C ∈ Rem, (C.supp.toFinset.image Subtype.val).card := Finset.card_biUnion_le
    have h2 : ∑ C ∈ Rem, (C.supp.toFinset.image Subtype.val).card ≤ ∑ C ∈ Rem, (2 * w C + 1) := by
      refine Finset.sum_le_sum (fun C _ => ?_)
      have h3 := Finset.card_image_le (f := Subtype.val) (s := C.supp.toFinset)
      rw [← Set.ncard_eq_toFinset_card'] at h3
      dsimp only [w]; omega
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one] at h2
    omega
  let u_sz : ℕ := min k' V_rem.card
  obtain ⟨U_peel, hU_sub, hU_card⟩ := Finset.exists_subset_card_eq (show u_sz ≤ V_rem.card from min_le_right _ _)
  let U : Finset (Fin N) := A ∪ U_peel
  let R : SimpleGraph (Fin N) :=
    { Adj := fun u v => G.Adj u v ∧ (u ∈ U ∨ v ∈ U ∨
        ∃ (hu : u ∉ A), G_A.connectedComponentMk ⟨u, ⟨Set.mem_univ _, hu⟩⟩ ∈ S)
      symm := ⟨fun u v ⟨h, hcond⟩ => ⟨h.symm, by
        rcases hcond with hu | hv | ⟨hu, hS⟩
        · exact Or.inr (Or.inl hu)
        · exact Or.inl hv
        · by_cases hv : v ∈ A
          · exact Or.inl (Finset.mem_union_left _ hv)
          · right; right; refine ⟨hv, ?_⟩
            have hGA : G_A.Adj ⟨u, ⟨Set.mem_univ _, hu⟩⟩ ⟨v, ⟨Set.mem_univ _, hv⟩⟩ := ⟨by simp [hu], by simp [hv], h⟩
            rwa [ConnectedComponent.eq.mpr hGA.reachable.symm]⟩⟩
      loopless := ⟨fun u ⟨h, _⟩ => G.loopless.irrefl u h⟩ }
  have hRle : R ≤ G := fun _ _ h => h.1
  rcases hArr R hRle with hred | hblue
  · have h1 := le_matchingNum_of_isContained_starForest hn1 hred
    have h2 := matchingNum_cover_union_comp_le G R A U S hRle (fun u v h => by
      rcases h.2 with hu | hv | ⟨hu, hS⟩
      · exact Or.inl hu
      · exact Or.inr (Or.inl hv)
      · by_cases hv : v ∈ A
        · exact Or.inr (Or.inl (Finset.mem_union_left _ hv))
        · exact Or.inr (Or.inr ⟨hu, hv, hS⟩))
    have hU_le : U.card ≤ A.card + k' := by
      have h1 := Finset.card_union_le A U_peel
      have h2' : u_sz ≤ k' := min_le_left _ _
      change U.card ≤ A.card + U_peel.card at h1; omega
    change matchingNum R ≤ U.card + ∑ C ∈ S, w C at h2
    change s ≤ matchingNum R at h1
    omega
  · have h1 := starForest_noniso_card_le hm1 hblue
    have hsub : Finset.univ.filter (fun v : Fin N => 1 ≤ (G \ R).degree v) ⊆ V_rem \ U_peel := by
      intro v hv
      have hpos := (Finset.mem_filter.mp hv).2
      rw [← (G \ R).card_neighborFinset_eq_degree] at hpos
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
      have hadj := (mem_neighborFinset _ _ _).mp hz
      have hv_notU : v ∉ U := fun h => hadj.2 ⟨hadj.1, Or.inl h⟩
      have hz_notU : z ∉ U := fun h => hadj.2 ⟨hadj.1, Or.inr (Or.inl h)⟩
      have hv_notA : v ∉ A := fun h => hv_notU (Finset.mem_union_left _ h)
      have hz_notA : z ∉ A := fun h => hz_notU (Finset.mem_union_left _ h)
      have hv_notP : v ∉ U_peel := fun h => hv_notU (Finset.mem_union_right _ h)
      let vV : ((⊤ : G.Subgraph).deleteVerts (A : Set (Fin N))).verts := ⟨v, ⟨Set.mem_univ _, hv_notA⟩⟩
      let zV : ((⊤ : G.Subgraph).deleteVerts (A : Set (Fin N))).verts := ⟨z, ⟨Set.mem_univ _, hz_notA⟩⟩
      let Cv := G_A.connectedComponentMk vV
      have hCv_notS : Cv ∉ S := fun hS => hadj.2 ⟨hadj.1, Or.inr (Or.inr ⟨hv_notA, hS⟩)⟩
      have hGA_vz : G_A.Adj vV zV := ⟨vV.2, zV.2, hadj.1⟩
      have hCv_ge2 : 2 ≤ Cv.supp.ncard := by
        have hpair : ({vV, zV} : Finset ((⊤ : G.Subgraph).deleteVerts (A : Set (Fin N))).verts) ⊆ Cv.supp.toFinset := by
          intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [Set.mem_toFinset, ConnectedComponent.mem_supp_iff]
          rcases hx with rfl | rfl
          · rfl
          · exact ConnectedComponent.eq.mpr hGA_vz.reachable.symm
        have hne : vV ≠ zV := fun h => G.ne_of_adj hadj.1 (congrArg Subtype.val h)
        have hle := Finset.card_le_card hpair
        rw [Finset.card_pair hne, ← Set.ncard_eq_toFinset_card'] at hle; exact hle
      have hCv_in_Rem : Cv ∈ Rem :=
        Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hCv_notS⟩, by dsimp only [w]; omega⟩
      have hv_in_Vrem : v ∈ V_rem := Finset.mem_biUnion.mpr ⟨Cv, hCv_in_Rem,
        Finset.mem_image.mpr ⟨vV, Set.mem_toFinset.mpr (by rw [ConnectedComponent.mem_supp_iff]), rfl⟩⟩
      exact Finset.mem_sdiff.mpr ⟨hv_in_Vrem, hv_notP⟩
    have hle := Finset.card_le_card hsub
    have hdiff := Finset.card_sdiff_add_card_eq_card hU_sub
    have hsum_m : ∑ j : Fin t, (m j + 1) = (∑ j : Fin t, m j) + t := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    have hthresh := hsum k' hk'_pos hk'_le
    omega
end UniversalMatching
end Erdos561
end Mod19
section Mod20
namespace Erdos561
open SimpleGraph Finset
section Domination
open Classical
def IsDomSet {N : ℕ} (G : SimpleGraph (Fin N)) (K Q : Finset (Fin N)) : Prop :=
  Q ⊆ K ∧ ∀ v ∈ K, v ∈ Q ∨ ∃ u ∈ Q, G.Adj u v
noncomputable def degIn {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N)) (v : Fin N) : ℕ :=
  (K.filter (fun w => G.Adj v w)).card
noncomputable def nbrIn {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N)) (v : Fin N) : Finset (Fin N) :=
  K.filter (fun w => G.Adj v w)
lemma degIn_eq_card_nbrIn {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N)) (v : Fin N) :
    degIn G K v = (nbrIn G K v).card := rfl
lemma nbrIn_subset {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N)) (v : Fin N) :
    nbrIn G K v ⊆ K := Finset.filter_subset _ _
lemma notMem_nbrIn_self {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N)) (v : Fin N) :
    v ∉ nbrIn G K v := fun h => G.loopless.irrefl v (Finset.mem_filter.mp h).2
lemma isDomSet_self {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N)) :
    IsDomSet G K K := ⟨Finset.Subset.rfl, fun _ hv => Or.inl hv⟩
noncomputable def domNumOn {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N)) : ℕ :=
  ((K.powerset.filter (fun Q => IsDomSet G K Q)).image Finset.card).min'
    (Finset.image_nonempty.mpr ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, isDomSet_self G K⟩⟩)
lemma exists_min_domSet {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N)) :
    ∃ Q : Finset (Fin N), IsDomSet G K Q ∧ Q.card = domNumOn G K := by
  have hmem := Finset.min'_mem ((K.powerset.filter (fun Q => IsDomSet G K Q)).image Finset.card)
    (Finset.image_nonempty.mpr ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, isDomSet_self G K⟩⟩)
  rcases Finset.mem_image.mp hmem with ⟨Q, hQ, hcard⟩
  exact ⟨Q, (Finset.mem_filter.mp hQ).2, hcard⟩
lemma domNumOn_le_of_isDomSet {N : ℕ} (G : SimpleGraph (Fin N)) {K Q : Finset (Fin N)}
    (hQ : IsDomSet G K Q) : domNumOn G K ≤ Q.card :=
  Finset.min'_le _ Q.card (Finset.mem_image.mpr ⟨Q, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hQ.1, hQ⟩, rfl⟩)
lemma domNumOn_empty {N : ℕ} (G : SimpleGraph (Fin N)) : domNumOn G ∅ = 0 :=
  Nat.le_zero.mp (domNumOn_le_of_isDomSet G (Q := ∅) (isDomSet_self G ∅))
lemma domNumOn_le_card {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N)) :
    domNumOn G K ≤ K.card :=
  domNumOn_le_of_isDomSet G (isDomSet_self G K)
lemma domNumOn_union_le {N : ℕ} (G : SimpleGraph (Fin N)) (K₁ K₂ : Finset (Fin N)) :
    domNumOn G (K₁ ∪ K₂) ≤ domNumOn G K₁ + domNumOn G K₂ := by
  obtain ⟨Q₁, hQ₁, hc₁⟩ := exists_min_domSet G K₁
  obtain ⟨Q₂, hQ₂, hc₂⟩ := exists_min_domSet G K₂
  have hU : IsDomSet G (K₁ ∪ K₂) (Q₁ ∪ Q₂) := by
    refine ⟨Finset.union_subset_union hQ₁.1 hQ₂.1, fun v hv => ?_⟩
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · rcases hQ₁.2 v hv1 with h | ⟨u, hu, hadj⟩
      · exact Or.inl (Finset.mem_union_left _ h)
      · exact Or.inr ⟨u, Finset.mem_union_left _ hu, hadj⟩
    · rcases hQ₂.2 v hv2 with h | ⟨u, hu, hadj⟩
      · exact Or.inl (Finset.mem_union_right _ h)
      · exact Or.inr ⟨u, Finset.mem_union_right _ hu, hadj⟩
  calc domNumOn G (K₁ ∪ K₂) ≤ (Q₁ ∪ Q₂).card := domNumOn_le_of_isDomSet G hU
    _ ≤ Q₁.card + Q₂.card := Finset.card_union_le Q₁ Q₂
    _ = domNumOn G K₁ + domNumOn G K₂ := by rw [hc₁, hc₂]
lemma domNumOn_biUnion_le {N : ℕ} {ι : Type*} (G : SimpleGraph (Fin N))
    (S : Finset ι) (f : ι → Finset (Fin N)) :
    domNumOn G (S.biUnion f) ≤ ∑ i ∈ S, domNumOn G (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [domNumOn_empty]
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact le_trans (domNumOn_union_le G (f a) (s.biUnion f)) (Nat.add_le_add_left ih _)
theorem ore_domination_le_half {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N))
    (hnoIso : ∀ v ∈ K, ∃ w ∈ K, G.Adj v w) :
    2 * domNumOn G K ≤ K.card := by
  obtain ⟨Q, hQ, hcard⟩ := exists_min_domSet G K
  have hcomp : IsDomSet G K (K \ Q) := by
    refine ⟨Finset.sdiff_subset, fun v hv => ?_⟩
    by_cases hvQ : v ∈ Q
    · right
      by_contra hno
      push Not at hno
      obtain ⟨w, hwK, hvw⟩ := hnoIso v hv
      have hwQ : w ∈ Q := by
        by_contra hnot
        exact hno w (Finset.mem_sdiff.mpr ⟨hwK, hnot⟩) hvw.symm
      have hwne : w ≠ v := (G.ne_of_adj hvw).symm
      have hsmaller : IsDomSet G K (Q.erase v) := by
        refine ⟨Finset.Subset.trans (Finset.erase_subset v Q) hQ.1, fun x hxK => ?_⟩
        by_cases hxv : x = v
        · subst hxv; exact Or.inr ⟨w, Finset.mem_erase.mpr ⟨hwne, hwQ⟩, hvw.symm⟩
        · by_cases hxQ : x ∈ Q
          · exact Or.inl (Finset.mem_erase.mpr ⟨hxv, hxQ⟩)
          · rcases hQ.2 x hxK with hxQ' | ⟨u, huQ, hux⟩
            · exact absurd hxQ' hxQ
            · have hune : u ≠ v := by
                rintro rfl
                exact hno x (Finset.mem_sdiff.mpr ⟨hxK, hxQ⟩) hux.symm
              exact Or.inr ⟨u, Finset.mem_erase.mpr ⟨hune, huQ⟩, hux⟩
      have hle := domNumOn_le_of_isDomSet G hsmaller
      have her := Finset.card_erase_of_mem hvQ
      have hpos : 1 ≤ Q.card := Finset.card_pos.mpr ⟨v, hvQ⟩
      omega
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨hv, hvQ⟩)
  have hle := domNumOn_le_of_isDomSet G hcomp
  rw [Finset.card_sdiff_of_subset hQ.1, hcard] at hle
  have hleK := domNumOn_le_card G K
  omega
lemma domNumOn_le_div_two {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N))
    (hnoIso : ∀ v ∈ K, ∃ w ∈ K, G.Adj v w) :
    domNumOn G K ≤ K.card / 2 := by
  have := ore_domination_le_half G K hnoIso; omega
theorem small_comp_domination {N D w : ℕ} (hD : 4 ≤ D)
    (G : SimpleGraph (Fin N)) (K : Finset (Fin N))
    (hcard : K.card = 2 * w + 1) (hge : D + 1 ≤ K.card)
    (hdeg : ∀ v ∈ K, degIn G K v ≤ D)
    (hdef : ∑ v ∈ K, (D - degIn G K v) ≤ D - 1) :
    domNumOn G K ≤ w - (D - 2) / 2 := by
  have hex_v0 : ∃ v₀ ∈ K, degIn G K v₀ = D := by
    by_contra hall; push Not at hall
    have hge1 : ∀ v ∈ K, 1 ≤ D - degIn G K v := fun v hv => by
      have := hdeg v hv; have := hall v hv; omega
    have hsum_ge : K.card ≤ ∑ v ∈ K, (D - degIn G K v) := by
      calc K.card = ∑ _v ∈ K, 1 := by simp
        _ ≤ ∑ v ∈ K, (D - degIn G K v) := Finset.sum_le_sum hge1
    omega
  obtain ⟨v₀, hv₀K, hv₀deg⟩ := hex_v0
  let N₀ : Finset (Fin N) := nbrIn G K v₀
  have hN₀_card : N₀.card = D := hv₀deg
  have hN₀_sub : N₀ ⊆ K := nbrIn_subset G K v₀
  have hv₀_notN₀ : v₀ ∉ N₀ := notMem_nbrIn_self G K v₀
  let N₀cl : Finset (Fin N) := insert v₀ N₀
  have hN₀cl_sub : N₀cl ⊆ K := Finset.insert_subset hv₀K hN₀_sub
  have hN₀cl_card : N₀cl.card = D + 1 := by
    rw [Finset.card_insert_of_notMem hv₀_notN₀, hN₀_card]
  let R : Finset (Fin N) := K \ N₀cl
  have hR_card : R.card = 2 * w - D := by
    rw [Finset.card_sdiff_of_subset hN₀cl_sub, hcard, hN₀cl_card]; omega
  let Iso : Finset (Fin N) := R.filter (fun u => ∀ z ∈ R, ¬ G.Adj u z)
  let R' : Finset (Fin N) := R \ Iso
  have hIso_sub_R : Iso ⊆ R := Finset.filter_subset _ _
  have hR'_card : R'.card = R.card - Iso.card := Finset.card_sdiff_of_subset hIso_sub_R
  have hR'_noIso : ∀ u ∈ R', ∃ z ∈ R', G.Adj u z := by
    intro u hu
    have huR : u ∈ R := (Finset.mem_sdiff.mp hu).1
    have huNotI : u ∉ Iso := (Finset.mem_sdiff.mp hu).2
    have hex : ∃ z ∈ R, G.Adj u z := by
      by_contra hno; push Not at hno
      exact huNotI (Finset.mem_filter.mpr ⟨huR, hno⟩)
    obtain ⟨z, hzR, huz⟩ := hex
    have hzNotI : z ∉ Iso := fun hzI => (Finset.mem_filter.mp hzI).2 u huR huz.symm
    exact ⟨z, Finset.mem_sdiff.mpr ⟨hzR, hzNotI⟩, huz⟩
  obtain ⟨Q', hQ', hQ'_card⟩ := exists_min_domSet G R'
  have hQ'_le : Q'.card ≤ R'.card / 2 := by
    rw [hQ'_card]; exact domNumOn_le_div_two G R' hR'_noIso
  by_cases hIso1 : Iso.card ≤ 1
  ·
    let Q : Finset (Fin N) := insert v₀ (Iso ∪ Q')
    have hQ_dom : IsDomSet G K Q := by
      refine ⟨Finset.insert_subset hv₀K (Finset.union_subset
        (Finset.Subset.trans hIso_sub_R Finset.sdiff_subset)
        (Finset.Subset.trans hQ'.1 (Finset.Subset.trans Finset.sdiff_subset Finset.sdiff_subset))),
        fun x hxK => ?_⟩
      by_cases hxcl : x ∈ N₀cl
      · rcases Finset.mem_insert.mp hxcl with rfl | hxN₀
        · exact Or.inl (Finset.mem_insert_self _ _)
        · exact Or.inr ⟨v₀, Finset.mem_insert_self _ _, (Finset.mem_filter.mp hxN₀).2⟩
      · have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨hxK, hxcl⟩
        by_cases hxI : x ∈ Iso
        · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_union_left _ hxI))
        · have hxR' : x ∈ R' := Finset.mem_sdiff.mpr ⟨hxR, hxI⟩
          rcases hQ'.2 x hxR' with h | ⟨u, hu, hadj⟩
          · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
          · exact Or.inr ⟨u, Finset.mem_insert_of_mem (Finset.mem_union_right _ hu), hadj⟩
    have hle := domNumOn_le_of_isDomSet G hQ_dom
    have hQ_sz : Q.card ≤ 1 + Iso.card + Q'.card := by
      calc Q.card ≤ (Iso ∪ Q').card + 1 := Finset.card_insert_le _ _
        _ ≤ Iso.card + Q'.card + 1 := Nat.add_le_add_right (Finset.card_union_le _ _) 1
        _ = 1 + Iso.card + Q'.card := by omega
    have hIso_le_R : Iso.card ≤ R.card := Finset.card_le_card hIso_sub_R
    omega
  ·
    push Not at hIso1
    have hIso_nbr_sub : ∀ u ∈ Iso, nbrIn G K u ⊆ N₀ := by
      intro u hu z hz
      have hzK : z ∈ K := (Finset.mem_filter.mp hz).1
      have huz : G.Adj u z := (Finset.mem_filter.mp hz).2
      have huR : u ∈ R := (Finset.mem_filter.mp hu).1
      have huNotcl : u ∉ N₀cl := (Finset.mem_sdiff.mp huR).2
      by_contra hzNotN₀
      by_cases hzv0 : z = v₀
      · subst hzv0
        exact huNotcl (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp huR).1, huz.symm⟩))
      · have hzR : z ∈ R := Finset.mem_sdiff.mpr ⟨hzK, fun h => by
          rcases Finset.mem_insert.mp h with rfl | hN
          · exact hzv0 rfl
          · exact hzNotN₀ hN⟩
        exact (Finset.mem_filter.mp hu).2 z hzR huz
    have hdc : ∑ x ∈ N₀, (Iso.filter (fun u => G.Adj x u)).card = ∑ u ∈ Iso, (nbrIn G K u).card := by
      have hL : ∑ x ∈ N₀, (Iso.filter (fun u => G.Adj x u)).card =
          ((N₀ ×ˢ Iso).filter (fun p => G.Adj p.1 p.2)).card := by
        rw [Finset.card_filter, Finset.sum_product]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.card_filter]
      have hR' : ∑ u ∈ Iso, (nbrIn G K u).card =
          ((N₀ ×ˢ Iso).filter (fun p => G.Adj p.1 p.2)).card := by
        rw [Finset.card_filter, Finset.sum_product_right]
        refine Finset.sum_congr rfl (fun u hu => ?_)
        have heq : nbrIn G K u = N₀.filter (fun x => G.Adj x u) := by
          ext x; simp only [nbrIn, Finset.mem_filter]
          constructor
          · intro h; exact ⟨hIso_nbr_sub u hu (Finset.mem_filter.mpr h), h.2.symm⟩
          · intro ⟨hxN, hxu⟩; exact ⟨hN₀_sub hxN, hxu.symm⟩
        rw [heq, Finset.card_filter]
      rw [hL, hR']
    have hsum_deg_ge : D * Iso.card - (D - 1) ≤ ∑ u ∈ Iso, (nbrIn G K u).card := by
      have hdef_sub : ∑ u ∈ Iso, (D - degIn G K u) ≤ D - 1 :=
        le_trans (Finset.sum_le_sum_of_subset (Finset.Subset.trans hIso_sub_R Finset.sdiff_subset)) hdef
      have hadd : (∑ u ∈ Iso, degIn G K u) + (∑ u ∈ Iso, (D - degIn G K u)) = D * Iso.card := by
        rw [← Finset.sum_add_distrib]
        calc ∑ u ∈ Iso, (degIn G K u + (D - degIn G K u)) = ∑ _u ∈ Iso, D :=
              Finset.sum_congr rfl (fun u hu => by
                have := hdeg u (Finset.sdiff_subset (hIso_sub_R hu)); omega)
          _ = D * Iso.card := by simp [Nat.mul_comm]
      have hsum_eq : ∑ u ∈ Iso, (nbrIn G K u).card = ∑ u ∈ Iso, degIn G K u := rfl
      omega
    have hex_x : ∃ x ∈ N₀, ∀ u ∈ Iso, G.Adj x u := by
      by_contra hno; push Not at hno
      have hlt_all : ∀ x ∈ N₀, (Iso.filter (fun u => G.Adj x u)).card ≤ Iso.card - 1 := by
        intro x hx
        obtain ⟨u, huI, hnadj⟩ := hno x hx
        have hsub : Iso.filter (fun w => G.Adj x w) ⊆ Iso.erase u := by
          intro w hw
          have hwI := (Finset.mem_filter.mp hw).1
          have hxw := (Finset.mem_filter.mp hw).2
          exact Finset.mem_erase.mpr ⟨fun h => hnadj (h ▸ hxw), hwI⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem huI] at hle; exact hle
      have hsum_ub : ∑ x ∈ N₀, (Iso.filter (fun u => G.Adj x u)).card ≤ D * (Iso.card - 1) := by
        calc ∑ x ∈ N₀, (Iso.filter (fun u => G.Adj x u)).card
            ≤ ∑ _x ∈ N₀, (Iso.card - 1) := Finset.sum_le_sum hlt_all
          _ = D * (Iso.card - 1) := by rw [Finset.sum_const, smul_eq_mul, hN₀_card]
      have hmul : D * (Iso.card - 1) + D = D * Iso.card := by
        have : Iso.card - 1 + 1 = Iso.card := by omega
        calc D * (Iso.card - 1) + D = D * (Iso.card - 1 + 1) := by ring
          _ = D * Iso.card := by rw [this]
      omega
    obtain ⟨x₀, hx₀N₀, hx₀Iso⟩ := hex_x
    let Q : Finset (Fin N) := insert v₀ (insert x₀ Q')
    have hQ_dom : IsDomSet G K Q := by
      refine ⟨Finset.insert_subset hv₀K (Finset.insert_subset (hN₀_sub hx₀N₀)
        (Finset.Subset.trans hQ'.1 (Finset.Subset.trans Finset.sdiff_subset Finset.sdiff_subset))),
        fun y hyK => ?_⟩
      by_cases hycl : y ∈ N₀cl
      · rcases Finset.mem_insert.mp hycl with rfl | hyN₀
        · exact Or.inl (Finset.mem_insert_self _ _)
        · exact Or.inr ⟨v₀, Finset.mem_insert_self _ _, (Finset.mem_filter.mp hyN₀).2⟩
      · have hyR : y ∈ R := Finset.mem_sdiff.mpr ⟨hyK, hycl⟩
        by_cases hyI : y ∈ Iso
        · exact Or.inr ⟨x₀, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hx₀Iso y hyI⟩
        · have hyR' : y ∈ R' := Finset.mem_sdiff.mpr ⟨hyR, hyI⟩
          rcases hQ'.2 y hyR' with h | ⟨u, hu, hadj⟩
          · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
          · exact Or.inr ⟨u, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hadj⟩
    have hle := domNumOn_le_of_isDomSet G hQ_dom
    have hQ_sz : Q.card ≤ 2 + Q'.card := by
      calc Q.card ≤ (insert x₀ Q').card + 1 := Finset.card_insert_le _ _
        _ ≤ (Q'.card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ = 2 + Q'.card := by omega
    have hIso_le_R : Iso.card ≤ R.card := Finset.card_le_card hIso_sub_R
    omega
lemma sum_powerset_weight {α : Type*} [DecidableEq α] (K : Finset α) (a b : ℕ) :
    ∑ A ∈ K.powerset, a ^ A.card * b ^ (K.card - A.card) = (a + b) ^ K.card := by
  induction K using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ A ∈ s.powerset, a ^ A.card * b ^ ((insert x s).card - A.card) =
          b * ∑ A ∈ s.powerset, a ^ A.card * b ^ (s.card - A.card) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun A hA => ?_)
        have hle : A.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hA)
        rw [Finset.card_insert_of_notMem hx, show s.card + 1 - A.card = (s.card - A.card) + 1 by omega, pow_succ]
        ring
      have h2 : ∑ A ∈ s.powerset.image (insert x), a ^ A.card * b ^ ((insert x s).card - A.card) =
          a * ∑ A ∈ s.powerset, a ^ A.card * b ^ (s.card - A.card) := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl (fun A hA => ?_)
          have hxA : x ∉ A := fun h => hx (Finset.mem_powerset.mp hA h)
          rw [Finset.card_insert_of_notMem hxA, Finset.card_insert_of_notMem hx,
              Nat.add_sub_add_right, pow_succ]
          ring
        · intro A hA B hB hEq
          have hxA : x ∉ A := fun h => hx (Finset.mem_powerset.mp hA h)
          have hxB : x ∉ B := fun h => hx (Finset.mem_powerset.mp hB h)
          have h1' := congrArg (fun T => T.erase x) hEq
          simpa [Finset.erase_insert hxA, Finset.erase_insert hxB] using h1'
      rw [h1, h2, ih, Finset.card_insert_of_notMem hx, pow_succ]; ring
    · rw [Finset.disjoint_left]; intro A hA hAim
      rcases Finset.mem_image.mp hAim with ⟨B, _, rfl⟩
      exact hx (Finset.mem_powerset.mp hA (Finset.mem_insert_self x B))
lemma sum_powerset_weight_mem {α : Type*} [DecidableEq α] {K : Finset α} {v : α} (hv : v ∈ K) (a b : ℕ) :
    ∑ A ∈ K.powerset.filter (fun A => v ∈ A), a ^ A.card * b ^ (K.card - A.card) =
      a * (a + b) ^ (K.card - 1) := by
  have hbij : K.powerset.filter (fun A => v ∈ A) = (K.erase v).powerset.image (insert v) := by
    ext A; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨hAK, hvA⟩
      refine ⟨A.erase v, Finset.erase_subset_erase v hAK, Finset.insert_erase hvA⟩
    · rintro ⟨B, hBK, rfl⟩
      exact ⟨Finset.insert_subset hv (Finset.Subset.trans hBK (Finset.erase_subset v K)), Finset.mem_insert_self v B⟩
  rw [hbij, Finset.sum_image]
  · rw [← Finset.card_erase_of_mem hv, ← sum_powerset_weight (K.erase v) a b, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun B hB => ?_)
    have hvB : v ∉ B := fun h => (Finset.notMem_erase v K) (Finset.mem_powerset.mp hB h)
    have hKpos : 1 ≤ K.card := Finset.card_pos.mpr ⟨v, hv⟩
    rw [Finset.card_insert_of_notMem hvB, Finset.card_erase_of_mem hv,
        show K.card - (B.card + 1) = K.card - 1 - B.card by omega, pow_succ]
    ring
  · intro B₁ hB₁ B₂ hB₂ hEq
    have hv1 : v ∉ B₁ := fun h => (Finset.notMem_erase v K) (Finset.mem_powerset.mp hB₁ h)
    have hv2 : v ∉ B₂ := fun h => (Finset.notMem_erase v K) (Finset.mem_powerset.mp hB₂ h)
    have h1 := congrArg (fun T => T.erase v) hEq
    simpa [Finset.erase_insert hv1, Finset.erase_insert hv2] using h1
lemma sum_powerset_weight_disjoint {α : Type*} [DecidableEq α] {K T : Finset α} (hTK : T ⊆ K) (a b : ℕ) :
    ∑ A ∈ K.powerset.filter (fun A => Disjoint A T), a ^ A.card * b ^ (K.card - A.card) =
      b ^ T.card * (a + b) ^ (K.card - T.card) := by
  have heq : K.powerset.filter (fun A => Disjoint A T) = (K \ T).powerset := by
    ext A; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff]
  rw [heq, ← Finset.card_sdiff_of_subset hTK, ← sum_powerset_weight (K \ T) a b, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun A hA => ?_)
  have hAK : A.card ≤ (K \ T).card := Finset.card_le_card (Finset.mem_powerset.mp hA)
  have hKT : (K \ T).card + T.card = K.card := Finset.card_sdiff_add_card_eq_card hTK
  rw [show K.card - A.card = T.card + ((K \ T).card - A.card) by omega, pow_add]
  ring
theorem weighted_finset_domination {N D : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N))
    (hdeg : ∀ v ∈ K, degIn G K v ≤ D) {a m : ℕ} (ha : 1 ≤ a) (ham : a < m) :
    domNumOn G K * m ^ (D + 1) ≤
      K.card * a * m ^ D + ∑ v ∈ K, (m - a) ^ (degIn G K v + 1) * m ^ (D - degIn G K v) := by
  by_cases hKe : K = ∅
  · subst hKe; simp [domNumOn_empty]
  have hKpos : 1 ≤ K.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hKe)
  set b : ℕ := m - a
  have hab : a + b = m := by omega
  let W : Finset (Fin N) → ℕ := fun A => a ^ A.card * b ^ (K.card - A.card)
  let Ncl : Fin N → Finset (Fin N) := fun v => insert v (nbrIn G K v)
  have hNcl_sub : ∀ v ∈ K, Ncl v ⊆ K := fun v hv => Finset.insert_subset hv (nbrIn_subset G K v)
  have hNcl_card : ∀ v ∈ K, (Ncl v).card = degIn G K v + 1 := fun v _ => by
    rw [Finset.card_insert_of_notMem (notMem_nbrIn_self G K v)]; rfl
  have hpoint : ∀ A ∈ K.powerset,
      domNumOn G K ≤ A.card + (K.filter (fun v => Disjoint A (Ncl v))).card := by
    intro A hA
    have hAK : A ⊆ K := Finset.mem_powerset.mp hA
    let U : Finset (Fin N) := K.filter (fun v => Disjoint A (Ncl v))
    have hdom : IsDomSet G K (A ∪ U) := by
      refine ⟨Finset.union_subset hAK (Finset.filter_subset _ _), fun v hvK => ?_⟩
      by_cases hdisj : Disjoint A (Ncl v)
      · exact Or.inl (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvK, hdisj⟩))
      · rw [Finset.not_disjoint_iff] at hdisj
        rcases hdisj with ⟨u, huA, huN⟩
        rcases Finset.mem_insert.mp huN with rfl | huNbr
        · exact Or.inl (Finset.mem_union_left _ huA)
        · exact Or.inr ⟨u, Finset.mem_union_left _ huA, (Finset.mem_filter.mp huNbr).2.symm⟩
    exact le_trans (domNumOn_le_of_isDomSet G hdom) (Finset.card_union_le A U)
  have hsum_le : ∑ A ∈ K.powerset, domNumOn G K * W A ≤
      (∑ A ∈ K.powerset, A.card * W A) +
      (∑ A ∈ K.powerset, (K.filter (fun v => Disjoint A (Ncl v))).card * W A) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun A hA => by
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right (W A) (hpoint A hA))
  have hLHS : ∑ A ∈ K.powerset, domNumOn G K * W A = domNumOn G K * m ^ K.card := by
    rw [← Finset.mul_sum, sum_powerset_weight, hab]
  have hRHS1 : ∑ A ∈ K.powerset, A.card * W A = K.card * a * m ^ (K.card - 1) := by
    have h1 : ∑ A ∈ K.powerset, A.card * W A =
        ∑ A ∈ K.powerset, ∑ v ∈ K, if v ∈ A then W A else 0 := by
      refine Finset.sum_congr rfl (fun A hA => ?_)
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      have hflt : K.filter (fun v => v ∈ A) = A := by
        ext v; simp only [Finset.mem_filter]
        exact ⟨And.right, fun hv => ⟨Finset.mem_powerset.mp hA hv, hv⟩⟩
      rw [hflt]
    rw [h1, Finset.sum_comm]
    calc ∑ v ∈ K, ∑ A ∈ K.powerset, (if v ∈ A then W A else 0)
        = ∑ v ∈ K, ∑ A ∈ K.powerset.filter (fun A => v ∈ A), W A :=
          Finset.sum_congr rfl (fun v _ => (Finset.sum_filter _ _).symm)
      _ = ∑ _v ∈ K, (a * m ^ (K.card - 1)) :=
          Finset.sum_congr rfl (fun v hv => by rw [sum_powerset_weight_mem hv a b, hab])
      _ = K.card * a * m ^ (K.card - 1) := by simp [Nat.mul_assoc]
  have hRHS2 : ∑ A ∈ K.powerset, (K.filter (fun v => Disjoint A (Ncl v))).card * W A =
      ∑ v ∈ K, b ^ (degIn G K v + 1) * m ^ (K.card - (degIn G K v + 1)) := by
    have h1 : ∑ A ∈ K.powerset, (K.filter (fun v => Disjoint A (Ncl v))).card * W A =
        ∑ A ∈ K.powerset, ∑ v ∈ K, if Disjoint A (Ncl v) then W A else 0 := by
      refine Finset.sum_congr rfl (fun A _ => ?_)
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    rw [← Finset.sum_filter, sum_powerset_weight_disjoint (hNcl_sub v hv) a b, hab, hNcl_card v hv]
  rw [hLHS, hRHS1, hRHS2] at hsum_le
  have hm_pos : 0 < m ^ K.card := pow_pos (by omega) K.card
  refine Nat.le_of_mul_le_mul_left ?_ hm_pos
  have hmul := Nat.mul_le_mul_left (m ^ (D + 1)) hsum_le
  have hL_eq : m ^ K.card * (domNumOn G K * m ^ (D + 1)) = m ^ (D + 1) * (domNumOn G K * m ^ K.card) := by ring
  have hR_eq : m ^ (D + 1) * (K.card * a * m ^ (K.card - 1) +
        ∑ v ∈ K, b ^ (degIn G K v + 1) * m ^ (K.card - (degIn G K v + 1))) =
      m ^ K.card * (K.card * a * m ^ D + ∑ v ∈ K, b ^ (degIn G K v + 1) * m ^ (D - degIn G K v)) := by
    rw [Nat.mul_add, Nat.mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · have hpow : m ^ (D + 1) * m ^ (K.card - 1) = m ^ K.card * m ^ D := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      calc m ^ (D + 1) * (K.card * a * m ^ (K.card - 1))
          = K.card * a * (m ^ (D + 1) * m ^ (K.card - 1)) := by ring
        _ = K.card * a * (m ^ K.card * m ^ D) := by rw [hpow]
        _ = m ^ K.card * (K.card * a * m ^ D) := by ring
    · refine Finset.sum_congr rfl (fun v hv => ?_)
      have hdv_le_D : degIn G K v ≤ D := hdeg v hv
      have hdv_lt_K : degIn G K v + 1 ≤ K.card := by
        rw [← hNcl_card v hv]; exact Finset.card_le_card (hNcl_sub v hv)
      have hpow : m ^ (D + 1) * m ^ (K.card - (degIn G K v + 1)) = m ^ K.card * m ^ (D - degIn G K v) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      calc m ^ (D + 1) * (b ^ (degIn G K v + 1) * m ^ (K.card - (degIn G K v + 1)))
          = b ^ (degIn G K v + 1) * (m ^ (D + 1) * m ^ (K.card - (degIn G K v + 1))) := by ring
        _ = b ^ (degIn G K v + 1) * (m ^ K.card * m ^ (D - degIn G K v)) := by rw [hpow]
        _ = m ^ K.card * (b ^ (degIn G K v + 1) * m ^ (D - degIn G K v)) := by ring
  rw [hL_eq, ← hR_eq]; exact hmul
end Domination
end Erdos561
end Mod20
