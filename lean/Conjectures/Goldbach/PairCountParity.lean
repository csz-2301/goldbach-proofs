import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Tauto

open Finset

theorem Conjectures.Goldbach.PairCountParity : (by
    classical
    exact ∀ n : ℕ,
      Odd (((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter
          (fun pq : ℕ × ℕ => Prime pq.1 ∧ Odd pq.1 ∧ Prime pq.2 ∧ Odd pq.2 ∧
            pq.1 + pq.2 = n)).card ↔
        (Even n ∧ Prime (n / 2) ∧ Odd (n / 2))) := by
  classical
  intro n
  let s := ((range (n+1)) ×ˢ (range (n+1))).filter
    (fun pq : ℕ × ℕ => Prime pq.1 ∧ Odd pq.1 ∧ Prime pq.2 ∧ Odd pq.2 ∧ pq.1 + pq.2 = n)
  let a := s.filter (fun p => p.1 < p.2)
  let b := s.filter (fun p => p.2 < p.1)
  let d := s.filter (fun p => p.1 = p.2)
  have swap {x y : ℕ} (h : (x,y) ∈ s) : (y,x) ∈ s := by
    simp only [s, mem_filter, mem_product] at *
    exact ⟨⟨h.1.2,h.1.1⟩,h.2.2.2.1,h.2.2.2.2.1,h.2.1,h.2.2.1,(Nat.add_comm y x).trans h.2.2.2.2.2⟩
  have ab : a.card = b.card := by
    apply card_bij (fun p _ => p.swap)
    · rintro ⟨x,y⟩ h
      exact mem_filter.mpr ⟨swap (mem_filter.mp h).1,(mem_filter.mp h).2⟩
    · exact fun _ _ _ _ h => Prod.swap_injective h
    · rintro ⟨x,y⟩ h
      exact ⟨(y,x),mem_filter.mpr ⟨swap (mem_filter.mp h).1,(mem_filter.mp h).2⟩,rfl⟩
  have decomp : s.card = a.card + b.card + d.card := by
    have split : s = (a ∪ b) ∪ d := by
      ext p
      simp only [a,b,d,mem_union,mem_filter]
      rcases lt_trichotomy p.1 p.2 with h|h|h <;> tauto
    have h : Disjoint a b := disjoint_left.mpr fun _ ha hb =>
      (mem_filter.mp ha).2.not_gt (mem_filter.mp hb).2
    have k : Disjoint (a ∪ b) d := by
      apply disjoint_left.mpr
      intro p hp hd
      have e := (mem_filter.mp hd).2
      rcases mem_union.mp hp with ha|hb
      · exact (mem_filter.mp ha).2.ne e
      · exact (mem_filter.mp hb).2.ne e.symm
    exact (congrArg card split).trans (by rw [card_union_of_disjoint k,card_union_of_disjoint h])
  have diag (x y : ℕ) : (x,y) ∈ d ↔
      (Even n ∧ Prime (n/2) ∧ Odd (n/2)) ∧ (x,y) = (n/2,n/2) := by
    simp only [d,s,mem_filter,mem_product,mem_range,Prod.mk.injEq,Nat.even_iff]
    constructor
    · rintro ⟨⟨_,hx,ho,_,_,he⟩,h⟩
      have e : x = n/2 := by omega
      exact ⟨⟨by omega,e ▸ hx,e ▸ ho⟩,e,by omega⟩
    · rintro ⟨⟨he,hp,ho⟩,rfl,rfl⟩
      exact ⟨⟨⟨by omega,by omega⟩,hp,ho,hp,ho,by omega⟩,rfl⟩
  change Odd s.card ↔ _
  rw [decomp,ab]
  by_cases h : Even n ∧ Prime (n/2) ∧ Odd (n/2)
  · have e : d = {(n/2,n/2)} := by
      ext ⟨x,y⟩
      rw [diag,mem_singleton,and_iff_right h]
    rw [e, card_singleton, Nat.odd_iff]
    exact iff_of_true (by omega) h
  · have e : d = ∅ := by
      ext ⟨x,y⟩
      simp only [diag,h,false_and,notMem_empty]
    rw [e,card_empty,Nat.odd_iff]
    exact iff_of_false (by omega) h
