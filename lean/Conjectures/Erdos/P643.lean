import Mathlib

/-
Copyright 2026 The Formal Conjectures Authors, Guillaume Baud and the Left to Solve contributors.
SPDX-License-Identifier: Apache-2.0
Source: open-math-agents, Erdos643.erdos_643.parts.ii.R1 and its H1 and H2 proofs.
Rank three: Yilin Liu, icekylinx/jsp-000523-proof, revision 59d41a6a1f3b8f99f148fa21b21e834525eed3a5.
Rank at least four: Huang, Ma and Yang; OMA contributions by MrSeizy, justusklocke-cloud and peyton-thalman.
Four-cycle copy arguments adapted from OMA Erdos765 (kDylanHayes) and Erdos60 (fecheteluca).
Reduction: marcusbuffett. Finite hypergraph definitions: The Formal Conjectures Authors.
Ported to version 4.36.0 with the singleton and graph cases and the frozen threshold identification.
https://www.apache.org/licenses/LICENSE-2.0
-/

namespace Finset
variable {V : Type*} [DecidableEq V]
def IsUniform (H : Finset (Finset V)) (r : ℕ) : Prop := ∀ e ∈ H, e.card = r
def HasRepeatedDisjointUnion (H : Finset (Finset V)) : Prop :=
  ∃ A ∈ H, ∃ B ∈ H, ∃ C ∈ H, ∃ D ∈ H,
    Disjoint A B ∧ Disjoint C D ∧ A ∪ B = C ∪ D ∧
    A ≠ B ∧ C ≠ D ∧ A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D
end Finset

open scoped Classical in
noncomputable def Hypergraph.extremalNumber (n r : ℕ) (P : Finset (Finset (Fin n)) → Prop) : ℕ :=
  (((Finset.univ : Finset (Fin n)).powersetCard r).powerset.filter P).sup Finset.card

noncomputable def Erdos643.forcingThreshold (n t : ℕ) : ℕ :=
  Hypergraph.extremalNumber n t (fun H ↦ ¬ H.HasRepeatedDisjointUnion) + 1

namespace OMA.R_Erdos643_erdos_643_parts_ii_R1

/- Binomial estimates adapted from Yilin Liu, icekylinx/jsp-000523-proof,
commit 59d41a6a1f3b8f99f148fa21b21e834525eed3a5 (Apache-2.0).
The star and squeeze below use the pinned hypergraph definitions. -/

open Filter Asymptotics Erdos643

def H1 : Prop := ∀ n : ℕ,
  Hypergraph.extremalNumber n 3 (fun H ↦ ¬ H.HasRepeatedDisjointUnion) ≤ n.choose 2

def H2 : Prop := ∀ r : ℕ, 4 ≤ r → ∀ᶠ n : ℕ in atTop,
  Hypergraph.extremalNumber n r (fun H ↦ ¬ H.HasRepeatedDisjointUnion) ≤ n.choose (r - 1) + n

/-- Clearing denominators in Mathlib's binomial lower bound. -/
theorem pow_sub_le_factorial_mul_choose (n t : ℕ) :
    (n + 1 - t) ^ t ≤ t.factorial * n.choose t := by
  have hq := Nat.pow_le_choose (α := ℚ) t n
  have hf : (0 : ℚ) < (t.factorial : ℚ) := by exact_mod_cast Nat.factorial_pos t
  rw [div_le_iff₀ hf] at hq
  have hNat : (n + 1 - t) ^ t ≤ n.choose t * t.factorial := by
    exact_mod_cast hq
  simpa [Nat.mul_comm] using hNat

/-- The elementary ratio between a star and its ambient shadow layer. -/
theorem shifted_choose_ratio (n k : ℕ) (hn : k + 1 ≤ n) :
    ((n - 1).choose k : ℝ) / (n.choose k : ℝ) = 1 - (k : ℝ) / n := by
  have hn1 : 1 ≤ n := by omega
  have hPos : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos (by omega : k ≤ n)
  have hnPos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hNat := Nat.choose_mul_succ_eq (n - 1) k
  rw [Nat.sub_add_cancel hn1] at hNat
  have hEqNat : ((n - 1).choose k : ℝ) * n = (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) := by
    exact_mod_cast hNat
  rw [Nat.cast_sub (show k ≤ n by omega)] at hEqNat
  have hEq := hEqNat
  apply (div_eq_iff hPos.ne').2
  field_simp [hnPos.ne']
  nlinarith only [hEq]

/-- A fixed binomial coefficient of order at least two dominates a
quadratic term, with an explicit constant. -/
theorem quadratic_le_factorial_choose (n k : ℕ) (hk : 2 ≤ k) (hn : 2 * k + 4 ≤ n) :
    n ^ 2 ≤ 4 * k.factorial * n.choose k := by
  let b := n + 1 - k
  have hb : 1 ≤ b := by dsimp [b]; omega
  have hnb : n ≤ 2 * b := by dsimp [b]; omega
  have hp : b ^ 2 ≤ b ^ k := Nat.pow_le_pow_right hb hk
  have hChoose := pow_sub_le_factorial_mul_choose n k
  have hSq := Nat.pow_le_pow_left hnb 2
  change b ^ k ≤ k.factorial * n.choose k at hChoose
  nlinarith only [hSq, hp, hChoose]

/-- Every nonnegative linear-size error is negligible relative to a
fixed binomial coefficient of order at least two. -/
theorem linear_error_choose_ratio_tendsto_zero
    (k : ℕ) (hk : 2 ≤ k) (f : ℕ → ℕ)
    (hf : ∀ᶠ n in atTop, f n ≤ n + 1) :
    Tendsto (fun n => (f n : ℝ) / (n.choose k : ℝ)) atTop (nhds 0) := by
  have hUpper := tendsto_const_div_atTop_nhds_zero_nat (8 * (k.factorial : ℝ))
  apply squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_ hUpper
  filter_upwards [hf, eventually_ge_atTop (2 * k + 4)] with n hfn hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hnPos : (0 : ℝ) < n := by linarith
  have hChoosePos : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos (by omega : k ≤ n)
  have hQuadratic : (n : ℝ) ^ 2 ≤ 4 * (k.factorial : ℝ) * (n.choose k : ℝ) := by
    exact_mod_cast quadratic_le_factorial_choose n k hk hn
  have hF : (f n : ℝ) ≤ 2 * n := by
    have h : (f n : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hfn
    linarith
  apply (div_le_div_iff₀ hChoosePos hnPos).2
  nlinarith only [mul_le_mul_of_nonneg_right hF hnPos.le, hQuadratic]

/-- Fixed-rank stars have coefficient one in the ambient binomial scale. -/
theorem shifted_choose_ratio_tendsto_one (k : ℕ) :
    Tendsto (fun n => ((n - 1).choose k : ℝ) / (n.choose k : ℝ)) atTop (nhds 1) := by
  have hLimit : Tendsto (fun n : ℕ => 1 - (k : ℝ) / n) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (k : ℝ))
  apply hLimit.congr'
  filter_upwards [eventually_ge_atTop (k + 1)] with n hn
  exact (shifted_choose_ratio n k hn).symm

private theorem star_lower (r n : ℕ) (hr : 1 ≤ r) (hn : 0 < n) :
    (n-1).choose (r-1) ≤ forcingThreshold n r := by
  classical
  let c : Fin n := ⟨0, hn⟩
  let H := ((Finset.univ : Finset (Fin n)).powersetCard r).filter ({c} ⊆ ·)
  have hcard : H.card = (n-1).choose (r-1) := by
    simpa [H] using Finset.card_filter_powersetCard_subset ({c} : Finset (Fin n))
      Finset.univ r (by simp) (by simpa using hr)
  have hfree : ¬ H.HasRepeatedDisjointUnion := by
    rintro ⟨A, hA, B, hB, C, hC, D, hD, hAB, _⟩
    have ha : c ∈ A := (Finset.mem_filter.mp hA).2 (by simp)
    have hb : c ∈ B := (Finset.mem_filter.mp hB).2 (by simp)
    exact Finset.disjoint_left.mp hAB ha hb
  rw [← hcard, forcingThreshold]
  apply Nat.le_succ_of_le
  unfold Hypergraph.extremalNumber
  apply Finset.le_sup (b := H)
  have hmem : H ∈ ((Finset.univ : Finset (Fin n)).powersetCard r).powerset.filter
      (fun K ↦ ¬ K.HasRepeatedDisjointUnion) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), hfree⟩
  simpa using hmem

theorem main : H1 → H2 → ∀ t : ℕ, 3 ≤ t → (fun n : ℕ ↦ (forcingThreshold n t : ℝ)) ~[atTop] (fun n : ℕ ↦ (n.choose (t - 1) : ℝ)) := by
  intro h3 hh r hr
  have hbound : ∀ᶠ n : ℕ in atTop, forcingThreshold n r ≤ n.choose (r-1) + (n+1) := by
    by_cases he : r = 3
    · subst r
      exact Eventually.of_forall fun n => by
        have h := h3 n
        unfold forcingThreshold
        change _ ≤ n.choose 2 + (n+1)
        omega
    · filter_upwards [hh r (by omega)] with n hn
      unfold forcingThreshold
      omega
  have hz := linear_error_choose_ratio_tendsto_zero (r-1) (by omega)
    (fun n => n+1) (Eventually.of_forall fun _ => le_rfl)
  have hu := (tendsto_const_nhds (x := (1 : ℝ))).add hz
  rw [add_zero] at hu
  apply Asymptotics.isEquivalent_of_tendsto_one
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (shifted_choose_ratio_tendsto_one (r-1)) hu
  · filter_upwards [eventually_ge_atTop 1] with n hn
    apply div_le_div_of_nonneg_right _ (by positivity)
    change (((n-1).choose (r-1)) : ℝ) ≤ (forcingThreshold n r : ℝ)
    exact_mod_cast star_lower r n (by omega) (by omega)
  · filter_upwards [hbound, eventually_ge_atTop (r-1)] with n hn hnr
    have hp : (0 : ℝ) < n.choose (r-1) := by exact_mod_cast Nat.choose_pos hnr
    change (forcingThreshold n r : ℝ) / _ ≤ 1 + ((n+1 : ℕ) : ℝ) / _
    rw [← div_self hp.ne', ← add_div]
    apply div_le_div_of_nonneg_right _ hp.le
    exact_mod_cast hn

end OMA.R_Erdos643_erdos_643_parts_ii_R1

/-
Port of the rank-three upper bound of Erdos Problem 643 from
Yilin Liu, icekylinx/jsp-000523-proof, commit 59d41a6a1f3b8f99f148fa21b21e834525eed3a5
(registered as PALOMAR-2026-11-23-000012). Mathematical proof and formalization by Yilin Liu.
Used under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
Changes: the modules reachable from JSP523.Rank3.PartIICorollary were concatenated into one file,
comments were removed, unused declarations were dropped, file-level options were attached to
declarations, and lemma names were adapted to the pinned Mathlib. The final bridge to the
pinned statement is new.
-/

theorem Ζie {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := if_pos h
theorem Ζdp {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := if_neg h
theorem Ζom {α : Sort _} {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α} (h : c) :
    dite c a b = a h := dif_pos h
section
namespace JSP523
abbrev Edge (α : Type*) := Finset α
abbrev Family (α : Type*) := Finset (Edge α)
section Basic
variable {α : Type*} [DecidableEq α]
def Uniform (r : ℕ) (F : Family α) : Prop :=
  ∀ ⦃E : Edge α⦄, E ∈ F → E.card = r
structure Ζvn (A B C D : Edge α) : Prop where
  ab : A ≠ B
  ac : A ≠ C
  ad : A ≠ D
  bc : B ≠ C
  bd : B ≠ D
  cd : C ≠ D
structure Ζvv (A B C D : Edge α) : Prop where
  distinct : Ζvn A B C D
  disjAB : Disjoint A B
  disjCD : Disjoint C D
  sameUnion : A ∪ B = C ∪ D
def Admissible (F : Family α) : Prop :=
  ∀ ⦃A B C D : Edge α⦄,
    A ∈ F → B ∈ F → C ∈ F → D ∈ F →
    Ζvv A B C D → False
theorem Ζvd {F G : Family α}
    (hGF : G ⊆ F) (hF : Admissible F) : Admissible G := by
  intro A B C D hA hB hC hD hq
  exact hF (hGF hA) (hGF hB) (hGF hC) (hGF hD) hq
end Basic
end JSP523
end
section
namespace JSP523.Rank3
end JSP523.Rank3
end
section
namespace JSP523.Rank3
section Supports
variable {α : Type*} [DecidableEq α]
def Ζbp (H : Family α) (V : Finset α) : Family α := by
  exact (V.powersetCard 2).filter (fun p => ∃ E ∈ H, p ⊆ E)
def Ζc (H : Family α) (V : Finset α) (q : Edge α) : Family α := by
  exact (V.powersetCard 2).filter (fun p =>
    ∃ x ∈ q, ∃ y ∈ q,
      x ≠ y ∧ Disjoint p q ∧
      p ∪ {x} ∈ H ∧ p ∪ {y} ∈ H)
def Ζac (H : Family α) (V : Finset α) : Family α := by
  exact (V.powersetCard 2).filter (fun q =>
    ∃ p ∈ V.powersetCard 2, ∃ x ∈ q, ∃ y ∈ q,
      x ≠ y ∧ Disjoint p q ∧
      p ∪ {x} ∈ H ∧ p ∪ {y} ∈ H)
theorem Ζhj (H : Family α) (V : Finset α) :
    Ζbp H V ⊆ V.powersetCard 2 := by
  intro p hp
  exact (Finset.mem_filter.mp hp).1
theorem Ζbr (H : Family α) (V : Finset α) :
    Ζac H V ⊆ V.powersetCard 2 := by
  intro q hq
  exact (Finset.mem_filter.mp hq).1
theorem Ζas
    (H : Family α) (V : Finset α) (q : Edge α) :
    q ∈ Ζac H V ↔
      q ∈ V.powersetCard 2 ∧ (Ζc H V q).Nonempty := by
  constructor
  · intro hq
    obtain ⟨hqV, p, hpV, x, hx, y, hy, hxy, hpq, hpx, hpy⟩ :=
      Finset.mem_filter.mp hq
    refine ⟨hqV, ⟨p, ?_⟩⟩
    exact Finset.mem_filter.mpr
      ⟨hpV, ⟨x, hx, y, hy, hxy, hpq, hpx, hpy⟩⟩
  · rintro ⟨hqV, ⟨p, hp⟩⟩
    obtain ⟨hpV, hcert⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hqV, ⟨p, hpV, hcert⟩⟩
end Supports
end JSP523.Rank3
end
section
namespace JSP523.Rank3
section CommonLink
variable {α : Type*} [DecidableEq α]
private theorem Ζsc
    {p q : Edge α} {u v : α}
    (hpq : Disjoint p q)
    (huq : u ∉ q) (hvp : v ∉ p) (huv : u ≠ v) :
    Disjoint (p ∪ {u}) (q ∪ {v}) := by
  apply Finset.disjoint_left.mpr
  intro t htL htR
  rcases Finset.mem_union.mp htL with htp | htu
  · rcases Finset.mem_union.mp htR with htq | htv
    · exact (Finset.disjoint_left.mp hpq) htp htq
    · have htv' : t = v := Finset.mem_singleton.mp htv
      exact hvp (htv' ▸ htp)
  · have htu' : t = u := Finset.mem_singleton.mp htu
    rcases Finset.mem_union.mp htR with htq | htv
    · exact huq (htu' ▸ htq)
    · have htv' : t = v := Finset.mem_singleton.mp htv
      exact huv (htu'.symm.trans htv')
private theorem Ζif
    {p q : Edge α} {u v : α}
    (huq : u ∉ q) (huv : u ≠ v) :
    p ∪ {u} ≠ q ∪ {v} := by
  intro heq
  have huL : u ∈ p ∪ {u} := by simp
  have huR : u ∈ q ∪ {v} := heq ▸ huL
  rcases Finset.mem_union.mp huR with huq' | huv'
  · exact huq huq'
  · exact huv (Finset.mem_singleton.mp huv')
private theorem Ζpt
    {p q : Edge α} {u v t : α}
    (htp : t ∈ p) (htq : t ∉ q) (htv : t ≠ v) :
    p ∪ {u} ≠ q ∪ {v} := by
  intro heq
  have htL : t ∈ p ∪ {u} := Finset.mem_union.mpr (Or.inl htp)
  have htR : t ∈ q ∪ {v} := heq ▸ htL
  rcases Finset.mem_union.mp htR with htq' | htv'
  · exact htq htq'
  · exact htv (Finset.mem_singleton.mp htv')
theorem Ζkn
    {H : Family α} {p q : Edge α} {x y : α}
    (hH : Admissible H)
    (hxy : x ≠ y)
    (hpq : Disjoint p q)
    (hpNonempty : p.Nonempty) (hqNonempty : q.Nonempty)
    (hxp : x ∉ p) (hyp : y ∉ p)
    (hxq : x ∉ q) (hyq : y ∉ q)
    (hpx : p ∪ {x} ∈ H) (hpy : p ∪ {y} ∈ H)
    (hqx : q ∪ {x} ∈ H) (hqy : q ∪ {y} ∈ H) :
    False := by
  obtain ⟨t, htp⟩ := hpNonempty
  obtain ⟨s, hsq⟩ := hqNonempty
  have htq : t ∉ q := by
    intro htq
    exact (Finset.disjoint_left.mp hpq) htp htq
  have hsp : s ∉ p := by
    intro hsp
    exact (Finset.disjoint_left.mp hpq) hsp hsq
  have htx : t ≠ x := by
    intro heq
    exact hxp (heq ▸ htp)
  have hsy : s ≠ y := by
    intro heq
    exact hyq (heq ▸ hsq)
  have hdistinct : Ζvn
      (p ∪ {x}) (q ∪ {y}) (p ∪ {y}) (q ∪ {x}) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Ζif hxq hxy
    · exact Ζif hxp hxy
    · exact Ζpt htp htq htx
    · exact Ζpt hsq hsp hsy
    · exact Ζif hyq (Ne.symm hxy)
    · exact Ζif hyq (Ne.symm hxy)
  have hAB : Disjoint (p ∪ {x}) (q ∪ {y}) :=
    Ζsc hpq hxq hyp hxy
  have hCD : Disjoint (p ∪ {y}) (q ∪ {x}) :=
    Ζsc hpq hyq hxp (Ne.symm hxy)
  have hunion : (p ∪ {x}) ∪ (q ∪ {y}) =
      (p ∪ {y}) ∪ (q ∪ {x}) := by
    ext z
    simp only [Finset.mem_union, Finset.mem_singleton]
    constructor
    · intro h
      rcases h with (hpz | hzx) | (hqz | hzy)
      · exact Or.inl (Or.inl hpz)
      · exact Or.inr (Or.inr hzx)
      · exact Or.inr (Or.inl hqz)
      · exact Or.inl (Or.inr hzy)
    · intro h
      rcases h with (hpz | hzy) | (hqz | hzx)
      · exact Or.inl (Or.inl hpz)
      · exact Or.inr (Or.inr hzy)
      · exact Or.inr (Or.inl hqz)
      · exact Or.inl (Or.inr hzx)
  exact hH hpx hqy hpy hqx ⟨hdistinct, hAB, hCD, hunion⟩
def Ζe
    (H : Family α) (V : Edge α) (x y : α) : Family α := by
  exact (V.powersetCard 2).filter (fun p =>
    Disjoint p ({x, y} : Edge α) ∧
      p ∪ {x} ∈ H ∧ p ∪ {y} ∈ H)
theorem Ζdu
    {H : Family α} {V : Edge α} {x y : α}
    (hH : Admissible H) (hxy : x ≠ y)
    {p q : Edge α}
    (hp : p ∈ Ζe H V x y)
    (hq : q ∈ Ζe H V x y) :
    ¬ Disjoint p q := by
  intro hpq
  obtain ⟨hpV, hpOut, hpx, hpy⟩ := Finset.mem_filter.mp hp
  obtain ⟨hqV, hqOut, hqx, hqy⟩ := Finset.mem_filter.mp hq
  have hp2 : p.card = 2 := (Finset.mem_powersetCard.mp hpV).2
  have hq2 : q.card = 2 := (Finset.mem_powersetCard.mp hqV).2
  have hpNonempty : p.Nonempty := Finset.card_pos.mp (by omega)
  have hqNonempty : q.Nonempty := Finset.card_pos.mp (by omega)
  have hxp : x ∉ p := by
    intro hx
    exact (Finset.disjoint_left.mp hpOut) hx (by simp)
  have hyp : y ∉ p := by
    intro hy
    exact (Finset.disjoint_left.mp hpOut) hy (by simp)
  have hxq : x ∉ q := by
    intro hx
    exact (Finset.disjoint_left.mp hqOut) hx (by simp)
  have hyq : y ∉ q := by
    intro hy
    exact (Finset.disjoint_left.mp hqOut) hy (by simp)
  exact Ζkn hH hxy hpq
    hpNonempty hqNonempty hxp hyp hxq hyq hpx hpy hqx hqy
theorem Ζr
    (H : Family α) (V : Edge α) {x y : α}
    (hxy : x ≠ y) (p : Edge α) :
    p ∈ Ζc H V ({x, y} : Edge α) ↔
      p ∈ Ζe H V x y := by
  constructor
  · intro hp
    obtain ⟨hpV, u, hu, v, hv, huv, hout, hpu, hpv⟩ :=
      Finset.mem_filter.mp hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    have hedges : p ∪ {x} ∈ H ∧ p ∪ {y} ∈ H := by
      rcases hu with hux | huy
      · rcases hv with hvx | hvy
        · exact False.elim (huv (hux.trans hvx.symm))
        · constructor
          · simpa only [hux] using hpu
          · simpa only [hvy] using hpv
      · rcases hv with hvx | hvy
        · constructor
          · simpa only [hvx] using hpv
          · simpa only [huy] using hpu
        · exact False.elim (huv (huy.trans hvy.symm))
    exact Finset.mem_filter.mpr ⟨hpV, hout, hedges.1, hedges.2⟩
  · intro hp
    obtain ⟨hpV, hout, hpx, hpy⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr
      ⟨hpV, ⟨x, by simp, y, by simp, hxy, hout, hpx, hpy⟩⟩
theorem Ζfn
    {H : Family α} {V : Edge α} {x y : α}
    (hH : Admissible H) (hxy : x ≠ y)
    {p q : Edge α}
    (hp : p ∈ Ζc H V ({x, y} : Edge α))
    (hq : q ∈ Ζc H V ({x, y} : Edge α)) :
    ¬ Disjoint p q := by
  have hp' := (Ζr H V hxy p).mp hp
  have hq' := (Ζr H V hxy q).mp hq
  exact Ζdu hH hxy hp' hq'
end CommonLink
end JSP523.Rank3
end
section
namespace JSP523.Rank3
section Incidence
variable {α : Type*} [DecidableEq α]
def Ζb (H : Family α) (V p : Edge α) : Edge α := by
  exact V.filter (fun x => x ∉ p ∧ p ∪ {x} ∈ H)
def Ζis (H : Family α) (V p : Edge α) : Family α :=
  (Ζb H V p).powersetCard 2
theorem Ζgg (H : Family α) (V p : Edge α) :
    Ζb H V p ⊆ V := by
  intro x hx
  exact (Finset.mem_filter.mp hx).1
theorem Ζsd (H : Family α) (V p : Edge α) :
    Ζis H V p ⊆ V.powersetCard 2 := by
  intro q hq
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hq
  exact Finset.mem_powersetCard.mpr
    ⟨hsub.trans (Ζgg H V p), hcard⟩
theorem Ζha
    (H : Family α) (V q p : Edge α)
    (hq : q ∈ V.powersetCard 2)
    (hp : p ∈ V.powersetCard 2) :
    p ∈ Ζc H V q ↔ q ∈ Ζis H V p := by
  constructor
  · intro hlink
    obtain ⟨_, x, hx, y, hy, hxy, hdis, hpx, hpy⟩ :=
      Finset.mem_filter.mp hlink
    have hqcard : q.card = 2 := (Finset.mem_powersetCard.mp hq).2
    have hqsub : q ⊆ V := (Finset.mem_powersetCard.mp hq).1
    have hpair : ({x, y} : Edge α) = q := by
      apply Finset.eq_of_subset_of_card_le
      · intro t ht
        rcases Finset.mem_insert.mp ht with htx | hty
        · exact htx ▸ hx
        · exact (Finset.mem_singleton.mp hty) ▸ hy
      · rw [Finset.card_pair hxy, hqcard]
    apply Finset.mem_powersetCard.mpr
    constructor
    · intro t ht
      have ht' : t ∈ ({x, y} : Edge α) := hpair.symm ▸ ht
      rcases Finset.mem_insert.mp ht' with htx | hty
      · subst t
        apply Finset.mem_filter.mpr
        refine ⟨hqsub hx, ?_, hpx⟩
        intro hxp
        exact (Finset.disjoint_left.mp hdis) hxp hx
      · have hty' : t = y := Finset.mem_singleton.mp hty
        subst t
        apply Finset.mem_filter.mpr
        refine ⟨hqsub hy, ?_, hpy⟩
        intro hyp
        exact (Finset.disjoint_left.mp hdis) hyp hy
    · exact hqcard
  · intro hcell
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hcell
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
    have hx := Finset.mem_filter.mp (hsub (by simp : x ∈ ({x, y} : Edge α)))
    have hy := Finset.mem_filter.mp (hsub (by simp : y ∈ ({x, y} : Edge α)))
    obtain ⟨_, hxp, hpx⟩ := hx
    obtain ⟨_, hyp, hpy⟩ := hy
    have hdis : Disjoint p ({x, y} : Edge α) := by
      apply Finset.disjoint_left.mpr
      intro t htp htq
      rcases Finset.mem_insert.mp htq with htx | hty
      · exact hxp (htx ▸ htp)
      · exact hyp ((Finset.mem_singleton.mp hty) ▸ htp)
    exact Finset.mem_filter.mpr
      ⟨hp, ⟨x, by simp, y, by simp, hxy, hdis, hpx, hpy⟩⟩
theorem Ζdw
    {H : Family α} {V q p t : Edge α}
    (hH : Admissible H)
    (hq : q ∈ V.powersetCard 2)
    (hp : p ∈ Ζc H V q)
    (ht : t ∈ Ζc H V q) :
    ¬ Disjoint p t := by
  obtain ⟨x, y, hxy, rfl⟩ :=
    Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hq).2
  exact Ζfn hH hxy hp ht
private theorem Ζmc
    {β : Type*} [DecidableEq β] (s t : Finset β) (hsub : t ⊆ s) :
    t.card = ∑ x ∈ s, if x ∈ t then (1 : ℕ) else 0 := by
  have hfilter : s.filter (fun x => x ∈ t) = t := by
    ext x
    constructor
    · intro hx
      exact (Finset.mem_filter.mp hx).2
    · intro hx
      exact Finset.mem_filter.mpr ⟨hsub hx, hx⟩
  calc
    t.card = (s.filter (fun x => x ∈ t)).card :=
      congrArg Finset.card hfilter.symm
    _ = ∑ x ∈ s, if x ∈ t then (1 : ℕ) else 0 :=
      Finset.card_filter (fun x => x ∈ t) s
theorem Ζrr
    (H : Family α) (V : Edge α) :
    (∑ q ∈ V.powersetCard 2, (Ζc H V q).card) =
      ∑ p ∈ V.powersetCard 2,
        (Ζb H V p).card.choose 2 := by
  classical
  let P : Family α := V.powersetCard 2
  calc
    (∑ q ∈ P, (Ζc H V q).card) =
        ∑ q ∈ P, ∑ p ∈ P,
          if p ∈ Ζc H V q then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro q _
      exact Ζmc P (Ζc H V q)
        (fun p hp => (Finset.mem_filter.mp hp).1)
    _ = ∑ p ∈ P, ∑ q ∈ P,
          if p ∈ Ζc H V q then (1 : ℕ) else 0 :=
      Finset.sum_comm
    _ = ∑ p ∈ P, ∑ q ∈ P,
          if q ∈ Ζis H V p then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      apply Finset.sum_congr rfl
      intro q hq
      exact if_congr
        (Ζha H V q p hq hp) rfl rfl
    _ = ∑ p ∈ P, (Ζis H V p).card := by
      apply Finset.sum_congr rfl
      intro p _
      exact (Ζmc P (Ζis H V p)
        (Ζsd H V p)).symm
    _ = ∑ p ∈ P,
          (Ζb H V p).card.choose 2 := by
      apply Finset.sum_congr rfl
      intro p _
      exact Finset.card_powersetCard 2 (Ζb H V p)
end Incidence
end JSP523.Rank3
end
section
namespace JSP523.Rank3
section PositiveSupports
variable {α : Type*} [DecidableEq α]
theorem Ζjw
    {p E : Edge α} {x : α}
    (hp2 : p.card = 2) (hE3 : E.card = 3)
    (hpE : p ⊆ E) (hxE : x ∈ E) (hxp : x ∉ p) :
    p ∪ {x} = E := by
  have hsub : p ∪ {x} ⊆ E := by
    intro y hy
    rcases Finset.mem_union.mp hy with hyp | hyx
    · exact hpE hyp
    · exact (Finset.mem_singleton.mp hyx) ▸ hxE
  have hUnion : p ∪ {x} = insert x p := by
    ext y
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    constructor
    · intro hy
      rcases hy with hyp | hyx
      · exact Or.inr hyp
      · exact Or.inl hyx
    · intro hy
      rcases hy with hyx | hyp
      · exact Or.inr hyx
      · exact Or.inl hyp
  have hcard : (p ∪ {x}).card = 3 := by
    rw [hUnion, Finset.card_insert_of_notMem hxp, hp2]
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hE3, hcard])
theorem Ζmd
    {p E : Edge α}
    (hp2 : p.card = 2) (hE3 : E.card = 3)
    (_hpE : p ⊆ E) :
    ∃ x ∈ E, x ∉ p := by
  by_contra h
  have hsub : E ⊆ p := by
    intro x hx
    by_contra hxp
    exact h ⟨x, hx, hxp⟩
  have hbound := Finset.card_le_card hsub
  omega
theorem Ζod
    (H : Family α) (V p : Edge α)
    (hp : p ∈ V.powersetCard 2)
    (hnon : (Ζb H V p).Nonempty) :
    p ∈ Ζbp H V := by
  obtain ⟨x, hx⟩ := hnon
  obtain ⟨_, _, hpx⟩ := Finset.mem_filter.mp hx
  apply Finset.mem_filter.mpr
  refine ⟨hp, ⟨p ∪ {x}, hpx, ?_⟩⟩
  intro y hy
  exact Finset.mem_union.mpr (Or.inl hy)
theorem Ζon
    (H : Family α) (V p : Edge α)
    (hUniform : Uniform 3 H)
    (hground : ∀ E ∈ H, E ⊆ V)
    (hp : p ∈ Ζbp H V) :
    (Ζb H V p).Nonempty := by
  obtain ⟨hpV, E, hEH, hpE⟩ := Finset.mem_filter.mp hp
  have hp2 : p.card = 2 := (Finset.mem_powersetCard.mp hpV).2
  have hE3 : E.card = 3 := hUniform hEH
  have hthird : ∃ x ∈ E, x ∉ p :=
    Ζmd hp2 hE3 hpE
  obtain ⟨x, hxE, hxp⟩ := hthird
  have hEq : p ∪ {x} = E :=
    Ζjw hp2 hE3 hpE hxE hxp
  refine ⟨x, Finset.mem_filter.mpr ⟨hground E hEH hxE, hxp, ?_⟩⟩
  exact hEq.symm ▸ hEH
theorem Ζfg
    (H : Family α) (V p : Edge α)
    (hUniform : Uniform 3 H)
    (hground : ∀ E ∈ H, E ⊆ V)
    (hp : p ∈ V.powersetCard 2) :
    p ∈ Ζbp H V ↔ (Ζb H V p).Nonempty := by
  constructor
  · exact Ζon H V p hUniform hground
  · exact Ζod H V p hp
end PositiveSupports
end JSP523.Rank3
end
section
namespace JSP523.Rank3
section FirstMoment
variable {α : Type*} [DecidableEq α]
def Ζeg (H : Family α) (p : Edge α) : Family α :=
  H.filter (fun E => p ⊆ E)
theorem Ζgh
    (H : Family α) (V p : Edge α)
    (hUniform : Uniform 3 H)
    (hground : ∀ E ∈ H, E ⊆ V)
    (hp : p ∈ V.powersetCard 2) :
    (Ζb H V p).card = (Ζeg H p).card := by
  apply Finset.card_bij (fun x _ => p ∪ {x})
  · intro x hx
    obtain ⟨_, _, hxH⟩ := Finset.mem_filter.mp hx
    apply Finset.mem_filter.mpr
    refine ⟨hxH, ?_⟩
    intro y hy
    exact Finset.mem_union.mpr (Or.inl hy)
  · intro x hx y hy heq
    have hxp : x ∉ p := (Finset.mem_filter.mp hx).2.1
    have hxUnion : x ∈ p ∪ ({x} : Edge α) := by simp
    have hxY : x ∈ p ∪ ({y} : Edge α) := heq ▸ hxUnion
    rcases Finset.mem_union.mp hxY with hxP | hxSingle
    · exact False.elim (hxp hxP)
    · exact Finset.mem_singleton.mp hxSingle
  · intro E hE
    obtain ⟨hEH, hpE⟩ := Finset.mem_filter.mp hE
    have hp2 : p.card = 2 := (Finset.mem_powersetCard.mp hp).2
    have hE3 : E.card = 3 := hUniform hEH
    obtain ⟨x, hxE, hxp⟩ :=
      Ζmd hp2 hE3 hpE
    have heq : p ∪ {x} = E :=
      Ζjw hp2 hE3 hpE hxE hxp
    refine ⟨x, Finset.mem_filter.mpr ⟨hground E hEH hxE, hxp, ?_⟩, heq⟩
    exact heq.symm ▸ hEH
theorem Ζsq
    (H : Family α) (V : Edge α)
    (hUniform : Uniform 3 H)
    (hground : ∀ E ∈ H, E ⊆ V) :
    (∑ p ∈ V.powersetCard 2, (Ζeg H p).card) =
      3 * H.card := by
  classical
  let P : Family α := V.powersetCard 2
  calc
    (∑ p ∈ P, (Ζeg H p).card) =
        ∑ p ∈ P, ∑ E ∈ H, if p ⊆ E then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      exact Finset.card_filter (fun E : Edge α => p ⊆ E) H
    _ = ∑ E ∈ H, ∑ p ∈ P,
          if p ⊆ E then (1 : ℕ) else 0 := Finset.sum_comm
    _ = ∑ E ∈ H, (E.powersetCard 2).card := by
      apply Finset.sum_congr rfl
      intro E hEH
      have hfilter : P.filter (fun p => p ⊆ E) =
          E.powersetCard 2 := by
        ext p
        constructor
        · intro hp
          obtain ⟨hpP, hpE⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_powersetCard.mpr
            ⟨hpE, (Finset.mem_powersetCard.mp hpP).2⟩
        · intro hp
          obtain ⟨hpE, hp2⟩ := Finset.mem_powersetCard.mp hp
          apply Finset.mem_filter.mpr
          exact ⟨Finset.mem_powersetCard.mpr
            ⟨hpE.trans (hground E hEH), hp2⟩, hpE⟩
      calc
        (∑ p ∈ P, if p ⊆ E then (1 : ℕ) else 0) =
            (P.filter (fun p => p ⊆ E)).card :=
          (Finset.card_filter (fun p => p ⊆ E) P).symm
        _ = (E.powersetCard 2).card := congrArg Finset.card hfilter
    _ = ∑ E ∈ H, (3 : ℕ) := by
      apply Finset.sum_congr rfl
      intro E hEH
      rw [Finset.card_powersetCard, hUniform hEH]
      decide
    _ = 3 * H.card := by simp [mul_comm]
theorem Ζrd
    (H : Family α) (V : Edge α)
    (hUniform : Uniform 3 H)
    (hground : ∀ E ∈ H, E ⊆ V) :
    (∑ p ∈ V.powersetCard 2,
        (Ζb H V p).card) = 3 * H.card := by
  calc
    (∑ p ∈ V.powersetCard 2,
        (Ζb H V p).card) =
      ∑ p ∈ V.powersetCard 2, (Ζeg H p).card := by
        apply Finset.sum_congr rfl
        intro p hp
        exact Ζgh
          H V p hUniform hground hp
    _ = 3 * H.card := Ζsq H V hUniform hground
theorem Ζpx
    (H : Family α) (V : Edge α)
    (hUniform : Uniform 3 H)
    (hground : ∀ E ∈ H, E ⊆ V) :
    (∑ p ∈ Ζbp H V,
        (Ζb H V p).card) = 3 * H.card := by
  calc
    (∑ p ∈ Ζbp H V,
        (Ζb H V p).card) =
      ∑ p ∈ V.powersetCard 2,
        (Ζb H V p).card := by
        apply Finset.sum_subset (Ζhj H V)
        intro p hp hnot
        by_cases hz : (Ζb H V p).card = 0
        · exact hz
        · have hpos : 0 < (Ζb H V p).card :=
            Nat.pos_of_ne_zero hz
          have hnon : (Ζb H V p).Nonempty :=
            Finset.card_pos.mp hpos
          exact False.elim (hnot
            ((Ζfg H V p
              hUniform hground hp).mpr hnon))
    _ = 3 * H.card := Ζrd H V hUniform hground
theorem Ζoy
    (H : Family α) (V : Edge α) :
    (∑ q ∈ Ζac H V, (Ζc H V q).card) =
      ∑ p ∈ V.powersetCard 2,
        (Ζb H V p).card.choose 2 := by
  calc
    (∑ q ∈ Ζac H V, (Ζc H V q).card) =
      ∑ q ∈ V.powersetCard 2, (Ζc H V q).card := by
        apply Finset.sum_subset (Ζbr H V)
        intro q hq hnot
        by_cases hz : (Ζc H V q).card = 0
        · exact hz
        · have hpos : 0 < (Ζc H V q).card :=
            Nat.pos_of_ne_zero hz
          have hnon : (Ζc H V q).Nonempty :=
            Finset.card_pos.mp hpos
          exact False.elim (hnot
            ((Ζas H V q).mpr ⟨hq, hnon⟩))
    _ = ∑ p ∈ V.powersetCard 2,
          (Ζb H V p).card.choose 2 :=
      Ζrr H V
end FirstMoment
end JSP523.Rank3
end
section
namespace JSP523.Rank3
section CellDegreeLedger
variable {α : Type*} [DecidableEq α]
def Ζcb (H : Family α) (V : Edge α) : Family α :=
  (Ζac H V).filter (fun q => (Ζc H V q).card = 1)
end CellDegreeLedger
end JSP523.Rank3
end
section
namespace JSP523.Rank3
section ExactSupportLedger
variable {α : Type*} [DecidableEq α]
def Ζcm (d : ℕ) : ℚ :=
  if 4 ≤ d then ((d : ℚ) - 2) * ((d : ℚ) - 3) else 0
def Ζbb (c : ℕ) : ℚ :=
  if 3 < c then (c : ℚ) - 3 else 0
def Ζdx (H : Family α) (V : Edge α) : ℚ :=
  ∑ p ∈ Ζbp H V, Ζcm (Ζb H V p).card
def Ζgb (H : Family α) (V : Edge α) : ℚ :=
  ∑ q ∈ Ζac H V, Ζbb (Ζc H V q).card
def Ζca (H : Family α) (V : Edge α) : Family α :=
  (Ζbp H V).filter (fun p => (Ζb H V p).card = 1)
def Ζau (H : Family α) (V : Edge α) : Family α :=
  (Ζac H V).filter (fun q => (Ζc H V q).card = 2)
private theorem Ζvf (d : ℕ) (hd : 0 < d) :
    2 * (d.choose 2 : ℚ) - Ζcm d =
      4 * (d : ℚ) - 6 + (if d = 1 then 2 else 0) := by
  rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3 ∨ 4 ≤ d) with h | h | h | h
  · subst d; norm_num [Ζcm]
  · subst d; norm_num [Ζcm]
  · subst d; norm_num [Ζcm]
  · have hne : d ≠ 1 := by omega
    simp [Ζcm, h, hne]
    rw [Nat.cast_choose_two ℚ d]
    ring
private theorem Ζve (c : ℕ) (hc : 0 < c) :
    Ζbb c = (c : ℚ) - 3 +
      (if c = 1 then 2 else 0) + (if c = 2 then 1 else 0) := by
  rcases (by omega : c = 1 ∨ c = 2 ∨ c = 3 ∨ 3 < c) with h | h | h | h
  · subst c; norm_num [Ζbb]
  · subst c; norm_num [Ζbb]
  · subst c; norm_num [Ζbb]
  · have hne1 : c ≠ 1 := by omega
    have hne2 : c ≠ 2 := by omega
    simp [Ζbb, h, hne1, hne2]
theorem Ζoz
    (H : Family α) (V : Edge α)
    (hUniform : Uniform 3 H)
    (hground : ∀ E ∈ H, E ⊆ V) :
    (∑ p ∈ Ζbp H V,
        (Ζb H V p).card.choose 2) =
      ∑ q ∈ Ζac H V, (Ζc H V q).card := by
  calc
    (∑ p ∈ Ζbp H V,
        (Ζb H V p).card.choose 2) =
        ∑ p ∈ V.powersetCard 2,
          (Ζb H V p).card.choose 2 := by
      apply Finset.sum_subset (Ζhj H V)
      intro p hp hnot
      by_cases hz : (Ζb H V p).card = 0
      · simp [hz]
      · have hnon : (Ζb H V p).Nonempty :=
          Finset.card_pos.mp (Nat.pos_of_ne_zero hz)
        exact False.elim (hnot
          ((Ζfg H V p
            hUniform hground hp).mpr hnon))
    _ = ∑ q ∈ Ζac H V, (Ζc H V q).card :=
      (Ζoy H V).symm
private theorem Ζhv
    {β : Type*} [DecidableEq β]
    (s : Finset β) (P : β → Prop) [DecidablePred P] :
    ((s.filter P).card : ℚ) =
      ∑ x ∈ s, if P x then (1 : ℚ) else 0 := by
  simpa using
    congrArg (fun n : ℕ => (n : ℚ)) (Finset.card_filter P s)
theorem Ζug
    (H : Family α) (V : Edge α)
    (hUniform : Uniform 3 H)
    (hground : ∀ E ∈ H, E ⊆ V) :
    2 * (∑ q ∈ Ζac H V, ((Ζc H V q).card : ℚ)) -
      Ζdx H V =
      12 * (H.card : ℚ) - 6 * ((Ζbp H V).card : ℚ) +
        2 * ((Ζca H V).card : ℚ) := by
  let U := Ζbp H V
  let d : Edge α → ℕ := fun p => (Ζb H V p).card
  have hfirst : (∑ p ∈ U, (d p : ℚ)) = 3 * (H.card : ℚ) := by
    simpa [U, d] using
      congrArg (fun n : ℕ => (n : ℚ))
        (Ζpx H V hUniform hground)
  have hsecond : (∑ p ∈ U, ((d p).choose 2 : ℚ)) =
      ∑ q ∈ Ζac H V, ((Ζc H V q).card : ℚ) := by
    simpa [U, d] using
      congrArg (fun n : ℕ => (n : ℚ))
        (Ζoz H V hUniform hground)
  have hK : (∑ p ∈ U, if d p = 1 then (1 : ℚ) else 0) =
      ((Ζca H V).card : ℚ) := by
    exact (Ζhv U (fun p => d p = 1)).symm
  have hpoint :
      (∑ p ∈ U, (2 * ((d p).choose 2 : ℚ) - Ζcm (d p))) =
        ∑ p ∈ U, (4 * (d p : ℚ) - 6 +
          (if d p = 1 then (2 : ℚ) else 0)) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hnon : (Ζb H V p).Nonempty :=
      Ζon H V p hUniform hground hp
    exact Ζvf (d p) (Finset.card_pos.mpr hnon)
  have hL :
      (∑ p ∈ U, (2 * ((d p).choose 2 : ℚ) - Ζcm (d p))) =
        2 * (∑ p ∈ U, ((d p).choose 2 : ℚ)) -
          Ζdx H V := by
    simp [Ζdx, U, d, Finset.sum_sub_distrib, Finset.mul_sum]
  have hR :
      (∑ p ∈ U, (4 * (d p : ℚ) - 6 +
        (if d p = 1 then (2 : ℚ) else 0))) =
      4 * (∑ p ∈ U, (d p : ℚ)) - 6 * (U.card : ℚ) +
        2 * (∑ p ∈ U, if d p = 1 then (1 : ℚ) else 0) := by
    have htwo :
        (∑ p ∈ U, if d p = 1 then (2 : ℚ) else 0) =
          2 * (∑ p ∈ U, if d p = 1 then (1 : ℚ) else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      split_ifs <;> ring
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, htwo]
    simp [Finset.mul_sum]
    ring
  rw [hL, hR, hfirst, hsecond, hK] at hpoint
  dsimp [U] at hpoint
  nlinarith
theorem Ζts (H : Family α) (V : Edge α) :
    Ζgb H V =
      (∑ q ∈ Ζac H V, ((Ζc H V q).card : ℚ)) -
        3 * ((Ζac H V).card : ℚ) +
        2 * ((Ζcb H V).card : ℚ) +
        ((Ζau H V).card : ℚ) := by
  let C := Ζac H V
  let c : Edge α → ℕ := fun q => (Ζc H V q).card
  have hOne : (∑ q ∈ C, if c q = 1 then (1 : ℚ) else 0) =
      ((Ζcb H V).card : ℚ) := by
    exact (Ζhv C (fun q => c q = 1)).symm
  have hTwo : (∑ q ∈ C, if c q = 2 then (1 : ℚ) else 0) =
      ((Ζau H V).card : ℚ) := by
    exact (Ζhv C (fun q => c q = 2)).symm
  have hpoint :
      (∑ q ∈ C, Ζbb (c q)) =
        ∑ q ∈ C, ((c q : ℚ) - 3 +
          (if c q = 1 then (2 : ℚ) else 0) +
          (if c q = 2 then (1 : ℚ) else 0)) := by
    apply Finset.sum_congr rfl
    intro q hq
    have hnon : (Ζc H V q).Nonempty :=
      ((Ζas H V q).mp hq).2
    exact Ζve (c q) (Finset.card_pos.mpr hnon)
  have htwice :
      (∑ q ∈ C, if c q = 1 then (2 : ℚ) else 0) =
        2 * (∑ q ∈ C, if c q = 1 then (1 : ℚ) else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    split_ifs <;> ring
  have hR :
      (∑ q ∈ C, ((c q : ℚ) - 3 +
        (if c q = 1 then (2 : ℚ) else 0) +
        (if c q = 2 then (1 : ℚ) else 0))) =
      (∑ q ∈ C, (c q : ℚ)) - 3 * (C.card : ℚ) +
        2 * (∑ q ∈ C, if c q = 1 then (1 : ℚ) else 0) +
        (∑ q ∈ C, if c q = 2 then (1 : ℚ) else 0) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, htwice]
    simp
    ring
  rw [hR, hOne, hTwo] at hpoint
  simpa only [Ζgb, C, c] using hpoint
theorem Ζvg
    (H : Family α) (V : Edge α)
    (hUniform : Uniform 3 H)
    (hground : ∀ E ∈ H, E ⊆ V) :
    6 * (2 * (H.card : ℚ) - ((Ζbp H V).card : ℚ) -
      ((Ζac H V).card : ℚ)) =
      2 * Ζgb H V - Ζdx H V -
        2 * ((Ζca H V).card : ℚ) -
        4 * ((Ζcb H V).card : ℚ) -
        2 * ((Ζau H V).card : ℚ) := by
  have hdegree := Ζug H V hUniform hground
  have hcell := Ζts H V
  linarith
end ExactSupportLedger
end JSP523.Rank3
end
section
namespace JSP523.Rank3
variable {α : Type*} [DecidableEq α]
def Ζfq (H : Family α) (A : Edge α) : Family α :=
  H.filter fun E => E ⊆ A
def Ζdo (H : Family α) (A : Edge α) : Family α :=
  A.powersetCard 3 \ H
def Ζar (H : Family α) (A : Edge α) : Prop :=
  A.card = 5 ∧ 9 ≤ (Ζfq H A).card
theorem Ζrs
    (H : Family α) (A : Edge α) (hU : Uniform 3 H) :
    Ζfq H A = A.powersetCard 3 ∩ H := by
  ext E
  simp only [Ζfq, Finset.mem_filter, Finset.mem_inter,
    Finset.mem_powersetCard]
  constructor
  · rintro ⟨hEH, hEA⟩
    exact ⟨⟨hEA, hU hEH⟩, hEH⟩
  · rintro ⟨⟨hEA, _⟩, hEH⟩
    exact ⟨hEH, hEA⟩
theorem Ζql
    (H : Family α) (A : Edge α) (hU : Uniform 3 H)
    (hA : Ζar H A) :
    (Ζdo H A).card ≤ 1 := by
  obtain ⟨hAcard, hDense⟩ := hA
  have hAll : (A.powersetCard 3).card = 10 := by
    rw [Finset.card_powersetCard, hAcard]
    decide
  have hPart := Finset.card_sdiff_add_card_inter
    (A.powersetCard 3) H
  rw [← Ζrs H A hU] at hPart
  change (Ζdo H A).card +
    (Ζfq H A).card = (A.powersetCard 3).card at hPart
  omega
theorem Ζhw
    (H : Family α) (A : Edge α) (hU : Uniform 3 H)
    (hA : Ζar H A)
    {S T : Edge α}
    (hS : S ∈ Ζdo H A)
    (hT : T ∈ Ζdo H A) : S = T := by
  exact (Finset.card_le_one.mp
    (Ζql H A hU hA)) S hS T hT
theorem Ζer
    (H : Family α) (A : Edge α) (hU : Uniform 3 H)
    (hA : Ζar H A)
    {S T : Edge α}
    (hS : S ∈ A.powersetCard 3)
    (hT : T ∈ A.powersetCard 3)
    (hST : S ≠ T) : S ∈ H ∨ T ∈ H := by
  by_contra h
  have hs : S ∈ Ζdo H A :=
    Finset.mem_sdiff.mpr ⟨hS, fun hSH => h (Or.inl hSH)⟩
  have ht : T ∈ Ζdo H A :=
    Finset.mem_sdiff.mpr ⟨hT, fun hTH => h (Or.inr hTH)⟩
  exact hST (Ζhw H A hU hA hs ht)
def Ζcz (H : Family α) (A : Edge α) (x : α) : Family α :=
  (A.powersetCard 2).filter fun p => p ∪ {x} ∈ H
def Ζaw
    (H : Family α) (A p : Edge α) : Edge α :=
  (A \ p).filter fun y => p ∪ {y} ∈ H
private theorem Ζcp
    (A p : Edge α) (hp : p ∈ A.powersetCard 2)
    {y : α} (hy : y ∈ A \ p) :
    p ∪ {y} ∈ A.powersetCard 3 := by
  obtain ⟨hpA, hp2⟩ := Finset.mem_powersetCard.mp hp
  obtain ⟨hyA, hyp⟩ := Finset.mem_sdiff.mp hy
  apply Finset.mem_powersetCard.mpr
  constructor
  · exact Finset.union_subset hpA (Finset.singleton_subset_iff.mpr hyA)
  · rw [Finset.union_singleton, Finset.card_insert_of_notMem hyp, hp2]
private theorem Ζsr
    (p : Edge α) {y z : α} (hy : y ∉ p) (_hz : z ∉ p)
    (h : p ∪ {y} = p ∪ {z}) : y = z := by
  have hyMem : y ∈ p ∪ {z} := h ▸ (by simp : y ∈ p ∪ {y})
  rcases Finset.mem_union.mp hyMem with hP | hZ
  · exact False.elim (hy hP)
  · simpa using hZ
theorem Ζib
    (H : Family α) (A p : Edge α)
    (hU : Uniform 3 H)
    (hA : Ζar H A)
    (hp : p ∈ A.powersetCard 2) :
    2 ≤ (Ζaw H A p).card := by
  let C := A \ p
  let Bad := C.filter fun y => p ∪ {y} ∉ H
  have hCcard : C.card = 3 := by
    rw [Finset.card_sdiff_of_subset
      (Finset.mem_powersetCard.mp hp).1,
      hA.1, (Finset.mem_powersetCard.mp hp).2]
  have hBad : Bad.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro y hy z hz
    have hyC : y ∈ C := (Finset.mem_filter.mp hy).1
    have hzC : z ∈ C := (Finset.mem_filter.mp hz).1
    have hyNot : p ∪ {y} ∉ H := (Finset.mem_filter.mp hy).2
    have hzNot : p ∪ {z} ∉ H := (Finset.mem_filter.mp hz).2
    have hyMissing : p ∪ {y} ∈ Ζdo H A :=
      Finset.mem_sdiff.mpr
        ⟨Ζcp A p hp hyC, hyNot⟩
    have hzMissing : p ∪ {z} ∈ Ζdo H A :=
      Finset.mem_sdiff.mpr
        ⟨Ζcp A p hp hzC, hzNot⟩
    have hEq := Ζhw H A hU hA hyMissing hzMissing
    exact Ζsr p
      (Finset.mem_sdiff.mp hyC).2
      (Finset.mem_sdiff.mp hzC).2 hEq
  have hPartition := Finset.card_filter_add_card_filter_not
    (s := C) (p := fun y => p ∪ {y} ∈ H)
  change (Ζaw H A p).card + Bad.card = C.card
    at hPartition
  omega
private theorem Ζnx
    (A p q : Edge α) (hp : p ⊆ A) (hq : q ⊆ A)
    (h : A \ p = A \ q) : p = q := by
  have h' := congrArg (fun S : Edge α => A \ S) h
  simpa [Finset.sdiff_sdiff_eq_self hp,
    Finset.sdiff_sdiff_eq_self hq] using h'
private theorem Ζit
    (A p : Edge α) (x : α) (hx : x ∉ A) :
    Disjoint (p ∪ {x}) (A \ p) := by
  apply Finset.disjoint_left.mpr
  intro v hv hComp
  obtain ⟨hvA, hvp⟩ := Finset.mem_sdiff.mp hComp
  rcases Finset.mem_union.mp hv with hP | hX
  · exact hvp hP
  · exact hx ((Finset.mem_singleton.mp hX) ▸ hvA)
private theorem Ζjx
    (A p : Edge α) (x : α) (hp : p ⊆ A) :
    (p ∪ {x}) ∪ (A \ p) = A ∪ {x} := by
  calc
    (p ∪ {x}) ∪ (A \ p) = (p ∪ (A \ p)) ∪ {x} := by ac_rfl
    _ = A ∪ {x} := by rw [Finset.union_sdiff_of_subset hp]
theorem Ζjy
    (H : Family α) (A : Edge α) (x : α)
    (hAdm : Admissible H) (hxA : x ∉ A)
    {p q : Edge α}
    (hp : p ∈ Ζcz H A x)
    (hq : q ∈ Ζcz H A x)
    (hpq : p ≠ q)
    (hpComp : A \ p ∈ H)
    (hqComp : A \ q ∈ H) : False := by
  obtain ⟨hpCand, hpEdge⟩ := Finset.mem_filter.mp hp
  obtain ⟨hqCand, hqEdge⟩ := Finset.mem_filter.mp hq
  have hpA := (Finset.mem_powersetCard.mp hpCand).1
  have hqA := (Finset.mem_powersetCard.mp hqCand).1
  have hxp : x ∉ p := fun h => hxA (hpA h)
  have hxq : x ∉ q := fun h => hxA (hqA h)
  have hExtNe : p ∪ {x} ≠ q ∪ {x} := by
    intro h
    have h' := congrArg (fun S : Edge α => S.erase x) h
    rw [Finset.union_singleton, Finset.erase_insert hxp,
      Finset.union_singleton, Finset.erase_insert hxq] at h'
    exact hpq h'
  have hCompNe : A \ p ≠ A \ q :=
    fun h => hpq (Ζnx A p q hpA hqA h)
  have hExtPNeCompP : p ∪ {x} ≠ A \ p := by
    intro h
    have hx : x ∈ A \ p := h ▸ (by simp : x ∈ p ∪ {x})
    exact hxA (Finset.mem_sdiff.mp hx).1
  have hExtPNeCompQ : p ∪ {x} ≠ A \ q := by
    intro h
    have hx : x ∈ A \ q := h ▸ (by simp : x ∈ p ∪ {x})
    exact hxA (Finset.mem_sdiff.mp hx).1
  have hExtQNeCompP : q ∪ {x} ≠ A \ p := by
    intro h
    have hx : x ∈ A \ p := h ▸ (by simp : x ∈ q ∪ {x})
    exact hxA (Finset.mem_sdiff.mp hx).1
  have hExtQNeCompQ : q ∪ {x} ≠ A \ q := by
    intro h
    have hx : x ∈ A \ q := h ▸ (by simp : x ∈ q ∪ {x})
    exact hxA (Finset.mem_sdiff.mp hx).1
  have hEqUnion :
      (p ∪ {x}) ∪ (A \ p) =
        (q ∪ {x}) ∪ (A \ q) := by
    rw [Ζjx A p x hpA,
      Ζjx A q x hqA]
  apply hAdm hpEdge hpComp hqEdge hqComp
  refine ⟨?_, Ζit A p x hxA,
    Ζit A q x hxA, hEqUnion⟩
  exact ⟨hExtPNeCompP, hExtNe, hExtPNeCompQ,
    hExtQNeCompP.symm, hCompNe, hExtQNeCompQ⟩
private theorem Ζgm
    (A p : Edge α)
    (hA : A.card = 5)
    (hp : p ∈ A.powersetCard 2) :
    A \ p ∈ A.powersetCard 3 := by
  obtain ⟨hpA, hp2⟩ := Finset.mem_powersetCard.mp hp
  apply Finset.mem_powersetCard.mpr
  constructor
  · exact Finset.sdiff_subset
  · rw [Finset.card_sdiff_of_subset hpA, hA, hp2]
theorem Ζuz
    (H : Family α) (A : Edge α) (x : α)
    (hU : Uniform 3 H) (hAdm : Admissible H)
    (hA : Ζar H A) (hxA : x ∉ A) :
    (Ζcz H A x).card ≤ 2 := by
  let T := Ζcz H A x
  let Good := T.filter fun p => A \ p ∈ H
  let Bad := T.filter fun p => A \ p ∉ H
  have hGood : Good.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp q hq
    by_contra hpq
    have hpT : p ∈ T := (Finset.mem_filter.mp hp).1
    have hqT : q ∈ T := (Finset.mem_filter.mp hq).1
    have hpH : A \ p ∈ H := (Finset.mem_filter.mp hp).2
    have hqH : A \ q ∈ H := (Finset.mem_filter.mp hq).2
    exact Ζjy H A x hAdm hxA
      hpT hqT hpq hpH hqH
  have hBad : Bad.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp q hq
    have hpT : p ∈ T := (Finset.mem_filter.mp hp).1
    have hqT : q ∈ T := (Finset.mem_filter.mp hq).1
    have hpCand := (Finset.mem_filter.mp hpT).1
    have hqCand := (Finset.mem_filter.mp hqT).1
    have hpMissing : A \ p ∈ Ζdo H A :=
      Finset.mem_sdiff.mpr
        ⟨Ζgm A p hA.1 hpCand,
          (Finset.mem_filter.mp hp).2⟩
    have hqMissing : A \ q ∈ Ζdo H A :=
      Finset.mem_sdiff.mpr
        ⟨Ζgm A q hA.1 hqCand,
          (Finset.mem_filter.mp hq).2⟩
    exact Ζnx A p q
      (Finset.mem_powersetCard.mp hpCand).1
      (Finset.mem_powersetCard.mp hqCand).1
      (Ζhw H A hU hA hpMissing hqMissing)
  have hPart := Finset.card_filter_add_card_filter_not
    (s := T) (p := fun p => A \ p ∈ H)
  change Good.card + Bad.card = T.card at hPart
  change T.card ≤ 2
  omega
theorem Ζnj
    (H : Family α) (A p : Edge α)
    (hU : Uniform 3 H) (hA : Ζar H A)
    (hp : p ∈ A.powersetCard 2)
    (hMissing : A \ p ∉ H) :
    Ζaw H A p = A \ p := by
  obtain ⟨t, ht⟩ : p.Nonempty := by
    apply Finset.card_pos.mp
    have hp2 := (Finset.mem_powersetCard.mp hp).2
    omega
  have hCompCand := Ζgm A p hA.1 hp
  apply Finset.ext
  intro y
  constructor
  · intro hy
    exact (Finset.mem_filter.mp hy).1
  · intro hy
    apply Finset.mem_filter.mpr
    refine ⟨hy, ?_⟩
    have hCandidate := Ζcp A p hp hy
    have hneq : p ∪ {y} ≠ A \ p := by
      intro heq
      have htComp : t ∈ A \ p := heq ▸
        (Finset.mem_union_left {y} ht)
      exact (Finset.mem_sdiff.mp htComp).2 ht
    exact (Ζer H A hU hA hCandidate
      hCompCand hneq).resolve_right hMissing
theorem Ζhb
    (H : Family α) (A p q : Edge α)
    (hU : Uniform 3 H) (hA : Ζar H A)
    (hp : p ∈ A.powersetCard 2)
    (hq : q ∈ A.powersetCard 2)
    (hpq : p ≠ q)
    (hMissing : A \ p ∉ H) :
    4 ≤ (Ζaw H A p ∪
      Ζaw H A q).card := by
  obtain ⟨hpA, hp2⟩ := Finset.mem_powersetCard.mp hp
  obtain ⟨hqA, hq2⟩ := Finset.mem_powersetCard.mp hq
  have hNotSub : ¬ p ⊆ q := by
    intro hsub
    exact hpq (Finset.eq_of_subset_of_card_le hsub (by omega))
  have hDiff : (p \ q).Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro hEmpty
    exact hNotSub (Finset.sdiff_eq_empty_iff_subset.mp hEmpty)
  obtain ⟨y, hyDiff⟩ := hDiff
  obtain ⟨hyP, hyQ⟩ := Finset.mem_sdiff.mp hyDiff
  have hyA : y ∈ A := hpA hyP
  have hyC : y ∈ A \ q := Finset.mem_sdiff.mpr ⟨hyA, hyQ⟩
  have hqCandidate := Ζcp A q hq hyC
  have hpCompCandidate := Ζgm A p hA.1 hp
  have hneq : q ∪ {y} ≠ A \ p := by
    intro heq
    have hyComp : y ∈ A \ p := heq ▸ (by simp : y ∈ q ∪ {y})
    exact (Finset.mem_sdiff.mp hyComp).2 hyP
  have hqy : q ∪ {y} ∈ H :=
    (Ζer H A hU hA hqCandidate
      hpCompCandidate hneq).resolve_right hMissing
  have hyNq : y ∈ Ζaw H A q :=
    Finset.mem_filter.mpr ⟨hyC, hqy⟩
  have hNp := Ζnj H A p
    hU hA hp hMissing
  have hyNotNp : y ∉ A \ p :=
    fun h => (Finset.mem_sdiff.mp h).2 hyP
  have hsub : insert y (A \ p) ⊆
      Ζaw H A p ∪
        Ζaw H A q := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact Finset.mem_union_right _ hyNq
    · exact Finset.mem_union_left _ (hNp.symm ▸ hv)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hyNotNp,
    Finset.card_sdiff_of_subset hpA, hA.1, hp2] at hcard
  omega
theorem Ζss
    (H : Family α) (A : Edge α) (x : α)
    (hU : Uniform 3 H) (hAdm : Admissible H)
    (hA : Ζar H A) (hxA : x ∉ A) :
    2 * (Ζcz H A x).card ≤
      ((Ζcz H A x).biUnion
        (Ζaw H A)).card := by
  let T := Ζcz H A x
  have hTle := Ζuz H A x hU hAdm hA hxA
  have hCases : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 := by
    change T.card ≤ 2 at hTle
    omega
  rcases hCases with hZero | hOne | hTwo
  · have hEmpty : T = ∅ := Finset.card_eq_zero.mp hZero
    simp [T, hEmpty]
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hOne
    have hpTrace : p ∈ Ζcz H A x := by
      change p ∈ T
      simp [hp]
    have hpCand := (Finset.mem_filter.mp hpTrace).1
    have hN := Ζib H A p hU hA hpCand
    change 2 * T.card ≤
      (T.biUnion (Ζaw H A)).card
    simp [hp]
    exact hN
  · obtain ⟨p, q, hpq, hT⟩ := Finset.card_eq_two.mp hTwo
    have hpTrace : p ∈ Ζcz H A x := by
      change p ∈ T
      simp [hT]
    have hqTrace : q ∈ Ζcz H A x := by
      change q ∈ T
      simp [hT]
    have hpCand := (Finset.mem_filter.mp hpTrace).1
    have hqCand := (Finset.mem_filter.mp hqTrace).1
    have hUnion : 4 ≤
        (Ζaw H A p ∪
          Ζaw H A q).card := by
      by_cases hpPresent : A \ p ∈ H
      · have hqMissing : A \ q ∉ H := by
          intro hqPresent
          exact Ζjy H A x hAdm hxA
            hpTrace hqTrace hpq hpPresent hqPresent
        simpa only [Finset.union_comm] using
          Ζhb H A q p
            hU hA hqCand hpCand hpq.symm hqMissing
      · exact Ζhb H A p q
          hU hA hpCand hqCand hpq hpPresent
    change 2 * T.card ≤
      (T.biUnion (Ζaw H A)).card
    rw [hTwo, hT]
    simpa only [Finset.biUnion_insert, Finset.singleton_biUnion,
      Finset.union_empty] using hUnion
def Ζbu (H : Family α) (A : Edge α) : Family α :=
  H.filter fun E => (E ∩ A).card ≤ 1
theorem Ζco (H : Family α) (A : Edge α) :
    Ζbu H A ⊆ H := by
  intro E hE
  exact (Finset.mem_filter.mp hE).1
theorem Ζtt
    (H : Family α) (A : Edge α) (hAdm : Admissible H) :
    Admissible (Ζbu H A) :=
  Ζvd (Ζco H A) hAdm
theorem Ζva
    (H : Family α) (A : Edge α) (hU : Uniform 3 H) :
    Uniform 3 (Ζbu H A) := by
  intro E hE
  exact hU (Ζco H A hE)
theorem Ζvq
    (H K : Family α) (V : Edge α) (hHK : H ⊆ K) :
    Ζbp H V ⊆ Ζbp K V := by
  intro p hp
  obtain ⟨hpV, E, hEH, hpE⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hpV, ⟨E, hHK hEH, hpE⟩⟩
theorem Ζvr
    (H K : Family α) (V : Edge α) (hHK : H ⊆ K) :
    Ζac H V ⊆ Ζac K V := by
  intro q hq
  obtain ⟨hqV, p, hpV, x, hx, y, hy, hxy, hDisj, hpx, hpy⟩ :=
    Finset.mem_filter.mp hq
  exact Finset.mem_filter.mpr
    ⟨hqV, ⟨p, hpV, x, hx, y, hy, hxy, hDisj,
      hHK hpx, hHK hpy⟩⟩
def Ζda
    (H : Family α) (A : Edge α) (x : α) : Edge α :=
  (Ζcz H A x).biUnion (Ζaw H A)
def Ζec
    (H : Family α) (V A : Edge α) : Family α :=
  (V \ A).biUnion fun x =>
    (Ζda H A x).image fun y => ({x, y} : Edge α)
theorem Ζgc
    (H : Family α) (A : Edge α) (x y : α) :
    y ∈ Ζda H A x ↔
      ∃ p ∈ Ζcz H A x,
        y ∈ Ζaw H A p := by
  simp [Ζda]
theorem Ζgi
    (H : Family α) (A : Edge α) (x : α) :
    Ζda H A x ⊆ A := by
  intro y hy
  obtain ⟨p, _, hyp⟩ := (Ζgc H A x y).mp hy
  exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hyp).1).1
theorem Ζrt
    (H : Family α) (V A : Edge α)
    (hAV : A ⊆ V)
    {x y : α}
    (hx : x ∈ V \ A)
    (hy : y ∈ Ζda H A x) :
    ({x, y} : Edge α) ∈ Ζac H V := by
  obtain ⟨hxV, hxA⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨p, hpTrace, hyN⟩ :=
    (Ζgc H A x y).mp hy
  obtain ⟨hpCand, hpx⟩ := Finset.mem_filter.mp hpTrace
  obtain ⟨hpA, hp2⟩ := Finset.mem_powersetCard.mp hpCand
  obtain ⟨hyC, hpy⟩ := Finset.mem_filter.mp hyN
  obtain ⟨hyA, hyp⟩ := Finset.mem_sdiff.mp hyC
  have hxy : x ≠ y := fun h => hxA (h ▸ hyA)
  have hCell : ({x, y} : Edge α) ∈ V.powersetCard 2 := by
    apply Finset.mem_powersetCard.mpr
    constructor
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact hxV
      · exact hAV (Finset.mem_singleton.mp hv ▸ hyA)
    · exact Finset.card_pair hxy
  have hpV : p ∈ V.powersetCard 2 :=
    Finset.mem_powersetCard.mpr
      ⟨hpA.trans hAV, hp2⟩
  have hDisj : Disjoint p ({x, y} : Edge α) := by
    apply Finset.disjoint_left.mpr
    intro v hvp hvCell
    rcases Finset.mem_insert.mp hvCell with hvx | hvy
    · exact hxA (hpA (hvx ▸ hvp))
    · exact hyp (Finset.mem_singleton.mp hvy ▸ hvp)
  exact Finset.mem_filter.mpr
    ⟨hCell, ⟨p, hpV, x, by simp, y, by simp, hxy,
      hDisj, hpx, hpy⟩⟩
theorem Ζmo
    (H : Family α) (V A : Edge α) (hAV : A ⊆ V) :
    Ζec H V A ⊆ Ζac H V := by
  intro q hq
  obtain ⟨x, hx, hqX⟩ := Finset.mem_biUnion.mp hq
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hqX
  exact Ζrt H V A hAV hx hy
private theorem Ζst
    (H : Family α) (V A p : Edge α)
    (hAV : A ⊆ V)
    {x y : α}
    (hx : x ∈ V \ A)
    (hp : p ∈ Ζcz H A x)
    (hy : y ∈ Ζaw H A p) :
    p ∈ Ζe H V x y := by
  obtain ⟨_, hxA⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hpCand, hpx⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpA, hp2⟩ := Finset.mem_powersetCard.mp hpCand
  obtain ⟨hyC, hpy⟩ := Finset.mem_filter.mp hy
  have hyNotP := (Finset.mem_sdiff.mp hyC).2
  have hDisj : Disjoint p ({x, y} : Edge α) := by
    apply Finset.disjoint_left.mpr
    intro v hvp hvPair
    rcases Finset.mem_insert.mp hvPair with hvx | hvy
    · exact hxA (hpA (hvx ▸ hvp))
    · exact hyNotP (Finset.mem_singleton.mp hvy ▸ hvp)
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_powersetCard.mpr
      ⟨hpA.trans hAV, hp2⟩, hDisj, hpx, hpy⟩
theorem Ζmp
    (H : Family α) (V A : Edge α)
    (hAdm : Admissible H) (hAV : A ⊆ V)
    {x y : α}
    (hx : x ∈ V \ A)
    (hy : y ∈ Ζda H A x) :
    ({x, y} : Edge α) ∉ Ζac (Ζbu H A) V := by
  obtain ⟨_, hxA⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨p, hpTrace, hyN⟩ :=
    (Ζgc H A x y).mp hy
  obtain ⟨hpCand, _⟩ := Finset.mem_filter.mp hpTrace
  have hpA := (Finset.mem_powersetCard.mp hpCand).1
  have hyA : y ∈ A :=
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hyN).1).1
  have hyNotP : y ∉ p :=
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hyN).1).2
  have hxy : x ≠ y := fun h => hxA (h ▸ hyA)
  have hpOrig := Ζst H V A p
    hAV hx hpTrace hyN
  intro hCell
  obtain ⟨_, ⟨r, hrClean⟩⟩ :=
    (Ζas
      (Ζbu H A) V ({x, y} : Edge α)).mp hCell
  have hrClean' := (Ζr
    (Ζbu H A) V hxy r).mp hrClean
  obtain ⟨hrV, hrDisj, hrxClean, hryClean⟩ :=
    Finset.mem_filter.mp hrClean'
  have hrOrig : r ∈ Ζe H V x y :=
    Finset.mem_filter.mpr
      ⟨hrV, hrDisj,
        Ζco H A hrxClean,
        Ζco H A hryClean⟩
  have hMeet : ¬ Disjoint p r :=
    Ζdu hAdm hxy hpOrig hrOrig
  have hInter : (p ∩ r).Nonempty := by
    by_contra h
    exact hMeet (Finset.disjoint_iff_inter_eq_empty.mpr
      (Finset.not_nonempty_iff_eq_empty.mp h))
  obtain ⟨t, ht⟩ := hInter
  obtain ⟨htP, htR⟩ := Finset.mem_inter.mp ht
  have htA : t ∈ A := hpA htP
  have hty : t ≠ y := fun h => hyNotP (h ▸ htP)
  have hSub : ({t, y} : Edge α) ⊆ (r ∪ {y}) ∩ A := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact Finset.mem_inter.mpr
        ⟨Finset.mem_union_left _ htR, htA⟩
    · have hvy : v = y := Finset.mem_singleton.mp hv
      subst v
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_union_right _ (by simp), hyA⟩
  have hTwo : 2 ≤ ((r ∪ {y}) ∩ A).card := by
    have h := Finset.card_le_card hSub
    rw [Finset.card_pair hty] at h
    exact h
  have hOne := (Finset.mem_filter.mp hryClean).2
  exact (by omega : False)
private theorem Ζoo
    (p q : Edge α) (x : α)
    (hxp : x ∉ p) (hxq : x ∉ q)
    (h : p ∪ {x} = q ∪ {x}) : p = q := by
  have he := congrArg (fun S : Edge α => S.erase x) h
  simpa [Finset.union_singleton, Finset.erase_insert hxp,
    Finset.erase_insert hxq] using he
private theorem Ζtk
    (p q : Edge α) {x y : α}
    (hxq : x ∉ q) (hxy : x ≠ y) :
    p ∪ {x} ≠ q ∪ {y} := by
  intro h
  have hx : x ∈ q ∪ {y} := h ▸ (by simp : x ∈ p ∪ {x})
  rcases Finset.mem_union.mp hx with hxq' | hxy'
  · exact hxq hxq'
  · exact hxy (Finset.mem_singleton.mp hxy')
theorem Ζjf
    (H : Family α) (V A : Edge α)
    (hU : Uniform 3 H) (hA : Ζar H A)
    (hAV : A ⊆ V)
    {x y : α} (hxy : x ≠ y)
    (hq : ({x, y} : Edge α) ∈ A.powersetCard 2) :
    ∃ p : Edge α,
      p ⊆ A \ ({x, y} : Edge α) ∧
      p ∈ Ζe H V x y := by
  let B := A \ ({x, y} : Edge α)
  have hqA := (Finset.mem_powersetCard.mp hq).1
  have hBcard : B.card = 3 := by
    rw [Finset.card_sdiff_of_subset hqA, hA.1,
      (Finset.mem_powersetCard.mp hq).2]
  have hPairs : (B.powersetCard 2).card = 3 := by
    rw [Finset.card_powersetCard, hBcard]
    decide
  have hTwo : 1 < (B.powersetCard 2).card := by omega
  obtain ⟨p, hp, r, hr, hpr⟩ := Finset.one_lt_card.mp hTwo
  have hpB := (Finset.mem_powersetCard.mp hp).1
  have hrB := (Finset.mem_powersetCard.mp hr).1
  have hpA : p ∈ A.powersetCard 2 :=
    Finset.mem_powersetCard.mpr
      ⟨hpB.trans Finset.sdiff_subset,
        (Finset.mem_powersetCard.mp hp).2⟩
  have hrA : r ∈ A.powersetCard 2 :=
    Finset.mem_powersetCard.mpr
      ⟨hrB.trans Finset.sdiff_subset,
        (Finset.mem_powersetCard.mp hr).2⟩
  have hxA : x ∈ A := hqA (by simp)
  have hyA : y ∈ A := hqA (by simp)
  have hxp : x ∉ p := by
    intro hx
    exact (Finset.mem_sdiff.mp (hpB hx)).2 (by simp)
  have hyp : y ∉ p := by
    intro hy
    exact (Finset.mem_sdiff.mp (hpB hy)).2 (by simp)
  have hxr : x ∉ r := by
    intro hx
    exact (Finset.mem_sdiff.mp (hrB hx)).2 (by simp)
  have hyr : y ∉ r := by
    intro hy
    exact (Finset.mem_sdiff.mp (hrB hy)).2 (by simp)
  have hpxC := Ζcp A p hpA
    (Finset.mem_sdiff.mpr ⟨hxA, hxp⟩)
  have hpyC := Ζcp A p hpA
    (Finset.mem_sdiff.mpr ⟨hyA, hyp⟩)
  have hrxC := Ζcp A r hrA
    (Finset.mem_sdiff.mpr ⟨hxA, hxr⟩)
  have hryC := Ζcp A r hrA
    (Finset.mem_sdiff.mpr ⟨hyA, hyr⟩)
  have hrxNeP : r ∪ {x} ≠ p ∪ {x} :=
    fun h => hpr (Ζoo r p x hxr hxp h).symm
  have hryNeP : r ∪ {y} ≠ p ∪ {y} :=
    fun h => hpr (Ζoo r p y hyr hyp h).symm
  have hrxNePY : r ∪ {x} ≠ p ∪ {y} :=
    Ζtk r p hxp hxy
  have hryNePX : r ∪ {y} ≠ p ∪ {x} :=
    Ζtk r p hyp hxy.symm
  have hDisjP : Disjoint p ({x, y} : Edge α) := by
    apply Finset.disjoint_left.mpr
    intro a ha haxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at haxy
    rcases haxy with h | h
    · exact hxp (h ▸ ha)
    · exact hyp (h ▸ ha)
  have hDisjR : Disjoint r ({x, y} : Edge α) := by
    apply Finset.disjoint_left.mpr
    intro a ha haxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at haxy
    rcases haxy with h | h
    · exact hxr (h ▸ ha)
    · exact hyr (h ▸ ha)
  have hpV : p ∈ V.powersetCard 2 :=
    Finset.mem_powersetCard.mpr
      ⟨(Finset.mem_powersetCard.mp hpA).1.trans hAV,
        (Finset.mem_powersetCard.mp hpA).2⟩
  have hrV : r ∈ V.powersetCard 2 :=
    Finset.mem_powersetCard.mpr
      ⟨(Finset.mem_powersetCard.mp hrA).1.trans hAV,
        (Finset.mem_powersetCard.mp hrA).2⟩
  by_cases hPX : p ∪ {x} ∈ H
  · by_cases hPY : p ∪ {y} ∈ H
    · exact ⟨p, hpB, Finset.mem_filter.mpr
        ⟨hpV, hDisjP, hPX, hPY⟩⟩
    · have hRX : r ∪ {x} ∈ H :=
        (Ζer H A hU hA hrxC hpyC hrxNePY).resolve_right hPY
      have hRY : r ∪ {y} ∈ H :=
        (Ζer H A hU hA hryC hpyC hryNeP).resolve_right hPY
      exact ⟨r, hrB, Finset.mem_filter.mpr
        ⟨hrV, hDisjR, hRX, hRY⟩⟩
  · have hRX : r ∪ {x} ∈ H :=
      (Ζer H A hU hA hrxC hpxC hrxNeP).resolve_right hPX
    have hRY : r ∪ {y} ∈ H :=
      (Ζer H A hU hA hryC hpxC hryNePX).resolve_right hPX
    exact ⟨r, hrB, Finset.mem_filter.mpr
      ⟨hrV, hDisjR, hRX, hRY⟩⟩
theorem Ζls
    (H : Family α) (V A p : Edge α)
    (hAdm : Admissible H)
    {x y : α} (hxy : x ≠ y)
    (hyA : y ∈ A) (hpA : p ⊆ A) (hyNotP : y ∉ p)
    (hpOrig : p ∈ Ζe H V x y) :
    ({x, y} : Edge α) ∉ Ζac (Ζbu H A) V := by
  intro hCell
  obtain ⟨_, ⟨r, hrClean⟩⟩ :=
    (Ζas
      (Ζbu H A) V ({x, y} : Edge α)).mp hCell
  have hrClean' := (Ζr
    (Ζbu H A) V hxy r).mp hrClean
  obtain ⟨hrV, hrDisj, hrxClean, hryClean⟩ :=
    Finset.mem_filter.mp hrClean'
  have hrOrig : r ∈ Ζe H V x y :=
    Finset.mem_filter.mpr
      ⟨hrV, hrDisj,
        Ζco H A hrxClean,
        Ζco H A hryClean⟩
  have hMeet : ¬ Disjoint p r :=
    Ζdu hAdm hxy hpOrig hrOrig
  have hInter : (p ∩ r).Nonempty := by
    by_contra h
    exact hMeet (Finset.disjoint_iff_inter_eq_empty.mpr
      (Finset.not_nonempty_iff_eq_empty.mp h))
  obtain ⟨t, ht⟩ := hInter
  obtain ⟨htP, htR⟩ := Finset.mem_inter.mp ht
  have htA : t ∈ A := hpA htP
  have hty : t ≠ y := fun h => hyNotP (h ▸ htP)
  have hSub : ({t, y} : Edge α) ⊆ (r ∪ {y}) ∩ A := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact Finset.mem_inter.mpr
        ⟨Finset.mem_union_left _ htR, htA⟩
    · have hvy : v = y := Finset.mem_singleton.mp hv
      subst v
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_union_right _ (by simp), hyA⟩
  have hTwo : 2 ≤ ((r ∪ {y}) ∩ A).card := by
    have h := Finset.card_le_card hSub
    rw [Finset.card_pair hty] at h
    exact h
  have hOne := (Finset.mem_filter.mp hryClean).2
  omega
theorem Ζlt
    (H : Family α) (V A : Edge α)
    (hU : Uniform 3 H) (hAdm : Admissible H)
    (hA : Ζar H A) (hAV : A ⊆ V)
    {x y : α} (hxy : x ≠ y)
    (hq : ({x, y} : Edge α) ∈ A.powersetCard 2) :
    ({x, y} : Edge α) ∉ Ζac (Ζbu H A) V := by
  obtain ⟨p, hpB, hpLink⟩ :=
    Ζjf H V A hU hA hAV hxy hq
  have hqA := (Finset.mem_powersetCard.mp hq).1
  have hyA : y ∈ A := hqA (by simp)
  have hpA : p ⊆ A := hpB.trans Finset.sdiff_subset
  have hyNotP : y ∉ p := by
    intro hy
    exact (Finset.mem_sdiff.mp (hpB hy)).2 (by simp)
  exact Ζls H V A p
    hAdm hxy hyA hpA hyNotP hpLink
theorem Ζqm
    (H : Family α) (V A : Edge α)
    (hU : Uniform 3 H) (hA : Ζar H A)
    (hAV : A ⊆ V)
    {x y : α} (hxy : x ≠ y)
    (hq : ({x, y} : Edge α) ∈ A.powersetCard 2) :
    ({x, y} : Edge α) ∈ Ζac H V := by
  obtain ⟨p, _, hpLink⟩ :=
    Ζjf H V A hU hA hAV hxy hq
  exact (Ζas H V ({x, y} : Edge α)).mpr
    ⟨Finset.mem_powersetCard.mpr
      ⟨(Finset.mem_powersetCard.mp hq).1.trans hAV,
        (Finset.mem_powersetCard.mp hq).2⟩,
      ⟨p, (Ζr H V hxy p).mpr hpLink⟩⟩
theorem Ζlu
    (H : Family α) (V A : Edge α)
    (hU : Uniform 3 H) (hA : Ζar H A)
    (hAV : A ⊆ V) :
    A.powersetCard 2 ⊆ Ζac H V := by
  intro q hq
  obtain ⟨x, y, hxy, rfl⟩ :=
    Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hq).2
  exact Ζqm H V A hU hA hAV hxy hq
theorem Ζjj
    (H : Family α) (V A : Edge α)
    (hU : Uniform 3 H) (hAdm : Admissible H)
    (hA : Ζar H A) (hAV : A ⊆ V)
    {q : Edge α} (hq : q ∈ A.powersetCard 2) :
    q ∉ Ζac (Ζbu H A) V := by
  obtain ⟨x, y, hxy, rfl⟩ :=
    Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hq).2
  exact Ζlt H V A
    hU hAdm hA hAV hxy hq
theorem Ζlv
    (H : Family α) (V A : Edge α)
    (hU : Uniform 3 H) (hA : Ζar H A)
    (hAV : A ⊆ V) :
    A.powersetCard 2 ⊆ Ζbp H V := by
  intro q hq
  have hN := Ζib H A q hU hA hq
  obtain ⟨z, hz⟩ : (Ζaw H A q).Nonempty := by
    apply Finset.card_pos.mp
    omega
  have hzH : q ∪ {z} ∈ H := (Finset.mem_filter.mp hz).2
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_powersetCard.mpr
      ⟨(Finset.mem_powersetCard.mp hq).1.trans hAV,
        (Finset.mem_powersetCard.mp hq).2⟩,
      ⟨q ∪ {z}, hzH, Finset.subset_union_left⟩⟩
theorem Ζjk
    (H : Family α) (V A : Edge α)
    {q : Edge α} (hq : q ∈ A.powersetCard 2) :
    q ∉ Ζbp (Ζbu H A) V := by
  intro hqClean
  obtain ⟨_, E, hEClean, hqE⟩ := Finset.mem_filter.mp hqClean
  have hqA := (Finset.mem_powersetCard.mp hq).1
  have hqSub : q ⊆ E ∩ A := Finset.subset_inter hqE hqA
  have hTwo : 2 ≤ (E ∩ A).card := by
    have h := Finset.card_le_card hqSub
    rw [(Finset.mem_powersetCard.mp hq).2] at h
    exact h
  have hOne := (Finset.mem_filter.mp hEClean).2
  omega
private theorem Ζvk
    (A : Edge α) {x : α} (hxA : x ∉ A) :
    Set.InjOn (fun y : α => ({x, y} : Edge α)) A := by
  intro y hy z hz h
  change ({x, y} : Edge α) = ({x, z} : Edge α) at h
  have hyx : y ≠ x := fun e => hxA (e ▸ hy)
  have hymem : y ∈ ({x, z} : Edge α) := h ▸ (by simp)
  rcases Finset.mem_insert.mp hymem with e | e
  · exact False.elim (hyx e)
  · exact Finset.mem_singleton.mp e
private theorem Ζtf
    (A : Edge α) {x x' : α}
    (hx : x ∉ A) (hxx' : x ≠ x')
    (Y Z : Edge α) (hZA : Z ⊆ A) :
    Disjoint (Y.image fun y => ({x, y} : Edge α))
      (Z.image fun z => ({x', z} : Edge α)) := by
  apply Finset.disjoint_left.mpr
  intro q hqY hqZ
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hqY
  obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp hqZ
  have hxmem : x ∈ ({x', z} : Edge α) := heq ▸ (by simp)
  rcases Finset.mem_insert.mp hxmem with e | e
  · exact hxx' e
  · have hxz : x = z := Finset.mem_singleton.mp e
    exact hx (hxz.symm ▸ hZA hz)
theorem Ζpa
    (H : Family α) (V A : Edge α) :
    (Ζec H V A).card =
      ∑ x ∈ V \ A, (Ζda H A x).card := by
  unfold Ζec
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro x hx
    apply Finset.card_image_of_injOn
    intro y hy z hz heq
    exact Ζvk A (Finset.mem_sdiff.mp hx).2
      (Ζgi H A x hy)
      (Ζgi H A x hz) heq
  · intro x hx x' hx' hxx'
    exact Ζtf A
      (Finset.mem_sdiff.mp hx).2 hxx'
      (Ζda H A x)
      (Ζda H A x')
      (Ζgi H A x')
theorem Ζky
    (H : Family α) (V A : Edge α)
    (hU : Uniform 3 H) (hAdm : Admissible H)
    (hA : Ζar H A) :
    2 * (∑ x ∈ V \ A, (Ζcz H A x).card) ≤
      (Ζec H V A).card := by
  rw [Ζpa]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x hx
  exact Ζss H A x hU hAdm hA
    (Finset.mem_sdiff.mp hx).2
theorem Ζlj
    (H : Family α) (V A : Edge α) :
    Disjoint (Ζec H V A) (A.powersetCard 2) := by
  apply Finset.disjoint_left.mpr
  intro q hq hqA
  obtain ⟨x, hx, hqX⟩ := Finset.mem_biUnion.mp hq
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hqX
  exact (Finset.mem_sdiff.mp hx).2
    ((Finset.mem_powersetCard.mp hqA).1 (by simp))
private theorem Ζrp
    {β : Type*} [DecidableEq β]
    (S T B : Finset β) (hT : T ⊆ S) (hB : B ⊆ S)
    (hDisj : Disjoint B T) :
    B.card + T.card ≤ S.card := by
  rw [← Finset.card_union_of_disjoint hDisj]
  exact Finset.card_le_card (Finset.union_subset hB hT)
theorem Ζoe
    (H : Family α) (V A : Edge α)
    (hU : Uniform 3 H) (hA : Ζar H A)
    (hAV : A ⊆ V) :
    10 + (Ζbp (Ζbu H A) V).card ≤
      (Ζbp H V).card := by
  have hCount : (A.powersetCard 2).card = 10 := by
    rw [Finset.card_powersetCard, hA.1]
    decide
  rw [← hCount]
  apply Ζrp
  · exact Ζvq _ _ V (Ζco H A)
  · exact Ζlv H V A hU hA hAV
  · apply Finset.disjoint_left.mpr
    intro q hq
    exact Ζjk H V A hq
theorem Ζof
    (H : Family α) (V A : Edge α)
    (hU : Uniform 3 H) (hAdm : Admissible H)
    (hA : Ζar H A) (hAV : A ⊆ V) :
    10 + (Ζec H V A).card +
        (Ζac (Ζbu H A) V).card ≤
      (Ζac H V).card := by
  have hCount : (A.powersetCard 2).card = 10 := by
    rw [Finset.card_powersetCard, hA.1]
    decide
  have hDisj :=
    Ζlj H V A
  have hUnionCard :
      (A.powersetCard 2 ∪ Ζec H V A).card =
        10 + (Ζec H V A).card := by
    rw [Finset.card_union_of_disjoint hDisj.symm, hCount]
  rw [← hUnionCard]
  apply Ζrp
  · exact Ζvr _ _ V (Ζco H A)
  · exact Finset.union_subset
      (Ζlu H V A hU hA hAV)
      (Ζmo H V A hAV)
  · apply Finset.disjoint_left.mpr
    intro q hq
    rcases Finset.mem_union.mp hq with hqA | hqCert
    · exact Ζjj
        H V A hU hAdm hA hAV hqA
    · obtain ⟨x, hx, hqX⟩ := Finset.mem_biUnion.mp hqCert
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hqX
      exact Ζmp
        H V A hAdm hAV hx hy
def Ζij
    (H : Family α) (V A : Edge α) : Family α :=
  (V \ A).biUnion fun x =>
    (Ζcz H A x).image fun p => p ∪ {x}
theorem Ζuh
    (H : Family α) (V A : Edge α)
    (hU : Uniform 3 H)
    (hGround : ∀ E ∈ H, E ⊆ V) :
    H \ Ζbu H A ⊆
      Ζfq H A ∪ Ζij H V A := by
  intro E hRemoved
  obtain ⟨hEH, hNotClean⟩ := Finset.mem_sdiff.mp hRemoved
  have hAtLeast : 2 ≤ (E ∩ A).card := by
    by_contra h
    have hOne : (E ∩ A).card ≤ 1 := by omega
    exact hNotClean (Finset.mem_filter.mpr ⟨hEH, hOne⟩)
  by_cases hEA : E ⊆ A
  · exact Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨hEH, hEA⟩)
  · have hOutNonempty : (E \ A).Nonempty := by
      by_contra h
      exact hEA (Finset.sdiff_eq_empty_iff_subset.mp
        (Finset.not_nonempty_iff_eq_empty.mp h))
    have hCardSplit := Finset.card_sdiff_add_card_inter E A
    have hCardE := hU hEH
    have hOutCard : (E \ A).card = 1 := by
      have hPos := Finset.card_pos.mpr hOutNonempty
      omega
    obtain ⟨x, hOutEq⟩ := Finset.card_eq_one.mp hOutCard
    have hxOut : x ∈ E \ A := hOutEq.symm ▸ (by simp)
    have hxV : x ∈ V \ A :=
      Finset.mem_sdiff.mpr
        ⟨hGround E hEH (Finset.mem_sdiff.mp hxOut).1,
          (Finset.mem_sdiff.mp hxOut).2⟩
    have hCoreCard : (E ∩ A).card = 2 := by omega
    have hCore : E ∩ A ∈ A.powersetCard 2 :=
      Finset.mem_powersetCard.mpr
        ⟨Finset.inter_subset_right, hCoreCard⟩
    have hEdgeEq : E = (E ∩ A) ∪ {x} := by
      calc
        E = (E \ A) ∪ (E ∩ A) :=
          (Finset.sdiff_union_inter E A).symm
        _ = (E ∩ A) ∪ {x} := by rw [hOutEq]; ac_rfl
    have hTrace : E ∩ A ∈ Ζcz H A x :=
      Finset.mem_filter.mpr ⟨hCore, hEdgeEq ▸ hEH⟩
    exact Finset.mem_union_right _
      (Finset.mem_biUnion.mpr
        ⟨x, hxV, Finset.mem_image.mpr
          ⟨E ∩ A, hTrace, hEdgeEq.symm⟩⟩)
theorem Ζui
    (H : Family α) (A : Edge α)
    (hU : Uniform 3 H) (hA : A.card = 5) :
    (Ζfq H A).card ≤ 10 := by
  have hSub : Ζfq H A ⊆ A.powersetCard 3 := by
    intro E hE
    obtain ⟨hEH, hEA⟩ := Finset.mem_filter.mp hE
    exact Finset.mem_powersetCard.mpr ⟨hEA, hU hEH⟩
  have hCard := Finset.card_le_card hSub
  rwa [Finset.card_powersetCard, hA] at hCard
theorem Ζno
    (H : Family α) (V A : Edge α) :
    (Ζij H V A).card ≤
      ∑ x ∈ V \ A, (Ζcz H A x).card := by
  unfold Ζij
  calc
    ((V \ A).biUnion fun x =>
        (Ζcz H A x).image fun p => p ∪ {x}).card
      ≤ ∑ x ∈ V \ A,
          ((Ζcz H A x).image fun p => p ∪ {x}).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ x ∈ V \ A, (Ζcz H A x).card := by
      apply Finset.sum_le_sum
      intro x hx
      exact Finset.card_image_le
theorem Ζtl
    (H : Family α) (V A : Edge α)
    (hU : Uniform 3 H)
    (hGround : ∀ E ∈ H, E ⊆ V)
    (hA : A.card = 5) :
    (H \ Ζbu H A).card ≤
      10 + ∑ x ∈ V \ A, (Ζcz H A x).card := by
  have hCover := Ζuh H V A hU hGround
  have hInternal := Ζui H A hU hA
  have hExternal := Ζno H V A
  calc
    (H \ Ζbu H A).card
      ≤ (Ζfq H A ∪ Ζij H V A).card :=
        Finset.card_le_card hCover
    _ ≤ (Ζfq H A).card +
        (Ζij H V A).card := Finset.card_union_le _ _
    _ ≤ 10 + ∑ x ∈ V \ A, (Ζcz H A x).card := by omega
theorem Ζnk
    (H : Family α) (V A : Edge α)
    (hU : Uniform 3 H)
    (hGround : ∀ E ∈ H, E ⊆ V)
    (hA : A.card = 5) :
    H.card ≤ (Ζbu H A).card +
      10 + ∑ x ∈ V \ A, (Ζcz H A x).card := by
  have hRemoved := Ζtl H V A hU hGround hA
  have hPartition := Finset.card_sdiff_add_card_eq_card
    (Ζco H A)
  omega
theorem Ζlk
    (H : Family α) (V A : Edge α)
    (hU : Uniform 3 H) (hAdm : Admissible H)
    (hGround : ∀ E ∈ H, E ⊆ V)
    (hA : Ζar H A) (hAV : A ⊆ V) :
    2 * H.card +
        (Ζbp (Ζbu H A) V).card +
        (Ζac (Ζbu H A) V).card ≤
      2 * (Ζbu H A).card +
        (Ζbp H V).card + (Ζac H V).card := by
  have hEdges := Ζnk H V A
    hU hGround hA.1
  have hPairs := Ζoe H V A
    hU hA hAV
  have hCells := Ζof H V A
    hU hAdm hA hAV
  have hCert := Ζky
    H V A hU hAdm hA
  omega
theorem Ζvb
    (H : Family α) (A : Edge α)
    (hU : Uniform 3 H)
    (hA : Ζar H A) :
    (Ζbu H A).card < H.card := by
  have hPos : 0 < (Ζfq H A).card := by
    have hDense := hA.2
    omega
  obtain ⟨E, hE⟩ := Finset.card_pos.mp hPos
  obtain ⟨hEH, hEA⟩ := Finset.mem_filter.mp hE
  have hNotClean : E ∉ Ζbu H A := by
    intro hEClean
    have hOne := (Finset.mem_filter.mp hEClean).2
    have hInter : E ∩ A = E := Finset.inter_eq_left.mpr hEA
    rw [hInter, hU hEH] at hOne
    omega
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset
    (Ζco H A)).mpr
  exact ⟨E, hEH, hNotClean⟩
private theorem Ζur
    (V : Edge α) (n : ℕ) :
    ∀ H : Family α, H.card = n →
      Uniform 3 H → Admissible H →
      (∀ E ∈ H, E ⊆ V) →
      ∃ H₀ : Family α,
        H₀ ⊆ H ∧
        (∀ A : Edge α, A ⊆ V → ¬ Ζar H₀ A) ∧
        2 * H.card + (Ζbp H₀ V).card +
            (Ζac H₀ V).card ≤
          2 * H₀.card + (Ζbp H V).card +
            (Ζac H V).card := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H hCard hU hAdm hGround
    by_cases hExists : ∃ A : Edge α, A ⊆ V ∧ Ζar H A
    · obtain ⟨A, hAV, hA⟩ := hExists
      let H₁ := Ζbu H A
      have hH₁sub : H₁ ⊆ H := Ζco H A
      have hH₁lt : H₁.card < n := by
        change (Ζbu H A).card < n
        rw [← hCard]
        exact Ζvb H A hU hA
      have hH₁ground : ∀ E ∈ H₁, E ⊆ V := by
        intro E hEH₁
        exact hGround E (hH₁sub hEH₁)
      obtain ⟨H₀, hH₀sub, hFree, hBal₁⟩ :=
        ih H₁.card hH₁lt H₁ rfl
          (Ζva H A hU)
          (Ζtt H A hAdm)
          hH₁ground
      have hBal₀ :=
        Ζlk
          H V A hU hAdm hGround hA hAV
      change 2 * H.card + (Ζbp H₁ V).card +
          (Ζac H₁ V).card ≤
        2 * H₁.card + (Ζbp H V).card +
          (Ζac H V).card at hBal₀
      refine ⟨H₀, hH₀sub.trans hH₁sub, hFree, ?_⟩
      omega
    · refine ⟨H, Finset.Subset.refl H, ?_, ?_⟩
      · intro A hAV hNear
        exact hExists ⟨A, hAV, hNear⟩
      · omega
theorem Ζtm
    (H : Family α) (V : Edge α)
    (hU : Uniform 3 H) (hAdm : Admissible H)
    (hGround : ∀ E ∈ H, E ⊆ V) :
    ∃ H₀ : Family α,
      H₀ ⊆ H ∧
      (∀ A : Edge α, A ⊆ V → ¬ Ζar H₀ A) ∧
      2 * H.card + (Ζbp H₀ V).card +
          (Ζac H₀ V).card ≤
        2 * H₀.card + (Ζbp H V).card +
          (Ζac H V).card :=
  Ζur V H.card H rfl hU hAdm hGround
theorem Ζqn
    (H : Family α) (V : Edge α)
    (hU : Uniform 3 H) (hAdm : Admissible H)
    (hGround : ∀ E ∈ H, E ⊆ V)
    (hBase : ∀ K : Family α,
      Uniform 3 K → Admissible K →
      (∀ E ∈ K, E ⊆ V) →
      (∀ A : Edge α, A ⊆ V → ¬ Ζar K A) →
      2 * K.card ≤ (Ζbp K V).card + (Ζac K V).card) :
    2 * H.card ≤ (Ζbp H V).card + (Ζac H V).card := by
  obtain ⟨H₀, hSub, hFree, hBalance⟩ :=
    Ζtm H V hU hAdm hGround
  have hBase₀ := hBase H₀
    (fun E hE => hU (hSub hE))
    (Ζvd hSub hAdm)
    (fun E hE => hGround E (hSub hE))
    hFree
  omega
end JSP523.Rank3
end
section
namespace JSP523.Rank3
def Ζg (d : ℕ) : ℚ :=
  if d ≤ 3 then 0 else ((d : ℚ) - 3) / (d : ℚ)
def Ζal (d : ℕ) : ℚ :=
  if d = 0 then 0 else Ζcm d / (d : ℚ)
def Ζfx (d e : ℕ) : ℚ :=
  Ζg d + Ζg e -
    ((d : ℚ) - (e : ℚ)) * (Ζg d - Ζg e)
theorem Ζek (d : ℕ) : 0 ≤ Ζg d := by
  by_cases hsmall : d ≤ 3
  · simp [Ζg, hsmall]
  · have hd : 4 ≤ d := by omega
    have hdpos : (0 : ℚ) < d := by exact_mod_cast (by omega : 0 < d)
    have hnum : (0 : ℚ) ≤ (d : ℚ) - 3 := by
      have : (4 : ℚ) ≤ d := by exact_mod_cast hd
      linarith
    simp only [Ζg, Ζdp hsmall]
    exact div_nonneg hnum hdpos.le
theorem Ζqo (d : ℕ) : Ζg d < 1 := by
  by_cases hsmall : d ≤ 3
  · simp [Ζg, hsmall]
  · have hd : 4 ≤ d := by omega
    have hdpos : (0 : ℚ) < d := by exact_mod_cast (by omega : 0 < d)
    simp only [Ζg, Ζdp hsmall]
    apply (div_lt_iff₀ hdpos).mpr
    linarith
theorem Ζdk
    {d : ℕ} (hd : d ≤ 3) : Ζg d = 0 := by
  simp [Ζg, hd]
theorem Ζmu (d : ℕ) :
    (d : ℚ) * Ζg d = Ζbb d := by
  by_cases hsmall : d ≤ 3
  · have hsurplus : ¬ 3 < d := by omega
    simp [Ζg, Ζbb, hsmall, hsurplus]
  · have hlarge : 3 < d := by omega
    have hdne : (d : ℚ) ≠ 0 := by
      exact_mod_cast (by omega : d ≠ 0)
    simp only [Ζg, Ζdp hsmall,
      Ζbb, Ζie hlarge]
    field_simp
theorem Ζdi {d e : ℕ} (hde : d ≤ e) :
    Ζg d ≤ Ζg e := by
  by_cases hdsmall : d ≤ 3
  · rw [Ζdk hdsmall]
    exact Ζek e
  · have hesmall : ¬ e ≤ 3 := by omega
    have hdpos : (0 : ℚ) < d := by exact_mod_cast (by omega : 0 < d)
    have hepos : (0 : ℚ) < e := by exact_mod_cast (by omega : 0 < e)
    have hcast : (d : ℚ) ≤ (e : ℚ) := by exact_mod_cast hde
    simp only [Ζg, Ζdp hdsmall,
      Ζdp hesmall]
    apply (div_le_div_iff₀ hdpos hepos).mpr
    nlinarith
theorem Ζme (d : ℕ) :
    Ζal d = ((d : ℚ) - 2) * Ζg d := by
  by_cases hd0 : d = 0
  · subst d; norm_num [Ζal, Ζg]
  by_cases hsmall : d ≤ 3
  · have hcases : d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases hcases with h | h | h
    · subst d; norm_num [Ζal, Ζcm, Ζg]
    · subst d; norm_num [Ζal, Ζcm, Ζg]
    · subst d; norm_num [Ζal, Ζcm, Ζg]
  · have hd : 4 ≤ d := by omega
    have hdq : (d : ℚ) ≠ 0 := by
      exact_mod_cast (by omega : d ≠ 0)
    simp [Ζal, Ζcm, Ζg, hd, hsmall, hd0]
    rw [mul_div_assoc]
theorem Ζgs (d : ℕ) :
    (d : ℚ) * Ζal d = Ζcm d := by
  by_cases hd0 : d = 0
  · subst d
    norm_num [Ζal, Ζcm]
  · have hdne : (d : ℚ) ≠ 0 := by exact_mod_cast hd0
    simp only [Ζal, Ζdp hd0]
    field_simp
theorem Ζvp (d e : ℕ) : Ζfx d e = Ζfx e d := by
  unfold Ζfx
  ring
private theorem Ζny
    {d e : ℕ} (hde : d ≤ e) :
    Ζfx d e ≤ 2 * Ζg d := by
  by_cases heq : d = e
  · subst e
    unfold Ζfx
    nlinarith
  · have hgapNat : d + 1 ≤ e := by omega
    have hgap : (0 : ℚ) ≤ (e : ℚ) - (d : ℚ) - 1 := by
      have hcast : (d : ℚ) + 1 ≤ (e : ℚ) := by
        exact_mod_cast hgapNat
      linarith
    have hfgap : (0 : ℚ) ≤ Ζg e - Ζg d := by
      have hf := Ζdi hde
      linarith
    have hprod := mul_nonneg hgap hfgap
    unfold Ζfx
    nlinarith
theorem Ζfr (d e : ℕ) :
    Ζfx d e ≤ 2 * min (Ζg d) (Ζg e) := by
  by_cases hde : d ≤ e
  · have hf := Ζdi hde
    rw [min_eq_left hf]
    exact Ζny hde
  · have hed : e ≤ d := by omega
    have hf := Ζdi hed
    rw [min_eq_right hf, Ζvp]
    exact Ζny hed
end JSP523.Rank3
end
section
namespace JSP523.Rank3
section PairGraphs
variable {α : Type*} [DecidableEq α]
private theorem Ζel
    {p : Edge α} {a b : α}
    (hp : p.card = 2) (ha : a ∈ p) (hb : b ∈ p)
    (hab : a ≠ b) : p = {a, b} := by
  have hsub : ({a, b} : Edge α) ⊆ p := by
    intro x hx
    rcases Finset.mem_insert.mp hx with hxa | hxb
    · exact hxa ▸ ha
    · exact (Finset.mem_singleton.mp hxb) ▸ hb
  have hcard : p.card ≤ ({a, b} : Edge α).card := by
    rw [hp, Finset.card_pair hab]
  exact (Finset.eq_of_subset_of_card_le hsub hcard).symm
private theorem Ζhk
    {W : Edge α} {a b : α}
    (hmeet : ¬ Disjoint W ({a, b} : Edge α)) :
    a ∈ W ∨ b ∈ W := by
  by_cases ha : a ∈ W
  · exact Or.inl ha
  · right
    by_contra hb
    apply hmeet
    apply Finset.disjoint_left.mpr
    intro x hxW hxpair
    rcases Finset.mem_insert.mp hxpair with hxa | hxb
    · exact ha (hxa ▸ hxW)
    · exact hb ((Finset.mem_singleton.mp hxb) ▸ hxW)
theorem Ζre
    (G : Family α)
    (hG : G.Nonempty)
    (hpair : ∀ p ∈ G, p.card = 2)
    (hmeet : ∀ p ∈ G, ∀ q ∈ G, ¬ Disjoint p q)
    (hnocenter : ¬ ∃ x : α, ∀ p ∈ G, x ∈ p) :
    ∃ a b c : α, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      G ⊆ ({({a, b} : Edge α), ({b, c} : Edge α),
        ({a, c} : Edge α)} : Family α) := by
  obtain ⟨E, hE⟩ := hG
  obtain ⟨a, b, hab, hEpair⟩ := Finset.card_eq_two.mp (hpair E hE)
  have habG : ({a, b} : Edge α) ∈ G := hEpair ▸ hE
  have hFexists : ∃ F ∈ G, a ∉ F := by
    by_contra h
    apply hnocenter
    refine ⟨a, ?_⟩
    intro F hFG
    by_contra haF
    exact h ⟨F, hFG, haF⟩
  obtain ⟨F, hFG, haF⟩ := hFexists
  have hbF : b ∈ F := by
    rcases Ζhk (hmeet F hFG _ habG) with haF' | hbF'
    · exact False.elim (haF haF')
    · exact hbF'
  have hFcard : F.card = 2 := hpair F hFG
  have hFrest : (F.erase b).Nonempty := by
    apply Finset.card_pos.mp
    have hcardErase := Finset.card_erase_add_one hbF
    omega
  obtain ⟨c, hcErase⟩ := hFrest
  have hcb : c ≠ b := (Finset.mem_erase.mp hcErase).1
  have hcF : c ∈ F := (Finset.mem_erase.mp hcErase).2
  have hca : c ≠ a := by
    intro hca
    exact haF (hca ▸ hcF)
  have hbc : b ≠ c := Ne.symm hcb
  have hac : a ≠ c := Ne.symm hca
  have hFpair : F = {b, c} :=
    Ζel hFcard hbF hcF hbc
  have hbcG : ({b, c} : Edge α) ∈ G := hFpair ▸ hFG
  have hTexists : ∃ T ∈ G, b ∉ T := by
    by_contra h
    apply hnocenter
    refine ⟨b, ?_⟩
    intro T hTG
    by_contra hbT
    exact h ⟨T, hTG, hbT⟩
  obtain ⟨T, hTG, hbT⟩ := hTexists
  have haT : a ∈ T := by
    rcases Ζhk (hmeet T hTG _ habG) with haT' | hbT'
    · exact haT'
    · exact False.elim (hbT hbT')
  have hcT : c ∈ T := by
    rcases Ζhk (hmeet T hTG _ hbcG) with hbT' | hcT'
    · exact False.elim (hbT hbT')
    · exact hcT'
  have hTpair : T = {a, c} :=
    Ζel (hpair T hTG) haT hcT hac
  have hacG : ({a, c} : Edge α) ∈ G := hTpair ▸ hTG
  refine ⟨a, b, c, hab, hbc, hac, ?_⟩
  intro W hWG
  have hWcard : W.card = 2 := hpair W hWG
  have hWab : a ∈ W ∨ b ∈ W :=
    Ζhk (hmeet W hWG _ habG)
  have hWbc : b ∈ W ∨ c ∈ W :=
    Ζhk (hmeet W hWG _ hbcG)
  have hWac : a ∈ W ∨ c ∈ W :=
    Ζhk (hmeet W hWG _ hacG)
  rcases hWab with haW | hbW
  · rcases hWbc with hbW | hcW
    · have heq : W = {a, b} :=
        Ζel hWcard haW hbW hab
      simp [heq]
    · have heq : W = {a, c} :=
        Ζel hWcard haW hcW hac
      simp [heq]
  · rcases hWac with haW | hcW
    · have heq : W = {a, b} :=
        Ζel hWcard haW hbW hab
      simp [heq]
    · have heq : W = {b, c} :=
        Ζel hWcard hbW hcW hbc
      simp [heq]
theorem Ζic
    (G : Family α)
    (hpair : ∀ p ∈ G, p.card = 2)
    (hmeet : ∀ p ∈ G, ∀ q ∈ G, ¬ Disjoint p q) :
    (∃ x : α, ∀ p ∈ G, x ∈ p) ∨ G.card ≤ 3 := by
  by_cases hG : G.Nonempty
  · by_cases hcenter : ∃ x : α, ∀ p ∈ G, x ∈ p
    · exact Or.inl hcenter
    · right
      obtain ⟨a, b, c, _, _, _, hsub⟩ :=
        Ζre G hG hpair hmeet hcenter
      exact (Finset.card_le_card hsub).trans (Finset.card_le_three)
  · right
    have hEmpty : G = ∅ := Finset.not_nonempty_iff_eq_empty.mp hG
    simp [hEmpty]
theorem Ζog
    (G : Family α)
    (hpair : ∀ p ∈ G, p.card = 2)
    (hlarge : 1 < G.card)
    {a b : α}
    (ha : ∀ p ∈ G, a ∈ p)
    (hb : ∀ p ∈ G, b ∈ p) :
    a = b := by
  by_contra hab
  have hsub : G ⊆ ({({a, b} : Edge α)} : Family α) := by
    intro p hp
    have heq : p = {a, b} :=
      Ζel (hpair p hp) (ha p hp) (hb p hp) hab
    exact Finset.mem_singleton.mpr heq
  have hbound := Finset.card_le_card hsub
  have hsingle : ({({a, b} : Edge α)} : Family α).card = 1 := by simp
  omega
theorem Ζrf
    {H : Family α} {V q : Edge α}
    (hH : Admissible H)
    (hq : q ∈ V.powersetCard 2) :
    (∃ x : α, ∀ p ∈ Ζc H V q, x ∈ p) ∨
      (Ζc H V q).card ≤ 3 := by
  apply Ζic (Ζc H V q)
  · intro p hp
    exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp).1).2
  · intro p hp t ht
    exact Ζdw hH hq hp ht
theorem Ζgu
    {H : Family α} {V q : Edge α}
    (hH : Admissible H)
    (hq : q ∈ V.powersetCard 2)
    (hlarge : 3 < (Ζc H V q).card) :
    ∃ x : α, (∀ p ∈ Ζc H V q, x ∈ p) ∧
      ∀ y : α, (∀ p ∈ Ζc H V q, y ∈ p) → y = x := by
  rcases Ζrf hH hq with ⟨x, hx⟩ | hsmall
  · refine ⟨x, hx, ?_⟩
    intro y hy
    have hpair : ∀ p ∈ Ζc H V q, p.card = 2 := by
      intro p hp
      exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp).1).2
    have htwo : 1 < (Ζc H V q).card := by omega
    exact (Ζog
      (Ζc H V q) hpair htwo hx hy).symm
  · omega
end PairGraphs
end JSP523.Rank3
end
section
namespace JSP523.Rank3
section LinkFiberBound
variable {α : Type*} [DecidableEq α]
def Ζcu (H : Family α) (V q : Edge α) (z : α) : Edge α :=
  V.filter (fun t => ({z, t} : Edge α) ∈ Ζc H V q)
theorem Ζhn
    {H : Family α} {V q p : Edge α} {z : α}
    (hH : Admissible H)
    (hq : q ∈ V.powersetCard 2)
    (hp : p ∈ Ζc H V q)
    (hzp : z ∉ p) :
    Ζcu H V q z ⊆ p := by
  intro t ht
  have hzt : ({z, t} : Edge α) ∈ Ζc H V q :=
    (Finset.mem_filter.mp ht).2
  have hmeet : ¬ Disjoint p ({z, t} : Edge α) :=
    Ζdw hH hq hp hzt
  by_contra htp
  apply hmeet
  apply Finset.disjoint_left.mpr
  intro x hx hxzt
  rcases Finset.mem_insert.mp hxzt with hzx | hxt
  · exact hzp (hzx ▸ hx)
  · exact htp ((Finset.mem_singleton.mp hxt) ▸ hx)
theorem Ζsu
    {H : Family α} {V q p : Edge α} {z : α}
    (hH : Admissible H)
    (hq : q ∈ V.powersetCard 2)
    (hp : p ∈ Ζc H V q)
    (hzp : z ∉ p) :
    (Ζcu H V q z).card ≤ 2 := by
  have hsub := Ζhn hH hq hp hzp
  have hp2 : p.card = 2 :=
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp).1).2
  exact (Finset.card_le_card hsub).trans_eq hp2
theorem Ζbk
    (H : Family α) (V : Edge α)
    {z v x y u : α}
    (hvV : v ∈ V)
    (hxy : x ≠ y) (hxu : x ≠ u) (hyu : y ≠ u)
    (hxyLink : ({x, y} : Edge α) ∈ Ζe H V z v)
    (hxuLink : ({x, u} : Edge α) ∈ Ζe H V z v) :
    ({v, x} : Edge α) ∈ Ζc H V ({y, u} : Edge α) := by
  obtain ⟨hxyV, hxyOut, _, hxyv⟩ := Finset.mem_filter.mp hxyLink
  obtain ⟨_, hxuOut, _, hxuv⟩ := Finset.mem_filter.mp hxuLink
  have hxV : x ∈ V := (Finset.mem_powersetCard.mp hxyV).1 (by simp)
  have hvNotXY : v ∉ ({x, y} : Edge α) := by
    intro hv
    exact (Finset.disjoint_left.mp hxyOut) hv (by simp)
  have hvNotXU : v ∉ ({x, u} : Edge α) := by
    intro hv
    exact (Finset.disjoint_left.mp hxuOut) hv (by simp)
  have hvx : v ≠ x := by
    intro h
    exact hvNotXY (by simp [h])
  have hvy : v ≠ y := by
    intro h
    exact hvNotXY (by simp [h])
  have hvu : v ≠ u := by
    intro h
    exact hvNotXU (by simp [h])
  have hpV : ({v, x} : Edge α) ∈ V.powersetCard 2 := by
    apply Finset.mem_powersetCard.mpr
    constructor
    · intro w hw
      have hw' : w = v ∨ w = x := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hw
      rcases hw' with rfl | rfl
      · exact hvV
      · exact hxV
    · exact Finset.card_pair hvx
  have hpOut : Disjoint ({v, x} : Edge α) ({y, u} : Edge α) := by
    apply Finset.disjoint_left.mpr
    intro w hw hcell
    have hw' : w = v ∨ w = x := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hw
    have hcell' : w = y ∨ w = u := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hcell
    rcases hw' with hwv | hwx
    · rcases hcell' with hwy | hwu
      · exact hvy (hwv.symm.trans hwy)
      · exact hvu (hwv.symm.trans hwu)
    · rcases hcell' with hwy | hwu
      · exact hxy (hwx.symm.trans hwy)
      · exact hxu (hwx.symm.trans hwu)
  have hpy : ({v, x} : Edge α) ∪ {y} ∈ H := by
    have heq : ({v, x} : Edge α) ∪ {y} =
        ({x, y} : Edge α) ∪ {v} := by
      ext w
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    exact heq.symm ▸ hxyv
  have hpu : ({v, x} : Edge α) ∪ {u} ∈ H := by
    have heq : ({v, x} : Edge α) ∪ {u} =
        ({x, u} : Edge α) ∪ {v} := by
      ext w
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    exact heq.symm ▸ hxuv
  have hpOrient : ({v, x} : Edge α) ∈ Ζe H V y u :=
    Finset.mem_filter.mpr ⟨hpV, hpOut, hpy, hpu⟩
  exact (Ζr H V hyu _).mpr hpOrient
def Ζm
    (H : Family α) (V : Edge α) (z y u : α) : Edge α :=
  V.filter (fun t => t ≠ z ∧ t ≠ y ∧ t ≠ u ∧
    ({y, t} : Edge α) ∪ {z} ∈ H ∧
    ({u, t} : Edge α) ∪ {z} ∈ H)
theorem Ζfz
    (H : Family α) (V : Edge α)
    {z y u : α}
    (hzV : z ∈ V) (hzy : z ≠ y) (hzu : z ≠ u) (hyu : y ≠ u) :
    Ζm H V z y u ⊆
      Ζcu H V ({y, u} : Edge α) z := by
  intro t ht
  obtain ⟨htV, htz, hty, htu, htyz, htuz⟩ := Finset.mem_filter.mp ht
  have hztV : ({z, t} : Edge α) ∈ V.powersetCard 2 := by
    apply Finset.mem_powersetCard.mpr
    constructor
    · intro w hw
      have hw' : w = z ∨ w = t := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hw
      rcases hw' with rfl | rfl
      · exact hzV
      · exact htV
    · exact Finset.card_pair (Ne.symm htz)
  have hdis : Disjoint ({z, t} : Edge α) ({y, u} : Edge α) := by
    apply Finset.disjoint_left.mpr
    intro w hw hcell
    have hw' : w = z ∨ w = t := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hw
    have hcell' : w = y ∨ w = u := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hcell
    rcases hw' with hwz | hwt
    · rcases hcell' with hwy | hwu
      · exact hzy (hwz.symm.trans hwy)
      · exact hzu (hwz.symm.trans hwu)
    · rcases hcell' with hwy | hwu
      · exact hty (hwt.symm.trans hwy)
      · exact htu (hwt.symm.trans hwu)
  have hzyEdge : ({z, t} : Edge α) ∪ {y} ∈ H := by
    have heq : ({z, t} : Edge α) ∪ {y} =
        ({y, t} : Edge α) ∪ {z} := by
      ext w
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    exact heq.symm ▸ htyz
  have hzuEdge : ({z, t} : Edge α) ∪ {u} ∈ H := by
    have heq : ({z, t} : Edge α) ∪ {u} =
        ({u, t} : Edge α) ∪ {z} := by
      ext w
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    exact heq.symm ▸ htuz
  have hOrient : ({z, t} : Edge α) ∈ Ζe H V y u :=
    Finset.mem_filter.mpr ⟨hztV, hdis, hzyEdge, hzuEdge⟩
  exact Finset.mem_filter.mpr
    ⟨htV, (Ζr H V hyu _).mpr hOrient⟩
theorem Ζjg
    {H : Family α} {V : Edge α} {z v x y u : α}
    (hH : Admissible H)
    (hzV : z ∈ V) (hvV : v ∈ V)
    (hzv : z ≠ v)
    (hxy : x ≠ y) (hxu : x ≠ u) (hyu : y ≠ u)
    (hxyLink : ({x, y} : Edge α) ∈ Ζe H V z v)
    (hxuLink : ({x, u} : Edge α) ∈ Ζe H V z v) :
    (Ζm H V z y u).card ≤ 2 := by
  have hrecip : ({v, x} : Edge α) ∈ Ζc H V ({y, u} : Edge α) :=
    Ζbk H V hvV hxy hxu hyu hxyLink hxuLink
  obtain ⟨_, hxyOut, _, _⟩ := Finset.mem_filter.mp hxyLink
  obtain ⟨_, hxuOut, _, _⟩ := Finset.mem_filter.mp hxuLink
  have hzNotXY : z ∉ ({x, y} : Edge α) := by
    intro hz
    exact (Finset.disjoint_left.mp hxyOut) hz (by simp)
  have hzNotXU : z ∉ ({x, u} : Edge α) := by
    intro hz
    exact (Finset.disjoint_left.mp hxuOut) hz (by simp)
  have hzx : z ≠ x := by
    intro h
    exact hzNotXY (by simp [h])
  have hzy : z ≠ y := by
    intro h
    exact hzNotXY (by simp [h])
  have hzu : z ≠ u := by
    intro h
    exact hzNotXU (by simp [h])
  have hzNotVX : z ∉ ({v, x} : Edge α) := by
    simp [hzv, hzx]
  have hcell : ({y, u} : Edge α) ∈ V.powersetCard 2 := by
    have hxyV : ({x, y} : Edge α) ∈ V.powersetCard 2 :=
      (Finset.mem_filter.mp hxyLink).1
    have hxuV : ({x, u} : Edge α) ∈ V.powersetCard 2 :=
      (Finset.mem_filter.mp hxuLink).1
    have hyV : y ∈ V := (Finset.mem_powersetCard.mp hxyV).1 (by simp)
    have huV : u ∈ V := (Finset.mem_powersetCard.mp hxuV).1 (by simp)
    apply Finset.mem_powersetCard.mpr
    constructor
    · intro w hw
      have hw' : w = y ∨ w = u := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hw
      rcases hw' with rfl | rfl
      · exact hyV
      · exact huV
    · exact Finset.card_pair hyu
  have hfiber : (Ζcu H V ({y, u} : Edge α) z).card ≤ 2 :=
    Ζsu hH hcell hrecip hzNotVX
  exact (Finset.card_le_card
    (Ζfz H V hzV hzy hzu hyu)).trans hfiber
end LinkFiberBound
end JSP523.Rank3
end
section
namespace JSP523.Rank3
section RootedSignedWeights
variable {α : Type*} [DecidableEq α]
def Ζaf (H : Family α) (V : Edge α) (z : α) : Family α :=
  (V.powersetCard 2).filter (fun p => z ∉ p ∧ p ∪ {z} ∈ H)
def Ζk (H : Family α) (V : Edge α) (z x : α) : Edge α :=
  Ζb H V ({z, x} : Edge α)
theorem Ζhx
    (H : Family α) (V : Edge α) (z x : α) :
    Ζk H V z x ⊆ V :=
  Ζgg H V _
theorem Ζvc
    (H : Family α) (V : Edge α) (z x : α) :
    z ∉ Ζk H V z x := by
  intro hz
  exact (Finset.mem_filter.mp hz).2.1 (by simp)
theorem Ζpu
    (H : Family α) (V : Edge α) (z x : α) :
    x ∉ Ζk H V z x := by
  intro hx
  exact (Finset.mem_filter.mp hx).2.1 (by simp)
theorem Ζpv
    (H : Family α) (V : Edge α) {z x y : α}
    (hxV : x ∈ V) (hzx : z ≠ x)
    (hy : y ∈ Ζk H V z x) :
    x ∈ Ζk H V z y := by
  obtain ⟨_, hyOut, htrip⟩ := Finset.mem_filter.mp hy
  have hyz : y ≠ z := by
    intro h
    exact hyOut (by simp [h])
  have hyx : y ≠ x := by
    intro h
    exact hyOut (by simp [h])
  apply Finset.mem_filter.mpr
  refine ⟨hxV, ?_, ?_⟩
  · simp [Ne.symm hzx, Ne.symm hyx]
  · have heq : ({z, y} : Edge α) ∪ {x} =
        ({z, x} : Edge α) ∪ {y} := by
      ext t
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    exact heq.symm ▸ htrip
private theorem Ζkx (a b c : α) :
    ({a, b} : Edge α) ∪ {c} = ({b, c} : Edge α) ∪ {a} := by
  ext w
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto
theorem Ζbc
    (H : Family α) (V : Edge α) (z x u : α) :
    Ζm H V z x u ⊆ Ζk H V z x := by
  intro t ht
  obtain ⟨htV, htz, htx, _, hxtz, _⟩ := Finset.mem_filter.mp ht
  apply Finset.mem_filter.mpr
  refine ⟨htV, ?_, ?_⟩
  · simp [htz, htx]
  · rw [Ζkx z x t]
    exact hxtz
theorem Ζju
    (H : Family α) (V : Edge α) (z x u : α) :
    Ζm H V z x u ⊆ Ζk H V z u := by
  intro t ht
  obtain ⟨htV, htz, _, htu, _, hutz⟩ := Finset.mem_filter.mp ht
  apply Finset.mem_filter.mpr
  refine ⟨htV, ?_, ?_⟩
  · simp [htz, htu]
  · rw [Ζkx z u t]
    exact hutz
theorem Ζge
    (H : Family α) (V : Edge α) (z x u : α) :
    Ζm H V z x u =
      Ζk H V z x ∩ Ζk H V z u := by
  ext t
  constructor
  · intro ht
    exact Finset.mem_inter.mpr
      ⟨Ζbc H V z x u ht,
        Ζju H V z x u ht⟩
  · intro ht
    obtain ⟨htx, htu⟩ := Finset.mem_inter.mp ht
    obtain ⟨htV, htNotZX, hxtz⟩ := Finset.mem_filter.mp htx
    obtain ⟨_, htNotZU, hutz⟩ := Finset.mem_filter.mp htu
    have htz : t ≠ z := by
      intro h
      exact htNotZX (by simp [h])
    have htx' : t ≠ x := by
      intro h
      exact htNotZX (by simp [h])
    have htu' : t ≠ u := by
      intro h
      exact htNotZU (by simp [h])
    apply Finset.mem_filter.mpr
    refine ⟨htV, htz, htx', htu', ?_, ?_⟩
    · rw [← Ζkx z x t]
      exact hxtz
    · rw [← Ζkx z u t]
      exact hutz
def Ζo
    (H : Family α) (V : Edge α) (z x y : α) : ℚ :=
  (∑ u ∈ (Ζk H V z y).erase x,
      Ζg (Ζm H V z x u).card) +
    (∑ v ∈ (Ζk H V z x).erase y,
      Ζg (Ζm H V z y v).card) -
    Ζal (Ζk H V z x).card -
    Ζal (Ζk H V z y).card
theorem Ζfk
    (H : Family α) (V : Edge α) (z x y : α) :
    Ζo H V z x y =
      Ζo H V z y x := by
  unfold Ζo
  ring
def Ζeq
    (H : Family α) (V : Edge α) (z x y : α) : ℚ :=
  (∑ u ∈ (Ζk H V z y).erase x,
      (Ζg (Ζk H V z x).card -
        Ζg (Ζm H V z x u).card)) +
    (∑ v ∈ (Ζk H V z x).erase y,
      (Ζg (Ζk H V z y).card -
        Ζg (Ζm H V z y v).card))
theorem Ζtg
    (H : Family α) (V : Edge α) (z x y : α) :
    0 ≤ Ζeq H V z x y := by
  unfold Ζeq
  apply add_nonneg
  · apply Finset.sum_nonneg
    intro u hu
    apply sub_nonneg.mpr
    exact Ζdi (Finset.card_le_card
      (Ζbc H V z x u))
  · apply Finset.sum_nonneg
    intro v hv
    apply sub_nonneg.mpr
    exact Ζdi (Finset.card_le_card
      (Ζbc H V z y v))
theorem Ζeh
    (H : Family α) (V : Edge α) {z x y : α}
    (hxy : ({x, y} : Edge α) ∈ Ζaf H V z)
    (hxyNe : x ≠ y) :
    y ∈ Ζk H V z x ∧ x ∈ Ζk H V z y := by
  obtain ⟨hxyV, hzOut, hxyz⟩ := Finset.mem_filter.mp hxy
  have hxV : x ∈ V := (Finset.mem_powersetCard.mp hxyV).1 (by simp)
  have hyV : y ∈ V := (Finset.mem_powersetCard.mp hxyV).1 (by simp)
  have hzx : z ≠ x := by
    intro h
    exact hzOut (by simp [h])
  have hzy : z ≠ y := by
    intro h
    exact hzOut (by simp [h])
  constructor
  · apply Finset.mem_filter.mpr
    refine ⟨hyV, ?_, ?_⟩
    · simp [Ne.symm hzy, Ne.symm hxyNe]
    · rw [Ζkx z x y]
      exact hxyz
  · apply Finset.mem_filter.mpr
    refine ⟨hxV, ?_, ?_⟩
    · simp [Ne.symm hzx, hxyNe]
    · have heq : ({z, y} : Edge α) ∪ {x} =
          ({x, y} : Edge α) ∪ {z} := by
        ext w
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        tauto
      exact heq.symm ▸ hxyz
theorem Ζik
    (H : Family α) (V : Edge α) {z x y : α}
    (hxV : x ∈ V) (hzx : z ≠ x) :
    y ∈ Ζk H V z x ↔
      ({x, y} : Edge α) ∈ Ζaf H V z := by
  constructor
  · intro hy
    obtain ⟨hyV, hyOut, htrip⟩ := Finset.mem_filter.mp hy
    have hyz : y ≠ z := by
      intro h
      exact hyOut (by simp [h])
    have hyx : y ≠ x := by
      intro h
      exact hyOut (by simp [h])
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_powersetCard.mpr
      constructor
      · intro t ht
        rcases Finset.mem_insert.mp ht with htx | hty
        · exact htx ▸ hxV
        · exact (Finset.mem_singleton.mp hty) ▸ hyV
      · exact Finset.card_pair (Ne.symm hyx)
    · constructor
      · simp [hzx, Ne.symm hyz]
      · rw [← Ζkx z x y]
        exact htrip
  · intro hxy
    have hxyNe : x ≠ y := by
      intro h
      have hp2 : ({x, y} : Edge α).card = 2 :=
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hxy).1).2
      simp [h] at hp2
    exact (Ζeh H V hxy hxyNe).1
theorem Ζdr
    (H : Family α) (V : Edge α) {z x y : α}
    (hxy : ({x, y} : Edge α) ∈ Ζaf H V z)
    (hxyNe : x ≠ y) :
    Ζo H V z x y =
      Ζfx (Ζk H V z x).card
        (Ζk H V z y).card -
      Ζeq H V z x y := by
  obtain ⟨hyNx, hxNy⟩ := Ζeh H V hxy hxyNe
  let Nx := Ζk H V z x
  let Ny := Ζk H V z y
  let dx := Nx.card
  let dy := Ny.card
  have hxCard : ((Ny.erase x).card : ℚ) = (dy : ℚ) - 1 := by
    have hNat : (Ny.erase x).card + 1 = Ny.card :=
      Finset.card_erase_add_one hxNy
    have hQ : ((Ny.erase x).card : ℚ) + 1 = (Ny.card : ℚ) := by
      exact_mod_cast hNat
    dsimp [dy]
    linarith
  have hyCard : ((Nx.erase y).card : ℚ) = (dx : ℚ) - 1 := by
    have hNat : (Nx.erase y).card + 1 = Nx.card :=
      Finset.card_erase_add_one hyNx
    have hQ : ((Nx.erase y).card : ℚ) + 1 = (Nx.card : ℚ) := by
      exact_mod_cast hNat
    dsimp [dx]
    linarith
  have hSumX :
      (∑ u ∈ Ny.erase x, Ζg dx) =
        ((dy : ℚ) - 1) * Ζg dx := by
    rw [Finset.sum_const, nsmul_eq_mul]
    rw [← hxCard]
  have hSumY :
      (∑ v ∈ Nx.erase y, Ζg dy) =
        ((dx : ℚ) - 1) * Ζg dy := by
    rw [Finset.sum_const, nsmul_eq_mul]
    rw [← hyCard]
  have hBudgetX := Ζme dx
  have hBudgetY := Ζme dy
  have hsum : Ζo H V z x y +
      Ζeq H V z x y = Ζfx dx dy := by
    simp only [Ζo, Ζeq,
      Finset.sum_sub_distrib]
    change
      ((∑ u ∈ Ny.erase x,
          Ζg (Ζm H V z x u).card) +
        (∑ v ∈ Nx.erase y,
          Ζg (Ζm H V z y v).card) -
        Ζal dx - Ζal dy) +
        ((∑ u ∈ Ny.erase x, Ζg dx) -
          (∑ u ∈ Ny.erase x,
            Ζg (Ζm H V z x u).card) +
          ((∑ v ∈ Nx.erase y, Ζg dy) -
            (∑ v ∈ Nx.erase y,
              Ζg (Ζm H V z y v).card))) =
        Ζfx dx dy
    rw [hSumX, hSumY, hBudgetX, hBudgetY]
    unfold Ζfx
    ring
  dsimp [Nx, Ny, dx, dy] at hsum
  linarith
theorem Ζjr
    (H : Family α) (V : Edge α) {z x y : α}
    (hxy : ({x, y} : Edge α) ∈ Ζaf H V z)
    (hxyNe : x ≠ y) :
    Ζo H V z x y ≤
      2 * min (Ζg (Ζk H V z x).card)
        (Ζg (Ζk H V z y).card) := by
  have hEq := Ζdr H V hxy hxyNe
  have hDef := Ζtg H V z x y
  have hBase := Ζfr
    (Ζk H V z x).card (Ζk H V z y).card
  linarith
theorem Ζmf
    (H : Family α) (V : Edge α) {z x y : α}
    (hxy : ({x, y} : Edge α) ∈ Ζaf H V z)
    (hxyNe : x ≠ y)
    (hpositive : 0 < Ζo H V z x y) :
    4 ≤ (Ζk H V z x).card ∧
      4 ≤ (Ζk H V z y).card := by
  have hbound := Ζjr H V hxy hxyNe
  have hminpos : 0 < min
      (Ζg (Ζk H V z x).card)
      (Ζg (Ζk H V z y).card) := by
    linarith
  have hxpos : 0 < Ζg (Ζk H V z x).card :=
    lt_of_lt_of_le hminpos (min_le_left _ _)
  have hypos : 0 < Ζg (Ζk H V z y).card :=
    lt_of_lt_of_le hminpos (min_le_right _ _)
  constructor
  · by_contra h
    have hsmall : (Ζk H V z x).card ≤ 3 := by omega
    rw [Ζdk hsmall] at hxpos
    exact (not_lt_of_ge le_rfl) hxpos
  · by_contra h
    have hsmall : (Ζk H V z y).card ≤ 3 := by omega
    rw [Ζdk hsmall] at hypos
    exact (not_lt_of_ge le_rfl) hypos
theorem Ζtn
    (H : Family α) (V : Edge α) {z x y : α}
    (hxy : ({x, y} : Edge α) ∈ Ζaf H V z)
    (hxyNe : x ≠ y) :
    Ζo H V z x y < 2 := by
  have hbound := Ζjr H V hxy hxyNe
  have hxlt := Ζqo (Ζk H V z x).card
  have hminlt : min
      (Ζg (Ζk H V z x).card)
      (Ζg (Ζk H V z y).card) < 1 :=
    lt_of_le_of_lt (min_le_left _ _) hxlt
  linarith
def Ζbs
    (H : Family α) (V : Edge α) (z x y : α) : Edge α :=
  ((Ζk H V z y).erase x).filter
    (fun u => (Ζm H V z x u).card ≤ 3)
def Ζav
    (H : Family α) (V : Edge α) (z x y : α) : Edge α :=
  ((Ζk H V z x).erase y).filter
    (fun v => (Ζm H V z y v).card ≤ 3)
private theorem Ζqp
    {β : Type*} [DecidableEq β]
    (S : Finset β) (d : ℕ) (degree : β → ℕ)
    (hdegree : ∀ t ∈ S, degree t ≤ d)
    (m : ℚ) (hm : m ≤ Ζg d) :
    ((S.filter (fun t => degree t ≤ 3)).card : ℚ) * m ≤
      ∑ t ∈ S, (Ζg d - Ζg (degree t)) := by
  let W := S.filter (fun t => degree t ≤ 3)
  have hWsub : W ⊆ S := Finset.filter_subset _ _
  have hweak : (∑ t ∈ W, m) ≤
      ∑ t ∈ W, (Ζg d - Ζg (degree t)) := by
    apply Finset.sum_le_sum
    intro t ht
    have hsmall : degree t ≤ 3 := (Finset.mem_filter.mp ht).2
    rw [Ζdk hsmall]
    linarith
  have hrest :
      (∑ t ∈ W, (Ζg d - Ζg (degree t))) ≤
        ∑ t ∈ S, (Ζg d - Ζg (degree t)) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hWsub
    intro t htS htW
    exact sub_nonneg.mpr (Ζdi (hdegree t htS))
  have hconst : ((W.card : ℚ) * m) = ∑ t ∈ W, m := by
    simp [Finset.sum_const, nsmul_eq_mul]
  exact hconst.trans_le (hweak.trans hrest)
theorem Ζiu
    (H : Family α) (V : Edge α) (z x y : α) :
    (((Ζbs H V z x y).card : ℚ) +
      ((Ζav H V z x y).card : ℚ)) *
        min (Ζg (Ζk H V z x).card)
          (Ζg (Ζk H V z y).card) ≤
      Ζeq H V z x y := by
  let dx := (Ζk H V z x).card
  let dy := (Ζk H V z y).card
  let m := min (Ζg dx) (Ζg dy)
  have hleft : ((Ζbs H V z x y).card : ℚ) * m ≤
      ∑ u ∈ (Ζk H V z y).erase x,
        (Ζg dx -
          Ζg (Ζm H V z x u).card) := by
    exact Ζqp _ dx
      (fun u => (Ζm H V z x u).card)
      (by
        intro u hu
        exact Finset.card_le_card
          (Ζbc H V z x u))
      m (min_le_left _ _)
  have hright : ((Ζav H V z x y).card : ℚ) * m ≤
      ∑ v ∈ (Ζk H V z x).erase y,
        (Ζg dy -
          Ζg (Ζm H V z y v).card) := by
    exact Ζqp _ dy
      (fun v => (Ζm H V z y v).card)
      (by
        intro v hv
        exact Finset.card_le_card
          (Ζbc H V z y v))
      m (min_le_right _ _)
  change _ ≤ _ + _
  nlinarith [hleft, hright]
theorem Ζfc
    (H : Family α) (V : Edge α) {z x y : α}
    (hxy : ({x, y} : Edge α) ∈ Ζaf H V z)
    (hxyNe : x ≠ y)
    (hweak : 2 ≤ (Ζbs H V z x y).card +
      (Ζav H V z x y).card) :
    Ζo H V z x y ≤ 0 := by
  let m := min (Ζg (Ζk H V z x).card)
    (Ζg (Ζk H V z y).card)
  have hm : 0 ≤ m :=
    le_min (Ζek _) (Ζek _)
  have hcount : (2 : ℚ) ≤
      ((Ζbs H V z x y).card : ℚ) +
        ((Ζav H V z x y).card : ℚ) := by
    exact_mod_cast hweak
  have hdef := Ζiu H V z x y
  have hbase := Ζfr
    (Ζk H V z x).card (Ζk H V z y).card
  have hEq := Ζdr H V hxy hxyNe
  have hmul := mul_le_mul_of_nonneg_right hcount hm
  dsimp [m] at hm hmul
  nlinarith
theorem Ζkh
    (H : Family α) (V : Edge α) {z x y : α}
    (hxy : ({x, y} : Edge α) ∈ Ζaf H V z)
    (hxyNe : x ≠ y)
    (hpositive : 0 < Ζo H V z x y) :
    (Ζbs H V z x y).card +
      (Ζav H V z x y).card ≤ 1 := by
  by_contra h
  have htwo : 2 ≤ (Ζbs H V z x y).card +
      (Ζav H V z x y).card := by omega
  have hnonpos := Ζfc
    H V hxy hxyNe htwo
  linarith
theorem Ζki
    (H : Family α) (V : Edge α) {z x y : α}
    (hxy : ({x, y} : Edge α) ∈ Ζaf H V z)
    (hxyNe : x ≠ y)
    (hweak : 1 ≤ (Ζbs H V z x y).card +
      (Ζav H V z x y).card) :
    Ζo H V z x y < 1 := by
  let m := min (Ζg (Ζk H V z x).card)
    (Ζg (Ζk H V z y).card)
  have hm : 0 ≤ m :=
    le_min (Ζek _) (Ζek _)
  have hcount : (1 : ℚ) ≤
      ((Ζbs H V z x y).card : ℚ) +
        ((Ζav H V z x y).card : ℚ) := by
    exact_mod_cast hweak
  have hdef := Ζiu H V z x y
  have hbase := Ζfr
    (Ζk H V z x).card (Ζk H V z y).card
  have hEq := Ζdr H V hxy hxyNe
  have hmul := mul_le_mul_of_nonneg_right hcount hm
  have hmlt : m < 1 :=
    lt_of_le_of_lt (min_le_left _ _)
      (Ζqo (Ζk H V z x).card)
  dsimp [m] at hm hmul hmlt
  nlinarith
theorem Ζat
    (H : Family α) (V : Edge α) {z v x y : α}
    (hxy : ({x, y} : Edge α) ∈ Ζe H V z v) :
    ({x, y} : Edge α) ∈ Ζaf H V z := by
  obtain ⟨hxyV, hdis, hxz, _⟩ := Finset.mem_filter.mp hxy
  have hzNot : z ∉ ({x, y} : Edge α) := by
    intro hz
    exact (Finset.disjoint_left.mp hdis) hz (by simp)
  exact Finset.mem_filter.mpr ⟨hxyV, hzNot, hxz⟩
theorem Ζdj
    {H : Family α} {V : Edge α} {z v x y u : α}
    (hH : Admissible H)
    (hzV : z ∈ V) (hvV : v ∈ V)
    (hzv : z ≠ v)
    (hxy : x ≠ y) (hxu : x ≠ u) (hyu : y ≠ u)
    (hxyLink : ({x, y} : Edge α) ∈ Ζe H V z v)
    (hxuLink : ({x, u} : Edge α) ∈ Ζe H V z v) :
    u ∈ Ζav H V z x y := by
  have hxuRoot := Ζat H V hxuLink
  have huNeighbor :=
    (Ζeh H V hxuRoot hxu).1
  have hmu := Ζjg
    hH hzV hvV hzv hxy hxu hyu hxyLink hxuLink
  apply Finset.mem_filter.mpr
  constructor
  · exact Finset.mem_erase.mpr ⟨Ne.symm hyu, huNeighbor⟩
  · omega
end RootedSignedWeights
end JSP523.Rank3
end
section
namespace JSP523.Rank3
section ReceiverExclusion
variable {α : Type*} [DecidableEq α]
private theorem Ζhc
    {p : Edge α} {a b : α}
    (hp : p.card = 2) (ha : a ∈ p) (hb : b ∈ p)
    (hab : a ≠ b) : p = {a, b} := by
  have hsub : ({a, b} : Edge α) ⊆ p := by
    intro t ht
    rcases Finset.mem_insert.mp ht with hta | htb
    · exact hta ▸ ha
    · exact (Finset.mem_singleton.mp htb) ▸ hb
  have hcard : p.card ≤ ({a, b} : Edge α).card := by
    rw [hp, Finset.card_pair hab]
  exact (Finset.eq_of_subset_of_card_le hsub hcard).symm
private theorem Ζus
    {p : Edge α} {x y : α}
    (hp : p.card = 2) (hxy : x ≠ y)
    (hne : p ≠ ({x, y} : Edge α))
    (hmeets : ¬ Disjoint p ({x, y} : Edge α)) :
    (∃ u : α, x ≠ u ∧ y ≠ u ∧ p = {x, u}) ∨
      (∃ u : α, y ≠ u ∧ x ≠ u ∧ p = {y, u}) := by
  have hxyMem : x ∈ p ∨ y ∈ p := by
    by_contra h
    have hx : x ∉ p := fun hpx => h (Or.inl hpx)
    have hy : y ∉ p := fun hpy => h (Or.inr hpy)
    apply hmeets
    apply Finset.disjoint_left.mpr
    intro t ht hpSource
    rcases Finset.mem_insert.mp hpSource with htx | hty
    · exact hx (htx ▸ ht)
    · exact hy ((Finset.mem_singleton.mp hty) ▸ ht)
  rcases hxyMem with hx | hy
  · have hyNot : y ∉ p := by
      intro hyMem
      exact hne (Ζhc hp hx hyMem hxy)
    have hmore : (p.erase x).Nonempty := by
      apply Finset.card_pos.mp
      have hErase := Finset.card_erase_add_one hx
      omega
    obtain ⟨u, huErase⟩ := hmore
    have hux : u ≠ x := (Finset.mem_erase.mp huErase).1
    have hu : u ∈ p := (Finset.mem_erase.mp huErase).2
    have hyu : y ≠ u := by
      intro h
      exact hyNot (h ▸ hu)
    exact Or.inl ⟨u, Ne.symm hux, hyu,
      Ζhc hp hx hu (Ne.symm hux)⟩
  · have hxNot : x ∉ p := by
      intro hxMem
      exact hne (Ζhc hp hxMem hy hxy)
    have hmore : (p.erase y).Nonempty := by
      apply Finset.card_pos.mp
      have hErase := Finset.card_erase_add_one hy
      omega
    obtain ⟨u, huErase⟩ := hmore
    have huy : u ≠ y := (Finset.mem_erase.mp huErase).1
    have hu : u ∈ p := (Finset.mem_erase.mp huErase).2
    have hxu : x ≠ u := by
      intro h
      exact hxNot (h ▸ hu)
    exact Or.inr ⟨u, Ne.symm huy, hxu,
      Ζhc hp hy hu (Ne.symm huy)⟩
theorem Ζds
    {H : Family α} {V : Edge α} {z v x y : α}
    (hH : Admissible H)
    (hzV : z ∈ V) (hvV : v ∈ V)
    (hzv : z ≠ v) (hxy : x ≠ y)
    (hsource : ({x, y} : Edge α) ∈ Ζe H V z v) :
    ((Ζe H V z v).erase ({x, y} : Edge α)) ⊆
      ((Ζav H V z x y).image
        (fun u => ({x, u} : Edge α))) ∪
      ((Ζbs H V z x y).image
        (fun u => ({y, u} : Edge α))) := by
  intro p hp
  have hpLink : p ∈ Ζe H V z v :=
    (Finset.mem_erase.mp hp).2
  have hpNe : p ≠ ({x, y} : Edge α) :=
    (Finset.mem_erase.mp hp).1
  have hp2 : p.card = 2 :=
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hpLink).1).2
  have hmeet := Ζdu hH hzv hpLink hsource
  rcases Ζus hp2 hxy hpNe hmeet with
    ⟨u, hxu, hyu, hpair⟩ | ⟨u, hyu, hxu, hpair⟩
  · have hxuLink : ({x, u} : Edge α) ∈ Ζe H V z v := by
      rw [← hpair]
      exact hpLink
    have huWeak := Ζdj
      hH hzV hvV hzv hxy hxu hyu hsource hxuLink
    apply Finset.mem_union.mpr
    left
    rw [hpair]
    exact Finset.mem_image_of_mem _ huWeak
  · have hyxSource : ({y, x} : Edge α) ∈ Ζe H V z v := by
      simpa only [Finset.pair_comm] using hsource
    have hyuLink : ({y, u} : Edge α) ∈ Ζe H V z v := by
      rw [← hpair]
      exact hpLink
    have huWeak : u ∈ Ζav H V z y x :=
      Ζdj
        hH hzV hvV hzv (Ne.symm hxy) hyu hxu hyxSource hyuLink
    have huWeakLeft : u ∈ Ζbs H V z x y := huWeak
    apply Finset.mem_union.mpr
    right
    rw [hpair]
    exact Finset.mem_image_of_mem _ huWeakLeft
theorem Ζkz
    {H : Family α} {V : Edge α} {z v x y : α}
    (hH : Admissible H)
    (hzV : z ∈ V) (hvV : v ∈ V)
    (hzv : z ≠ v) (hxy : x ≠ y)
    (hsource : ({x, y} : Edge α) ∈ Ζe H V z v)
    (hlarge : 3 ≤ (Ζe H V z v).card) :
    2 ≤ (Ζbs H V z x y).card +
      (Ζav H V z x y).card := by
  have hcover := Ζds
    hH hzV hvV hzv hxy hsource
  have hErase := Finset.card_erase_add_one hsource
  have hcard := Finset.card_le_card hcover
  have hUnion := Finset.card_union_le
    ((Ζav H V z x y).image
      (fun u => ({x, u} : Edge α)))
    ((Ζbs H V z x y).image
      (fun u => ({y, u} : Edge α)))
  have hright := Finset.card_image_le
    (s := Ζav H V z x y)
    (f := fun u => ({x, u} : Edge α))
  have hleft := Finset.card_image_le
    (s := Ζbs H V z x y)
    (f := fun u => ({y, u} : Edge α))
  omega
theorem Ζjh
    {H : Family α} {V : Edge α} {z v x y : α}
    (hH : Admissible H)
    (hzV : z ∈ V) (hvV : v ∈ V)
    (hzv : z ≠ v) (hxy : x ≠ y)
    (hsource : ({x, y} : Edge α) ∈ Ζe H V z v)
    (hlarge : 3 ≤ (Ζe H V z v).card) :
    Ζo H V z x y ≤ 0 := by
  have htwo := Ζkz
    hH hzV hvV hzv hxy hsource hlarge
  exact Ζfc H V
    (Ζat H V hsource) hxy htwo
theorem Ζfd
    {H : Family α} {V : Edge α} {z v x y : α}
    (hH : Admissible H)
    (hzV : z ∈ V) (hvV : v ∈ V)
    (hzv : z ≠ v) (hxy : x ≠ y)
    (hsource : ({x, y} : Edge α) ∈ Ζe H V z v)
    (hdouble : (Ζe H V z v).card = 2) :
    Ζo H V z x y < 1 := by
  have hcover := Ζds
    hH hzV hvV hzv hxy hsource
  have hErase := Finset.card_erase_add_one hsource
  have hnonempty :
      ((Ζe H V z v).erase ({x, y} : Edge α)).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨p, hp⟩ := hnonempty
  have hcovered := hcover hp
  have hcount : 1 ≤ (Ζbs H V z x y).card +
      (Ζav H V z x y).card := by
    rcases Finset.mem_union.mp hcovered with hright | hleft
    · obtain ⟨u, hu, _⟩ := Finset.mem_image.mp hright
      have hpos := Finset.card_pos.mpr ⟨u, hu⟩
      omega
    · obtain ⟨u, hu, _⟩ := Finset.mem_image.mp hleft
      have hpos := Finset.card_pos.mpr ⟨u, hu⟩
      omega
  exact Ζki H V
    (Ζat H V hsource) hxy hcount
theorem Ζhd
    (H : Family α) (V : Edge α) {z v x y : α}
    (hsource : ({x, y} : Edge α) ∈ Ζaf H V z)
    (hv : v ∈ Ζb H V ({x, y} : Edge α)) :
    ({x, y} : Edge α) ∈ Ζe H V z v := by
  obtain ⟨hxyV, hzOut, hxz⟩ := Finset.mem_filter.mp hsource
  obtain ⟨_, hvOut, hxv⟩ := Finset.mem_filter.mp hv
  have hdis : Disjoint ({x, y} : Edge α) ({z, v} : Edge α) := by
    apply Finset.disjoint_left.mpr
    intro t ht htv
    rcases Finset.mem_insert.mp htv with htz | htv'
    · exact hzOut (htz ▸ ht)
    · exact hvOut ((Finset.mem_singleton.mp htv') ▸ ht)
  exact Finset.mem_filter.mpr ⟨hxyV, hdis, hxz, hxv⟩
theorem Ζmg
    {H : Family α} {V : Edge α} {z v x y : α}
    (hH : Admissible H)
    (hzV : z ∈ V)
    (hsource : ({x, y} : Edge α) ∈ Ζaf H V z)
    (hxy : x ≠ y)
    (hv : v ∈ Ζb H V ({x, y} : Edge α))
    (hzv : z ≠ v)
    (hpositive : 0 < Ζo H V z x y) :
    (Ζc H V ({z, v} : Edge α)).card ≤ 2 := by
  have hvV : v ∈ V := (Finset.mem_filter.mp hv).1
  have hsourceLink := Ζhd H V hsource hv
  have hcardEq :
      (Ζc H V ({z, v} : Edge α)).card =
      (Ζe H V z v).card := by
    congr 1
    ext p
    exact Ζr H V hzv p
  by_contra h
  have hlarge : 3 ≤ (Ζe H V z v).card := by omega
  have hnonpos := Ζjh
    hH hzV hvV hzv hxy hsourceLink hlarge
  linarith
end ReceiverExclusion
end JSP523.Rank3
end
section
namespace JSP523.Rank3
section LargeLinkCenters
variable {α : Type*} [DecidableEq α]
def Ζpb (H : Family α) (V : Edge α) : Family α :=
  (Ζac H V).filter (fun q => 3 < (Ζc H V q).card)
theorem Ζpy (H : Family α) (V : Edge α) :
    Ζpb H V ⊆ Ζac H V := by
  intro q hq
  exact (Finset.mem_filter.mp hq).1
theorem Ζop (H : Family α) (V : Edge α) :
    Ζpb H V ⊆ V.powersetCard 2 := by
  intro q hq
  exact Ζbr H V (Ζpy H V hq)
theorem Ζpz
    {H : Family α} {V q : Edge α}
    (hH : Admissible H)
    (hq : q ∈ Ζpb H V) :
    ∃ x ∈ V, x ∉ q ∧
      (∀ p ∈ Ζc H V q, x ∈ p) ∧
      ∀ y : α, (∀ p ∈ Ζc H V q, y ∈ p) → y = x := by
  have hqP : q ∈ V.powersetCard 2 :=
    Ζop H V hq
  have hlarge : 3 < (Ζc H V q).card :=
    (Finset.mem_filter.mp hq).2
  obtain ⟨x, hx, hunique⟩ :=
    Ζgu hH hqP hlarge
  have hpos : 0 < (Ζc H V q).card := by omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  obtain ⟨hpP, hcert⟩ := Finset.mem_filter.mp hp
  have hxV : x ∈ V := (Finset.mem_powersetCard.mp hpP).1 (hx p hp)
  obtain ⟨_, _, _, _, _, hdis, _, _⟩ := hcert
  have hxq : x ∉ q := by
    intro hxq
    exact (Finset.disjoint_left.mp hdis) (hx p hp) hxq
  exact ⟨x, hxV, hxq, hx, hunique⟩
end LargeLinkCenters
end JSP523.Rank3
end
section
namespace JSP523.Rank3
section RootCommonLinkFibers
variable {α : Type*} [DecidableEq α]
theorem Ζaq
    (H : Family α) (V : Edge α)
    {z x u : α}
    (hzV : z ∈ V) (hzx : z ≠ x) (hzu : z ≠ u) (hxu : x ≠ u) :
    Ζm H V z x u =
      Ζcu H V ({x, u} : Edge α) z := by
  apply Finset.Subset.antisymm
  · exact Ζfz H V
      hzV hzx hzu hxu
  · intro t ht
    obtain ⟨htV, hztLink⟩ := Finset.mem_filter.mp ht
    have hztOrient : ({z, t} : Edge α) ∈ Ζe H V x u :=
      (Ζr H V hxu _).mp hztLink
    obtain ⟨_, hdis, hzxEdge, hzuEdge⟩ :=
      Finset.mem_filter.mp hztOrient
    have htz : t ≠ z := by
      intro h
      have hcard : ({z, t} : Edge α).card = 2 :=
        (Finset.mem_powersetCard.mp
          (Finset.mem_filter.mp hztOrient).1).2
      simp [h] at hcard
    have htx : t ≠ x := by
      intro h
      subst t
      have hxL : x ∈ ({z, x} : Edge α) := by simp
      have hxR : x ∈ ({x, u} : Edge α) := by simp
      exact (Finset.disjoint_left.mp hdis) hxL hxR
    have htu : t ≠ u := by
      intro h
      subst t
      have huL : u ∈ ({z, u} : Edge α) := by simp
      have huR : u ∈ ({x, u} : Edge α) := by simp
      exact (Finset.disjoint_left.mp hdis) huL huR
    have hxTriple : ({x, t} : Edge α) ∪ {z} ∈ H := by
      have heq : ({x, t} : Edge α) ∪ {z} =
          ({z, t} : Edge α) ∪ {x} := by
        ext w
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        tauto
      exact heq.symm ▸ hzxEdge
    have huTriple : ({u, t} : Edge α) ∪ {z} ∈ H := by
      have heq : ({u, t} : Edge α) ∪ {z} =
          ({z, t} : Edge α) ∪ {u} := by
        ext w
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        tauto
      exact heq.symm ▸ hzuEdge
    exact Finset.mem_filter.mpr ⟨htV, htz, htx, htu, hxTriple, huTriple⟩
private theorem Ζgo
    (H : Family α) (V q : Edge α) (z : α)
    {t : α} (ht : t ∈ Ζcu H V q z) : t ≠ z := by
  intro h
  have hzt : ({z, t} : Edge α) ∈ Ζc H V q :=
    (Finset.mem_filter.mp ht).2
  have hcard : ({z, t} : Edge α).card = 2 :=
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hzt).1).2
  simp [h] at hcard
theorem Ζpc
    (H : Family α) (V q : Edge α) (z : α)
    (hcenter : ∀ p ∈ Ζc H V q, z ∈ p) :
    (Ζcu H V q z).card = (Ζc H V q).card := by
  apply Finset.card_bij (fun t _ => ({z, t} : Edge α))
  · intro t ht
    exact (Finset.mem_filter.mp ht).2
  · intro t ht u hu heq
    have htz := Ζgo H V q z ht
    have huz := Ζgo H V q z hu
    have htMem : t ∈ ({z, t} : Edge α) := by simp
    have htOther : t ∈ ({z, u} : Edge α) := heq ▸ htMem
    rcases Finset.mem_insert.mp htOther with htz' | htu
    · exact False.elim (htz htz')
    · exact Finset.mem_singleton.mp htu
  · intro p hp
    have hp2 : p.card = 2 :=
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp).1).2
    have hz : z ∈ p := hcenter p hp
    have hmore : (p.erase z).Nonempty := by
      apply Finset.card_pos.mp
      have hErase := Finset.card_erase_add_one hz
      omega
    obtain ⟨t, htErase⟩ := hmore
    have htz : t ≠ z := (Finset.mem_erase.mp htErase).1
    have ht : t ∈ p := (Finset.mem_erase.mp htErase).2
    have heq : ({z, t} : Edge α) = p := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        rcases Finset.mem_insert.mp hw with hwz | hwt
        · exact hwz ▸ hz
        · exact (Finset.mem_singleton.mp hwt) ▸ ht
      · rw [Finset.card_pair (Ne.symm htz), hp2]
    have htV : t ∈ V :=
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp).1).1 ht
    refine ⟨t, Finset.mem_filter.mpr ⟨htV, ?_⟩, heq⟩
    exact heq.symm ▸ hp
theorem Ζcv
    (H : Family α) (V q : Edge α) (z : α) :
    (Ζcu H V q z).card ≤ (Ζc H V q).card := by
  apply Finset.card_le_card_of_injOn
    (fun t => ({z, t} : Edge α))
  · intro t ht
    exact (Finset.mem_filter.mp ht).2
  · intro t ht u hu heq
    have htz := Ζgo H V q z ht
    have htMem : t ∈ ({z, t} : Edge α) := by simp
    change ({z, t} : Edge α) = ({z, u} : Edge α) at heq
    have htOther : t ∈ ({z, u} : Edge α) := heq ▸ htMem
    rcases Finset.mem_insert.mp htOther with htz' | htu
    · exact False.elim (htz htz')
    · exact Finset.mem_singleton.mp htu
theorem Ζhy
    (H : Family α) (V : Edge α)
    {z x u : α}
    (hzV : z ∈ V) (hzx : z ≠ x) (hzu : z ≠ u) (hxu : x ≠ u)
    (hcenter : ∀ p ∈ Ζc H V ({x, u} : Edge α), z ∈ p) :
    (Ζm H V z x u).card =
      (Ζc H V ({x, u} : Edge α)).card := by
  rw [Ζaq H V hzV hzx hzu hxu]
  exact Ζpc H V _ z hcenter
theorem Ζkq
    (H : Family α) (V : Edge α)
    {z x u : α}
    (hzV : z ∈ V) (hzx : z ≠ x) (hzu : z ≠ u) (hxu : x ≠ u) :
    (Ζm H V z x u).card ≤
      (Ζc H V ({x, u} : Edge α)).card := by
  rw [Ζaq H V hzV hzx hzu hxu]
  exact Ζcv H V _ z
theorem Ζjv
    (H : Family α) (V : Edge α)
    {z x u c : α}
    (hzV : z ∈ V) (hzx : z ≠ x) (hzu : z ≠ u) (hxu : x ≠ u)
    (hzc : z ≠ c)
    (hcenter : ∀ p ∈ Ζc H V ({x, u} : Edge α), c ∈ p) :
    (Ζm H V z x u).card ≤ 1 := by
  have hsub : Ζcu H V ({x, u} : Edge α) z ⊆ ({c} : Edge α) := by
    intro t ht
    have hzt : ({z, t} : Edge α) ∈ Ζc H V ({x, u} : Edge α) :=
      (Finset.mem_filter.mp ht).2
    have hc : c ∈ ({z, t} : Edge α) := hcenter _ hzt
    rcases Finset.mem_insert.mp hc with hcz | hct
    · exact False.elim (hzc hcz.symm)
    · exact Finset.mem_singleton.mpr (Finset.mem_singleton.mp hct).symm
  rw [Ζaq H V hzV hzx hzu hxu]
  exact (Finset.card_le_card hsub).trans (by simp)
theorem Ζoh
    {H : Family α} {V : Edge α} {x u : α}
    (hH : Admissible H)
    (hxV : x ∈ V) (huV : u ∈ V) (hxu : x ≠ u) :
    (∑ z ∈ V.filter (fun z => z ≠ x ∧ z ≠ u),
      Ζbb (Ζm H V z x u).card) =
      Ζbb (Ζc H V ({x, u} : Edge α)).card := by
  let q : Edge α := {x, u}
  have hqV : q ∈ V.powersetCard 2 := by
    apply Finset.mem_powersetCard.mpr
    constructor
    · intro t ht
      rcases Finset.mem_insert.mp ht with htx | htu
      · exact htx ▸ hxV
      · exact (Finset.mem_singleton.mp htu) ▸ huV
    · exact Finset.card_pair hxu
  by_cases hlarge : 3 < (Ζc H V q).card
  · have hqUsed : q ∈ Ζac H V :=
      (Ζas H V q).mpr
        ⟨hqV, Finset.card_pos.mp (by omega)⟩
    have hqLarge : q ∈ Ζpb H V :=
      Finset.mem_filter.mpr ⟨hqUsed, hlarge⟩
    obtain ⟨c, hcV, hcNot, hcenter, _⟩ :=
      Ζpz hH hqLarge
    have hcx : c ≠ x := by
      intro h
      exact hcNot (by simp [q, h])
    have hcu : c ≠ u := by
      intro h
      exact hcNot (by simp [q, h])
    have hcFiltered : c ∈ V.filter (fun z => z ≠ x ∧ z ≠ u) :=
      Finset.mem_filter.mpr ⟨hcV, hcx, hcu⟩
    have hsingle :
        (∑ z ∈ V.filter (fun z => z ≠ x ∧ z ≠ u),
          Ζbb (Ζm H V z x u).card) =
        Ζbb (Ζm H V c x u).card := by
      apply Finset.sum_eq_single_of_mem c hcFiltered
      intro z hz hzc
      obtain ⟨hzV, hzx, hzu⟩ := Finset.mem_filter.mp hz
      have hsmall := Ζjv
        H V hzV hzx hzu hxu hzc hcenter
      simp [Ζbb, show ¬ 3 < (Ζm H V z x u).card by omega]
    rw [hsingle, Ζhy
      H V hcV hcx hcu hxu hcenter]
  · have hzero : Ζbb (Ζc H V q).card = 0 := by
      simp [Ζbb, hlarge]
    rw [hzero]
    apply Finset.sum_eq_zero
    intro z hz
    obtain ⟨hzV, hzx, hzu⟩ := Finset.mem_filter.mp hz
    have hbound := Ζkq
      H V hzV hzx hzu hxu
    dsimp [q] at hlarge
    have hsmall : ¬ 3 < (Ζm H V z x u).card := by
      omega
    simp [Ζbb, hsmall]
end RootCommonLinkFibers
end JSP523.Rank3
end
section
namespace JSP523.Rank3
section ChargeTransfer
variable {α : Type*} [DecidableEq α]
def Ζq
    (H : Family α) (V : Edge α) (z x y : α) : ℚ :=
  max (Ζo H V z x y) 0
def Ζao
    (H : Family α) (V : Edge α) (z x y : α) : ℚ :=
  Ζq H V z x y /
    (((Ζb H V ({x, y} : Edge α)).card : ℚ) - 1)
theorem Ζv
    (H : Family α) (V : Edge α) {z x y : α}
    (hzV : z ∈ V)
    (hsource : ({x, y} : Edge α) ∈ Ζaf H V z) :
    z ∈ Ζb H V ({x, y} : Edge α) := by
  obtain ⟨_, hzOut, hxz⟩ := Finset.mem_filter.mp hsource
  exact Finset.mem_filter.mpr ⟨hzV, hzOut, hxz⟩
theorem Ζth
    (H : Family α) (V : Edge α) {z x y : α}
    (hzV : z ∈ V)
    (hsource : ({x, y} : Edge α) ∈ Ζaf H V z)
    (hdegree : 2 ≤
      (Ζb H V ({x, y} : Edge α)).card) :
    (∑ _v ∈ (Ζb H V ({x, y} : Edge α)).erase z,
      Ζao H V z x y) =
      Ζq H V z x y := by
  let N := Ζb H V ({x, y} : Edge α)
  have hzN : z ∈ N := Ζv H V hzV hsource
  have hCardNat := Finset.card_erase_add_one hzN
  have hCardQ : ((N.erase z).card : ℚ) = (N.card : ℚ) - 1 := by
    have hCast : ((N.erase z).card : ℚ) + 1 = (N.card : ℚ) := by
      exact_mod_cast hCardNat
    linarith
  have hDen : (N.card : ℚ) - 1 ≠ 0 := by
    have hCast : (2 : ℚ) ≤ N.card := by exact_mod_cast hdegree
    linarith
  change (∑ _v ∈ N.erase z,
    Ζq H V z x y / ((N.card : ℚ) - 1)) = _
  rw [Finset.sum_const, nsmul_eq_mul, hCardQ]
  field_simp
theorem Ζoq
    {H : Family α} {V : Edge α} {z v x y : α}
    (hH : Admissible H)
    (hzV : z ∈ V)
    (hsource : ({x, y} : Edge α) ∈ Ζaf H V z)
    (hxy : x ≠ y)
    (hv : v ∈ (Ζb H V ({x, y} : Edge α)).erase z)
    (hpositive : 0 < Ζq H V z x y) :
    (Ζc H V ({z, v} : Edge α)).card ≤ 2 := by
  have hvComp : v ∈ Ζb H V ({x, y} : Edge α) :=
    (Finset.mem_erase.mp hv).2
  have hzv : z ≠ v := Ne.symm (Finset.mem_erase.mp hv).1
  have hwPos : 0 < Ζo H V z x y := by
    simpa [Ζq] using hpositive
  exact Ζmg
    hH hzV hsource hxy hvComp hzv hwPos
theorem Ζrg
    {H : Family α} {V : Edge α} {z v x y : α}
    (hH : Admissible H)
    (hzV : z ∈ V)
    (hsource : ({x, y} : Edge α) ∈ Ζaf H V z)
    (hxy : x ≠ y)
    (hv : v ∈ (Ζb H V ({x, y} : Edge α)).erase z)
    (hdouble : (Ζc H V ({z, v} : Edge α)).card = 2) :
    Ζao H V z x y < 1 := by
  let N := Ζb H V ({x, y} : Edge α)
  have hvN : v ∈ N := (Finset.mem_erase.mp hv).2
  have hzv : z ≠ v := Ne.symm (Finset.mem_erase.mp hv).1
  have hvV : v ∈ V := (Finset.mem_filter.mp hvN).1
  have hzN : z ∈ N := Ζv H V hzV hsource
  have hpair : ({z, v} : Edge α) ⊆ N := by
    intro t ht
    rcases Finset.mem_insert.mp ht with htz | htv
    · exact htz ▸ hzN
    · exact (Finset.mem_singleton.mp htv) ▸ hvN
  have hdegree : 2 ≤ N.card := by
    have hbound := Finset.card_le_card hpair
    rw [Finset.card_pair hzv] at hbound
    exact hbound
  have hden : (1 : ℚ) ≤ (N.card : ℚ) - 1 := by
    have hcast : (2 : ℚ) ≤ N.card := by exact_mod_cast hdegree
    linarith
  have hsourceLink := Ζhd H V hsource hvN
  have hdoubleOrient : (Ζe H V z v).card = 2 := by
    have heq : Ζc H V ({z, v} : Edge α) =
        Ζe H V z v := by
      ext p
      exact Ζr H V hzv p
    rw [← heq]
    exact hdouble
  have hweight := Ζfd
    hH hzV hvV hzv hxy hsourceLink hdoubleOrient
  have hpositive : Ζq H V z x y < 1 := by
    by_cases hw : Ζo H V z x y ≤ 0
    · simp [Ζq, max_eq_right hw]
    · have hwNonneg : 0 ≤ Ζo H V z x y :=
        le_of_lt (lt_of_not_ge hw)
      simpa [Ζq, max_eq_left hwNonneg] using hweight
  have hpNonneg : 0 ≤ Ζq H V z x y := by
    unfold Ζq
    exact le_max_right _ _
  have hchargeLe : Ζao H V z x y ≤
      Ζq H V z x y := by
    unfold Ζao
    change Ζq H V z x y / ((N.card : ℚ) - 1) ≤ _
    apply (div_le_iff₀ (by linarith : 0 < (N.card : ℚ) - 1)).mpr
    nlinarith [mul_nonneg hpNonneg (by linarith : 0 ≤ (N.card : ℚ) - 2)]
  exact lt_of_le_of_lt hchargeLe hpositive
end ChargeTransfer
end JSP523.Rank3
end
section
namespace JSP523.Rank3
section RootedWeightSum
variable {α : Type*} [DecidableEq α]
private theorem Ζpw
    (U : Finset α) (N : α → Finset α)
    (hN : ∀ x ∈ U, N x ⊆ U)
    (hSym : ∀ x ∈ U, ∀ y ∈ U, y ∈ N x ↔ x ∈ N y)
    (g : α → α → ℚ) :
    (∑ x ∈ U, ∑ y ∈ N x, g x y) =
      ∑ x ∈ U, ∑ y ∈ N x, g y x := by
  have hExpand (f : α → α → ℚ) :
      (∑ x ∈ U, ∑ y ∈ N x, f x y) =
        ∑ x ∈ U, ∑ y ∈ U,
          if y ∈ N x then f x y else 0 := by
    apply Finset.sum_congr rfl
    intro x hx
    have hFilter : U.filter (fun y => y ∈ N x) = N x := by
      ext y
      simp only [Finset.mem_filter]
      constructor
      · intro h
        exact h.2
      · intro h
        exact ⟨hN x hx h, h⟩
    calc
      (∑ y ∈ N x, f x y) =
          ∑ y ∈ U.filter (fun y => y ∈ N x), f x y := by rw [hFilter]
      _ = ∑ y ∈ U, if y ∈ N x then f x y else 0 := by
        simp only [Finset.sum_filter]
  rw [hExpand g, hExpand (fun x y => g y x)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  simp only [(hSym x hx y hy)]
private theorem Ζvs
    (U : Finset α) (N : α → Finset α)
    (hN : ∀ x ∈ U, N x ⊆ U)
    (hSym : ∀ x ∈ U, ∀ y ∈ U, y ∈ N x ↔ x ∈ N y) :
    (∑ x ∈ U, ∑ y ∈ N x,
      ∑ u ∈ (N y).erase x,
        Ζg (N x ∩ N u).card) =
      ∑ x ∈ U, ∑ u ∈ U.erase x,
        Ζbb (N x ∩ N u).card := by
  apply Finset.sum_congr rfl
  intro x hx
  have hInner (y : α) (hy : y ∈ N x) :
      (∑ u ∈ (N y).erase x,
        Ζg (N x ∩ N u).card) =
        ∑ u ∈ U.erase x,
          if u ∈ N y then Ζg (N x ∩ N u).card else 0 := by
    have hyU : y ∈ U := hN x hx hy
    have hFilter : (U.erase x).filter (fun u => u ∈ N y) =
        (N y).erase x := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨hux, _⟩, huN⟩
        exact ⟨hux, huN⟩
      · rintro ⟨hux, huN⟩
        exact ⟨⟨hux, hN y hyU huN⟩, huN⟩
    calc
      (∑ u ∈ (N y).erase x,
          Ζg (N x ∩ N u).card) =
          ∑ u ∈ (U.erase x).filter (fun u => u ∈ N y),
            Ζg (N x ∩ N u).card := by rw [hFilter]
      _ = ∑ u ∈ U.erase x,
            if u ∈ N y then Ζg (N x ∩ N u).card else 0 := by
          simp only [Finset.sum_filter]
  calc
    (∑ y ∈ N x,
      ∑ u ∈ (N y).erase x,
        Ζg (N x ∩ N u).card) =
        ∑ y ∈ N x, ∑ u ∈ U.erase x,
          if u ∈ N y then Ζg (N x ∩ N u).card else 0 := by
      apply Finset.sum_congr rfl
      intro y hy
      exact hInner y hy
    _ = ∑ u ∈ U.erase x, ∑ y ∈ N x,
          if u ∈ N y then Ζg (N x ∩ N u).card else 0 :=
      Finset.sum_comm
    _ = ∑ u ∈ U.erase x,
          Ζbb (N x ∩ N u).card := by
      apply Finset.sum_congr rfl
      intro u hu
      have huU : u ∈ U := (Finset.mem_erase.mp hu).2
      have hSymInner :
          (∑ y ∈ N x,
            if u ∈ N y then Ζg (N x ∩ N u).card else 0) =
          ∑ y ∈ N x,
            if y ∈ N u then Ζg (N x ∩ N u).card else 0 := by
        apply Finset.sum_congr rfl
        intro y hy
        have hyU : y ∈ U := hN x hx hy
        simp only [(hSym y hyU u huU)]
      rw [hSymInner]
      have hFilter : (N x).filter (fun y => y ∈ N u) = N x ∩ N u := by
        ext y
        simp
      calc
        (∑ y ∈ N x,
            if y ∈ N u then Ζg (N x ∩ N u).card else 0) =
            ∑ y ∈ N x ∩ N u,
              Ζg (N x ∩ N u).card := by
          rw [← hFilter]
          simp only [Finset.sum_filter]
        _ = Ζbb (N x ∩ N u).card := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact Ζmu _
def Ζcw
    (H : Family α) (V : Edge α) (z : α) : ℚ :=
  ∑ x ∈ V.erase z,
    ∑ y ∈ Ζk H V z x,
      Ζo H V z x y
theorem Ζtu
    (H : Family α) (V : Edge α) (z : α) :
    Ζcw H V z =
      2 * (∑ x ∈ V.erase z, ∑ u ∈ (V.erase z).erase x,
        Ζbb (Ζm H V z x u).card) -
      2 * (∑ x ∈ V.erase z,
        Ζcm (Ζk H V z x).card) := by
  let U := V.erase z
  let N : α → Edge α := fun x => Ζk H V z x
  have hN : ∀ x ∈ U, N x ⊆ U := by
    intro x hx y hy
    apply Finset.mem_erase.mpr
    constructor
    · intro hyz
      subst y
      exact Ζvc H V z x hy
    · exact Ζhx H V z x hy
  have hSym : ∀ x ∈ U, ∀ y ∈ U, y ∈ N x ↔ x ∈ N y := by
    intro x hx y hy
    constructor
    · exact Ζpv H V
        (Finset.mem_erase.mp hx).2
        (Ne.symm (Finset.mem_erase.mp hx).1)
    · exact Ζpv H V
        (Finset.mem_erase.mp hy).2
        (Ne.symm (Finset.mem_erase.mp hy).1)
  let A : ℚ := ∑ x ∈ U, ∑ y ∈ N x,
    ∑ u ∈ (N y).erase x,
      Ζg (Ζm H V z x u).card
  let B : ℚ := ∑ x ∈ U, ∑ y ∈ N x,
    ∑ u ∈ (N x).erase y,
      Ζg (Ζm H V z y u).card
  let C : ℚ := ∑ x ∈ U, ∑ y ∈ N x,
    Ζal (N x).card
  let D : ℚ := ∑ x ∈ U, ∑ y ∈ N x,
    Ζal (N y).card
  have hB : B = A := by
    exact Ζpw U N hN hSym
      (fun x y => ∑ u ∈ (N x).erase y,
        Ζg (Ζm H V z y u).card)
  have hD : D = C := by
    exact Ζpw U N hN hSym
      (fun x y => Ζal (N y).card)
  have hC : C = ∑ x ∈ U, Ζcm (N x).card := by
    dsimp [C]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.sum_const, nsmul_eq_mul]
    exact Ζgs _
  have hA : A = ∑ x ∈ U, ∑ u ∈ U.erase x,
      Ζbb (Ζm H V z x u).card := by
    have hWedge := Ζvs U N hN hSym
    dsimp [A, N] at hWedge ⊢
    calc
      (∑ x ∈ U, ∑ y ∈ Ζk H V z x,
        ∑ u ∈ (Ζk H V z y).erase x,
          Ζg (Ζm H V z x u).card) =
          ∑ x ∈ U, ∑ y ∈ Ζk H V z x,
            ∑ u ∈ (Ζk H V z y).erase x,
              Ζg
                (Ζk H V z x ∩ Ζk H V z u).card := by
          apply Finset.sum_congr rfl
          intro x hx
          apply Finset.sum_congr rfl
          intro y hy
          apply Finset.sum_congr rfl
          intro u hu
          rw [Ζge]
      _ = ∑ x ∈ U, ∑ u ∈ U.erase x,
            Ζbb
              (Ζk H V z x ∩ Ζk H V z u).card :=
          hWedge
      _ = ∑ x ∈ U, ∑ u ∈ U.erase x,
            Ζbb (Ζm H V z x u).card := by
          apply Finset.sum_congr rfl
          intro x hx
          apply Finset.sum_congr rfl
          intro u hu
          rw [Ζge]
  have hExpand : Ζcw H V z = A + B - C - D := by
    simp only [Ζcw, Ζo,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    dsimp [A, B, C, D, U, N]
  rw [hExpand, hB, hD, hC, hA]
  ring
private theorem Ζut
    (V : Finset α) (f : α → α → α → ℚ) :
    (∑ z ∈ V, ∑ x ∈ V.erase z, ∑ u ∈ (V.erase z).erase x,
      f z x u) =
      ∑ x ∈ V, ∑ u ∈ V.erase x,
        ∑ z ∈ V.filter (fun z => z ≠ x ∧ z ≠ u),
          f z x u := by
  calc
    (∑ z ∈ V, ∑ x ∈ V.erase z, ∑ u ∈ (V.erase z).erase x,
        f z x u) =
        ∑ x ∈ V, ∑ z ∈ V.erase x, ∑ u ∈ (V.erase z).erase x,
          f z x u := by
      apply Finset.sum_comm'
      intro z x
      constructor
      · rintro ⟨hz, hx⟩
        have h := Finset.mem_erase.mp hx
        exact ⟨Finset.mem_erase.mpr ⟨Ne.symm h.1, hz⟩, h.2⟩
      · rintro ⟨hz, hx⟩
        have h := Finset.mem_erase.mp hz
        exact ⟨h.2, Finset.mem_erase.mpr ⟨Ne.symm h.1, hx⟩⟩
    _ = ∑ x ∈ V, ∑ u ∈ V.erase x,
          ∑ z ∈ V.filter (fun z => z ≠ x ∧ z ≠ u),
            f z x u := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_comm'
      intro z u
      constructor
      · rintro ⟨hz, hu⟩
        obtain ⟨hzNeX, hzV⟩ := Finset.mem_erase.mp hz
        obtain ⟨huNeX, huEraseZ⟩ := Finset.mem_erase.mp hu
        obtain ⟨huNeZ, huV⟩ := Finset.mem_erase.mp huEraseZ
        exact ⟨Finset.mem_filter.mpr
          ⟨hzV, hzNeX, Ne.symm huNeZ⟩,
          Finset.mem_erase.mpr ⟨huNeX, huV⟩⟩
      · rintro ⟨hz, hu⟩
        obtain ⟨hzV, hzNeX, hzNeU⟩ := Finset.mem_filter.mp hz
        obtain ⟨huNeX, huV⟩ := Finset.mem_erase.mp hu
        exact ⟨Finset.mem_erase.mpr ⟨hzNeX, hzV⟩,
          Finset.mem_erase.mpr
            ⟨huNeX, Finset.mem_erase.mpr ⟨Ne.symm hzNeU, huV⟩⟩⟩
theorem Ζem
    (V : Edge α) (F : Edge α → ℚ) :
    (∑ x ∈ V, ∑ u ∈ V.erase x, F ({x, u} : Edge α)) =
      2 * (∑ p ∈ V.powersetCard 2, F p) := by
  let P := V.powersetCard 2
  have hInner (x : α) (hx : x ∈ V) :
      (∑ u ∈ V.erase x, F ({x, u} : Edge α)) =
        ∑ p ∈ P.filter (fun p => x ∈ p), F p := by
    apply Finset.sum_bij (fun u _ => ({x, u} : Edge α))
    · intro u hu
      obtain ⟨hux, huV⟩ := Finset.mem_erase.mp hu
      apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_powersetCard.mpr
        constructor
        · intro t ht
          rcases Finset.mem_insert.mp ht with htx | htu
          · exact htx ▸ hx
          · exact (Finset.mem_singleton.mp htu) ▸ huV
        · exact Finset.card_pair (Ne.symm hux)
      · simp
    · intro u hu v hv heq
      have hux : u ≠ x := (Finset.mem_erase.mp hu).1
      have huMem : u ∈ ({x, u} : Edge α) := by simp
      have huOther : u ∈ ({x, v} : Edge α) := heq ▸ huMem
      rcases Finset.mem_insert.mp huOther with hux' | huv
      · exact False.elim (hux hux')
      · exact Finset.mem_singleton.mp huv
    · intro p hp
      obtain ⟨hpP, hxP⟩ := Finset.mem_filter.mp hp
      have hp2 : p.card = 2 := (Finset.mem_powersetCard.mp hpP).2
      have hmore : (p.erase x).Nonempty := by
        apply Finset.card_pos.mp
        have hErase := Finset.card_erase_add_one hxP
        omega
      obtain ⟨u, huErase⟩ := hmore
      have hux : u ≠ x := (Finset.mem_erase.mp huErase).1
      have huP : u ∈ p := (Finset.mem_erase.mp huErase).2
      have huV : u ∈ V := (Finset.mem_powersetCard.mp hpP).1 huP
      have heq : ({x, u} : Edge α) = p := by
        apply Finset.eq_of_subset_of_card_le
        · intro t ht
          rcases Finset.mem_insert.mp ht with htx | htu
          · exact htx ▸ hxP
          · exact (Finset.mem_singleton.mp htu) ▸ huP
        · rw [Finset.card_pair (Ne.symm hux), hp2]
      exact ⟨u, Finset.mem_erase.mpr ⟨hux, huV⟩, heq⟩
    · intro u hu
      rfl
  calc
    (∑ x ∈ V, ∑ u ∈ V.erase x, F ({x, u} : Edge α)) =
        ∑ x ∈ V, ∑ p ∈ P.filter (fun p => x ∈ p), F p := by
      apply Finset.sum_congr rfl
      intro x hx
      exact hInner x hx
    _ = ∑ p ∈ P, ∑ x ∈ p, F p := by
      apply Finset.sum_comm'
      intro x p
      constructor
      · rintro ⟨hxV, hp⟩
        exact ⟨(Finset.mem_filter.mp hp).2,
          (Finset.mem_filter.mp hp).1⟩
      · rintro ⟨hxP, hpP⟩
        have hxV : x ∈ V := (Finset.mem_powersetCard.mp hpP).1 hxP
        exact ⟨hxV, Finset.mem_filter.mpr ⟨hpP, hxP⟩⟩
    _ = 2 * (∑ p ∈ P, F p) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.sum_const, nsmul_eq_mul]
      have hp2 : p.card = 2 := (Finset.mem_powersetCard.mp hp).2
      rw [hp2]
      norm_num
theorem Ζsv
    {H : Family α} (V : Edge α) (hH : Admissible H) :
    (∑ z ∈ V, Ζcw H V z) =
      2 * (∑ x ∈ V, ∑ u ∈ V.erase x,
        Ζbb (Ζc H V ({x, u} : Edge α)).card) -
      2 * (∑ z ∈ V, ∑ x ∈ V.erase z,
        Ζcm (Ζk H V z x).card) := by
  have hSum := Ζut V
    (fun z x u => Ζbb (Ζm H V z x u).card)
  calc
    (∑ z ∈ V, Ζcw H V z) =
        ∑ z ∈ V,
          (2 * (∑ x ∈ V.erase z, ∑ u ∈ (V.erase z).erase x,
            Ζbb (Ζm H V z x u).card) -
           2 * (∑ x ∈ V.erase z,
             Ζcm (Ζk H V z x).card)) := by
      apply Finset.sum_congr rfl
      intro z hz
      exact Ζtu H V z
    _ = 2 * (∑ z ∈ V, ∑ x ∈ V.erase z,
            ∑ u ∈ (V.erase z).erase x,
              Ζbb (Ζm H V z x u).card) -
          2 * (∑ z ∈ V, ∑ x ∈ V.erase z,
            Ζcm (Ζk H V z x).card) := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = 2 * (∑ x ∈ V, ∑ u ∈ V.erase x,
            ∑ z ∈ V.filter (fun z => z ≠ x ∧ z ≠ u),
              Ζbb (Ζm H V z x u).card) -
          2 * (∑ z ∈ V, ∑ x ∈ V.erase z,
            Ζcm (Ζk H V z x).card) := by rw [hSum]
    _ = 2 * (∑ x ∈ V, ∑ u ∈ V.erase x,
            Ζbb (Ζc H V ({x, u} : Edge α)).card) -
          2 * (∑ z ∈ V, ∑ x ∈ V.erase z,
            Ζcm (Ζk H V z x).card) := by
      congr 1
      congr 1
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro u hu
      have huV : u ∈ V := (Finset.mem_erase.mp hu).2
      have hxu : x ≠ u := Ne.symm (Finset.mem_erase.mp hu).1
      exact Ζoh hH hx huV hxu
private theorem Ζll
    (H : Family α) (V : Edge α) :
    (∑ q ∈ V.powersetCard 2,
      Ζbb (Ζc H V q).card) =
      Ζgb H V := by
  unfold Ζgb
  symm
  apply Finset.sum_subset (Ζbr H V)
  intro q hq hnot
  have hEmpty : Ζc H V q = ∅ := by
    apply Finset.not_nonempty_iff_eq_empty.mp
    intro hn
    exact hnot ((Ζas H V q).mpr
      ⟨hq, hn⟩)
  simp [hEmpty, Ζbb]
theorem Ζid
    (H : Family α) (V : Edge α) :
    (∑ p ∈ V.powersetCard 2,
      Ζcm (Ζb H V p).card) =
      Ζdx H V := by
  unfold Ζdx
  symm
  apply Finset.sum_subset (Ζhj H V)
  intro p hp hnot
  have hEmpty : Ζb H V p = ∅ := by
    apply Finset.not_nonempty_iff_eq_empty.mp
    rintro ⟨x, hx⟩
    obtain ⟨_, _, hxEdge⟩ := Finset.mem_filter.mp hx
    have hUsed : p ∈ Ζbp H V := by
      apply Finset.mem_filter.mpr
      exact ⟨hp, ⟨p ∪ {x}, hxEdge, Finset.subset_union_left⟩⟩
    exact hnot hUsed
  simp [hEmpty, Ζcm]
theorem Ζkj
    {H : Family α} (V : Edge α) (hH : Admissible H) :
    (∑ z ∈ V, Ζcw H V z) =
      4 * Ζgb H V - 4 * Ζdx H V := by
  have hGlobal := Ζsv V hH
  have hLinkPairs := Ζem V
    (fun q => Ζbb (Ζc H V q).card)
  have hBudgetPairs := Ζem V
    (fun p => Ζcm (Ζb H V p).card)
  have hL := Ζll H V
  have hB := Ζid H V
  simp only [Ζk] at hGlobal
  rw [hLinkPairs, hBudgetPairs, hL, hB] at hGlobal
  nlinarith
end RootedWeightSum
end JSP523.Rank3
end
section
namespace JSP523.Rank3
section LocalPaymentLedger
variable {α : Type*} [DecidableEq α]
theorem Ζlw
    (H : Family α) (V : Edge α)
    (hUniform : Uniform 3 H)
    (hground : ∀ E ∈ H, E ⊆ V) :
    (∑ E ∈ H, ∑ p ∈ E.powersetCard 2,
      Ζal (Ζb H V p).card) =
      Ζdx H V := by
  let P : Family α := V.powersetCard 2
  have hSwap :
      (∑ E ∈ H, ∑ p ∈ E.powersetCard 2,
        Ζal (Ζb H V p).card) =
      ∑ p ∈ P, ∑ E ∈ Ζeg H p,
        Ζal (Ζb H V p).card := by
    apply Finset.sum_comm'
    intro E p
    constructor
    · rintro ⟨hE, hpE⟩
      obtain ⟨hpSub, hpCard⟩ := Finset.mem_powersetCard.mp hpE
      have hpP : p ∈ P :=
        Finset.mem_powersetCard.mpr
          ⟨hpSub.trans (hground E hE), hpCard⟩
      exact ⟨Finset.mem_filter.mpr ⟨hE, hpSub⟩, hpP⟩
    · rintro ⟨hContain, hpP⟩
      obtain ⟨hE, hpSub⟩ := Finset.mem_filter.mp hContain
      have hpCard : p.card = 2 := (Finset.mem_powersetCard.mp hpP).2
      exact ⟨hE, Finset.mem_powersetCard.mpr ⟨hpSub, hpCard⟩⟩
  calc
    (∑ E ∈ H, ∑ p ∈ E.powersetCard 2,
      Ζal (Ζb H V p).card) =
        ∑ p ∈ P, ∑ E ∈ Ζeg H p,
          Ζal (Ζb H V p).card := hSwap
    _ = ∑ p ∈ P,
          Ζcm (Ζb H V p).card := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard := Ζgh
        H V p hUniform hground hp
      rw [← hcard]
      exact Ζgs _
    _ = Ζdx H V :=
      Ζid H V
theorem Ζti
    (H : Family α) (V : Edge α) {z x : α}
    (hUniform : Uniform 3 H)
    (hground : ∀ E ∈ H, E ⊆ V)
    (hzx : z ≠ x)
    (f : α → ℚ) :
    (∑ E ∈ Ζeg H ({z, x} : Edge α),
      ∑ y ∈ (E.erase z).erase x, f y) =
      ∑ y ∈ Ζk H V z x, f y := by
  let p : Edge α := {z, x}
  have hp2 : p.card = 2 := Finset.card_pair hzx
  calc
    (∑ E ∈ Ζeg H p,
      ∑ y ∈ (E.erase z).erase x, f y) =
        ∑ y ∈ Ζk H V z x,
          ∑ E ∈ ({p ∪ {y}} : Family α), f y := by
      apply Finset.sum_comm'
      intro E y
      constructor
      · rintro ⟨hContain, hyErase⟩
        obtain ⟨hEH, hpE⟩ := Finset.mem_filter.mp hContain
        obtain ⟨hyNeX, hyEraseZ⟩ := Finset.mem_erase.mp hyErase
        obtain ⟨hyNeZ, hyE⟩ := Finset.mem_erase.mp hyEraseZ
        have hyNotP : y ∉ p := by simp [p, hyNeZ, hyNeX]
        have hEq : p ∪ {y} = E :=
          Ζjw hp2 (hUniform hEH) hpE hyE hyNotP
        have hyNeighbor : y ∈ Ζk H V z x :=
          Finset.mem_filter.mpr
            ⟨hground E hEH hyE, hyNotP, hEq.symm ▸ hEH⟩
        exact ⟨Finset.mem_singleton.mpr hEq.symm, hyNeighbor⟩
      · rintro ⟨hSingle, hyNeighbor⟩
        have hEq : E = p ∪ {y} := Finset.mem_singleton.mp hSingle
        obtain ⟨_, hyNotP, hExt⟩ := Finset.mem_filter.mp hyNeighbor
        have hyNeZ : y ≠ z := by
          intro h
          exact hyNotP (by simp [h])
        have hyNeX : y ≠ x := by
          intro h
          exact hyNotP (by simp [h])
        have hContain : E ∈ Ζeg H p := by
          apply Finset.mem_filter.mpr
          constructor
          · exact hEq.symm ▸ hExt
          · intro t ht
            rw [hEq]
            exact Finset.mem_union.mpr (Or.inl ht)
        have hyErase : y ∈ (E.erase z).erase x := by
          apply Finset.mem_erase.mpr
          refine ⟨hyNeX, Finset.mem_erase.mpr ⟨hyNeZ, ?_⟩⟩
          rw [hEq]
          simp
        exact ⟨hContain, hyErase⟩
    _ = ∑ y ∈ Ζk H V z x, f y := by simp
theorem Ζqq
    (H : Family α) (V : Edge α)
    (hUniform : Uniform 3 H)
    (hground : ∀ E ∈ H, E ⊆ V)
    (f : α → α → α → ℚ) :
    (∑ E ∈ H, ∑ z ∈ E, ∑ x ∈ E.erase z,
      ∑ y ∈ (E.erase z).erase x, f z x y) =
      ∑ z ∈ V, ∑ x ∈ V.erase z,
        ∑ y ∈ Ζk H V z x, f z x y := by
  have hRootSwap :
      (∑ E ∈ H, ∑ z ∈ E, ∑ x ∈ E.erase z,
        ∑ y ∈ (E.erase z).erase x, f z x y) =
        ∑ z ∈ V, ∑ E ∈ H.filter (fun E => z ∈ E),
          ∑ x ∈ E.erase z,
            ∑ y ∈ (E.erase z).erase x, f z x y := by
    apply Finset.sum_comm'
    intro E z
    constructor
    · rintro ⟨hE, hzE⟩
      exact ⟨Finset.mem_filter.mpr ⟨hE, hzE⟩,
        hground E hE hzE⟩
    · rintro ⟨hzFilter, _⟩
      exact Finset.mem_filter.mp hzFilter
  have hPairSwap (z : α) :
      (∑ E ∈ H.filter (fun E => z ∈ E),
        ∑ x ∈ E.erase z,
          ∑ y ∈ (E.erase z).erase x, f z x y) =
        ∑ x ∈ V.erase z,
          ∑ E ∈ Ζeg H ({z, x} : Edge α),
            ∑ y ∈ (E.erase z).erase x, f z x y := by
    apply Finset.sum_comm'
    intro E x
    constructor
    · rintro ⟨hEFilter, hxErase⟩
      obtain ⟨hE, hzE⟩ := Finset.mem_filter.mp hEFilter
      obtain ⟨hxNeZ, hxE⟩ := Finset.mem_erase.mp hxErase
      have hpair : ({z, x} : Edge α) ⊆ E := by
        intro t ht
        rcases Finset.mem_insert.mp ht with htz | htx
        · exact htz ▸ hzE
        · exact (Finset.mem_singleton.mp htx) ▸ hxE
      exact ⟨Finset.mem_filter.mpr ⟨hE, hpair⟩,
        Finset.mem_erase.mpr ⟨hxNeZ, hground E hE hxE⟩⟩
    · rintro ⟨hContain, hxErase⟩
      obtain ⟨hE, hpair⟩ := Finset.mem_filter.mp hContain
      have hzE : z ∈ E := hpair (by simp)
      have hxE : x ∈ E := hpair (by simp)
      exact ⟨Finset.mem_filter.mpr ⟨hE, hzE⟩,
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hxErase).1, hxE⟩⟩
  calc
    (∑ E ∈ H, ∑ z ∈ E, ∑ x ∈ E.erase z,
      ∑ y ∈ (E.erase z).erase x, f z x y) =
        ∑ z ∈ V, ∑ E ∈ H.filter (fun E => z ∈ E),
          ∑ x ∈ E.erase z,
            ∑ y ∈ (E.erase z).erase x, f z x y := hRootSwap
    _ = ∑ z ∈ V, ∑ x ∈ V.erase z,
          ∑ E ∈ Ζeg H ({z, x} : Edge α),
            ∑ y ∈ (E.erase z).erase x, f z x y := by
      apply Finset.sum_congr rfl
      intro z hz
      exact hPairSwap z
    _ = ∑ z ∈ V, ∑ x ∈ V.erase z,
          ∑ y ∈ Ζk H V z x, f z x y := by
      apply Finset.sum_congr rfl
      intro z hz
      apply Finset.sum_congr rfl
      intro x hx
      exact Ζti H V hUniform hground
        (Ne.symm (Finset.mem_erase.mp hx).1) (fun y => f z x y)
def Ζbx
    (H : Family α) (V : Edge α) (z x y : α) : ℚ :=
  max (-Ζo H V z x y) 0
def Ζbv
    (H : Family α) (V : Edge α) : ℚ :=
  ∑ z ∈ V, ∑ x ∈ V.erase z,
    ∑ y ∈ Ζk H V z x,
      Ζq H V z x y
def Ζex
    (H : Family α) (V : Edge α) : ℚ :=
  ∑ z ∈ V, ∑ x ∈ V.erase z,
    ∑ y ∈ Ζk H V z x,
      Ζbx H V z x y
def Ζdv
    (H : Family α) (V E : Edge α) : ℚ :=
  ∑ z ∈ E, ∑ x ∈ E.erase z,
    ∑ y ∈ (E.erase z).erase x,
      Ζbx H V z x y
def Ζax
    (H : Family α) (V E : Edge α) : ℚ :=
  Ζdv H V E / 2 -
    ∑ p ∈ E.powersetCard 2,
      Ζal (Ζb H V p).card
theorem Ζoi
    (H : Family α) (V : Edge α)
    (hUniform : Uniform 3 H)
    (hground : ∀ E ∈ H, E ⊆ V) :
    (∑ E ∈ H, Ζdv H V E) =
      Ζex H V := by
  exact Ζqq H V hUniform hground
    (fun z x y => Ζbx H V z x y)
theorem Ζkr
    (H : Family α) (V : Edge α)
    (hUniform : Uniform 3 H)
    (hground : ∀ E ∈ H, E ⊆ V) :
    (∑ E ∈ H, Ζax H V E) =
      Ζex H V / 2 -
        Ζdx H V := by
  have hNegative := Ζoi
    H V hUniform hground
  have hBudget := Ζlw
    H V hUniform hground
  have hHalf :
      (∑ E ∈ H, Ζdv H V E / 2) =
        (∑ E ∈ H, Ζdv H V E) / 2 := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
  simp only [Ζax, Finset.sum_sub_distrib]
  rw [hHalf, hNegative, hBudget]
private theorem Ζru (w : ℚ) :
    w = max w 0 - max (-w) 0 := by
  by_cases hw : w ≤ 0
  · rw [max_eq_right hw, max_eq_left (by linarith : 0 ≤ -w)]
    ring
  · have hwNonneg : 0 ≤ w := le_of_lt (lt_of_not_ge hw)
    rw [max_eq_left hwNonneg,
      max_eq_right (by linarith : -w ≤ 0)]
    ring
theorem Ζmv
    (H : Family α) (V : Edge α) :
    (∑ z ∈ V, Ζcw H V z) =
      Ζbv H V -
        Ζex H V := by
  calc
    (∑ z ∈ V, Ζcw H V z) =
        ∑ z ∈ V, ∑ x ∈ V.erase z,
          ∑ y ∈ Ζk H V z x,
            (Ζq H V z x y -
              Ζbx H V z x y) := by
      apply Finset.sum_congr rfl
      intro z hz
      unfold Ζcw
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      exact Ζru _
    _ = Ζbv H V -
          Ζex H V := by
      simp only [Ζbv, Ζex,
        Finset.sum_sub_distrib]
theorem Ζmh
    {H : Family α} (V : Edge α)
    (hH : Admissible H)
    (hUniform : Uniform 3 H)
    (hground : ∀ E ∈ H, E ⊆ V) :
    2 * Ζgb H V - Ζdx H V =
      Ζbv H V / 2 -
        ∑ E ∈ H, Ζax H V E := by
  have hSigned := Ζkj V hH
  have hSplit := Ζmv H V
  have hDefect := Ζkr
    H V hUniform hground
  linarith
end LocalPaymentLedger
end JSP523.Rank3
end
section
namespace JSP523.Rank3
def Ζl (n : ℕ) : ℚ := Ζg (n + 1)
def Ζa (n : ℕ) : ℚ := ((n : ℚ) - 1) * Ζl n
theorem Ζdy (n : ℕ) : 0 ≤ Ζl n :=
  Ζek (n + 1)
theorem Ζdl {m n : ℕ} (hmn : m ≤ n) :
    Ζl m ≤ Ζl n :=
  Ζdi (Nat.add_le_add_right hmn 1)
theorem Ζey {m n : ℕ} (hmn : m ≤ n) :
    Ζa m ≤ Ζa n := by
  by_cases hm : m = 0
  · subst m
    have hZero : Ζa 0 = 0 := by
      norm_num [Ζa, Ζl, Ζg]
    rw [hZero]
    by_cases hn : n = 0
    · subst n; norm_num [Ζa, Ζl, Ζg]
    · have hnPos : 1 ≤ n := Nat.pos_of_ne_zero hn
      have hnCast : (1 : ℚ) ≤ n := by exact_mod_cast hnPos
      unfold Ζa
      exact mul_nonneg (by linarith) (Ζdy n)
  · have hmPos : 1 ≤ m := Nat.pos_of_ne_zero hm
    have hmCast : (1 : ℚ) ≤ m := by exact_mod_cast hmPos
    have hCast : (m : ℚ) ≤ n := by exact_mod_cast hmn
    have hPhi : Ζl m ≤ Ζl n := Ζdl hmn
    have hFirst := mul_le_mul_of_nonneg_left hPhi
      (show 0 ≤ (m : ℚ) - 1 by linarith)
    have hSecond := mul_le_mul_of_nonneg_right
      (show (m : ℚ) - 1 ≤ (n : ℚ) - 1 by linarith)
      (Ζdy n)
    unfold Ζa
    linarith
theorem Ζew (n : ℕ) :
    Ζa n = Ζal (n + 1) := by
  rw [Ζme]
  unfold Ζa Ζl
  push_cast
  ring
theorem Ζfa {n : ℕ} (hn : 2 ≤ n) :
    Ζl n = ((n : ℚ) - 2) / ((n : ℚ) + 1) := by
  by_cases hn2 : n = 2
  · subst n
    norm_num [Ζl, Ζg]
  · have hlarge : ¬ n + 1 ≤ 3 := by omega
    simp only [Ζl, Ζg, Ζdp hlarge]
    push_cast
    ring
theorem Ζde {n : ℕ} (hn : 2 ≤ n) :
    Ζa n =
      (((n : ℚ) - 1) * ((n : ℚ) - 2)) / ((n : ℚ) + 1) := by
  rw [Ζa, Ζfa hn]
  ring
theorem Ζmi
    {n : ℕ} (hn : 2 ≤ n) :
    Ζl (n + 1) - Ζl n =
      3 / (((n : ℚ) + 1) * ((n : ℚ) + 2)) := by
  rw [Ζfa (by omega : 2 ≤ n + 1),
    Ζfa hn]
  have hn1Pos : (0 : ℚ) < (n : ℚ) + 1 := by
    have : (0 : ℚ) ≤ n := by exact_mod_cast (Nat.zero_le n)
    linarith
  have hn2Pos : (0 : ℚ) < (n : ℚ) + 2 := by linarith
  push_cast
  field_simp
  ring
theorem Ζlq (n : ℕ) :
    Ζl (n + 1) - Ζl n ≤ (1 : ℚ) / 4 := by
  by_cases hn : n ≤ 1
  · rcases (by omega : n = 0 ∨ n = 1) with h | h
    · subst n; norm_num [Ζl, Ζg]
    · subst n; norm_num [Ζl, Ζg]
  · have hn2 : 2 ≤ n := by omega
    rw [Ζmi hn2]
    have hnq : (2 : ℚ) ≤ n := by exact_mod_cast hn2
    have hden : 0 < ((n : ℚ) + 1) * ((n : ℚ) + 2) := by
      apply mul_pos <;> linarith
    apply (div_le_iff₀ hden).mpr
    nlinarith
theorem Ζmw (x y : ℕ) :
    (x : ℚ) * Ζl y + (y : ℚ) * Ζl x -
      Ζa x - Ζa y =
      Ζfx (x + 1) (y + 1) := by
  unfold Ζa Ζl Ζfx
  push_cast
  ring
theorem Ζfh (x y : ℕ) :
    (x : ℚ) * Ζl y + (y : ℚ) * Ζl x -
      Ζa x - Ζa y ≤
      2 * min (Ζl x) (Ζl y) := by
  rw [Ζmw]
  exact Ζfr (x + 1) (y + 1)
theorem Ζla
    {x u : ℕ} (hx : 2 ≤ x) (hu : 2 ≤ u) :
    Ζa (x + u) - Ζa x -
        Ζa u =
      2 * Ζl x + 2 * Ζl u +
        6 / (((x + u : ℕ) : ℚ) + 1) := by
  have hxu : 2 ≤ x + u := by omega
  rw [Ζde hxu,
    Ζde hx,
    Ζde hu,
    Ζfa hx, Ζfa hu]
  have hxPos : (0 : ℚ) < (x : ℚ) + 1 := by
    have : (0 : ℚ) ≤ x := by exact_mod_cast (Nat.zero_le x)
    linarith
  have huPos : (0 : ℚ) < (u : ℚ) + 1 := by
    have : (0 : ℚ) ≤ u := by exact_mod_cast (Nat.zero_le u)
    linarith
  have hxuPos : (0 : ℚ) < ((x + u : ℕ) : ℚ) + 1 := by
    have : (0 : ℚ) ≤ (x + u : ℕ) := by
      exact_mod_cast (Nat.zero_le (x + u))
    linarith
  push_cast
  field_simp
  ring
theorem Ζmj
    {u : ℕ} (hu : 2 ≤ u) :
    Ζa (1 + u) - Ζa 1 -
      Ζa u - Ζl 1 - Ζl u =
      (3 * (u : ℚ)) / (((u : ℚ) + 1) * ((u : ℚ) + 2)) := by
  have hplus : 2 ≤ 1 + u := by omega
  rw [Ζde hplus,
    Ζde hu, Ζfa hu]
  have hOneBudget : Ζa 1 = 0 := by
    norm_num [Ζa]
  have hOnePhi : Ζl 1 = 0 := by
    norm_num [Ζl, Ζg]
  rw [hOneBudget, hOnePhi]
  have hu1Pos : (0 : ℚ) < (u : ℚ) + 1 := by
    have : (0 : ℚ) ≤ u := by exact_mod_cast (Nat.zero_le u)
    linarith
  have hu2Pos : (0 : ℚ) < (u : ℚ) + 2 := by linarith
  push_cast
  field_simp
  ring
theorem Ζhe
    {x u : ℕ} (hx : 0 < x) (hu : 0 < u) :
    Ζa (x + u) ≥ Ζa x +
      Ζa u + Ζl x + Ζl u := by
  rcases (by omega : x = 1 ∨ 2 ≤ x) with hx1 | hx2
  · subst x
    rcases (by omega : u = 1 ∨ 2 ≤ u) with hu1 | hu2
    · subst u
      norm_num [Ζa, Ζl, Ζg]
    · have hExact := Ζmj hu2
      have huq : (0 : ℚ) ≤ u := by exact_mod_cast (Nat.zero_le u)
      have hden : 0 < ((u : ℚ) + 1) * ((u : ℚ) + 2) := by
        apply mul_pos <;> linarith
      have hNonneg : 0 ≤ (3 * (u : ℚ)) /
          (((u : ℚ) + 1) * ((u : ℚ) + 2)) :=
        div_nonneg (by positivity) hden.le
      linarith
  · rcases (by omega : u = 1 ∨ 2 ≤ u) with hu1 | hu2
    · subst u
      have hExact := Ζmj hx2
      have hxq : (0 : ℚ) ≤ x := by exact_mod_cast (Nat.zero_le x)
      have hden : 0 < ((x : ℚ) + 1) * ((x : ℚ) + 2) := by
        apply mul_pos <;> linarith
      have hNonneg : 0 ≤ (3 * (x : ℚ)) /
          (((x : ℚ) + 1) * ((x : ℚ) + 2)) :=
        div_nonneg (by positivity) hden.le
      have hsum : x + 1 = 1 + x := Nat.add_comm x 1
      rw [hsum]
      linarith
    · have hExact := Ζla hx2 hu2
      have hPhiX := Ζdy x
      have hPhiU := Ζdy u
      have hDen : (0 : ℚ) < ((x + u : ℕ) : ℚ) + 1 := by
        have : (0 : ℚ) ≤ (x + u : ℕ) := by
          exact_mod_cast (Nat.zero_le (x + u))
        linarith
      have hFrac : 0 ≤ 6 / (((x + u : ℕ) : ℚ) + 1) :=
        div_nonneg (by norm_num) hDen.le
      linarith
theorem Ζlb
    {a : ℕ} (ha : 2 ≤ a) :
    Ζa (a + 1) - Ζa a =
      1 - 6 / (((a : ℚ) + 1) * ((a : ℚ) + 2)) := by
  rw [Ζde (by omega : 2 ≤ a + 1),
    Ζde ha]
  have ha1Pos : (0 : ℚ) < (a : ℚ) + 1 := by
    have : (0 : ℚ) ≤ a := by exact_mod_cast (Nat.zero_le a)
    linarith
  have ha2Pos : (0 : ℚ) < (a : ℚ) + 2 := by linarith
  push_cast
  field_simp
  ring
theorem Ζpd
    {a : ℕ} (ha : 2 ≤ a) :
    (1 : ℚ) / 2 ≤ Ζa (a + 1) -
      Ζa a := by
  rw [Ζlb ha]
  have haq : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have hden : 0 < ((a : ℚ) + 1) * ((a : ℚ) + 2) := by
    apply mul_pos <;> linarith
  have hdenBound : (12 : ℚ) ≤
      ((a : ℚ) + 1) * ((a : ℚ) + 2) := by nlinarith
  have hFrac : 6 / (((a : ℚ) + 1) * ((a : ℚ) + 2)) ≤
      (1 : ℚ) / 2 :=
    (div_le_iff₀ hden).mpr (by nlinarith)
  linarith
theorem Ζei
    {d : ℕ} (hd : d ≤ 1) :
    Ζl (d + 1) - Ζl d = 0 := by
  rcases (by omega : d = 0 ∨ d = 1) with h | h
  · subst d; norm_num [Ζl, Ζg]
  · subst d; norm_num [Ζl, Ζg]
theorem Ζmk
    (a d₁ d₂ : ℕ)
    (hd₁ : d₁ ≤ a) (hd₂ : d₂ ≤ a) :
    (Ζl (d₁ + 1) - Ζl d₁) +
      (Ζl (d₂ + 1) - Ζl d₂) ≤
      Ζa (a + 1) - Ζa a := by
  by_cases ha : a ≤ 1
  · have hd₁' : d₁ ≤ 1 := hd₁.trans ha
    have hd₂' : d₂ ≤ 1 := hd₂.trans ha
    rw [Ζei hd₁',
      Ζei hd₂']
    rcases (by omega : a = 0 ∨ a = 1) with h | h
    · subst a; norm_num [Ζa, Ζl, Ζg]
    · subst a; norm_num [Ζa, Ζl, Ζg]
  · have ha2 : 2 ≤ a := by omega
    have h₁ := Ζlq d₁
    have h₂ := Ζlq d₂
    have hBudget := Ζpd ha2
    linarith
def Ζbt (x y : ℕ) : ℚ :=
  (x : ℚ) * Ζl y + (y : ℚ) * Ζl x
theorem Ζfe (x y : ℕ) :
    Ζbt x y ≤
      Ζa x + Ζa y +
        Ζl x + Ζl y := by
  have hExcess := Ζfh x y
  have hMinX : min (Ζl x) (Ζl y) ≤ Ζl x := min_le_left _ _
  have hMinY : min (Ζl x) (Ζl y) ≤ Ζl y := min_le_right _ _
  dsimp [Ζbt]
  linarith
theorem Ζnp
    {n : ℕ} (hn : 0 < n) :
    Ζl n ≤ Ζa n := by
  rcases (by omega : n = 1 ∨ 2 ≤ n) with hOne | hTwo
  · subst n
    norm_num [Ζl, Ζa, Ζg]
  · have hcast : (0 : ℚ) ≤ (n : ℚ) - 2 := by
      have hq : (2 : ℚ) ≤ n := by exact_mod_cast hTwo
      linarith
    have hprod := mul_nonneg hcast (Ζdy n)
    unfold Ζa
    nlinarith
theorem Ζed (n : ℕ) :
    Ζl n ≤ Ζa n := by
  by_cases hn : n = 0
  · subst n
    norm_num [Ζl, Ζa, Ζg]
  · exact Ζnp (Nat.pos_of_ne_zero hn)
theorem Ζml (y : ℕ) :
    Ζbt 1 y = Ζl y := by
  norm_num [Ζbt, Ζl, Ζg]
theorem Ζmq
    {a₁ a₂ b₁ b₂ c₁ c₂ : ℕ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    Ζbt a₁ b₁ +
      Ζbt a₂ c₁ +
      Ζbt b₂ c₂ ≤
      Ζa (a₁ + a₂) +
      Ζa (b₁ + b₂) +
      Ζa (c₁ + c₂) := by
  have hAB := Ζfe a₁ b₁
  have hAC := Ζfe a₂ c₁
  have hBC := Ζfe b₂ c₂
  have hA := Ζhe ha₁ ha₂
  have hB := Ζhe hb₁ hb₂
  have hC := Ζhe hc₁ hc₂
  linarith
theorem Ζlc
    {x u y v : ℕ} (hx : 2 ≤ x) (hu : 2 ≤ u) :
    Ζbt x y + Ζbt u v ≤
      Ζa (x + u) +
      Ζa y + Ζa v := by
  have hXY := Ζfh x y
  have hUV := Ζfh u v
  have hMinX : min (Ζl x) (Ζl y) ≤ Ζl x := min_le_left _ _
  have hMinU : min (Ζl u) (Ζl v) ≤ Ζl u := min_le_left _ _
  have hMerge := Ζla hx hu
  have hDen : (0 : ℚ) < (((x + u : ℕ) : ℚ) + 1) := by
    have hNat : (0 : ℚ) ≤ (x + u : ℕ) := by
      exact_mod_cast (Nat.zero_le (x + u))
    linarith
  have hFrac : 0 ≤ 6 / (((x + u : ℕ) : ℚ) + 1) :=
    div_nonneg (by norm_num) hDen.le
  dsimp [Ζbt]
  linarith
theorem Ζcx (n : ℕ) :
    0 ≤ Ζa n := by
  by_cases hn : n = 0
  · subst n
    norm_num [Ζa, Ζl, Ζg]
  · have hnPos : 0 < n := Nat.pos_of_ne_zero hn
    have hcast : (0 : ℚ) ≤ (n : ℚ) - 1 := by
      have : (1 : ℚ) ≤ n := by exact_mod_cast hnPos
      linarith
    exact mul_nonneg hcast (Ζdy n)
def Ζy
    (nA nB nC : ℕ) (tAB tAC tBC : ℚ) : ℚ :=
  max (Ζa nA + Ζa nB - tAB) 0 +
  max (Ζa nA + Ζa nC - tAC) 0 +
  max (Ζa nB + Ζa nC - tBC) 0
theorem Ζdd
    (nA nB nC : ℕ) (tAB tAC tBC : ℚ) :
    Ζy nA nB nC tAB tAC tBC =
      Ζy nB nA nC tAB tBC tAC := by
  unfold Ζy
  ac_rfl
theorem Ζbj
    (nA nB nC : ℕ) (tAB tAC tBC : ℚ) :
    Ζy nA nB nC tAB tAC tBC =
      Ζy nA nC nB tAC tAB tBC := by
  unfold Ζy
  ac_rfl
theorem Ζgt (budget score : ℚ) :
    max (budget - score) 0 = budget - min score budget := by
  by_cases h : score ≤ budget
  · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]
  · have h' : budget ≤ score := le_of_not_ge h
    rw [min_eq_right h', max_eq_right (sub_nonpos.mpr h')]
    ring
theorem Ζdb
    (nA nB nC : ℕ) (tAB tAC tBC : ℚ) :
    Ζa nA + Ζa nB +
        Ζa nC ≤
      Ζy nA nB nC tAB tAC tBC ↔
    min tAB (Ζa nA + Ζa nB) +
      min tAC (Ζa nA + Ζa nC) +
      min tBC (Ζa nB + Ζa nC) ≤
        Ζa nA + Ζa nB +
          Ζa nC := by
  unfold Ζy
  rw [Ζgt,
    Ζgt,
    Ζgt]
  constructor <;> intro h <;> linarith
theorem Ζil
    (nA nB nC : ℕ) (tAB : ℚ) :
    Ζa nA + Ζa nB +
        Ζa nC ≤
      Ζy nA nB nC tAB 0 0 := by
  rw [Ζdb]
  have hAC : 0 ≤ Ζa nA + Ζa nC :=
    (add_nonneg (Ζcx nA) (Ζcx nC))
  have hBC : 0 ≤ Ζa nB + Ζa nC :=
    (add_nonneg (Ζcx nB) (Ζcx nC))
  rw [min_eq_left hAC, min_eq_left hBC]
  have hAB := min_le_right tAB
    (Ζa nA + Ζa nB)
  have hC := Ζcx nC
  linarith
theorem Ζse
    (nA nB nC : ℕ) (tAC : ℚ) :
    Ζa nA + Ζa nB +
        Ζa nC ≤
      Ζy nA nB nC 0 tAC 0 := by
  rw [Ζbj nA nB nC 0 tAC 0]
  have h := Ζil nA nC nB tAC
  convert h using 1
  ring
theorem Ζsf
    (nA nB nC : ℕ) (tBC : ℚ) :
    Ζa nA + Ζa nB +
        Ζa nC ≤
      Ζy nA nB nC 0 0 tBC := by
  rw [Ζdd nA nB nC 0 0 tBC,
    Ζbj nB nA nC 0 tBC 0]
  have h := Ζil nB nC nA tBC
  convert h using 1
  ring
theorem Ζjl
    {x u y v nA nB nC : ℕ} {tAB tAC : ℚ}
    (hx : 0 < x) (hu : 0 < u)
    (hA : x + u ≤ nA) (hB : y ≤ nB) (hC : v ≤ nC)
    (hAB : tAB ≤ Ζbt x y)
    (hAC : tAC ≤ Ζbt u v) :
    Ζa nA + Ζa nB +
        Ζa nC ≤
      Ζy nA nB nC tAB tAC 0 := by
  rw [Ζdb]
  have hBC : 0 ≤ Ζa nB + Ζa nC :=
    (add_nonneg (Ζcx nB) (Ζcx nC))
  rw [min_eq_left hBC]
  have hBudgetA := Ζey hA
  have hBudgetB := Ζey hB
  have hBudgetC := Ζey hC
  rcases (by omega : x = 1 ∨ 2 ≤ x) with hxOne | hxLarge
  · subst x
    have hFirst : tAB ≤ Ζa nB := by
      calc
        tAB ≤ Ζbt 1 y := hAB
        _ = Ζl y := Ζml y
        _ ≤ Ζa y := Ζed y
        _ ≤ Ζa nB := hBudgetB
    have hMinFirst := min_le_left tAB
      (Ζa nA + Ζa nB)
    have hMinSecond := min_le_right tAC
      (Ζa nA + Ζa nC)
    linarith
  · rcases (by omega : u = 1 ∨ 2 ≤ u) with huOne | huLarge
    · subst u
      have hSecond : tAC ≤ Ζa nC := by
        calc
          tAC ≤ Ζbt 1 v := hAC
          _ = Ζl v := Ζml v
          _ ≤ Ζa v := Ζed v
          _ ≤ Ζa nC := hBudgetC
      have hMinFirst := min_le_right tAB
        (Ζa nA + Ζa nB)
      have hMinSecond := min_le_left tAC
        (Ζa nA + Ζa nC)
      linarith
    · have hTotal := Ζlc
        hxLarge huLarge (y := y) (v := v)
      have hMinFirst := min_le_left tAB
        (Ζa nA + Ζa nB)
      have hMinSecond := min_le_left tAC
        (Ζa nA + Ζa nC)
      linarith
theorem Ζjc
    {a₁ a₂ b₁ b₂ c₁ c₂ nA nB nC : ℕ}
    {tAB tAC tBC : ℚ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hA : a₁ + a₂ ≤ nA)
    (hB : b₁ + b₂ ≤ nB)
    (hC : c₁ + c₂ ≤ nC)
    (hAB : tAB ≤ Ζbt a₁ b₁)
    (hAC : tAC ≤ Ζbt a₂ c₁)
    (hBC : tBC ≤ Ζbt b₂ c₂) :
    Ζa nA + Ζa nB +
        Ζa nC ≤
      Ζy nA nB nC tAB tAC tBC := by
  rw [Ζdb]
  have hTotal := Ζmq
    ha₁ ha₂ hb₁ hb₂ hc₁ hc₂
  have hBudgetA := Ζey hA
  have hBudgetB := Ζey hB
  have hBudgetC := Ζey hC
  have hMinAB := min_le_left tAB
    (Ζa nA + Ζa nB)
  have hMinAC := min_le_left tAC
    (Ζa nA + Ζa nC)
  have hMinBC := min_le_left tBC
    (Ζa nB + Ζa nC)
  linarith
end JSP523.Rank3
end
section
namespace JSP523.Rank3
end JSP523.Rank3
end
section
namespace JSP523.Rank3
theorem Ζbe
    {d : ℕ} (hd : d ≤ 1) : Ζl d = 0 := by
  rcases (by omega : d = 0 ∨ d = 1) with h | h
  · subst d; norm_num [Ζl, Ζg]
  · subst d; norm_num [Ζl, Ζg]
theorem Ζuu
    (a b : ℕ) :
    ((a : ℚ) - 2) * Ζl b +
      (b : ℚ) * Ζl a ≤
        Ζa a + Ζa b := by
  have hGap : Ζa a + Ζa b -
      (((a : ℚ) - 2) * Ζl b +
        (b : ℚ) * Ζl a) =
      ((a : ℚ) - b - 1) * (Ζl a - Ζl b) := by
    unfold Ζa
    ring
  rw [← sub_nonneg, hGap]
  by_cases h : b + 1 ≤ a
  · have hCast : (b : ℚ) + 1 ≤ a := by exact_mod_cast h
    have hPhi : Ζl b ≤ Ζl a :=
      Ζdl (by omega : b ≤ a)
    exact mul_nonneg (by linarith) (by linarith)
  · have hNat : a ≤ b := by omega
    have hCast : (a : ℚ) ≤ b := by exact_mod_cast hNat
    have hPhi : Ζl a ≤ Ζl b := Ζdl hNat
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
theorem Ζsw
    (a b : ℕ) :
    ((a : ℚ) - 1) * Ζl b +
      ((b : ℚ) - 1) * Ζl a ≤
        Ζa a + Ζa b := by
  have hGap : Ζa a + Ζa b -
      (((a : ℚ) - 1) * Ζl b +
        ((b : ℚ) - 1) * Ζl a) =
      ((a : ℚ) - b) * (Ζl a - Ζl b) := by
    unfold Ζa
    ring
  rw [← sub_nonneg, hGap]
  rcases le_total a b with hab | hba
  · have hCast : (a : ℚ) ≤ b := by exact_mod_cast hab
    have hPhi : Ζl a ≤ Ζl b := Ζdl hab
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · have hCast : (b : ℚ) ≤ a := by exact_mod_cast hba
    have hPhi : Ζl b ≤ Ζl a := Ζdl hba
    exact mul_nonneg (by linarith) (by linarith)
section BipartiteGraph
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
def Ζi (G : Finset (α × β)) (B : Finset β) (x : α) : ℕ :=
  (B.filter fun y => (x, y) ∈ G).card
def Ζf (G : Finset (α × β)) (A : Finset α) (y : β) : ℕ :=
  (A.filter fun x => (x, y) ∈ G).card
def Ζd
    (G : Finset (α × β)) (A : Finset α) (B : Finset β) : ℚ :=
  (∑ x ∈ A, Ζl (Ζi G B x)) +
    ∑ y ∈ B, Ζl (Ζf G A y)
def Ζbn {α β : Type*} [DecidableEq α] [DecidableEq β]
    (G : Finset (α × β)) : Finset (β × α) :=
  G.image Prod.swap
theorem Ζgd {α β : Type*}
    [DecidableEq α] [DecidableEq β]
    (G : Finset (α × β)) (y : β) (x : α) :
    (y, x) ∈ Ζbn G ↔ (x, y) ∈ G := by
  simp [Ζbn, Finset.mem_image]
theorem Ζcl {α β : Type*}
    [DecidableEq α] [DecidableEq β]
    (G : Finset (α × β)) (A : Finset α) (y : β) :
    Ζi (Ζbn G) A y =
      Ζf G A y := by
  simp [Ζi, Ζf, Ζgd]
theorem Ζef {α β : Type*}
    [DecidableEq α] [DecidableEq β]
    (G : Finset (α × β)) (B : Finset β) (x : α) :
    Ζf (Ζbn G) B x =
      Ζi G B x := by
  simp [Ζi, Ζf, Ζgd]
theorem Ζcq {α β : Type*}
    [DecidableEq α] [DecidableEq β]
    (G : Finset (α × β)) (A : Finset α) (B : Finset β) :
    Ζd (Ζbn G) B A =
      Ζd G A B := by
  have hLeft (y : β) :
      Ζi (Ζbn G) A y =
        Ζf G A y := by
    exact Ζcl G A y
  have hRight (x : α) :
      Ζf (Ζbn G) B x =
        Ζi G B x := by
    exact Ζef G B x
  simp only [Ζd, hLeft, hRight]
  ac_rfl
theorem Ζai
    (G : Finset (α × β)) (A : Finset α) (B : Finset β)
    (hNo : ∀ x ∈ A, ∀ y ∈ B, (x, y) ∉ G) :
    Ζd G A B = 0 := by
  have hLeft (x : α) (hx : x ∈ A) :
      Ζi G B x = 0 := by
    unfold Ζi
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro y hyB hxy
    exact hNo x hx y hyB hxy
  have hRight (y : β) (hy : y ∈ B) :
      Ζf G A y = 0 := by
    unfold Ζf
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro x hxA hxy
    exact hNo x hxA y hy hxy
  unfold Ζd
  have hL : (∑ x ∈ A, Ζl (Ζi G B x)) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    rw [hLeft x hx]
    exact Ζbe (by omega)
  have hR : (∑ y ∈ B, Ζl (Ζf G A y)) = 0 := by
    apply Finset.sum_eq_zero
    intro y hy
    rw [hRight y hy]
    exact Ζbe (by omega)
  rw [hL, hR]
  ring
theorem Ζnl
    (G : Finset (α × β)) (A : Finset α) (B : Finset β) :
    0 ≤ Ζd G A B := by
  unfold Ζd
  apply add_nonneg <;> apply Finset.sum_nonneg
  · intro x hx
    exact Ζdy _
  · intro y hy
    exact Ζdy _
theorem Ζks
    (G : Finset (α × β)) (B : Finset β) (x : α) :
    Ζi G B x ≤ B.card :=
  Finset.card_filter_le _ _
theorem Ζor
    (G : Finset (α × β)) (A : Finset α) (y : β) :
    Ζf G A y ≤ A.card :=
  Finset.card_filter_le _ _
theorem Ζbz
    (G : Finset (α × β)) (A : Finset α) (B : Finset β)
    (A' : Finset α) (B' : Finset β)
    (hA' : A' ⊆ A) (hB' : B' ⊆ B)
    (hEdges : ∀ x ∈ A, ∀ y ∈ B,
      (x, y) ∈ G → x ∈ A' ∧ y ∈ B') :
    Ζd G A B ≤
      Ζbt A'.card B'.card := by
  have hLeftDeg (x : α) (hx : x ∈ A) :
      Ζi G B x ≤ B'.card := by
    unfold Ζi
    apply Finset.card_le_card
    intro y hy
    exact (hEdges x hx y (Finset.mem_filter.mp hy).1
      (Finset.mem_filter.mp hy).2).2
  have hRightDeg (y : β) (hy : y ∈ B) :
      Ζf G A y ≤ A'.card := by
    unfold Ζf
    apply Finset.card_le_card
    intro x hx
    exact (hEdges x (Finset.mem_filter.mp hx).1 y hy
      (Finset.mem_filter.mp hx).2).1
  have hLeftZero (x : α) (hx : x ∈ A) (hxNot : x ∉ A') :
      Ζl (Ζi G B x) = 0 := by
    have hDeg : Ζi G B x = 0 := by
      by_contra hNe
      have hPos : 0 < (B.filter fun y => (x, y) ∈ G).card :=
        Nat.pos_of_ne_zero hNe
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hPos
      exact hxNot ((hEdges x hx y (Finset.mem_filter.mp hy).1
        (Finset.mem_filter.mp hy).2).1)
    rw [hDeg]
    exact Ζbe (by omega)
  have hRightZero (y : β) (hy : y ∈ B) (hyNot : y ∉ B') :
      Ζl (Ζf G A y) = 0 := by
    have hDeg : Ζf G A y = 0 := by
      by_contra hNe
      have hPos : 0 < (A.filter fun x => (x, y) ∈ G).card :=
        Nat.pos_of_ne_zero hNe
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hPos
      exact hyNot ((hEdges x (Finset.mem_filter.mp hx).1 y hy
        (Finset.mem_filter.mp hx).2).2)
    rw [hDeg]
    exact Ζbe (by omega)
  have hLeftSplit :
      (∑ x ∈ A, Ζl (Ζi G B x)) =
      ∑ x ∈ A', Ζl (Ζi G B x) := by
    symm
    apply Finset.sum_subset hA'
    intro x hxA hxNot
    exact hLeftZero x hxA hxNot
  have hRightSplit :
      (∑ y ∈ B, Ζl (Ζf G A y)) =
      ∑ y ∈ B', Ζl (Ζf G A y) := by
    symm
    apply Finset.sum_subset hB'
    intro y hyB hyNot
    exact hRightZero y hyB hyNot
  have hLeftBound :
      (∑ x ∈ A', Ζl (Ζi G B x)) ≤
      (A'.card : ℚ) * Ζl B'.card := by
    calc
      (∑ x ∈ A', Ζl (Ζi G B x)) ≤
          ∑ _x ∈ A', Ζl B'.card := by
            apply Finset.sum_le_sum
            intro x hx
            exact Ζdl (hLeftDeg x (hA' hx))
      _ = (A'.card : ℚ) * Ζl B'.card := by
            simp [Finset.sum_const, nsmul_eq_mul]
  have hRightBound :
      (∑ y ∈ B', Ζl (Ζf G A y)) ≤
      (B'.card : ℚ) * Ζl A'.card := by
    calc
      (∑ y ∈ B', Ζl (Ζf G A y)) ≤
          ∑ _y ∈ B', Ζl A'.card := by
            apply Finset.sum_le_sum
            intro y hy
            exact Ζdl (hRightDeg y (hB' hy))
      _ = (B'.card : ℚ) * Ζl A'.card := by
            simp [Finset.sum_const, nsmul_eq_mul]
  unfold Ζd Ζbt
  rw [hLeftSplit, hRightSplit]
  linarith
theorem Ζmt
    (G : Finset (α × β)) (A : Finset α) (B : Finset β)
    {x y : α}
    (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y)
    (hdx : Ζi G B x ≤ 1)
    (hdy : Ζi G B y ≤ 1) :
    Ζd G A B ≤
      Ζa A.card + Ζa B.card := by
  let f : α → ℚ := fun z => Ζl (Ζi G B z)
  let g : β → ℚ := fun z => Ζl (Ζf G A z)
  have hfx : f x = 0 := Ζbe hdx
  have hfy : f y = 0 := Ζbe hdy
  have hyErase : y ∈ A.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
  have hLeftSplit : (∑ z ∈ A, f z) =
      ∑ z ∈ (A.erase x).erase y, f z := by
    calc
      (∑ z ∈ A, f z) = (∑ z ∈ A.erase x, f z) + f x :=
        (Finset.sum_erase_add A f hx).symm
      _ = ((∑ z ∈ (A.erase x).erase y, f z) + f y) + f x := by
        rw [← Finset.sum_erase_add (A.erase x) f hyErase]
      _ = ∑ z ∈ (A.erase x).erase y, f z := by rw [hfx, hfy]; ring
  have hLeftBound : (∑ z ∈ (A.erase x).erase y, f z) ≤
      (((A.erase x).erase y).card : ℚ) * Ζl B.card := by
    calc
      (∑ z ∈ (A.erase x).erase y, f z) ≤
          ∑ _z ∈ (A.erase x).erase y, Ζl B.card := by
            apply Finset.sum_le_sum
            intro z hz
            exact Ζdl (Ζks G B z)
      _ = (((A.erase x).erase y).card : ℚ) * Ζl B.card := by
        simp [Finset.sum_const, nsmul_eq_mul]
  have hRightBound : (∑ z ∈ B, g z) ≤
      (B.card : ℚ) * Ζl A.card := by
    calc
      (∑ z ∈ B, g z) ≤ ∑ _z ∈ B, Ζl A.card := by
        apply Finset.sum_le_sum
        intro z hz
        exact Ζdl (Ζor G A z)
      _ = (B.card : ℚ) * Ζl A.card := by
        simp [Finset.sum_const, nsmul_eq_mul]
  have hCardX := Finset.card_erase_add_one hx
  have hCardY := Finset.card_erase_add_one hyErase
  have hCardQ : (((A.erase x).erase y).card : ℚ) =
      (A.card : ℚ) - 2 := by
    have hNat : ((A.erase x).erase y).card + 2 = A.card := by omega
    have hRat : (((A.erase x).erase y).card : ℚ) + 2 =
        (A.card : ℚ) := by exact_mod_cast hNat
    linarith
  have hScalar := Ζuu A.card B.card
  unfold Ζd
  change (∑ z ∈ A, f z) + (∑ z ∈ B, g z) ≤ _
  rw [hLeftSplit]
  rw [hCardQ] at hLeftBound
  linarith
theorem Ζgp
    (G : Finset (α × β)) (A : Finset α) (B : Finset β)
    {x : α} {y : β}
    (hx : x ∈ A) (hy : y ∈ B)
    (hdx : Ζi G B x ≤ 1)
    (hdy : Ζf G A y ≤ 1) :
    Ζd G A B ≤
      Ζa A.card + Ζa B.card := by
  let f : α → ℚ := fun z => Ζl (Ζi G B z)
  let g : β → ℚ := fun z => Ζl (Ζf G A z)
  have hfx : f x = 0 := Ζbe hdx
  have hgy : g y = 0 := Ζbe hdy
  have hLeftSplit : (∑ z ∈ A, f z) = ∑ z ∈ A.erase x, f z := by
    calc
      (∑ z ∈ A, f z) = (∑ z ∈ A.erase x, f z) + f x :=
        (Finset.sum_erase_add A f hx).symm
      _ = ∑ z ∈ A.erase x, f z := by rw [hfx]; ring
  have hRightSplit : (∑ z ∈ B, g z) = ∑ z ∈ B.erase y, g z := by
    calc
      (∑ z ∈ B, g z) = (∑ z ∈ B.erase y, g z) + g y :=
        (Finset.sum_erase_add B g hy).symm
      _ = ∑ z ∈ B.erase y, g z := by rw [hgy]; ring
  have hLeftBound : (∑ z ∈ A.erase x, f z) ≤
      ((A.erase x).card : ℚ) * Ζl B.card := by
    calc
      (∑ z ∈ A.erase x, f z) ≤
          ∑ _z ∈ A.erase x, Ζl B.card := by
            apply Finset.sum_le_sum
            intro z hz
            exact Ζdl (Ζks G B z)
      _ = ((A.erase x).card : ℚ) * Ζl B.card := by
        simp [Finset.sum_const, nsmul_eq_mul]
  have hRightBound : (∑ z ∈ B.erase y, g z) ≤
      ((B.erase y).card : ℚ) * Ζl A.card := by
    calc
      (∑ z ∈ B.erase y, g z) ≤
          ∑ _z ∈ B.erase y, Ζl A.card := by
            apply Finset.sum_le_sum
            intro z hz
            exact Ζdl (Ζor G A z)
      _ = ((B.erase y).card : ℚ) * Ζl A.card := by
        simp [Finset.sum_const, nsmul_eq_mul]
  have hCardX := Finset.card_erase_add_one hx
  have hCardY := Finset.card_erase_add_one hy
  have hCardAQ : ((A.erase x).card : ℚ) = (A.card : ℚ) - 1 := by
    have hRat : ((A.erase x).card : ℚ) + 1 = (A.card : ℚ) := by
      exact_mod_cast hCardX
    linarith
  have hCardBQ : ((B.erase y).card : ℚ) = (B.card : ℚ) - 1 := by
    have hRat : ((B.erase y).card : ℚ) + 1 = (B.card : ℚ) := by
      exact_mod_cast hCardY
    linarith
  have hScalar := Ζsw A.card B.card
  unfold Ζd
  change (∑ z ∈ A, f z) + (∑ z ∈ B, g z) ≤ _
  rw [hLeftSplit, hRightSplit]
  rw [hCardAQ] at hLeftBound
  rw [hCardBQ] at hRightBound
  linarith
def Ζcn (G : Finset (α × β)) : Finset (β × α) :=
  G.image fun e => (e.2, e.1)
theorem Ζfs
    (G : Finset (α × β)) (x : α) (y : β) :
    (y, x) ∈ Ζcn G ↔ (x, y) ∈ G := by
  classical
  constructor
  · intro h
    obtain ⟨e, he, heq⟩ := Finset.mem_image.mp h
    rcases e with ⟨u, v⟩
    cases Prod.mk.inj heq with
    | intro hv hu =>
      change u = x at hu
      change v = y at hv
      simpa only [hu, hv] using he
  · intro h
    exact Finset.mem_image.mpr ⟨(x, y), h, rfl⟩
theorem Ζdt
    (G : Finset (α × β)) (A : Finset α)
    (y : β) :
    Ζi (Ζcn G) A y =
      Ζf G A y := by
  unfold Ζi Ζf
  congr 1
  ext x
  simp [Ζfs]
theorem Ζvh
    (G : Finset (α × β)) (B : Finset β) (x : α) :
    Ζf (Ζcn G) B x =
      Ζi G B x := by
  unfold Ζi Ζf
  congr 1
  ext y
  simp [Ζfs]
theorem Ζuv
    (G : Finset (α × β)) (A : Finset α)
    (B : Finset β) :
    Ζd (Ζcn G) B A =
      Ζd G A B := by
  unfold Ζd
  simp_rw [Ζdt, Ζvh]
  ring
theorem Ζqr
    (G : Finset (α × β)) (A : Finset α) (B : Finset β)
    {x y : β}
    (hx : x ∈ B) (hy : y ∈ B) (hxy : x ≠ y)
    (hdx : Ζf G A x ≤ 1)
    (hdy : Ζf G A y ≤ 1) :
    Ζd G A B ≤
      Ζa A.card + Ζa B.card := by
  have hFlip := Ζmt
    (Ζcn G) B A hx hy hxy
    (by rw [Ζdt]; exact hdx)
    (by rw [Ζdt]; exact hdy)
  rw [Ζuv] at hFlip
  linarith
def Ζig
    (A : Finset α) (B : Finset β) : Sum α β → Prop
  | Sum.inl x => x ∈ A
  | Sum.inr y => y ∈ B
def Ζiv
    (G : Finset (α × β)) (A : Finset α)
    (B : Finset β) : Sum α β → ℕ
  | Sum.inl x => Ζi G B x
  | Sum.inr y => Ζf G A y
theorem Ζtv
    (G : Finset (α × β)) (A : Finset α) (B : Finset β)
    (u v : Sum α β)
    (hu : Ζig A B u)
    (hv : Ζig A B v)
    (huv : u ≠ v)
    (hdu : Ζiv G A B u ≤ 1)
    (hdv : Ζiv G A B v ≤ 1) :
    Ζd G A B ≤
      Ζa A.card + Ζa B.card := by
  cases u with
  | inl x =>
    cases v with
    | inl y =>
      have hxy : x ≠ y := by
        intro h
        exact huv (by rw [h])
      exact Ζmt G A B hu hv hxy hdu hdv
    | inr y =>
      exact Ζgp G A B hu hv hdu hdv
  | inr x =>
    cases v with
    | inl y =>
      exact Ζgp G A B hv hu hdv hdu
    | inr y =>
      have hxy : x ≠ y := by
        intro h
        exact huv (by rw [h])
      exact Ζqr G A B hu hv hxy hdu hdv
theorem Ζdq
    (G : Finset (α × β)) (A : Finset α) (B : Finset β)
    (hPositive : Ζa A.card + Ζa B.card <
      Ζd G A B)
    {u v : Sum α β}
    (hu : Ζig A B u)
    (hv : Ζig A B v)
    (hdu : Ζiv G A B u ≤ 1)
    (hdv : Ζiv G A B v ≤ 1) :
    u = v := by
  by_contra hNe
  have hBound := Ζtv G A B
    u v hu hv hNe hdu hdv
  exact (not_le.mpr hPositive) hBound
theorem Ζdz
    (G : Finset (α × β)) (A : Finset α) (B : Finset β)
    (hZero : ∀ x ∈ A, Ζi G B x = 0) :
    Ζd G A B = 0 := by
  have hRightZero : ∀ y ∈ B, Ζf G A y = 0 := by
    intro y hy
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hxA : x ∈ A := (Finset.mem_filter.mp hx).1
    have hxy : (x, y) ∈ G := (Finset.mem_filter.mp hx).2
    have hLeftPos : 0 < Ζi G B x := by
      apply Finset.card_pos.mpr
      exact ⟨y, Finset.mem_filter.mpr ⟨hy, hxy⟩⟩
    have hLeftZero := hZero x hxA
    omega
  unfold Ζd
  have hLeftSum : (∑ x ∈ A, Ζl (Ζi G B x)) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    rw [hZero x hx]
    exact Ζbe (by omega)
  have hRightSum : (∑ y ∈ B, Ζl (Ζf G A y)) = 0 := by
    apply Finset.sum_eq_zero
    intro y hy
    rw [hRightZero y hy]
    exact Ζbe (by omega)
  rw [hLeftSum, hRightSum]
  ring
theorem Ζjs
    (G : Finset (α × β)) (A : Finset α) (B : Finset β)
    {c : α} (hc : c ∈ A)
    (hStar : ∀ x ∈ A, x ≠ c → Ζi G B x = 0) :
    Ζd G A B ≤ Ζl B.card := by
  have hRightOne : ∀ y ∈ B, Ζf G A y ≤ 1 := by
    intro y hy
    have hsub : A.filter (fun x => (x, y) ∈ G) ⊆ ({c} : Finset α) := by
      intro x hx
      have hxA : x ∈ A := (Finset.mem_filter.mp hx).1
      have hxy : (x, y) ∈ G := (Finset.mem_filter.mp hx).2
      by_contra hxNotC
      have hxc : x ≠ c := by
        intro h
        exact hxNotC (by simp [h])
      have hLeftPos : 0 < Ζi G B x := by
        apply Finset.card_pos.mpr
        exact ⟨y, Finset.mem_filter.mpr ⟨hy, hxy⟩⟩
      have hLeftZero := hStar x hxA hxc
      omega
    exact (Finset.card_le_card hsub).trans (by simp)
  have hLeftSum : (∑ x ∈ A, Ζl (Ζi G B x)) =
      Ζl (Ζi G B c) := by
    apply Finset.sum_eq_single_of_mem c hc
    intro x hx hxc
    rw [hStar x hx hxc]
    exact Ζbe (by omega)
  have hRightSum :
      (∑ y ∈ B, Ζl (Ζf G A y)) = 0 := by
    apply Finset.sum_eq_zero
    intro y hy
    exact Ζbe (hRightOne y hy)
  have hCenterBound : Ζl (Ζi G B c) ≤
      Ζl B.card := Ζdl (Ζks G B c)
  unfold Ζd
  rw [hLeftSum, hRightSum]
  simpa using hCenterBound
end BipartiteGraph
end JSP523.Rank3
end
section
namespace JSP523.Rank3
section TripartitePositive
variable {α : Type*} [DecidableEq α]
structure Ζs (α : Type*) where
  ab : Finset (α × α)
  ac : Finset (α × α)
  bc : Finset (α × α)
def Ζz
    (G : Ζs α)
    (A B C : Finset α) : Prop :=
  (∀ a ∈ A,
    0 < Ζi G.ab B a →
    0 < Ζi G.ac C a →
      Ζi G.ab B a = 1 ∧
        Ζi G.ac C a = 1) ∧
  (∀ b ∈ B,
    0 < Ζf G.ab A b →
    0 < Ζi G.bc C b →
      Ζf G.ab A b = 1 ∧
        Ζi G.bc C b = 1) ∧
  (∀ c ∈ C,
    0 < Ζf G.ac A c →
    0 < Ζf G.bc B c →
      Ζf G.ac A c = 1 ∧
        Ζf G.bc B c = 1)
theorem Ζfo
    {G : Ζs α} {A B C : Finset α}
    (hMixed : Ζz G A B C)
    {a : α} (ha : a ∈ A)
    (hAC : 0 < Ζi G.ac C a) :
    Ζi G.ab B a ≤ 1 := by
  by_cases hAB : Ζi G.ab B a = 0
  · omega
  · have hABPos : 0 < Ζi G.ab B a := Nat.pos_of_ne_zero hAB
    exact (hMixed.1 a ha hABPos hAC).1.le
theorem Ζho
    {G : Ζs α} {A B C : Finset α}
    (hMixed : Ζz G A B C)
    {b : α} (hb : b ∈ B)
    (hBC : 0 < Ζi G.bc C b) :
    Ζf G.ab A b ≤ 1 := by
  by_cases hAB : Ζf G.ab A b = 0
  · omega
  · have hABPos : 0 < Ζf G.ab A b := Nat.pos_of_ne_zero hAB
    exact (hMixed.2.1 b hb hABPos hBC).1.le
theorem Ζgq
    (G : Ζs α)
    (A B C : Finset α)
    (hMixed : Ζz G A B C)
    (hPositive : Ζa A.card + Ζa B.card <
      Ζd G.ab A B) :
    Ζd G.ac A C +
      Ζd G.bc B C ≤
        Ζl C.card := by
  by_cases hA : ∃ a ∈ A, 0 < Ζi G.ac C a
  · obtain ⟨a, haA, haAC⟩ := hA
    have haLow : Ζi G.ab B a ≤ 1 :=
      Ζfo hMixed haA haAC
    have hOnlyA : ∀ a' ∈ A, a' ≠ a →
        Ζi G.ac C a' = 0 := by
      intro a' ha'A hNe
      by_contra hNotZero
      have ha'AC : 0 < Ζi G.ac C a' :=
        Nat.pos_of_ne_zero hNotZero
      have ha'Low : Ζi G.ab B a' ≤ 1 :=
        Ζfo hMixed ha'A ha'AC
      have hEq : (Sum.inl a' : Sum α α) = Sum.inl a :=
        Ζdq G.ab A B
          hPositive ha'A haA ha'Low haLow
      exact hNe (Sum.inl.inj hEq)
    have hBZero : ∀ b ∈ B, Ζi G.bc C b = 0 := by
      intro b hbB
      by_contra hNotZero
      have hbBC : 0 < Ζi G.bc C b :=
        Nat.pos_of_ne_zero hNotZero
      have hbLow : Ζf G.ab A b ≤ 1 :=
        Ζho hMixed hbB hbBC
      have hEq : (Sum.inr b : Sum α α) = Sum.inl a :=
        Ζdq G.ab A B
          hPositive hbB haA hbLow haLow
      cases hEq
    have hACBound := Ζjs
      G.ac A C haA hOnlyA
    have hBCZero := Ζdz
      G.bc B C hBZero
    rw [hBCZero]
    simpa using hACBound
  · have hAZero : ∀ a ∈ A, Ζi G.ac C a = 0 := by
      intro a haA
      by_contra hNotZero
      exact hA ⟨a, haA, Nat.pos_of_ne_zero hNotZero⟩
    have hACZero := Ζdz
      G.ac A C hAZero
    rw [hACZero]
    by_cases hB : ∃ b ∈ B, 0 < Ζi G.bc C b
    · obtain ⟨b, hbB, hbBC⟩ := hB
      have hbLow : Ζf G.ab A b ≤ 1 :=
        Ζho hMixed hbB hbBC
      have hOnlyB : ∀ b' ∈ B, b' ≠ b →
          Ζi G.bc C b' = 0 := by
        intro b' hb'B hNe
        by_contra hNotZero
        have hb'BC : 0 < Ζi G.bc C b' :=
          Nat.pos_of_ne_zero hNotZero
        have hb'Low : Ζf G.ab A b' ≤ 1 :=
          Ζho hMixed hb'B hb'BC
        have hEq : (Sum.inr b' : Sum α α) = Sum.inr b :=
          Ζdq G.ab A B
            hPositive hb'B hbB hb'Low hbLow
        exact hNe (Sum.inr.inj hEq)
      have hBCBound := Ζjs
        G.bc B C hbB hOnlyB
      simpa using hBCBound
    · have hBZero : ∀ b ∈ B, Ζi G.bc C b = 0 := by
        intro b hbB
        by_contra hNotZero
        exact hB ⟨b, hbB, Nat.pos_of_ne_zero hNotZero⟩
      have hBCZero := Ζdz
        G.bc B C hBZero
      rw [hBCZero]
      simpa using Ζdy C.card
theorem Ζjm
    (G : Ζs α)
    (A B C : Finset α)
    (hMixed : Ζz G A B C)
    (hPositive : Ζa A.card + Ζa B.card <
      Ζd G.ab A B) :
    Ζa A.card + Ζa B.card +
        Ζa C.card ≤
      Ζy A.card B.card C.card
        (Ζd G.ab A B)
        (Ζd G.ac A C)
        (Ζd G.bc B C) := by
  have hOther := Ζgq
    G A B C hMixed hPositive
  have hPhiBudget := Ζed C.card
  have hACnonneg := Ζnl G.ac A C
  have hBCnonneg := Ζnl G.bc B C
  have hA := Ζcx A.card
  have hB := Ζcx B.card
  have hAC : 0 ≤ Ζa A.card + Ζa C.card -
      Ζd G.ac A C := by linarith
  have hBC : 0 ≤ Ζa B.card + Ζa C.card -
      Ζd G.bc B C := by linarith
  have hAB : Ζa A.card + Ζa B.card -
      Ζd G.ab A B ≤ 0 := by linarith
  unfold Ζy
  rw [max_eq_right hAB, max_eq_left hAC, max_eq_left hBC]
  linarith
end TripartitePositive
end JSP523.Rank3
end
section
namespace JSP523.Rank3
variable {α : Type*} [DecidableEq α]
theorem Ζji
    (G : Ζs α)
    (A B C : Finset α)
    (hAC : ∀ a ∈ A, ∀ c ∈ C, (a, c) ∉ G.ac)
    (hBC : ∀ b ∈ B, ∀ c ∈ C, (b, c) ∉ G.bc) :
    Ζa A.card + Ζa B.card +
        Ζa C.card ≤
      Ζy A.card B.card C.card
        (Ζd G.ab A B)
        (Ζd G.ac A C)
        (Ζd G.bc B C) := by
  rw [Ζai
      G.ac A C hAC,
    Ζai
      G.bc B C hBC]
  exact Ζil A.card B.card C.card
    (Ζd G.ab A B)
theorem Ζnq
    (G : Ζs α)
    (A B C Aab Aac Bab Cac : Finset α)
    (hA : Aab ∪ Aac ⊆ A)
    (hADisj : Disjoint Aab Aac)
    (hB : Bab ⊆ B) (hC : Cac ⊆ C)
    (hAB : ∀ a ∈ A, ∀ b ∈ B,
      (a, b) ∈ G.ab → a ∈ Aab ∧ b ∈ Bab)
    (hAC : ∀ a ∈ A, ∀ c ∈ C,
      (a, c) ∈ G.ac → a ∈ Aac ∧ c ∈ Cac)
    (hBC : ∀ b ∈ B, ∀ c ∈ C, (b, c) ∉ G.bc)
    (haAB : 0 < Aab.card) (haAC : 0 < Aac.card) :
    Ζa A.card + Ζa B.card +
        Ζa C.card ≤
      Ζy A.card B.card C.card
        (Ζd G.ab A B)
        (Ζd G.ac A C)
        (Ζd G.bc B C) := by
  have hAabSub : Aab ⊆ A := by
    exact Finset.subset_union_left.trans hA
  have hAacSub : Aac ⊆ A := by
    exact Finset.subset_union_right.trans hA
  have hABBound := Ζbz
    G.ab A B Aab Bab hAabSub hB hAB
  have hACBound := Ζbz
    G.ac A C Aac Cac hAacSub hC hAC
  have hCardA := Finset.card_le_card hA
  rw [Finset.card_union_of_disjoint hADisj] at hCardA
  have hCardB := Finset.card_le_card hB
  have hCardC := Finset.card_le_card hC
  have hPay := Ζjl
    haAB haAC hCardA hCardB hCardC hABBound hACBound
  rw [Ζai
    G.bc B C hBC]
  exact hPay
theorem Ζmx
    (G : Ζs α)
    (A B C Aab Aac Bab Bbc Cac Cbc : Finset α)
    (hA : Aab ∪ Aac ⊆ A) (hADisj : Disjoint Aab Aac)
    (hB : Bab ∪ Bbc ⊆ B) (hBDisj : Disjoint Bab Bbc)
    (hC : Cac ∪ Cbc ⊆ C) (hCDisj : Disjoint Cac Cbc)
    (hAB : ∀ a ∈ A, ∀ b ∈ B,
      (a, b) ∈ G.ab → a ∈ Aab ∧ b ∈ Bab)
    (hAC : ∀ a ∈ A, ∀ c ∈ C,
      (a, c) ∈ G.ac → a ∈ Aac ∧ c ∈ Cac)
    (hBC : ∀ b ∈ B, ∀ c ∈ C,
      (b, c) ∈ G.bc → b ∈ Bbc ∧ c ∈ Cbc)
    (haAB : 0 < Aab.card) (haAC : 0 < Aac.card)
    (hbAB : 0 < Bab.card) (hbBC : 0 < Bbc.card)
    (hcAC : 0 < Cac.card) (hcBC : 0 < Cbc.card) :
    Ζa A.card + Ζa B.card +
        Ζa C.card ≤
      Ζy A.card B.card C.card
        (Ζd G.ab A B)
        (Ζd G.ac A C)
        (Ζd G.bc B C) := by
  have hAabSub : Aab ⊆ A := by
    exact Finset.subset_union_left.trans hA
  have hAacSub : Aac ⊆ A := by
    exact Finset.subset_union_right.trans hA
  have hBabSub : Bab ⊆ B := by
    exact Finset.subset_union_left.trans hB
  have hBbcSub : Bbc ⊆ B := by
    exact Finset.subset_union_right.trans hB
  have hCacSub : Cac ⊆ C := by
    exact Finset.subset_union_left.trans hC
  have hCbcSub : Cbc ⊆ C := by
    exact Finset.subset_union_right.trans hC
  have hABBound := Ζbz
    G.ab A B Aab Bab hAabSub hBabSub hAB
  have hACBound := Ζbz
    G.ac A C Aac Cac hAacSub hCacSub hAC
  have hBCBound := Ζbz
    G.bc B C Bbc Cbc hBbcSub hCbcSub hBC
  have hCardA := Finset.card_le_card hA
  rw [Finset.card_union_of_disjoint hADisj] at hCardA
  have hCardB := Finset.card_le_card hB
  rw [Finset.card_union_of_disjoint hBDisj] at hCardB
  have hCardC := Finset.card_le_card hC
  rw [Finset.card_union_of_disjoint hCDisj] at hCardC
  have hPay := Ζjc
    haAB haAC hbAB hbBC hcAC hcBC
    hCardA hCardB hCardC hABBound hACBound hBCBound
  exact hPay
theorem Ζpe
    (G : Ζs α) (A B C : Finset α)
    (hPureA : ∀ a ∈ A,
      Ζi G.ab B a = 0 ∨ Ζi G.ac C a = 0)
    (hPureB : ∀ b ∈ B,
      Ζf G.ab A b = 0 ∨ Ζi G.bc C b = 0)
    (hPureC : ∀ c ∈ C,
      Ζf G.ac A c = 0 ∨ Ζf G.bc B c = 0)
    (hABedge : ∃ a ∈ A, ∃ b ∈ B, (a, b) ∈ G.ab)
    (hACedge : ∃ a ∈ A, ∃ c ∈ C, (a, c) ∈ G.ac)
    (hBCedge : ∃ b ∈ B, ∃ c ∈ C, (b, c) ∈ G.bc) :
    Ζa A.card + Ζa B.card +
        Ζa C.card ≤
      Ζy A.card B.card C.card
        (Ζd G.ab A B)
        (Ζd G.ac A C)
        (Ζd G.bc B C) := by
  let Aab := A.filter fun a => 0 < Ζi G.ab B a
  let Aac := A.filter fun a => 0 < Ζi G.ac C a
  let Bab := B.filter fun b => 0 < Ζf G.ab A b
  let Bbc := B.filter fun b => 0 < Ζi G.bc C b
  let Cac := C.filter fun c => 0 < Ζf G.ac A c
  let Cbc := C.filter fun c => 0 < Ζf G.bc B c
  have hA : Aab ∪ Aac ⊆ A := by
    intro a ha
    rcases Finset.mem_union.mp ha with hAB | hAC
    · exact (Finset.mem_filter.mp hAB).1
    · exact (Finset.mem_filter.mp hAC).1
  have hB : Bab ∪ Bbc ⊆ B := by
    intro b hb
    rcases Finset.mem_union.mp hb with hAB | hBC
    · exact (Finset.mem_filter.mp hAB).1
    · exact (Finset.mem_filter.mp hBC).1
  have hC : Cac ∪ Cbc ⊆ C := by
    intro c hc
    rcases Finset.mem_union.mp hc with hAC | hBC
    · exact (Finset.mem_filter.mp hAC).1
    · exact (Finset.mem_filter.mp hBC).1
  have hADisj : Disjoint Aab Aac := by
    apply Finset.disjoint_left.mpr
    intro a haAB haAC
    have ha := (Finset.mem_filter.mp haAB).1
    have hAB := (Finset.mem_filter.mp haAB).2
    have hAC := (Finset.mem_filter.mp haAC).2
    rcases hPureA a ha with hZero | hZero <;> omega
  have hBDisj : Disjoint Bab Bbc := by
    apply Finset.disjoint_left.mpr
    intro b hbAB hbBC
    have hb := (Finset.mem_filter.mp hbAB).1
    have hAB := (Finset.mem_filter.mp hbAB).2
    have hBC := (Finset.mem_filter.mp hbBC).2
    rcases hPureB b hb with hZero | hZero <;> omega
  have hCDisj : Disjoint Cac Cbc := by
    apply Finset.disjoint_left.mpr
    intro c hcAC hcBC
    have hc := (Finset.mem_filter.mp hcAC).1
    have hAC := (Finset.mem_filter.mp hcAC).2
    have hBC := (Finset.mem_filter.mp hcBC).2
    rcases hPureC c hc with hZero | hZero <;> omega
  have hAB : ∀ a ∈ A, ∀ b ∈ B,
      (a, b) ∈ G.ab → a ∈ Aab ∧ b ∈ Bab := by
    intro a ha b hb hab
    have hda : 0 < Ζi G.ab B a := by
      unfold Ζi
      exact Finset.card_pos.mpr
        ⟨b, Finset.mem_filter.mpr ⟨hb, hab⟩⟩
    have hdb : 0 < Ζf G.ab A b := by
      unfold Ζf
      exact Finset.card_pos.mpr
        ⟨a, Finset.mem_filter.mpr ⟨ha, hab⟩⟩
    exact ⟨Finset.mem_filter.mpr ⟨ha, hda⟩,
      Finset.mem_filter.mpr ⟨hb, hdb⟩⟩
  have hAC : ∀ a ∈ A, ∀ c ∈ C,
      (a, c) ∈ G.ac → a ∈ Aac ∧ c ∈ Cac := by
    intro a ha c hc hac
    have hda : 0 < Ζi G.ac C a := by
      unfold Ζi
      exact Finset.card_pos.mpr
        ⟨c, Finset.mem_filter.mpr ⟨hc, hac⟩⟩
    have hdc : 0 < Ζf G.ac A c := by
      unfold Ζf
      exact Finset.card_pos.mpr
        ⟨a, Finset.mem_filter.mpr ⟨ha, hac⟩⟩
    exact ⟨Finset.mem_filter.mpr ⟨ha, hda⟩,
      Finset.mem_filter.mpr ⟨hc, hdc⟩⟩
  have hBC : ∀ b ∈ B, ∀ c ∈ C,
      (b, c) ∈ G.bc → b ∈ Bbc ∧ c ∈ Cbc := by
    intro b hb c hc hbc
    have hdb : 0 < Ζi G.bc C b := by
      unfold Ζi
      exact Finset.card_pos.mpr
        ⟨c, Finset.mem_filter.mpr ⟨hc, hbc⟩⟩
    have hdc : 0 < Ζf G.bc B c := by
      unfold Ζf
      exact Finset.card_pos.mpr
        ⟨b, Finset.mem_filter.mpr ⟨hb, hbc⟩⟩
    exact ⟨Finset.mem_filter.mpr ⟨hb, hdb⟩,
      Finset.mem_filter.mpr ⟨hc, hdc⟩⟩
  obtain ⟨a, ha, b, hb, hab⟩ := hABedge
  obtain ⟨a', ha', c, hc, hac⟩ := hACedge
  obtain ⟨b', hb', c', hc', hbc⟩ := hBCedge
  have haAB : 0 < Aab.card :=
    Finset.card_pos.mpr ⟨a, (hAB a ha b hb hab).1⟩
  have hbAB : 0 < Bab.card :=
    Finset.card_pos.mpr ⟨b, (hAB a ha b hb hab).2⟩
  have haAC : 0 < Aac.card :=
    Finset.card_pos.mpr ⟨a', (hAC a' ha' c hc hac).1⟩
  have hcAC : 0 < Cac.card :=
    Finset.card_pos.mpr ⟨c, (hAC a' ha' c hc hac).2⟩
  have hbBC : 0 < Bbc.card :=
    Finset.card_pos.mpr ⟨b', (hBC b' hb' c' hc' hbc).1⟩
  have hcBC : 0 < Cbc.card :=
    Finset.card_pos.mpr ⟨c', (hBC b' hb' c' hc' hbc).2⟩
  exact Ζmx G
    A B C Aab Aac Bab Bbc Cac Cbc
    hA hADisj hB hBDisj hC hCDisj
    hAB hAC hBC haAB haAC hbAB hbBC hcAC hcBC
theorem Ζgj
    (G : Ζs α) (A B C : Finset α)
    (hPureA : ∀ a ∈ A,
      Ζi G.ab B a = 0 ∨ Ζi G.ac C a = 0)
    (hBC : ∀ b ∈ B, ∀ c ∈ C, (b, c) ∉ G.bc)
    (hABedge : ∃ a ∈ A, ∃ b ∈ B, (a, b) ∈ G.ab)
    (hACedge : ∃ a ∈ A, ∃ c ∈ C, (a, c) ∈ G.ac) :
    Ζa A.card + Ζa B.card +
        Ζa C.card ≤
      Ζy A.card B.card C.card
        (Ζd G.ab A B)
        (Ζd G.ac A C)
        (Ζd G.bc B C) := by
  let Aab := A.filter fun a => 0 < Ζi G.ab B a
  let Aac := A.filter fun a => 0 < Ζi G.ac C a
  have hA : Aab ∪ Aac ⊆ A := by
    intro a ha
    rcases Finset.mem_union.mp ha with hAB | hAC
    · exact (Finset.mem_filter.mp hAB).1
    · exact (Finset.mem_filter.mp hAC).1
  have hADisj : Disjoint Aab Aac := by
    apply Finset.disjoint_left.mpr
    intro a haAB haAC
    have ha := (Finset.mem_filter.mp haAB).1
    have hAB := (Finset.mem_filter.mp haAB).2
    have hAC := (Finset.mem_filter.mp haAC).2
    rcases hPureA a ha with hZero | hZero <;> omega
  have hAB : ∀ a ∈ A, ∀ b ∈ B,
      (a, b) ∈ G.ab → a ∈ Aab ∧ b ∈ B := by
    intro a ha b hb hab
    have hda : 0 < Ζi G.ab B a := by
      unfold Ζi
      exact Finset.card_pos.mpr
        ⟨b, Finset.mem_filter.mpr ⟨hb, hab⟩⟩
    exact ⟨Finset.mem_filter.mpr ⟨ha, hda⟩, hb⟩
  have hAC : ∀ a ∈ A, ∀ c ∈ C,
      (a, c) ∈ G.ac → a ∈ Aac ∧ c ∈ C := by
    intro a ha c hc hac
    have hda : 0 < Ζi G.ac C a := by
      unfold Ζi
      exact Finset.card_pos.mpr
        ⟨c, Finset.mem_filter.mpr ⟨hc, hac⟩⟩
    exact ⟨Finset.mem_filter.mpr ⟨ha, hda⟩, hc⟩
  obtain ⟨a, ha, b, hb, hab⟩ := hABedge
  obtain ⟨a', ha', c, hc, hac⟩ := hACedge
  have haAB : 0 < Aab.card :=
    Finset.card_pos.mpr ⟨a, (hAB a ha b hb hab).1⟩
  have haAC : 0 < Aac.card :=
    Finset.card_pos.mpr ⟨a', (hAC a' ha' c hc hac).1⟩
  exact Ζnq G
    A B C Aab Aac B C hA hADisj subset_rfl subset_rfl
    hAB hAC hBC haAB haAC
private def Ζqs (G : Ζs α) :
    Ζs α :=
  ⟨Ζbn G.ab, G.bc, G.ac⟩
private def Ζpf (G : Ζs α) :
    Ζs α :=
  ⟨Ζbn G.ac, Ζbn G.bc, G.ab⟩
theorem Ζpg
    (G : Ζs α) (A B C : Finset α)
    (hPureB : ∀ b ∈ B,
      Ζf G.ab A b = 0 ∨ Ζi G.bc C b = 0)
    (hAC : ∀ a ∈ A, ∀ c ∈ C, (a, c) ∉ G.ac)
    (hABedge : ∃ a ∈ A, ∃ b ∈ B, (a, b) ∈ G.ab)
    (hBCedge : ∃ b ∈ B, ∃ c ∈ C, (b, c) ∈ G.bc) :
    Ζa A.card + Ζa B.card +
        Ζa C.card ≤
      Ζy A.card B.card C.card
        (Ζd G.ab A B)
        (Ζd G.ac A C)
        (Ζd G.bc B C) := by
  let G' := Ζqs G
  have hPure : ∀ b ∈ B,
      Ζi G'.ab A b = 0 ∨
        Ζi G'.ac C b = 0 := by
    intro b hb
    simpa [G', Ζqs, Ζi, Ζf,
      Ζgd] using hPureB b hb
  have hAB' : ∃ b ∈ B, ∃ a ∈ A, (b, a) ∈ G'.ab := by
    obtain ⟨a, ha, b, hb, hab⟩ := hABedge
    exact ⟨b, hb, a, ha, (Ζgd G.ab b a).2 hab⟩
  have hAC' : ∃ b ∈ B, ∃ c ∈ C, (b, c) ∈ G'.ac := by
    simpa [G', Ζqs] using hBCedge
  have h := Ζgj G' B A C
    hPure (by simpa [G', Ζqs] using hAC) hAB' hAC'
  have h' :
      Ζa B.card + Ζa A.card +
          Ζa C.card ≤
        Ζy B.card A.card C.card
          (Ζd G.ab A B)
          (Ζd G.bc B C) 0 := by
    simpa [G', Ζqs, Ζcq,
      Ζai
        G.ac A C hAC] using h
  rw [Ζdd B.card A.card C.card
    (Ζd G.ab A B)
    (Ζd G.bc B C) 0] at h'
  rw [Ζai
    G.ac A C hAC]
  convert h' using 1
  ring
theorem Ζph
    (G : Ζs α) (A B C : Finset α)
    (hPureC : ∀ c ∈ C,
      Ζf G.ac A c = 0 ∨ Ζf G.bc B c = 0)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, (a, b) ∉ G.ab)
    (hACedge : ∃ a ∈ A, ∃ c ∈ C, (a, c) ∈ G.ac)
    (hBCedge : ∃ b ∈ B, ∃ c ∈ C, (b, c) ∈ G.bc) :
    Ζa A.card + Ζa B.card +
        Ζa C.card ≤
      Ζy A.card B.card C.card
        (Ζd G.ab A B)
        (Ζd G.ac A C)
        (Ζd G.bc B C) := by
  let G' := Ζpf G
  have hPure : ∀ c ∈ C,
      Ζi G'.ab A c = 0 ∨
        Ζi G'.ac B c = 0 := by
    intro c hc
    simpa [G', Ζpf, Ζi, Ζf,
      Ζgd] using hPureC c hc
  have hAB' : ∃ c ∈ C, ∃ a ∈ A, (c, a) ∈ G'.ab := by
    obtain ⟨a, ha, c, hc, hac⟩ := hACedge
    exact ⟨c, hc, a, ha, (Ζgd G.ac c a).2 hac⟩
  have hAC' : ∃ c ∈ C, ∃ b ∈ B, (c, b) ∈ G'.ac := by
    obtain ⟨b, hb, c, hc, hbc⟩ := hBCedge
    exact ⟨c, hc, b, hb, (Ζgd G.bc c b).2 hbc⟩
  have h := Ζgj G' C A B
    hPure (by simpa [G', Ζpf] using hAB) hAB' hAC'
  have h' :
      Ζa C.card + Ζa A.card +
          Ζa B.card ≤
        Ζy C.card A.card B.card
          (Ζd G.ac A C)
          (Ζd G.bc B C) 0 := by
    simpa [G', Ζpf, Ζcq,
      Ζai
        G.ab A B hAB] using h
  rw [Ζdd C.card A.card B.card
    (Ζd G.ac A C)
    (Ζd G.bc B C) 0,
    Ζbj A.card C.card B.card
      (Ζd G.ac A C) 0
      (Ζd G.bc B C)] at h'
  rw [Ζai
    G.ab A B hAB]
  convert h' using 1
  ring
theorem Ζsx
    (G : Ζs α) (A B C : Finset α)
    (hPureA : ∀ a ∈ A,
      Ζi G.ab B a = 0 ∨ Ζi G.ac C a = 0)
    (hPureB : ∀ b ∈ B,
      Ζf G.ab A b = 0 ∨ Ζi G.bc C b = 0)
    (hPureC : ∀ c ∈ C,
      Ζf G.ac A c = 0 ∨ Ζf G.bc B c = 0) :
    Ζa A.card + Ζa B.card +
        Ζa C.card ≤
      Ζy A.card B.card C.card
        (Ζd G.ab A B)
        (Ζd G.ac A C)
        (Ζd G.bc B C) := by
  have noAB (h : ¬ ∃ a ∈ A, ∃ b ∈ B, (a, b) ∈ G.ab) :
      ∀ a ∈ A, ∀ b ∈ B, (a, b) ∉ G.ab := by
    intro a ha b hb hab
    exact h ⟨a, ha, b, hb, hab⟩
  have noAC (h : ¬ ∃ a ∈ A, ∃ c ∈ C, (a, c) ∈ G.ac) :
      ∀ a ∈ A, ∀ c ∈ C, (a, c) ∉ G.ac := by
    intro a ha c hc hac
    exact h ⟨a, ha, c, hc, hac⟩
  have noBC (h : ¬ ∃ b ∈ B, ∃ c ∈ C, (b, c) ∈ G.bc) :
      ∀ b ∈ B, ∀ c ∈ C, (b, c) ∉ G.bc := by
    intro b hb c hc hbc
    exact h ⟨b, hb, c, hc, hbc⟩
  by_cases hAB : ∃ a ∈ A, ∃ b ∈ B, (a, b) ∈ G.ab
  · by_cases hAC : ∃ a ∈ A, ∃ c ∈ C, (a, c) ∈ G.ac
    · by_cases hBC : ∃ b ∈ B, ∃ c ∈ C, (b, c) ∈ G.bc
      · exact Ζpe G A B C
          hPureA hPureB hPureC hAB hAC hBC
      · exact Ζgj G A B C
          hPureA (noBC hBC) hAB hAC
    · by_cases hBC : ∃ b ∈ B, ∃ c ∈ C, (b, c) ∈ G.bc
      · exact Ζpg G A B C
          hPureB (noAC hAC) hAB hBC
      · exact Ζji G A B C
          (noAC hAC) (noBC hBC)
  · by_cases hAC : ∃ a ∈ A, ∃ c ∈ C, (a, c) ∈ G.ac
    · by_cases hBC : ∃ b ∈ B, ∃ c ∈ C, (b, c) ∈ G.bc
      · exact Ζph G A B C
          hPureC (noAB hAB) hAC hBC
      · rw [Ζai
          G.ab A B (noAB hAB),
          Ζai
          G.bc B C (noBC hBC)]
        exact Ζse A.card B.card C.card
          (Ζd G.ac A C)
    · by_cases hBC : ∃ b ∈ B, ∃ c ∈ C, (b, c) ∈ G.bc
      · rw [Ζai
          G.ab A B (noAB hAB),
          Ζai
          G.ac A C (noAC hAC)]
        exact Ζsf A.card B.card C.card
          (Ζd G.bc B C)
      · exact Ζji G A B C
          (noAC hAC) (noBC hBC)
end JSP523.Rank3
end
section
namespace JSP523.Rank3
variable {α : Type*} [DecidableEq α]
def Ζev (G : Ζs α) :
    Ζs α :=
  ⟨G.ac, G.ab, Ζbn G.bc⟩
theorem Ζen
    (G : Ζs α) (A B C : Finset α)
    (hMixed : Ζz G A B C) :
    Ζz (Ζev G) A C B := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha hAC hAB
    have h := hMixed.1 a ha hAB hAC
    exact ⟨h.2, h.1⟩
  · intro c hc hAC hBC
    have hBC' : 0 < Ζf G.bc B c := by
      change 0 < Ζi (Ζbn G.bc) B c at hBC
      rw [Ζcl] at hBC
      exact hBC
    have h := hMixed.2.2 c hc hAC hBC'
    change Ζf G.ac A c = 1 ∧
      Ζi (Ζbn G.bc) B c = 1
    rw [Ζcl]
    exact h
  · intro b hb hAB hBC
    have hBC' : 0 < Ζi G.bc C b := by
      change 0 < Ζf (Ζbn G.bc) C b at hBC
      rw [Ζef] at hBC
      exact hBC
    have h := hMixed.2.1 b hb hAB hBC'
    change Ζf G.ab A b = 1 ∧
      Ζf (Ζbn G.bc) C b = 1
    rw [Ζef]
    exact h
theorem Ζrh
    (G : Ζs α) (A B C : Finset α)
    (hMixed : Ζz G A B C)
    (hPositive :
      Ζa A.card + Ζa C.card <
        Ζd G.ac A C) :
    Ζd G.ab A B +
        Ζd G.bc B C ≤ Ζl B.card := by
  have h := Ζgq
    (Ζev G) A C B
    (Ζen G A B C hMixed) hPositive
  simpa [Ζev, Ζcq, add_comm]
    using h
theorem Ζuj
    (G : Ζs α) (A B C : Finset α)
    (hMixed : Ζz G A B C)
    (hPositive :
      Ζa A.card + Ζa C.card <
        Ζd G.ac A C) :
    Ζa A.card + Ζa B.card +
        Ζa C.card ≤
      Ζy A.card B.card C.card
        (Ζd G.ab A B)
        (Ζd G.ac A C)
        (Ζd G.bc B C) := by
  have h := Ζjm
    (Ζev G) A C B
    (Ζen G A B C hMixed) hPositive
  have h' :
      Ζa A.card + Ζa C.card +
          Ζa B.card ≤
        Ζy A.card C.card B.card
          (Ζd G.ac A C)
          (Ζd G.ab A B)
          (Ζd G.bc B C) := by
    simpa [Ζev, Ζcq] using h
  rw [← Ζbj A.card B.card C.card
    (Ζd G.ab A B)
    (Ζd G.ac A C)
    (Ζd G.bc B C)] at h'
  convert h' using 1
  ring
def Ζhz (G : Ζs α) :
    Ζs α :=
  ⟨G.bc, Ζbn G.ab, Ζbn G.ac⟩
theorem Ζfi
    (G : Ζs α) (A B C : Finset α)
    (hMixed : Ζz G A B C) :
    Ζz (Ζhz G) B C A := by
  refine ⟨?_, ?_, ?_⟩
  · intro b hb hBC hBA
    change 0 < Ζi (Ζbn G.ab) A b at hBA
    rw [Ζcl] at hBA
    have h := hMixed.2.1 b hb hBA hBC
    change Ζi G.bc C b = 1 ∧
      Ζi (Ζbn G.ab) A b = 1
    rw [Ζcl]
    exact ⟨h.2, h.1⟩
  · intro c hc hBC hCA
    change 0 < Ζi (Ζbn G.ac) A c at hCA
    rw [Ζcl] at hCA
    have h := hMixed.2.2 c hc hCA hBC
    change Ζf G.bc B c = 1 ∧
      Ζi (Ζbn G.ac) A c = 1
    rw [Ζcl]
    exact ⟨h.2, h.1⟩
  · intro a ha hBA hCA
    change 0 < Ζf (Ζbn G.ab) B a at hBA
    change 0 < Ζf (Ζbn G.ac) C a at hCA
    rw [Ζef] at hBA hCA
    have h := hMixed.1 a ha hBA hCA
    change Ζf (Ζbn G.ab) B a = 1 ∧
      Ζf (Ζbn G.ac) C a = 1
    rw [Ζef, Ζef]
    exact h
theorem Ζuk
    (G : Ζs α) (A B C : Finset α)
    (hMixed : Ζz G A B C)
    (hPositive :
      Ζa B.card + Ζa C.card <
        Ζd G.bc B C) :
    Ζa A.card + Ζa B.card +
        Ζa C.card ≤
      Ζy A.card B.card C.card
        (Ζd G.ab A B)
        (Ζd G.ac A C)
        (Ζd G.bc B C) := by
  have h := Ζjm
    (Ζhz G) B C A
    (Ζfi G A B C hMixed) hPositive
  have h' :
      Ζa B.card + Ζa C.card +
          Ζa A.card ≤
        Ζy B.card C.card A.card
          (Ζd G.bc B C)
          (Ζd G.ab A B)
          (Ζd G.ac A C) := by
    simpa [Ζhz, Ζcq] using h
  have hPay :
      Ζy A.card B.card C.card
          (Ζd G.ab A B)
          (Ζd G.ac A C)
          (Ζd G.bc B C) =
        Ζy B.card C.card A.card
          (Ζd G.bc B C)
          (Ζd G.ab A B)
          (Ζd G.ac A C) := by
    calc
      _ = Ζy B.card A.card C.card
          (Ζd G.ab A B)
          (Ζd G.bc B C)
          (Ζd G.ac A C) :=
        Ζdd _ _ _ _ _ _
      _ = _ := Ζbj _ _ _ _ _ _
  rw [hPay]
  convert h' using 1
  ring
def Ζbm
    (G : Ζs α) (A B C : Finset α) : Prop :=
  Ζa A.card + Ζa B.card +
      Ζa C.card ≤
    Ζy A.card B.card C.card
      (Ζd G.ab A B)
      (Ζd G.ac A C)
      (Ζd G.bc B C)
theorem Ζnr
    (G : Ζs α) (A B C : Finset α) :
    Ζbm (Ζev G) A C B ↔
      Ζbm G A B C := by
  unfold Ζbm
  simp only [Ζev, Ζcq]
  constructor
  · intro h
    rw [← Ζbj A.card B.card C.card
      (Ζd G.ab A B)
      (Ζd G.ac A C)
      (Ζd G.bc B C)] at h
    linarith
  · intro h
    rw [Ζbj A.card B.card C.card
      (Ζd G.ab A B)
      (Ζd G.ac A C)
      (Ζd G.bc B C)] at h
    linarith
theorem Ζgv
    (G : Ζs α) (A B C : Finset α) :
    Ζbm (Ζhz G) B C A ↔
      Ζbm G A B C := by
  unfold Ζbm
  simp only [Ζhz, Ζcq]
  constructor
  · intro h
    rw [← Ζbj B.card A.card C.card
      (Ζd G.ab A B)
      (Ζd G.bc B C)
      (Ζd G.ac A C),
      ← Ζdd A.card B.card C.card
        (Ζd G.ab A B)
        (Ζd G.ac A C)
        (Ζd G.bc B C)] at h
    linarith
  · intro h
    rw [Ζdd A.card B.card C.card
      (Ζd G.ab A B)
      (Ζd G.ac A C)
      (Ζd G.bc B C),
      Ζbj B.card A.card C.card
        (Ζd G.ab A B)
        (Ζd G.bc B C)
        (Ζd G.ac A C)] at h
    linarith
end JSP523.Rank3
end
section
namespace JSP523.Rank3
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
theorem Ζnm
    (G : Finset (α × β)) {A' A : Finset α}
    (hSub : A' ⊆ A) (y : β) :
    Ζf G A' y ≤ Ζf G A y := by
  unfold Ζf
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hxA, hxy⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hSub hxA, hxy⟩
theorem Ζdm
    (G : Ζs α)
    {A' A : Finset α} (B C : Finset α)
    (hSub : A' ⊆ A)
    (hMixed : Ζz G A B C) :
    Ζz G A' B C := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha hAB hAC
    exact hMixed.1 a (hSub ha) hAB hAC
  · intro b hb hAB hBC
    have hMono := Ζnm G.ab hSub b
    have hABFull : 0 < Ζf G.ab A b := by omega
    have hFull := hMixed.2.1 b hb hABFull hBC
    exact ⟨by omega, hFull.2⟩
  · intro c hc hAC hBC
    have hMono := Ζnm G.ac hSub c
    have hACFull : 0 < Ζf G.ac A c := by omega
    have hFull := hMixed.2.2 c hc hACFull hBC
    exact ⟨by omega, hFull.2⟩
theorem Ζch
    (G : Finset (α × β)) (A : Finset α) (B : Finset β)
    (v : α) (y : β)
    (hv : v ∈ A) (hy : y ∈ B)
    (hNbr : B.filter (fun z => (v, z) ∈ G) = {y}) :
    Ζd G A B =
      Ζd G (A.erase v) B +
        (Ζl (Ζf G A y) -
          Ζl (Ζf G (A.erase v) y)) := by
  have hLeftOne : Ζi G B v = 1 := by
    simp [Ζi, hNbr]
  have hLeftPhi : Ζl (Ζi G B v) = 0 := by
    rw [hLeftOne]
    exact Ζbe (by omega)
  have hLeft :
      (∑ x ∈ A, Ζl (Ζi G B x)) =
        ∑ x ∈ A.erase v, Ζl (Ζi G B x) := by
    have hSum := Finset.sum_erase_add A
      (fun x => Ζl (Ζi G B x)) hv
    rw [hLeftPhi, add_zero] at hSum
    exact hSum.symm
  have hNoOther (z : β) (hz : z ∈ B.erase y) :
      (v, z) ∉ G := by
    intro hEdgeZ
    have hzB : z ∈ B := (Finset.mem_erase.mp hz).2
    have hzFilter : z ∈ B.filter (fun t => (v, t) ∈ G) :=
      Finset.mem_filter.mpr ⟨hzB, hEdgeZ⟩
    rw [hNbr] at hzFilter
    exact (Finset.mem_erase.mp hz).1 (Finset.mem_singleton.mp hzFilter)
  have hRightOther (z : β) (hz : z ∈ B.erase y) :
      Ζf G A z =
        Ζf G (A.erase v) z := by
    unfold Ζf
    rw [Finset.filter_erase]
    have hvNot : v ∉ A.filter (fun x => (x, z) ∈ G) := by
      simp [hNoOther z hz]
    simp [Finset.erase_eq_of_notMem hvNot]
  have hRight :
      (∑ z ∈ B, Ζl (Ζf G A z)) =
        (∑ z ∈ B, Ζl
          (Ζf G (A.erase v) z)) +
          (Ζl (Ζf G A y) -
            Ζl (Ζf G (A.erase v) y)) := by
    have hSumA := Finset.sum_erase_add B
      (fun z => Ζl (Ζf G A z)) hy
    have hSumErase := Finset.sum_erase_add B
      (fun z => Ζl (Ζf G (A.erase v) z)) hy
    have hOther :
        (∑ z ∈ B.erase y, Ζl (Ζf G A z)) =
          ∑ z ∈ B.erase y,
            Ζl (Ζf G (A.erase v) z) := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [hRightOther z hz]
    rw [← hSumA, ← hSumErase]
    rw [hOther]
    ring
  unfold Ζd
  rw [hLeft, hRight]
  ring
theorem Ζbw
    (G : Finset (α × β)) (A : Finset α) (B : Finset β)
    (v : α) (y : β)
    (hv : v ∈ A)
    (hNbr : B.filter (fun z => (v, z) ∈ G) = {y}) :
    Ζf G A y =
      Ζf G (A.erase v) y + 1 := by
  have hEdge : (v, y) ∈ G := by
    have hyFilter : y ∈ B.filter (fun z => (v, z) ∈ G) := by
      rw [hNbr]
      simp
    exact (Finset.mem_filter.mp hyFilter).2
  have hvFilter : v ∈ A.filter (fun x => (x, y) ∈ G) :=
    Finset.mem_filter.mpr ⟨hv, hEdge⟩
  unfold Ζf
  rw [Finset.filter_erase]
  exact (Finset.card_erase_add_one hvFilter).symm
theorem Ζld
    (GAB : Finset (α × β)) (GAC : Finset (α × β))
    (A : Finset α) (B C : Finset β)
    (v : α) (y z : β)
    (hv : v ∈ A) (hy : y ∈ B) (hz : z ∈ C)
    (hNbrAB : B.filter (fun t => (v, t) ∈ GAB) = {y})
    (hNbrAC : C.filter (fun t => (v, t) ∈ GAC) = {z}) :
    Ζd GAB A B +
        Ζd GAC A C ≤
      Ζd GAB (A.erase v) B +
        Ζd GAC (A.erase v) C +
          (Ζa A.card -
            Ζa (A.erase v).card) := by
  let a := (A.erase v).card
  let d₁ := Ζf GAB (A.erase v) y
  let d₂ := Ζf GAC (A.erase v) z
  have hd₁ : d₁ ≤ a :=
    Finset.card_filter_le (A.erase v) (fun x => (x, y) ∈ GAB)
  have hd₂ : d₂ ≤ a :=
    Finset.card_filter_le (A.erase v) (fun x => (x, z) ∈ GAC)
  have hNum := Ζmk
    a d₁ d₂ hd₁ hd₂
  have hCard : A.card = a + 1 := by
    have h := Finset.card_erase_add_one hv
    omega
  have hAB := Ζch
    GAB A B v y hv hy hNbrAB
  have hAC := Ζch
    GAC A C v z hv hz hNbrAC
  rw [Ζbw GAB A B v y hv hNbrAB] at hAB
  rw [Ζbw GAC A C v z hv hNbrAC] at hAC
  rw [hAB, hAC, hCard]
  dsimp [d₁, d₂, a] at hNum ⊢
  linarith
theorem Ζfw
    {γ : Type*} [DecidableEq γ]
    (G₁ : Finset (α × β)) (G₂ : Finset (α × γ))
    (A : Finset α) (B : Finset β) (v : α) (z : γ)
    (hPositive :
      Ζa (A.erase v).card + Ζa B.card <
        Ζd G₁ (A.erase v) B)
    (hLow : ∀ x ∈ A.erase v, (x, z) ∈ G₂ →
      Ζi G₁ B x ≤ 1) :
    Ζf G₂ (A.erase v) z ≤ 1 := by
  by_contra hNot
  have hTwo : 1 < Ζf G₂ (A.erase v) z := by omega
  obtain ⟨x₁, hx₁, x₂, hx₂, hNe⟩ :=
    Finset.one_lt_card.mp hTwo
  have hx₁A : x₁ ∈ A.erase v := (Finset.mem_filter.mp hx₁).1
  have hx₂A : x₂ ∈ A.erase v := (Finset.mem_filter.mp hx₂).1
  have hx₁G : (x₁, z) ∈ G₂ := (Finset.mem_filter.mp hx₁).2
  have hx₂G : (x₂, z) ∈ G₂ := (Finset.mem_filter.mp hx₂).2
  have hEq : (Sum.inl x₁ : Sum α β) = Sum.inl x₂ :=
    Ζdq G₁ (A.erase v) B
      hPositive hx₁A hx₂A
      (hLow x₁ hx₁A hx₁G) (hLow x₂ hx₂A hx₂G)
  exact hNe (Sum.inl.inj hEq)
theorem Ζqa
    (G : Ζs α)
    (A B C : Finset α) (v z : α)
    (hv : v ∈ A) (hz : z ∈ C)
    (hMixed : Ζz G A B C)
    (hNbrAC : C.filter (fun t => (v, t) ∈ G.ac) = {z})
    (hPositiveOld :
      Ζa (A.erase v).card + Ζa B.card <
        Ζd G.ab (A.erase v) B) :
    Ζd G.ac A C =
      Ζd G.ac (A.erase v) C := by
  have hLow : ∀ x ∈ A.erase v, (x, z) ∈ G.ac →
      Ζi G.ab B x ≤ 1 := by
    intro x hx hzEdge
    have hxA : x ∈ A := (Finset.mem_erase.mp hx).2
    have hACpos : 0 < Ζi G.ac C x := by
      unfold Ζi
      exact Finset.card_pos.mpr
        ⟨z, Finset.mem_filter.mpr ⟨hz, hzEdge⟩⟩
    exact Ζfo hMixed hxA hACpos
  have hDegLe := Ζfw
    G.ab G.ac A B v z hPositiveOld hLow
  have hScore := Ζch
    G.ac A C v z hv hz hNbrAC
  rw [Ζbw G.ac A C v z hv hNbrAC]
    at hScore
  have hZero := Ζei hDegLe
  rw [hZero, add_zero] at hScore
  exact hScore
theorem Ζqb
    (G : Ζs α)
    (A B C : Finset α) (v y : α)
    (hv : v ∈ A) (hy : y ∈ B)
    (hMixed : Ζz G A B C)
    (hNbrAB : B.filter (fun t => (v, t) ∈ G.ab) = {y})
    (hPositiveOld :
      Ζa (A.erase v).card + Ζa C.card <
        Ζd G.ac (A.erase v) C) :
    Ζd G.ab A B =
      Ζd G.ab (A.erase v) B := by
  have hLow : ∀ x ∈ A.erase v, (x, y) ∈ G.ab →
      Ζi G.ac C x ≤ 1 := by
    intro x hx hyEdge
    have hxA : x ∈ A := (Finset.mem_erase.mp hx).2
    have hABpos : 0 < Ζi G.ab B x := by
      unfold Ζi
      exact Finset.card_pos.mpr
        ⟨y, Finset.mem_filter.mpr ⟨hy, hyEdge⟩⟩
    by_cases hACzero : Ζi G.ac C x = 0
    · omega
    · have hACpos : 0 < Ζi G.ac C x :=
        Nat.pos_of_ne_zero hACzero
      exact (hMixed.1 x hxA hABpos hACpos).2.le
  have hDegLe := Ζfw
    G.ac G.ab A C v y hPositiveOld hLow
  have hScore := Ζch
    G.ab A B v y hv hy hNbrAB
  rw [Ζbw G.ab A B v y hv hNbrAB]
    at hScore
  have hZero := Ζei hDegLe
  rw [hZero, add_zero] at hScore
  exact hScore
theorem Ζsy
    (G : Ζs α)
    (A B C : Finset α) (v y z : α)
    (hv : v ∈ A) (hy : y ∈ B) (hz : z ∈ C)
    (hMixed : Ζz G A B C)
    (hNbrAB : B.filter (fun t => (v, t) ∈ G.ab) = {y})
    (hNbrAC : C.filter (fun t => (v, t) ∈ G.ac) = {z})
    (hOld :
      Ζa (A.erase v).card +
          Ζa B.card + Ζa C.card ≤
        Ζy (A.erase v).card B.card C.card
          (Ζd G.ab (A.erase v) B)
          (Ζd G.ac (A.erase v) C)
          (Ζd G.bc B C)) :
    Ζa A.card + Ζa B.card +
        Ζa C.card ≤
      Ζy A.card B.card C.card
        (Ζd G.ab A B)
        (Ζd G.ac A C)
        (Ζd G.bc B C) := by
  let hA := Ζa A.card
  let hA₀ := Ζa (A.erase v).card
  let hB := Ζa B.card
  let hC := Ζa C.card
  let pAB := Ζd G.ab A B
  let pAC := Ζd G.ac A C
  let pBC := Ζd G.bc B C
  let pAB₀ := Ζd G.ab (A.erase v) B
  let pAC₀ := Ζd G.ac (A.erase v) C
  have hMixedOld : Ζz G (A.erase v) B C :=
    Ζdm G B C
      (Finset.erase_subset v A) hMixed
  have hInc : pAB + pAC ≤ pAB₀ + pAC₀ + (hA - hA₀) :=
    Ζld
      G.ab G.ac A B C v y z hv hy hz hNbrAB hNbrAC
  change hA + hB + hC ≤
    Ζy A.card B.card C.card pAB pAC pBC
  by_cases hPAB : hA + hB < pAB
  · exact Ζjm G A B C hMixed hPAB
  by_cases hPAC : hA + hC < pAC
  · exact Ζuj G A B C hMixed hPAC
  by_cases hPBC : hB + hC < pBC
  · exact Ζuk G A B C hMixed hPBC
  have hABBound : pAB ≤ hA + hB := le_of_not_gt hPAB
  have hACBound : pAC ≤ hA + hC := le_of_not_gt hPAC
  have hBCBound : pBC ≤ hB + hC := le_of_not_gt hPBC
  have hTotal : pAB + pAC + pBC ≤ hA + hB + hC := by
    by_cases hOldPAB : hA₀ + hB < pAB₀
    · have hOther : pAC₀ + pBC ≤ Ζl C.card :=
        Ζgq G (A.erase v) B C
          hMixedOld hOldPAB
      have hACeq : pAC = pAC₀ :=
        Ζqa G A B C v z
          hv hz hMixed hNbrAC hOldPAB
      have hPhi := Ζed C.card
      linarith
    by_cases hOldPAC : hA₀ + hC < pAC₀
    · have hOther : pAB₀ + pBC ≤ Ζl B.card :=
        Ζrh G (A.erase v) B C
          hMixedOld hOldPAC
      have hABeq : pAB = pAB₀ :=
        Ζqb G A B C v y
          hv hy hMixed hNbrAB hOldPAC
      have hPhi := Ζed B.card
      linarith
    · have hOldABBound : pAB₀ ≤ hA₀ + hB :=
        le_of_not_gt hOldPAB
      have hOldACBound : pAC₀ ≤ hA₀ + hC :=
        le_of_not_gt hOldPAC
      have hOldTotal : pAB₀ + pAC₀ + pBC ≤ hA₀ + hB + hC := by
        have h := (Ζdb
          (A.erase v).card B.card C.card pAB₀ pAC₀ pBC).mp hOld
        rw [min_eq_left hOldABBound,
          min_eq_left hOldACBound,
          min_eq_left hBCBound] at h
        exact h
      linarith
  apply (Ζdb
    A.card B.card C.card pAB pAC pBC).mpr
  rw [min_eq_left hABBound,
    min_eq_left hACBound,
    min_eq_left hBCBound]
  exact hTotal
theorem Ζft
    (G : Ζs α)
    (A B C : Finset α) (v : α)
    (hv : v ∈ A)
    (hMixed : Ζz G A B C)
    (hAB : 0 < Ζi G.ab B v)
    (hAC : 0 < Ζi G.ac C v)
    (hOld :
      Ζa (A.erase v).card +
          Ζa B.card + Ζa C.card ≤
        Ζy (A.erase v).card B.card C.card
          (Ζd G.ab (A.erase v) B)
          (Ζd G.ac (A.erase v) C)
          (Ζd G.bc B C)) :
    Ζa A.card + Ζa B.card +
        Ζa C.card ≤
      Ζy A.card B.card C.card
        (Ζd G.ab A B)
        (Ζd G.ac A C)
        (Ζd G.bc B C) := by
  obtain ⟨hABOne, hACOne⟩ := hMixed.1 v hv hAB hAC
  obtain ⟨y, hNbrAB⟩ := Finset.card_eq_one.mp hABOne
  obtain ⟨z, hNbrAC⟩ := Finset.card_eq_one.mp hACOne
  have hy : y ∈ B := by
    have hyFilter : y ∈ B.filter (fun t => (v, t) ∈ G.ab) := by
      rw [hNbrAB]
      simp
    exact (Finset.mem_filter.mp hyFilter).1
  have hz : z ∈ C := by
    have hzFilter : z ∈ C.filter (fun t => (v, t) ∈ G.ac) := by
      rw [hNbrAC]
      simp
    exact (Finset.mem_filter.mp hzFilter).1
  exact Ζsy G A B C v y z
    hv hy hz hMixed hNbrAB hNbrAC hOld
end JSP523.Rank3
end
section
namespace JSP523.Rank3
variable {α : Type*} [DecidableEq α]
private theorem Ζsg
    (G : Ζs α) (A B C : Finset α)
    (hNot : ¬ ∀ a ∈ A,
      Ζi G.ab B a = 0 ∨
        Ζi G.ac C a = 0) :
    ∃ a ∈ A, 0 < Ζi G.ab B a ∧
      0 < Ζi G.ac C a := by
  simp only [not_forall, not_or] at hNot
  obtain ⟨a, ha, hAB, hAC⟩ := hNot
  exact ⟨a, ha, Nat.pos_of_ne_zero hAB, Nat.pos_of_ne_zero hAC⟩
private theorem Ζsh :
    ∀ n : ℕ, ∀ (G : Ζs α) (A B C : Finset α),
      A.card + B.card + C.card ≤ n →
      Ζz G A B C →
      Ζbm G A B C := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G A B C hSize hMixed
    by_cases hPureA : ∀ a ∈ A,
        Ζi G.ab B a = 0 ∨
          Ζi G.ac C a = 0
    · by_cases hPureB : ∀ b ∈ B,
          Ζf G.ab A b = 0 ∨
            Ζi G.bc C b = 0
      · by_cases hPureC : ∀ c ∈ C,
            Ζf G.ac A c = 0 ∨
              Ζf G.bc B c = 0
        · exact Ζsx G A B C
            hPureA hPureB hPureC
        · obtain ⟨c, hc, hAC, hBC⟩ := by
            simpa only [not_forall, not_or] using hPureC
          let G' := Ζhz (Ζev G)
          have hMixedSwap : Ζz
              (Ζev G) A C B :=
            Ζen G A B C hMixed
          have hMixed' : Ζz G' C B A :=
            Ζfi
              (Ζev G) A C B hMixedSwap
          have hFirstAB : 0 < Ζi G'.ab B c := by
            change 0 < Ζi (Ζbn G.bc) B c
            rw [Ζcl]
            exact Nat.pos_of_ne_zero hBC
          have hFirstAC : 0 < Ζi G'.ac A c := by
            change 0 < Ζi (Ζbn G.ac) A c
            rw [Ζcl]
            exact Nat.pos_of_ne_zero hAC
          have hMixedOld : Ζz G'
              (C.erase c) B A :=
            Ζdm G' B A
              (Finset.erase_subset c C) hMixed'
          have hLess : (C.erase c).card + B.card + A.card < n := by
            have hCard := Finset.card_erase_add_one hc
            omega
          have hOld : Ζbm G' (C.erase c) B A :=
            ih _ hLess G' (C.erase c) B A le_rfl hMixedOld
          have hNew : Ζbm G' C B A :=
            Ζft G' C B A c
              hc hMixed' hFirstAB hFirstAC hOld
          exact (Ζnr G A B C).mp
            ((Ζgv
              (Ζev G) A C B).mp hNew)
      · obtain ⟨b, hb, hAB, hBC⟩ := by
          simpa only [not_forall, not_or] using hPureB
        let G' := Ζhz G
        have hMixed' : Ζz G' B C A :=
          Ζfi G A B C hMixed
        have hFirstAB : 0 < Ζi G'.ab C b :=
          Nat.pos_of_ne_zero hBC
        have hFirstAC : 0 < Ζi G'.ac A b := by
          change 0 < Ζi (Ζbn G.ab) A b
          rw [Ζcl]
          exact Nat.pos_of_ne_zero hAB
        have hMixedOld : Ζz G'
            (B.erase b) C A :=
          Ζdm G' C A
            (Finset.erase_subset b B) hMixed'
        have hLess : (B.erase b).card + C.card + A.card < n := by
          have hCard := Finset.card_erase_add_one hb
          omega
        have hOld : Ζbm G' (B.erase b) C A :=
          ih _ hLess G' (B.erase b) C A le_rfl hMixedOld
        have hNew : Ζbm G' B C A :=
          Ζft G' B C A b
            hb hMixed' hFirstAB hFirstAC hOld
        exact (Ζgv G A B C).mp hNew
    · obtain ⟨a, ha, hAB, hAC⟩ :=
        Ζsg G A B C hPureA
      have hMixedOld : Ζz G (A.erase a) B C :=
        Ζdm G B C
          (Finset.erase_subset a A) hMixed
      have hLess : (A.erase a).card + B.card + C.card < n := by
        have hCard := Finset.card_erase_add_one ha
        omega
      have hOld : Ζbm G (A.erase a) B C :=
        ih _ hLess G (A.erase a) B C le_rfl hMixedOld
      exact Ζft G A B C a
        ha hMixed hAB hAC hOld
theorem Ζos
    (G : Ζs α) (A B C : Finset α)
    (hMixed : Ζz G A B C) :
    Ζbm G A B C :=
  Ζsh
    (A.card + B.card + C.card) G A B C le_rfl hMixed
end JSP523.Rank3
end
section
namespace JSP523.Rank3
section ActualTripartite
variable {α : Type*} [DecidableEq α]
def Ζn
    (H : Family α) (V : Edge α) (a b c : α) : Edge α :=
  V.filter fun x => x ≠ a ∧ x ≠ b ∧ x ≠ c ∧
    ({b, c, x} : Edge α) ∈ H
def Ζu
    (H : Family α) (V : Edge α) (a b c : α) : Edge α :=
  V.filter fun y => y ≠ a ∧ y ≠ b ∧ y ≠ c ∧
    ({a, c, y} : Edge α) ∈ H
def Ζae
    (H : Family α) (V : Edge α) (a b c : α) : Edge α :=
  V.filter fun z => z ≠ a ∧ z ≠ b ∧ z ≠ c ∧
    ({a, b, z} : Edge α) ∈ H
theorem Ζcd
    {H : Family α} {V : Edge α} {a b c x : α} :
    x ∈ Ζn H V a b c ↔
      x ∈ V ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c ∧
        ({b, c, x} : Edge α) ∈ H := by
  simp [Ζn]
theorem Ζbi
    {H : Family α} {V : Edge α} {a b c y : α} :
    y ∈ Ζu H V a b c ↔
      y ∈ V ∧ y ≠ a ∧ y ≠ b ∧ y ≠ c ∧
        ({a, c, y} : Edge α) ∈ H := by
  simp [Ζu]
theorem Ζdf
    {H : Family α} {V : Edge α} {a b c z : α} :
    z ∈ Ζae H V a b c ↔
      z ∈ V ∧ z ≠ a ∧ z ≠ b ∧ z ≠ c ∧
        ({a, b, z} : Edge α) ∈ H := by
  simp [Ζae]
theorem Ζap
    (H : Family α) (V : Edge α) (a b c : α) :
    Ζn H V a b c =
      (Ζb H V ({b, c} : Edge α)).erase a := by
  ext x
  have hEdgeEq : ({b, c} : Edge α) ∪ {x} =
      ({b, c, x} : Edge α) := by
    ext w
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  simp only [Ζcd, Finset.mem_erase,
    Ζb, Finset.mem_filter]
  rw [hEdgeEq]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto
theorem Ζbd
    (H : Family α) (V : Edge α) (a b c : α) :
    Ζu H V a b c =
      (Ζb H V ({a, c} : Edge α)).erase b := by
  ext y
  have hEdgeEq : ({a, c} : Edge α) ∪ {y} =
      ({a, c, y} : Edge α) := by
    ext w
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  simp only [Ζbi, Finset.mem_erase,
    Ζb, Finset.mem_filter]
  rw [hEdgeEq]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto
theorem Ζcg
    (H : Family α) (V : Edge α) (a b c : α) :
    Ζae H V a b c =
      (Ζb H V ({a, b} : Edge α)).erase c := by
  ext z
  have hEdgeEq : ({a, b} : Edge α) ∪ {z} =
      ({a, b, z} : Edge α) := by
    ext w
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  simp only [Ζdf, Finset.mem_erase,
    Ζb, Finset.mem_filter]
  rw [hEdgeEq]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto
def Ζj
    (H : Family α) (V : Edge α) (a b c : α) :
    Ζs α :=
  let A := Ζn H V a b c
  let B := Ζu H V a b c
  let C := Ζae H V a b c
  ⟨(A.product B).filter (fun e =>
      ({c, e.1, e.2} : Edge α) ∈ H),
   (A.product C).filter (fun e =>
      ({b, e.1, e.2} : Edge α) ∈ H),
   (B.product C).filter (fun e =>
      ({a, e.1, e.2} : Edge α) ∈ H)⟩
theorem Ζcc
    {H : Family α} {V : Edge α} {a b c x y : α} :
    (x, y) ∈ (Ζj H V a b c).ab ↔
      x ∈ Ζn H V a b c ∧
      y ∈ Ζu H V a b c ∧
      ({c, x, y} : Edge α) ∈ H := by
  simp only [Ζj, Finset.mem_filter]
  constructor
  · rintro ⟨hxy, hEdge⟩
    exact ⟨(Finset.mem_product.mp hxy).1,
      (Finset.mem_product.mp hxy).2, hEdge⟩
  · rintro ⟨hx, hy, hEdge⟩
    exact ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hEdge⟩
theorem Ζcy
    {H : Family α} {V : Edge α} {a b c x z : α} :
    (x, z) ∈ (Ζj H V a b c).ac ↔
      x ∈ Ζn H V a b c ∧
      z ∈ Ζae H V a b c ∧
      ({b, x, z} : Edge α) ∈ H := by
  simp only [Ζj, Finset.mem_filter]
  constructor
  · rintro ⟨hxz, hEdge⟩
    exact ⟨(Finset.mem_product.mp hxz).1,
      (Finset.mem_product.mp hxz).2, hEdge⟩
  · rintro ⟨hx, hz, hEdge⟩
    exact ⟨Finset.mem_product.mpr ⟨hx, hz⟩, hEdge⟩
theorem Ζhq
    {H : Family α} {V : Edge α} {a b c y z : α} :
    (y, z) ∈ (Ζj H V a b c).bc ↔
      y ∈ Ζu H V a b c ∧
      z ∈ Ζae H V a b c ∧
      ({a, y, z} : Edge α) ∈ H := by
  simp only [Ζj, Finset.mem_filter]
  constructor
  · rintro ⟨hyz, hEdge⟩
    exact ⟨(Finset.mem_product.mp hyz).1,
      (Finset.mem_product.mp hyz).2, hEdge⟩
  · rintro ⟨hy, hz, hEdge⟩
    exact ⟨Finset.mem_product.mpr ⟨hy, hz⟩, hEdge⟩
theorem Ζia
    {H : Family α} {u v s t y z : α}
    (hH : Admissible H)
    (huv : u ≠ v)
    (hst : s ≠ t)
    (hys : y ≠ s) (hyt : y ≠ t)
    (hzs : z ≠ s) (hzt : z ≠ t)
    (huOut : u ∉ ({s, t, y, z} : Edge α))
    (hvOut : v ∉ ({s, t, y, z} : Edge α))
    (hsyu : ({s, y} : Edge α) ∪ {u} ∈ H)
    (hsyv : ({s, y} : Edge α) ∪ {v} ∈ H)
    (htzu : ({t, z} : Edge α) ∪ {u} ∈ H)
    (htzv : ({t, z} : Edge α) ∪ {v} ∈ H) :
    y = z := by
  by_contra hyz
  have hpq : Disjoint ({s, y} : Edge α) ({t, z} : Edge α) := by
    apply Finset.disjoint_left.mpr
    intro w hwP hwQ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwP hwQ
    rcases hwP with rfl | rfl <;> rcases hwQ with rfl | rfl
    · exact hst rfl
    · exact hzs rfl
    · exact hyt rfl
    · exact hyz rfl
  have huP : u ∉ ({s, y} : Edge α) := by
    intro h
    exact huOut (by simp only [Finset.mem_insert, Finset.mem_singleton] at *; tauto)
  have hvP : v ∉ ({s, y} : Edge α) := by
    intro h
    exact hvOut (by simp only [Finset.mem_insert, Finset.mem_singleton] at *; tauto)
  have huQ : u ∉ ({t, z} : Edge α) := by
    intro h
    exact huOut (by simp only [Finset.mem_insert, Finset.mem_singleton] at *; tauto)
  have hvQ : v ∉ ({t, z} : Edge α) := by
    intro h
    exact hvOut (by simp only [Finset.mem_insert, Finset.mem_singleton] at *; tauto)
  exact Ζkn hH huv hpq
    (by simp) (by simp) huP hvP huQ hvQ
    hsyu hsyv htzu htzv
private theorem Ζce
    {H : Family α} {s x y : α}
    (hUniform : Uniform 3 H)
    (hEdge : ({s, x, y} : Edge α) ∈ H)
    (hsx : s ≠ x) :
    x ≠ y := by
  intro hxy
  subst y
  have hCard := hUniform hEdge
  have hEq : ({s, x, x} : Edge α) = ({s, x} : Edge α) := by simp
  rw [hEq, Finset.card_pair hsx] at hCard
  omega
theorem Ζjt
    {H : Family α} {V : Edge α} {a b c x y z : α}
    (hH : Admissible H) (hUniform : Uniform 3 H)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hAB : (x, y) ∈ (Ζj H V a b c).ab)
    (hAC : (x, z) ∈ (Ζj H V a b c).ac) :
    y = z := by
  obtain ⟨hxA, hyB, hCXY⟩ := Ζcc.mp hAB
  obtain ⟨_, hzC, hBXZ⟩ := Ζcy.mp hAC
  obtain ⟨_, hxa, hxb, hxc, _⟩ := Ζcd.mp hxA
  obtain ⟨_, hya, hyb, hyc, hACY⟩ := Ζbi.mp hyB
  obtain ⟨_, hza, hzb, hzc, hABZ⟩ := Ζdf.mp hzC
  have hxy : x ≠ y :=
    Ζce hUniform hCXY hxc.symm
  have hxz : x ≠ z :=
    Ζce hUniform hBXZ hxb.symm
  have haOut : a ∉ ({c, b, y, z} : Edge α) := by
    simp [hac, hab, Ne.symm hya, Ne.symm hza]
  have hxOut : x ∉ ({c, b, y, z} : Edge α) := by
    simp [hxc, hxb, hxy, hxz]
  have hCY_A : ({c, y} : Edge α) ∪ {a} ∈ H := by
    have hEq : ({c, y} : Edge α) ∪ {a} =
        ({a, c, y} : Edge α) := by
      ext w
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    exact hEq.symm ▸ hACY
  have hCY_X : ({c, y} : Edge α) ∪ {x} ∈ H := by
    have hEq : ({c, y} : Edge α) ∪ {x} =
        ({c, x, y} : Edge α) := by
      ext w
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    exact hEq.symm ▸ hCXY
  have hBZ_A : ({b, z} : Edge α) ∪ {a} ∈ H := by
    have hEq : ({b, z} : Edge α) ∪ {a} =
        ({a, b, z} : Edge α) := by
      ext w
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    exact hEq.symm ▸ hABZ
  have hBZ_X : ({b, z} : Edge α) ∪ {x} ∈ H := by
    have hEq : ({b, z} : Edge α) ∪ {x} =
        ({b, x, z} : Edge α) := by
      ext w
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    exact hEq.symm ▸ hBXZ
  exact Ζia hH (Ne.symm hxa)
    hbc.symm hyc hyb hzc hzb haOut hxOut
    hCY_A hCY_X hBZ_A hBZ_X
theorem Ζtw
    {H : Family α} {V : Edge α} {a b c x : α}
    (hH : Admissible H) (hUniform : Uniform 3 H)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hABpos : 0 < Ζi
      (Ζj H V a b c).ab
      (Ζu H V a b c) x)
    (hACpos : 0 < Ζi
      (Ζj H V a b c).ac
      (Ζae H V a b c) x) :
    Ζi (Ζj H V a b c).ab
        (Ζu H V a b c) x = 1 ∧
      Ζi (Ζj H V a b c).ac
        (Ζae H V a b c) x = 1 := by
  let G := Ζj H V a b c
  let B := Ζu H V a b c
  let C := Ζae H V a b c
  change 0 < (B.filter fun y => (x, y) ∈ G.ab).card at hABpos
  change 0 < (C.filter fun z => (x, z) ∈ G.ac).card at hACpos
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hABpos
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hACpos
  have hAB : (x, y) ∈ G.ab := (Finset.mem_filter.mp hy).2
  have hAC : (x, z) ∈ G.ac := (Finset.mem_filter.mp hz).2
  have hABsub : B.filter (fun y' => (x, y') ∈ G.ab) ⊆
      ({z} : Edge α) := by
    intro y' hy'
    have hAB' : (x, y') ∈ G.ab := (Finset.mem_filter.mp hy').2
    have hy'z := Ζjt
      hH hUniform hab hac hbc hAB' hAC
    exact Finset.mem_singleton.mpr hy'z
  have hACsub : C.filter (fun z' => (x, z') ∈ G.ac) ⊆
      ({y} : Edge α) := by
    intro z' hz'
    have hAC' : (x, z') ∈ G.ac := (Finset.mem_filter.mp hz').2
    have hyz' := Ζjt
      hH hUniform hab hac hbc hAB hAC'
    exact Finset.mem_singleton.mpr hyz'.symm
  have hABle : (B.filter fun y' => (x, y') ∈ G.ab).card ≤ 1 :=
    (Finset.card_le_card hABsub).trans (by simp)
  have hACle : (C.filter fun z' => (x, z') ∈ G.ac).card ≤ 1 :=
    (Finset.card_le_card hACsub).trans (by simp)
  change (B.filter fun y' => (x, y') ∈ G.ab).card = 1 ∧
    (C.filter fun z' => (x, z') ∈ G.ac).card = 1
  constructor <;> omega
theorem Ζqt
    {H : Family α} {V : Edge α} {a b c x y z : α}
    (hH : Admissible H) (hUniform : Uniform 3 H)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hAB : (x, y) ∈ (Ζj H V a b c).ab)
    (hBC : (y, z) ∈ (Ζj H V a b c).bc) :
    z = x := by
  obtain ⟨hxA, hyB, hCXY⟩ := Ζcc.mp hAB
  obtain ⟨_, hzC, hAYZ⟩ := Ζhq.mp hBC
  obtain ⟨_, hxa, hxb, hxc, hBCX⟩ := Ζcd.mp hxA
  obtain ⟨_, hya, hyb, hyc, _⟩ := Ζbi.mp hyB
  obtain ⟨_, hza, hzb, hzc, hABZ⟩ := Ζdf.mp hzC
  have hxy : x ≠ y :=
    Ζce hUniform hCXY hxc.symm
  have hyz : y ≠ z :=
    Ζce hUniform hAYZ hya.symm
  have hbOut : b ∉ ({a, c, z, x} : Edge α) := by
    simp [Ne.symm hab, hbc, Ne.symm hzb, Ne.symm hxb]
  have hyOut : y ∉ ({a, c, z, x} : Edge α) := by
    simp [hya, hyc, hyz, Ne.symm hxy]
  have hAZ_B : ({a, z} : Edge α) ∪ {b} ∈ H := by
    have hEq : ({a, z} : Edge α) ∪ {b} =
        ({a, b, z} : Edge α) := by
      ext w
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    exact hEq.symm ▸ hABZ
  have hAZ_Y : ({a, z} : Edge α) ∪ {y} ∈ H := by
    have hEq : ({a, z} : Edge α) ∪ {y} =
        ({a, y, z} : Edge α) := by
      ext w
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    exact hEq.symm ▸ hAYZ
  have hCX_B : ({c, x} : Edge α) ∪ {b} ∈ H := by
    have hEq : ({c, x} : Edge α) ∪ {b} =
        ({b, c, x} : Edge α) := by
      ext w
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    exact hEq.symm ▸ hBCX
  have hCX_Y : ({c, x} : Edge α) ∪ {y} ∈ H := by
    have hEq : ({c, x} : Edge α) ∪ {y} =
        ({c, x, y} : Edge α) := by
      ext w
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    exact hEq.symm ▸ hCXY
  exact Ζia hH (Ne.symm hyb)
    hac hza hzc hxa hxc hbOut hyOut
    hAZ_B hAZ_Y hCX_B hCX_Y
theorem Ζqu
    {H : Family α} {V : Edge α} {a b c x y z : α}
    (hH : Admissible H) (hUniform : Uniform 3 H)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hAC : (x, z) ∈ (Ζj H V a b c).ac)
    (hBC : (y, z) ∈ (Ζj H V a b c).bc) :
    x = y := by
  obtain ⟨hxA, hzC, hBXZ⟩ := Ζcy.mp hAC
  obtain ⟨hyB, _, hAYZ⟩ := Ζhq.mp hBC
  obtain ⟨_, hxa, hxb, hxc, hBCX⟩ := Ζcd.mp hxA
  obtain ⟨_, hya, hyb, hyc, hACY⟩ := Ζbi.mp hyB
  obtain ⟨_, hza, hzb, hzc, _⟩ := Ζdf.mp hzC
  have hxz : x ≠ z :=
    Ζce hUniform hBXZ hxb.symm
  have hyz : y ≠ z :=
    Ζce hUniform hAYZ hya.symm
  have hcOut : c ∉ ({b, a, x, y} : Edge α) := by
    simp [Ne.symm hbc, Ne.symm hac, Ne.symm hxc, Ne.symm hyc]
  have hzOut : z ∉ ({b, a, x, y} : Edge α) := by
    simp [hzb, hza, Ne.symm hxz, Ne.symm hyz]
  have hBX_C : ({b, x} : Edge α) ∪ {c} ∈ H := by
    have hEq : ({b, x} : Edge α) ∪ {c} =
        ({b, c, x} : Edge α) := by
      ext w
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    exact hEq.symm ▸ hBCX
  have hBX_Z : ({b, x} : Edge α) ∪ {z} ∈ H := by
    have hEq : ({b, x} : Edge α) ∪ {z} =
        ({b, x, z} : Edge α) := by
      ext w
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    exact hEq.symm ▸ hBXZ
  have hAY_C : ({a, y} : Edge α) ∪ {c} ∈ H := by
    have hEq : ({a, y} : Edge α) ∪ {c} =
        ({a, c, y} : Edge α) := by
      ext w
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    exact hEq.symm ▸ hACY
  have hAY_Z : ({a, y} : Edge α) ∪ {z} ∈ H := by
    have hEq : ({a, y} : Edge α) ∪ {z} =
        ({a, y, z} : Edge α) := by
      ext w
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    exact hEq.symm ▸ hAYZ
  exact Ζia hH (Ne.symm hzc)
    hab.symm hxb hxa hyb hya hcOut hzOut
    hBX_C hBX_Z hAY_C hAY_Z
private theorem Ζiw
    (G₁ G₂ : Finset (α × α)) (B C : Edge α) (x : α)
    (h₁ : 0 < Ζi G₁ B x)
    (h₂ : 0 < Ζi G₂ C x)
    (hCross : ∀ y z, (x, y) ∈ G₁ → (x, z) ∈ G₂ → y = z) :
    Ζi G₁ B x = 1 ∧
      Ζi G₂ C x = 1 := by
  change 0 < (B.filter fun y => (x, y) ∈ G₁).card at h₁
  change 0 < (C.filter fun z => (x, z) ∈ G₂).card at h₂
  obtain ⟨y, hy⟩ := Finset.card_pos.mp h₁
  obtain ⟨z, hz⟩ := Finset.card_pos.mp h₂
  have hEdge₁ : (x, y) ∈ G₁ := (Finset.mem_filter.mp hy).2
  have hEdge₂ : (x, z) ∈ G₂ := (Finset.mem_filter.mp hz).2
  have hSub₁ : B.filter (fun y' => (x, y') ∈ G₁) ⊆
      ({z} : Edge α) := by
    intro y' hy'
    exact Finset.mem_singleton.mpr
      (hCross y' z (Finset.mem_filter.mp hy').2 hEdge₂)
  have hSub₂ : C.filter (fun z' => (x, z') ∈ G₂) ⊆
      ({y} : Edge α) := by
    intro z' hz'
    exact Finset.mem_singleton.mpr
      (hCross y z' hEdge₁ (Finset.mem_filter.mp hz').2).symm
  have hLe₁ : (B.filter fun y' => (x, y') ∈ G₁).card ≤ 1 :=
    (Finset.card_le_card hSub₁).trans (by simp)
  have hLe₂ : (C.filter fun z' => (x, z') ∈ G₂).card ≤ 1 :=
    (Finset.card_le_card hSub₂).trans (by simp)
  change (B.filter fun y' => (x, y') ∈ G₁).card = 1 ∧
    (C.filter fun z' => (x, z') ∈ G₂).card = 1
  constructor <;> omega
theorem Ζtx
    {H : Family α} {V : Edge α} {a b c y : α}
    (hH : Admissible H) (hUniform : Uniform 3 H)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hABpos : 0 < Ζf
      (Ζj H V a b c).ab
      (Ζn H V a b c) y)
    (hBCpos : 0 < Ζi
      (Ζj H V a b c).bc
      (Ζae H V a b c) y) :
    Ζf (Ζj H V a b c).ab
        (Ζn H V a b c) y = 1 ∧
      Ζi (Ζj H V a b c).bc
        (Ζae H V a b c) y = 1 := by
  let G := Ζj H V a b c
  let A := Ζn H V a b c
  let C := Ζae H V a b c
  have hFlipPos : 0 < Ζi (Ζcn G.ab) A y := by
    rw [Ζdt]
    exact hABpos
  have hCross : ∀ z x,
      (y, z) ∈ G.bc →
      (y, x) ∈ Ζcn G.ab → z = x := by
    intro z x hBC hFlip
    have hAB : (x, y) ∈ G.ab :=
      (Ζfs G.ab x y).mp hFlip
    exact Ζqt
      hH hUniform hab hac hbc hAB hBC
  have hPair := Ζiw
    G.bc (Ζcn G.ab) C A y hBCpos hFlipPos hCross
  rw [Ζdt] at hPair
  exact ⟨hPair.2, hPair.1⟩
theorem Ζty
    {H : Family α} {V : Edge α} {a b c z : α}
    (hH : Admissible H) (hUniform : Uniform 3 H)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hACpos : 0 < Ζf
      (Ζj H V a b c).ac
      (Ζn H V a b c) z)
    (hBCpos : 0 < Ζf
      (Ζj H V a b c).bc
      (Ζu H V a b c) z) :
    Ζf (Ζj H V a b c).ac
        (Ζn H V a b c) z = 1 ∧
      Ζf (Ζj H V a b c).bc
        (Ζu H V a b c) z = 1 := by
  let G := Ζj H V a b c
  let A := Ζn H V a b c
  let B := Ζu H V a b c
  have hFlipAC : 0 < Ζi (Ζcn G.ac) A z := by
    rw [Ζdt]
    exact hACpos
  have hFlipBC : 0 < Ζi (Ζcn G.bc) B z := by
    rw [Ζdt]
    exact hBCpos
  have hCross : ∀ x y,
      (z, x) ∈ Ζcn G.ac →
      (z, y) ∈ Ζcn G.bc → x = y := by
    intro x y hFlipACEdge hFlipBCEdge
    have hAC : (x, z) ∈ G.ac :=
      (Ζfs G.ac x z).mp hFlipACEdge
    have hBC : (y, z) ∈ G.bc :=
      (Ζfs G.bc y z).mp hFlipBCEdge
    exact Ζqu
      hH hUniform hab hac hbc hAC hBC
  have hPair := Ζiw
    (Ζcn G.ac) (Ζcn G.bc)
    A B z hFlipAC hFlipBC hCross
  rw [Ζdt, Ζdt] at hPair
  exact hPair
theorem Ζdc
    {H : Family α} {V : Edge α} {a b c : α}
    (hH : Admissible H) (hUniform : Uniform 3 H)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Ζz (Ζj H V a b c)
      (Ζn H V a b c)
      (Ζu H V a b c)
      (Ζae H V a b c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx hAB hAC
    exact Ζtw hH hUniform hab hac hbc hAB hAC
  · intro y hy hAB hBC
    exact Ζtx hH hUniform hab hac hbc hAB hBC
  · intro z hz hAC hBC
    exact Ζty hH hUniform hab hac hbc hAC hBC
theorem Ζvi
    {H : Family α} {V : Edge α} {a b c : α}
    (hH : Admissible H) (hUniform : Uniform 3 H)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Ζbm
      (Ζj H V a b c)
      (Ζn H V a b c)
      (Ζu H V a b c)
      (Ζae H V a b c) :=
  Ζos
    (Ζj H V a b c)
    (Ζn H V a b c)
    (Ζu H V a b c)
    (Ζae H V a b c)
    (Ζdc
      hH hUniform hab hac hbc)
theorem Ζrv
    {H : Family α} {V : Edge α} {a b c x : α}
    (hUniform : Uniform 3 H)
    (hground : ∀ E ∈ H, E ⊆ V)
    (hab : a ≠ b) (hbc : b ≠ c)
    (hE : ({a, b, c} : Edge α) ∈ H)
    (hxA : x ∈ Ζn H V a b c) :
    Ζm H V c a x =
      insert b ((Ζu H V a b c).filter fun y =>
        (x, y) ∈ (Ζj H V a b c).ab) := by
  obtain ⟨_, _, hxb, hxc, hBCX⟩ := Ζcd.mp hxA
  have hbV : b ∈ V := hground _ hE (by simp)
  have hbRoot : b ∈ Ζm H V c a x := by
    apply Finset.mem_filter.mpr
    refine ⟨hbV, hbc, Ne.symm hab, Ne.symm hxb, ?_, ?_⟩
    · have hEq : ({a, b} : Edge α) ∪ {c} =
          ({a, b, c} : Edge α) := by
        ext w
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        tauto
      exact hEq.symm ▸ hE
    · have hEq : ({x, b} : Edge α) ∪ {c} =
          ({b, c, x} : Edge α) := by
        ext w
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        tauto
      exact hEq.symm ▸ hBCX
  ext t
  constructor
  · intro htRoot
    by_cases htb : t = b
    · subst t
      exact Finset.mem_insert_self b _
    · obtain ⟨htV, htc, hta, htx, hACT, hXCT⟩ :=
        Finset.mem_filter.mp htRoot
      have hACY : ({a, c, t} : Edge α) ∈ H := by
        have hEq : ({a, t} : Edge α) ∪ {c} =
            ({a, c, t} : Edge α) := by
          ext w
          simp only [Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton]
          tauto
        exact hEq ▸ hACT
      have hCXT : ({c, x, t} : Edge α) ∈ H := by
        have hEq : ({x, t} : Edge α) ∪ {c} =
            ({c, x, t} : Edge α) := by
          ext w
          simp only [Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton]
          tauto
        exact hEq ▸ hXCT
      have htB : t ∈ Ζu H V a b c :=
        Ζbi.mpr ⟨htV, hta, htb, htc, hACY⟩
      have hAB : (x, t) ∈ (Ζj H V a b c).ab :=
        Ζcc.mpr ⟨hxA, htB, hCXT⟩
      exact Finset.mem_insert.mpr
        (Or.inr (Finset.mem_filter.mpr ⟨htB, hAB⟩))
  · intro ht
    rcases Finset.mem_insert.mp ht with htb | htTail
    · exact htb ▸ hbRoot
    · obtain ⟨htB, hAB⟩ := Finset.mem_filter.mp htTail
      obtain ⟨htV, hta, _, htc, hACT⟩ := Ζbi.mp htB
      have hCXT : ({c, x, t} : Edge α) ∈ H :=
        (Ζcc.mp hAB).2.2
      have hxt : x ≠ t :=
        Ζce hUniform hCXT hxc.symm
      apply Finset.mem_filter.mpr
      refine ⟨htV, htc, hta, hxt.symm, ?_, ?_⟩
      · have hEq : ({a, t} : Edge α) ∪ {c} =
            ({a, c, t} : Edge α) := by
          ext w
          simp only [Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton]
          tauto
        exact hEq.symm ▸ hACT
      · have hEq : ({x, t} : Edge α) ∪ {c} =
            ({c, x, t} : Edge α) := by
          ext w
          simp only [Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton]
          tauto
        exact hEq.symm ▸ hCXT
theorem Ζri
    {H : Family α} {V : Edge α} {a b c y : α}
    (hUniform : Uniform 3 H)
    (hground : ∀ E ∈ H, E ⊆ V)
    (hab : a ≠ b) (hac : a ≠ c)
    (hE : ({a, b, c} : Edge α) ∈ H)
    (hyB : y ∈ Ζu H V a b c) :
    Ζm H V c b y =
      insert a ((Ζn H V a b c).filter fun x =>
        (x, y) ∈ (Ζj H V a b c).ab) := by
  obtain ⟨_, hya, _, hyc, hACY⟩ := Ζbi.mp hyB
  have haV : a ∈ V := hground _ hE (by simp)
  have haRoot : a ∈ Ζm H V c b y := by
    apply Finset.mem_filter.mpr
    refine ⟨haV, hac, hab, Ne.symm hya, ?_, ?_⟩
    · have hEq : ({b, a} : Edge α) ∪ {c} =
          ({a, b, c} : Edge α) := by
        ext w
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        tauto
      exact hEq.symm ▸ hE
    · have hEq : ({y, a} : Edge α) ∪ {c} =
          ({a, c, y} : Edge α) := by
        ext w
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        tauto
      exact hEq.symm ▸ hACY
  ext t
  constructor
  · intro htRoot
    by_cases hta : t = a
    · subst t
      exact Finset.mem_insert_self a _
    · obtain ⟨htV, htc, htb, hty, hBCT, hYCT⟩ :=
        Finset.mem_filter.mp htRoot
      have hBCX : ({b, c, t} : Edge α) ∈ H := by
        have hEq : ({b, t} : Edge α) ∪ {c} =
            ({b, c, t} : Edge α) := by
          ext w
          simp only [Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton]
          tauto
        exact hEq ▸ hBCT
      have hCXT : ({c, t, y} : Edge α) ∈ H := by
        have hEq : ({y, t} : Edge α) ∪ {c} =
            ({c, t, y} : Edge α) := by
          ext w
          simp only [Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton]
          tauto
        exact hEq ▸ hYCT
      have htA : t ∈ Ζn H V a b c :=
        Ζcd.mpr ⟨htV, hta, htb, htc, hBCX⟩
      have hAB : (t, y) ∈ (Ζj H V a b c).ab :=
        Ζcc.mpr ⟨htA, hyB, hCXT⟩
      exact Finset.mem_insert.mpr
        (Or.inr (Finset.mem_filter.mpr ⟨htA, hAB⟩))
  · intro ht
    rcases Finset.mem_insert.mp ht with hta | htTail
    · exact hta ▸ haRoot
    · obtain ⟨htA, hAB⟩ := Finset.mem_filter.mp htTail
      obtain ⟨htV, _, htb, htc, hBCT⟩ := Ζcd.mp htA
      have hCTY : ({c, t, y} : Edge α) ∈ H :=
        (Ζcc.mp hAB).2.2
      have hty : t ≠ y :=
        Ζce hUniform hCTY (Ne.symm htc)
      apply Finset.mem_filter.mpr
      refine ⟨htV, htc, htb, hty, ?_, ?_⟩
      · have hEq : ({b, t} : Edge α) ∪ {c} =
            ({b, c, t} : Edge α) := by
          ext w
          simp only [Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton]
          tauto
        exact hEq.symm ▸ hBCT
      · have hEq : ({y, t} : Edge α) ∪ {c} =
            ({c, t, y} : Edge α) := by
          ext w
          simp only [Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton]
          tauto
        exact hEq.symm ▸ hCTY
theorem Ζnn
    {H : Family α} {V : Edge α} {a b c x : α}
    (hUniform : Uniform 3 H)
    (hground : ∀ E ∈ H, E ⊆ V)
    (hab : a ≠ b) (hbc : b ≠ c)
    (hE : ({a, b, c} : Edge α) ∈ H)
    (hxA : x ∈ Ζn H V a b c) :
    Ζg (Ζm H V c a x).card =
      Ζl (Ζi
        (Ζj H V a b c).ab
        (Ζu H V a b c) x) := by
  rw [Ζrv hUniform hground hab hbc hE hxA]
  have hbNot : b ∉
      (Ζu H V a b c).filter
        (fun y => (x, y) ∈ (Ζj H V a b c).ab) := by
    intro hb
    have hbPart := (Finset.mem_filter.mp hb).1
    obtain ⟨_, _, hbb, _, _⟩ := Ζbi.mp hbPart
    exact hbb rfl
  rw [Finset.card_insert_of_notMem hbNot]
  rfl
theorem Ζmy
    {H : Family α} {V : Edge α} {a b c y : α}
    (hUniform : Uniform 3 H)
    (hground : ∀ E ∈ H, E ⊆ V)
    (hab : a ≠ b) (hac : a ≠ c)
    (hE : ({a, b, c} : Edge α) ∈ H)
    (hyB : y ∈ Ζu H V a b c) :
    Ζg (Ζm H V c b y).card =
      Ζl (Ζf
        (Ζj H V a b c).ab
        (Ζn H V a b c) y) := by
  rw [Ζri hUniform hground hab hac hE hyB]
  have haNot : a ∉
      (Ζn H V a b c).filter
        (fun x => (x, y) ∈ (Ζj H V a b c).ab) := by
    intro ha
    have haPart := (Finset.mem_filter.mp ha).1
    obtain ⟨_, haa, _, _, _⟩ := Ζcd.mp haPart
    exact haa rfl
  rw [Finset.card_insert_of_notMem haNot]
  rfl
theorem Ζix
    (H : Family α) (V : Edge α) (a b c : α) :
    (Ζk H V c b).erase a =
      Ζn H V a b c := by
  change (Ζb H V ({c, b} : Edge α)).erase a = _
  have hPair : ({c, b} : Edge α) = ({b, c} : Edge α) := by
    ext w
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [hPair]
  exact (Ζap H V a b c).symm
theorem Ζim
    (H : Family α) (V : Edge α) (a b c : α) :
    (Ζk H V c a).erase b =
      Ζu H V a b c := by
  change (Ζb H V ({c, a} : Edge α)).erase b = _
  have hPair : ({c, a} : Edge α) = ({a, c} : Edge α) := by
    ext w
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [hPair]
  exact (Ζbd H V a b c).symm
theorem Ζqc
    {H : Family α} {V : Edge α} {a b c : α}
    (hground : ∀ E ∈ H, E ⊆ V)
    (hab : a ≠ b) (hac : a ≠ c)
    (hE : ({a, b, c} : Edge α) ∈ H) :
    (Ζk H V c b).card =
      (Ζn H V a b c).card + 1 := by
  have haV : a ∈ V := hground _ hE (by simp)
  have haRoot : a ∈ Ζk H V c b := by
    apply Finset.mem_filter.mpr
    refine ⟨haV, ?_, ?_⟩
    · simp [hac, hab]
    · have hEq : ({c, b} : Edge α) ∪ {a} =
          ({a, b, c} : Edge α) := by
        ext w
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        tauto
      exact hEq.symm ▸ hE
  have hCard := Finset.card_erase_add_one haRoot
  rw [Ζix] at hCard
  exact hCard.symm
theorem Ζpi
    {H : Family α} {V : Edge α} {a b c : α}
    (hground : ∀ E ∈ H, E ⊆ V)
    (hab : a ≠ b) (hbc : b ≠ c)
    (hE : ({a, b, c} : Edge α) ∈ H) :
    (Ζk H V c a).card =
      (Ζu H V a b c).card + 1 := by
  have hbV : b ∈ V := hground _ hE (by simp)
  have hbRoot : b ∈ Ζk H V c a := by
    apply Finset.mem_filter.mpr
    refine ⟨hbV, ?_, ?_⟩
    · simp [hab.symm, hbc]
    · have hEq : ({c, a} : Edge α) ∪ {b} =
          ({a, b, c} : Edge α) := by
        ext w
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        tauto
      exact hEq.symm ▸ hE
  have hCard := Finset.card_erase_add_one hbRoot
  rw [Ζim] at hCard
  exact hCard.symm
theorem Ζeb
    {H : Family α} {V : Edge α} {a b c : α}
    (hUniform : Uniform 3 H)
    (hground : ∀ E ∈ H, E ⊆ V)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hE : ({a, b, c} : Edge α) ∈ H) :
    Ζo H V c a b =
      Ζd (Ζj H V a b c).ab
        (Ζn H V a b c)
        (Ζu H V a b c) -
      Ζa (Ζn H V a b c).card -
      Ζa (Ζu H V a b c).card := by
  let A := Ζn H V a b c
  let B := Ζu H V a b c
  let G := Ζj H V a b c
  have hLeftSum :
      (∑ x ∈ A,
        Ζg (Ζm H V c a x).card) =
      ∑ x ∈ A, Ζl (Ζi G.ab B x) := by
    apply Finset.sum_congr rfl
    intro x hx
    exact Ζnn
      hUniform hground hab hbc hE hx
  have hRightSum :
      (∑ y ∈ B,
        Ζg (Ζm H V c b y).card) =
      ∑ y ∈ B, Ζl (Ζf G.ab A y) := by
    apply Finset.sum_congr rfl
    intro y hy
    exact Ζmy
      hUniform hground hab hac hE hy
  have hBudgetA : Ζal (Ζk H V c b).card =
      Ζa A.card := by
    rw [Ζqc hground hab hac hE]
    exact (Ζew A.card).symm
  have hBudgetB : Ζal (Ζk H V c a).card =
      Ζa B.card := by
    rw [Ζpi hground hab hbc hE]
    exact (Ζew B.card).symm
  unfold Ζo Ζd
  rw [Ζix,
    Ζim,
    hLeftSum, hRightSum, hBudgetA, hBudgetB]
  ring
private theorem Ζrq
    (H : Family α) (V : Edge α) (a b c : α) :
    Ζn H V a c b = Ζn H V a b c := by
  rw [Ζap,
    Ζap]
  have hPair : ({c, b} : Edge α) = ({b, c} : Edge α) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [hPair]
private theorem Ζqv
    (H : Family α) (V : Edge α) (a b c : α) :
    Ζu H V a c b = Ζae H V a b c := by
  rw [Ζbd,
    Ζcg]
private theorem Ζul
    (H : Family α) (V : Edge α) (a b c : α) :
    (Ζj H V a c b).ab =
      (Ζj H V a b c).ac := by
  ext p
  rcases p with ⟨x, z⟩
  rw [Ζcc, Ζcy,
    Ζrq H V a b c,
    Ζqv H V a b c]
private theorem Ζqw
    (H : Family α) (V : Edge α) (a b c : α) :
    Ζn H V b c a = Ζu H V a b c := by
  rw [Ζap,
    Ζbd]
  have hPair : ({c, a} : Edge α) = ({a, c} : Edge α) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [hPair]
private theorem Ζqx
    (H : Family α) (V : Edge α) (a b c : α) :
    Ζu H V b c a = Ζae H V a b c := by
  rw [Ζbd,
    Ζcg]
  have hPair : ({b, a} : Edge α) = ({a, b} : Edge α) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [hPair]
private theorem Ζum
    (H : Family α) (V : Edge α) (a b c : α) :
    (Ζj H V b c a).ab =
      (Ζj H V a b c).bc := by
  ext p
  rcases p with ⟨y, z⟩
  rw [Ζcc, Ζhq,
    Ζqw H V a b c,
    Ζqx H V a b c]
theorem Ζhr
    {H : Family α} {V : Edge α} {a b c : α}
    (hUniform : Uniform 3 H)
    (hground : ∀ E ∈ H, E ⊆ V)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hE : ({a, b, c} : Edge α) ∈ H) :
    Ζo H V b a c =
      Ζd (Ζj H V a b c).ac
        (Ζn H V a b c)
        (Ζae H V a b c) -
      Ζa (Ζn H V a b c).card -
      Ζa (Ζae H V a b c).card := by
  have hPerm : ({a, c, b} : Edge α) ∈ H := by
    have hEq : ({a, c, b} : Edge α) = ({a, b, c} : Edge α) := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    exact hEq.symm ▸ hE
  have hAB := Ζeb
    hUniform hground hac hab hbc.symm hPerm
  rw [Ζrq H V a b c,
    Ζqv H V a b c,
    Ζul H V a b c] at hAB
  exact hAB
theorem Ζhs
    {H : Family α} {V : Edge α} {a b c : α}
    (hUniform : Uniform 3 H)
    (hground : ∀ E ∈ H, E ⊆ V)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hE : ({a, b, c} : Edge α) ∈ H) :
    Ζo H V a b c =
      Ζd (Ζj H V a b c).bc
        (Ζu H V a b c)
        (Ζae H V a b c) -
      Ζa (Ζu H V a b c).card -
      Ζa (Ζae H V a b c).card := by
  have hPerm : ({b, c, a} : Edge α) ∈ H := by
    have hEq : ({b, c, a} : Edge α) = ({a, b, c} : Edge α) := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    exact hEq.symm ▸ hE
  have hAB := Ζeb
    hUniform hground hbc hab.symm hac.symm hPerm
  rw [Ζqw H V a b c,
    Ζqx H V a b c,
    Ζum H V a b c] at hAB
  exact hAB
theorem Ζqd
    {H : Family α} {V : Edge α} {a b c : α}
    (hH : Admissible H) (hUniform : Uniform 3 H)
    (hground : ∀ E ∈ H, E ⊆ V)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hE : ({a, b, c} : Edge α) ∈ H) :
    Ζa (Ζn H V a b c).card +
        Ζa (Ζu H V a b c).card +
        Ζa (Ζae H V a b c).card ≤
      Ζbx H V c a b +
        Ζbx H V b a c +
        Ζbx H V a b c := by
  have hPay := Ζvi
    (V := V) (a := a) (b := b) (c := c)
    hH hUniform hab hac hbc
  have hAB := Ζeb
    hUniform hground hab hac hbc hE
  have hAC := Ζhr
    hUniform hground hab hac hbc hE
  have hBC := Ζhs
    hUniform hground hab hac hbc hE
  unfold Ζbm Ζy at hPay
  unfold Ζbx
  rw [hAB, hAC, hBC]
  convert hPay using 1
  ring_nf
end ActualTripartite
end JSP523.Rank3
end
section
namespace JSP523.Rank3
private theorem Ζvl (r : ℚ) (hr : 3 ≤ r) :
    (r - 2) / (r + 1) +
      6 / ((2 * r - 1) * (2 * r)) +
      6 / (r * (r + 1)) ≤ 1 := by
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < r + 1 := by linarith
  have hr2 : 0 < 2 * r - 1 := by linarith
  have hpoly : 0 ≤ 2 * r * (r - 3) + 1 := by nlinarith
  have hBase : (r - 2) / (r + 1) + 6 / (r * (r + 1)) =
      1 - 3 * (r - 2) / (r * (r + 1)) := by
    field_simp [ne_of_gt hr0, ne_of_gt hr1]
    ring
  have hDen₁ : 0 < (2 * r - 1) * (2 * r) := by
    exact mul_pos hr2 (by linarith)
  have hDen₂ : 0 < r * (r + 1) := mul_pos hr0 hr1
  have hBound : 6 / ((2 * r - 1) * (2 * r)) ≤
      3 * (r - 2) / (r * (r + 1)) := by
    apply (div_le_div_iff₀ hDen₁ hDen₂).mpr
    nlinarith [mul_nonneg hr0.le hpoly]
  linarith only [hBase, hBound]
theorem Ζun
    (a r s : ℕ) (hr : 2 ≤ r) (hrs : r ≤ s)
    (ha : r + s ≤ a) :
    Ζl (r + 1) ≤
      (Ζa (a + 1) - Ζa a) -
      ((Ζl (r + 1) - Ζl r) +
        (Ζl (s + 1) - Ζl s)) := by
  have hs : 2 ≤ s := hr.trans hrs
  rw [Ζlb (by omega : 2 ≤ a),
    Ζmi hr,
    Ζmi hs,
    Ζfa (by omega : 2 ≤ r + 1)]
  push_cast
  have hrq : (3 : ℚ) ≤ (r : ℚ) + 1 := by exact_mod_cast (by omega : 3 ≤ r + 1)
  have hsrq : (r : ℚ) ≤ s := by exact_mod_cast hrs
  have harq : (r : ℚ) + s ≤ a := by exact_mod_cast ha
  let R : ℚ := (r : ℚ) + 1
  have hAden : 0 < ((a : ℚ) + 1) * ((a : ℚ) + 2) := by
    apply mul_pos <;> linarith
  have hRden : 0 < ((r : ℚ) + 1) * ((r : ℚ) + 2) := by
    apply mul_pos <;> linarith
  have hSden : 0 < ((s : ℚ) + 1) * ((s : ℚ) + 2) := by
    apply mul_pos <;> linarith
  have hAmin : (2 * R - 1) * (2 * R) ≤
      ((a : ℚ) + 1) * ((a : ℚ) + 2) := by
    dsimp [R]
    nlinarith [mul_nonneg (by linarith : 0 ≤ (a : ℚ) - 2 * (r : ℚ))
      (by linarith : 0 ≤ (a : ℚ) + 2 * (r : ℚ) + 3)]
  have hSmin : ((r : ℚ) + 1) * ((r : ℚ) + 2) ≤
      ((s : ℚ) + 1) * ((s : ℚ) + 2) := by nlinarith
  have hAminPos : 0 < (2 * R - 1) * (2 * R) := by
    apply mul_pos <;> dsimp [R] <;> linarith
  have hAfrac : 6 / (((a : ℚ) + 1) * ((a : ℚ) + 2)) ≤
      6 / ((2 * R - 1) * (2 * R)) := by
    apply (div_le_div_iff₀ hAden hAminPos).mpr
    nlinarith
  have hSfrac : 3 / (((s : ℚ) + 1) * ((s : ℚ) + 2)) ≤
      3 / (((r : ℚ) + 1) * ((r : ℚ) + 2)) := by
    apply (div_le_div_iff₀ hSden hRden).mpr
    nlinarith
  have hCore := Ζvl R hrq
  dsimp [R] at hCore hAfrac
  have hCore' : (((r : ℚ) - 1) / ((r : ℚ) + 2)) +
      6 / ((2 * ((r : ℚ) + 1) - 1) * (2 * ((r : ℚ) + 1))) +
      6 / (((r : ℚ) + 1) * ((r : ℚ) + 2)) ≤ 1 := by
    convert hCore using 1
    ring
  have hGoal : (((r : ℚ) - 1) / ((r : ℚ) + 2)) +
      6 / (((a : ℚ) + 1) * ((a : ℚ) + 2)) +
      3 / (((r : ℚ) + 1) * ((r : ℚ) + 2)) +
      3 / (((s : ℚ) + 1) * ((s : ℚ) + 2)) ≤ 1 := by
    have hHalf : 3 / (((r : ℚ) + 1) * ((r : ℚ) + 2)) +
        3 / (((s : ℚ) + 1) * ((s : ℚ) + 2)) ≤
        6 / (((r : ℚ) + 1) * ((r : ℚ) + 2)) := by
      calc
        _ ≤ 3 / (((r : ℚ) + 1) * ((r : ℚ) + 2)) +
            3 / (((r : ℚ) + 1) * ((r : ℚ) + 2)) :=
              (add_le_add_right hSfrac _)
        _ = _ := by ring
    calc
      _ ≤ (((r : ℚ) - 1) / ((r : ℚ) + 2)) +
          6 / (((a : ℚ) + 1) * ((a : ℚ) + 2)) +
          6 / (((r : ℚ) + 1) * ((r : ℚ) + 2)) := by
            convert add_le_add_left hHalf
              ((((r : ℚ) - 1) / ((r : ℚ) + 2)) +
                6 / (((a : ℚ) + 1) * ((a : ℚ) + 2))) using 1 <;> ring
      _ ≤ (((r : ℚ) - 1) / ((r : ℚ) + 2)) +
          6 / ((2 * ((r : ℚ) + 1) - 1) * (2 * ((r : ℚ) + 1))) +
          6 / (((r : ℚ) + 1) * ((r : ℚ) + 2)) := by
            convert add_le_add_right
              (add_le_add_left hAfrac (((r : ℚ) - 1) / ((r : ℚ) + 2)))
              (6 / (((r : ℚ) + 1) * ((r : ℚ) + 2))) using 1 <;> ring
      _ ≤ 1 := hCore'
  have hPhiEq : (((r : ℚ) + 1) - 2) / (((r : ℚ) + 1) + 1) =
      (((r : ℚ) - 1) / ((r : ℚ) + 2)) := by ring
  rw [hPhiEq]
  linarith only [hGoal]
def Ζci {α : Type*} [DecidableEq α]
    (G : Ζs α) (A B C : Finset α) : ℚ :=
  Ζy A.card B.card C.card
      (Ζd G.ab A B)
      (Ζd G.ac A C)
      (Ζd G.bc B C) -
    (Ζa A.card + Ζa B.card +
      Ζa C.card)
def Ζjn {α : Type*} [DecidableEq α]
    (G : Ζs α) (A B C : Finset α) : Prop :=
  Ζd G.ab A B ≤
      Ζa A.card + Ζa B.card ∧
  Ζd G.ac A C ≤
      Ζa A.card + Ζa C.card ∧
  Ζd G.bc B C ≤
      Ζa B.card + Ζa C.card
theorem Ζfm
    {α : Type*} [DecidableEq α]
    (G : Ζs α) (A B C : Finset α)
    (h : Ζjn G A B C) :
    Ζci G A B C =
      Ζa A.card + Ζa B.card +
        Ζa C.card -
      (Ζd G.ab A B +
        Ζd G.ac A C +
        Ζd G.bc B C) := by
  obtain ⟨hAB, hAC, hBC⟩ := h
  unfold Ζci Ζy
  rw [max_eq_left (sub_nonneg.mpr hAB),
    max_eq_left (sub_nonneg.mpr hAC),
    max_eq_left (sub_nonneg.mpr hBC)]
  ring
private theorem Ζfu
    {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (G₁ : Finset (α × β)) (G₂ : Finset (α × γ))
    (A : Finset α) (B : Finset β) (z : γ)
    (hTwo : 2 ≤ Ζf G₂ A z)
    (hLow : ∀ x ∈ A, (x, z) ∈ G₂ → Ζi G₁ B x ≤ 1) :
    Ζd G₁ A B ≤
      Ζa A.card + Ζa B.card := by
  by_contra h
  have hPositive : Ζa A.card + Ζa B.card <
      Ζd G₁ A B := lt_of_not_ge h
  have hOne : 1 < (A.filter (fun x => (x, z) ∈ G₂)).card := by
    dsimp [Ζf] at hTwo
    omega
  obtain ⟨x₁, hx₁, x₂, hx₂, hNe⟩ :=
    Finset.one_lt_card.mp hOne
  have hx₁A : x₁ ∈ A := (Finset.mem_filter.mp hx₁).1
  have hx₂A : x₂ ∈ A := (Finset.mem_filter.mp hx₂).1
  have hx₁G : (x₁, z) ∈ G₂ := (Finset.mem_filter.mp hx₁).2
  have hx₂G : (x₂, z) ∈ G₂ := (Finset.mem_filter.mp hx₂).2
  have hEq : (Sum.inl x₁ : Sum α β) = Sum.inl x₂ :=
    Ζdq G₁ A B hPositive
      hx₁A hx₂A (hLow x₁ hx₁A hx₁G)
      (hLow x₂ hx₂A hx₂G)
  exact hNe (Sum.inl.inj hEq)
theorem Ζhf
    {α : Type*} [DecidableEq α]
    (G : Ζs α) (A B C : Finset α)
    (y z : α)
    (hMixed : Ζz G A B C)
    (hy : y ∈ B) (hz : z ∈ C)
    (hyDegree : 2 ≤ Ζf G.ab A y)
    (hzDegree : 2 ≤ Ζf G.ac A z) :
    Ζjn G A B C := by
  have hAB : Ζd G.ab A B ≤
      Ζa A.card + Ζa B.card := by
    apply Ζfu
      G.ab G.ac A B z hzDegree
    intro x hxA hxAC
    have hPos : 0 < Ζi G.ac C x := by
      unfold Ζi
      exact Finset.card_pos.mpr
        ⟨z, Finset.mem_filter.mpr ⟨hz, hxAC⟩⟩
    exact Ζfo hMixed hxA hPos
  have hAC : Ζd G.ac A C ≤
      Ζa A.card + Ζa C.card := by
    apply Ζfu
      G.ac G.ab A C y hyDegree
    intro x hxA hxAB
    have hABPos : 0 < Ζi G.ab B x := by
      unfold Ζi
      exact Finset.card_pos.mpr
        ⟨y, Finset.mem_filter.mpr ⟨hy, hxAB⟩⟩
    by_cases hACZero : Ζi G.ac C x = 0
    · omega
    · exact (hMixed.1 x hxA hABPos
        (Nat.pos_of_ne_zero hACZero)).2.le
  have hYZero : Ζi G.bc C y = 0 := by
    by_contra hNonzero
    have hOne := (hMixed.2.1 y hy (by omega :
      0 < Ζf G.ab A y)
      (Nat.pos_of_ne_zero hNonzero)).1
    omega
  have hZZero : Ζf G.bc B z = 0 := by
    by_contra hNonzero
    have hOne := (hMixed.2.2 z hz (by omega :
      0 < Ζf G.ac A z)
      (Nat.pos_of_ne_zero hNonzero)).1
    omega
  have hBC := Ζgp
    G.bc B C hy hz (by omega : Ζi G.bc C y ≤ 1)
      (by omega : Ζf G.bc B z ≤ 1)
  exact ⟨hAB, hAC, hBC⟩
theorem Ζmz
    {α : Type*} [DecidableEq α]
    (G : Ζs α) (A B C : Finset α)
    (x y z : α) (r s : ℕ)
    (hMixed : Ζz G A B C)
    (hx : x ∈ A) (hy : y ∈ B) (hz : z ∈ C)
    (hAB : B.filter (fun t => (x, t) ∈ G.ab) = {y})
    (hAC : C.filter (fun t => (x, t) ∈ G.ac) = {z})
    (hrDegree : Ζf G.ab (A.erase x) y = r)
    (hsDegree : Ζf G.ac (A.erase x) z = s)
    (hr : 2 ≤ r) (hrs : r ≤ s)
    (hSize : r + s ≤ (A.erase x).card) :
    Ζl (r + 1) ≤ Ζci G A B C := by
  have hMixedOld : Ζz G (A.erase x) B C :=
    Ζdm G B C
      (Finset.erase_subset x A) hMixed
  have hABDegree := Ζbw
    G.ab A B x y hx hAB
  have hACDegree := Ζbw
    G.ac A C x z hx hAC
  have hCurrent : Ζjn G A B C :=
    Ζhf G A B C y z
      hMixed hy hz (by rw [hABDegree, hrDegree]; omega)
        (by rw [hACDegree, hsDegree]; omega)
  have hOld : Ζjn G (A.erase x) B C :=
    Ζhf G (A.erase x) B C y z
      hMixedOld hy hz (by rw [hrDegree]; omega)
        (by rw [hsDegree]; omega)
  have hOldPay := Ζos G (A.erase x) B C hMixedOld
  have hOldNonneg : 0 ≤ Ζci G (A.erase x) B C := by
    unfold Ζci
    exact sub_nonneg.mpr hOldPay
  have hABInc := Ζch
    G.ab A B x y hx hy hAB
  rw [hABDegree, hrDegree] at hABInc
  have hACInc := Ζch
    G.ac A C x z hx hz hAC
  rw [hACDegree, hsDegree] at hACInc
  have hCard : A.card = (A.erase x).card + 1 := by
    have h := Finset.card_erase_add_one hx
    omega
  have hGain := Ζun
    (A.erase x).card r s hr hrs hSize
  have hCurrentLinear := Ζfm
    G A B C hCurrent
  have hOldLinear := Ζfm
    G (A.erase x) B C hOld
  rw [hCard] at hCurrentLinear
  linarith only [hOldNonneg, hGain, hCurrentLinear,
    hOldLinear, hABInc, hACInc]
theorem Ζns
    {α : Type*} [DecidableEq α]
    (G : Ζs α) (A B C : Finset α) :
    Ζci (Ζev G) A C B =
      Ζci G A B C := by
  unfold Ζci
  simp only [Ζev, Ζcq]
  rw [Ζbj]
  ring
theorem Ζfv
    {α : Type*} [DecidableEq α]
    (G : Ζs α) (A B C : Finset α)
    (x y z : α) (r s : ℕ)
    (hMixed : Ζz G A B C)
    (hx : x ∈ A) (hy : y ∈ B) (hz : z ∈ C)
    (hAB : B.filter (fun t => (x, t) ∈ G.ab) = {y})
    (hAC : C.filter (fun t => (x, t) ∈ G.ac) = {z})
    (hrDegree : Ζf G.ab (A.erase x) y = r)
    (hsDegree : Ζf G.ac (A.erase x) z = s)
    (hr : 2 ≤ r) (hrs : r ≤ s)
    (hDisj : Disjoint
      ((A.erase x).filter (fun t => (t, y) ∈ G.ab))
      ((A.erase x).filter (fun t => (t, z) ∈ G.ac))) :
    Ζl (r + 1) ≤ Ζci G A B C := by
  have hSub :
      ((A.erase x).filter (fun t => (t, y) ∈ G.ab)) ∪
        ((A.erase x).filter (fun t => (t, z) ∈ G.ac)) ⊆
        A.erase x :=
    Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)
  have hCard := Finset.card_le_card hSub
  rw [Finset.card_union_of_disjoint hDisj] at hCard
  have hSize : r + s ≤ (A.erase x).card := by
    change Ζf G.ab (A.erase x) y +
      Ζf G.ac (A.erase x) z ≤ (A.erase x).card at hCard
    rw [hrDegree, hsDegree] at hCard
    exact hCard
  exact Ζmz
    G A B C x y z r s hMixed hx hy hz hAB hAC
      hrDegree hsDegree hr hrs hSize
theorem Ζtz
    {α : Type*} [DecidableEq α]
    (G : Ζs α) (A B C : Finset α)
    (x y z : α) (r s : ℕ)
    (hMixed : Ζz G A B C)
    (hx : x ∈ A) (hy : y ∈ B) (hz : z ∈ C)
    (hAB : B.filter (fun t => (x, t) ∈ G.ab) = {y})
    (hAC : C.filter (fun t => (x, t) ∈ G.ac) = {z})
    (hrDegree : Ζf G.ab (A.erase x) y = r)
    (hsDegree : Ζf G.ac (A.erase x) z = s)
    (hr : 2 ≤ r) (hs : 2 ≤ s)
    (hDisj : Disjoint
      ((A.erase x).filter (fun t => (t, y) ∈ G.ab))
      ((A.erase x).filter (fun t => (t, z) ∈ G.ac))) :
    min (Ζl (r + 1)) (Ζl (s + 1)) ≤
      Ζci G A B C := by
  by_cases hrs : r ≤ s
  · rw [min_eq_left (Ζdl (by omega : r + 1 ≤ s + 1))]
    exact Ζfv
      G A B C x y z r s hMixed hx hy hz hAB hAC
        hrDegree hsDegree hr hrs hDisj
  · have hsr : s ≤ r := by omega
    have hMixedSwap := Ζen G A B C hMixed
    have hSwap := Ζfv
      (Ζev G) A C B x z y s r hMixedSwap hx hz hy
        hAC hAB hsDegree hrDegree hs hsr hDisj.symm
    rw [Ζns] at hSwap
    rw [min_eq_right (Ζdl (by omega : s + 1 ≤ r + 1))]
    exact hSwap
end JSP523.Rank3
end
section
namespace JSP523.Rank3
variable {α : Type*} [DecidableEq α]
private theorem Ζnz
    (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b} : Edge α) ≠ {a, c} ∧
      ({a, b} : Edge α) ≠ {b, c} ∧
      ({a, c} : Edge α) ≠ {b, c} := by
  constructor
  · intro h
    have hb : b ∈ ({a, c} : Edge α) := by rw [← h]; simp
    simp [hab.symm, hbc] at hb
  constructor
  · intro h
    have ha : a ∈ ({b, c} : Edge α) := by rw [← h]; simp
    simp [hab, hac] at ha
  · intro h
    have ha : a ∈ ({b, c} : Edge α) := by rw [← h]; simp
    simp [hab, hac] at ha
private theorem Ζuw
    (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Edge α).powersetCard 2 =
      ({{a, b}, {a, c}, {b, c}} : Family α) := by
  classical
  have hSub :
      ({{a, b}, {a, c}, {b, c}} : Family α) ⊆
        ({a, b, c} : Edge α).powersetCard 2 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact Finset.mem_powersetCard.mpr
        ⟨by simp, Finset.card_pair hab⟩
    · exact Finset.mem_powersetCard.mpr
        ⟨by simp, Finset.card_pair hac⟩
    · exact Finset.mem_powersetCard.mpr
        ⟨by simp, Finset.card_pair hbc⟩
  have hTriple : ({a, b, c} : Edge α).card = 3 := by
    simp [hab, hac, hbc]
  obtain ⟨hABAC, hABBC, hACBC⟩ :=
    Ζnz a b c hab hac hbc
  have hRight :
      ({{a, b}, {a, c}, {b, c}} : Family α).card = 3 := by
    simp [hABAC, hABBC, hACBC]
  symm
  apply Finset.eq_of_subset_of_card_le hSub
  rw [hRight, Finset.card_powersetCard, hTriple]
  norm_num
private theorem Ζto
    (H : Family α) (V : Edge α) (z x y : α) :
    Ζbx H V z x y =
      Ζbx H V z y x := by
  unfold Ζbx
  rw [Ζfk]
private theorem Ζjz
    (H : Family α) (V : Edge α) (a b c : α)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Ζdv H V ({a, b, c} : Edge α) / 2 =
      Ζbx H V a b c +
        Ζbx H V b a c +
        Ζbx H V c a b := by
  have hEraseBC : (({a, b, c} : Edge α).erase b).erase c = {a} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxc, hxb, hxa | hxb' | hxc'⟩
      · exact hxa
      · exact False.elim (hxb hxb')
      · exact False.elim (hxc hxc')
    · intro hxa
      subst x
      exact ⟨hac, hab, Or.inl rfl⟩
  simp [Ζdv, hab, hac, hbc,
    Finset.sum_insert, hEraseBC, Ζto]
  ring_nf
private theorem Ζfb
    (H : Family α) (V p : Edge α) (x : α)
    (hx : x ∈ Ζb H V p) :
    Ζal (Ζb H V p).card =
      Ζa ((Ζb H V p).erase x).card := by
  have hCard := Finset.card_erase_add_one hx
  rw [show (Ζb H V p).card =
    ((Ζb H V p).erase x).card + 1 by omega]
  exact (Ζew _).symm
private theorem Ζrw
    (H : Family α) (V : Edge α) (a b c : α)
    (hground : ∀ E ∈ H, E ⊆ V)
    (hab : a ≠ b) (hac : a ≠ c)
    (hE : ({a, b, c} : Edge α) ∈ H) :
    Ζal
        (Ζb H V ({b, c} : Edge α)).card =
      Ζa (Ζn H V a b c).card := by
  have haV : a ∈ V := hground _ hE (by simp)
  have haComp : a ∈ Ζb H V ({b, c} : Edge α) := by
    apply Finset.mem_filter.mpr
    refine ⟨haV, ?_, ?_⟩
    · simp [hab, hac]
    · have hEq : ({b, c} : Edge α) ∪ {a} = {a, b, c} := by
        ext x
        simp only [Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton]
        tauto
      rw [hEq]
      exact hE
  have h := Ζfb
    H V ({b, c} : Edge α) a haComp
  rw [← Ζap H V a b c]
    at h
  exact h
private theorem Ζrx
    (H : Family α) (V : Edge α) (a b c : α)
    (hground : ∀ E ∈ H, E ⊆ V)
    (hab : a ≠ b) (hbc : b ≠ c)
    (hE : ({a, b, c} : Edge α) ∈ H) :
    Ζal
        (Ζb H V ({a, c} : Edge α)).card =
      Ζa (Ζu H V a b c).card := by
  have hbV : b ∈ V := hground _ hE (by simp)
  have hbComp : b ∈ Ζb H V ({a, c} : Edge α) := by
    apply Finset.mem_filter.mpr
    refine ⟨hbV, ?_, ?_⟩
    · simp [hab.symm, hbc]
    · have hEq : ({a, c} : Edge α) ∪ {b} = {a, b, c} := by
        ext x
        simp only [Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton]
        tauto
      rw [hEq]
      exact hE
  have h := Ζfb
    H V ({a, c} : Edge α) b hbComp
  rw [← Ζbd H V a b c]
    at h
  exact h
private theorem Ζry
    (H : Family α) (V : Edge α) (a b c : α)
    (hground : ∀ E ∈ H, E ⊆ V)
    (hac : a ≠ c) (hbc : b ≠ c)
    (hE : ({a, b, c} : Edge α) ∈ H) :
    Ζal
        (Ζb H V ({a, b} : Edge α)).card =
      Ζa (Ζae H V a b c).card := by
  have hcV : c ∈ V := hground _ hE (by simp)
  have hcComp : c ∈ Ζb H V ({a, b} : Edge α) := by
    apply Finset.mem_filter.mpr
    refine ⟨hcV, ?_, ?_⟩
    · simp [hac.symm, hbc.symm]
    · have hEq : ({a, b} : Edge α) ∪ {c} = {a, b, c} := by
        ext x
        simp only [Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton]
        tauto
      rw [hEq]
      exact hE
  have h := Ζfb
    H V ({a, b} : Edge α) c hcComp
  rw [← Ζcg H V a b c]
    at h
  exact h
private theorem Ζgw
    (H : Family α) (V : Edge α) (a b c : α)
    (hground : ∀ E ∈ H, E ⊆ V)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hE : ({a, b, c} : Edge α) ∈ H) :
    (∑ p ∈ ({a, b, c} : Edge α).powersetCard 2,
      Ζal (Ζb H V p).card) =
      Ζa (Ζn H V a b c).card +
        Ζa (Ζu H V a b c).card +
        Ζa (Ζae H V a b c).card := by
  rw [Ζuw a b c hab hac hbc]
  obtain ⟨hABAC, hABBC, hACBC⟩ :=
    Ζnz a b c hab hac hbc
  have hAB :
      Ζal
          (Ζb H V ({a, b} : Edge α)).card =
        Ζa (Ζae H V a b c).card :=
    Ζry H V a b c hground hac hbc hE
  have hAC :
      Ζal
          (Ζb H V ({a, c} : Edge α)).card =
        Ζa (Ζu H V a b c).card :=
    Ζrx H V a b c hground hab hbc hE
  have hBC :
      Ζal
          (Ζb H V ({b, c} : Edge α)).card =
        Ζa (Ζn H V a b c).card :=
    Ζrw H V a b c hground hab hac hE
  simp [hABAC, hABBC, hACBC, hAB, hAC, hBC]
  ring
theorem Ζot
    {H : Family α} {V : Edge α} {a b c : α}
    (hUniform : Uniform 3 H)
    (hground : ∀ E ∈ H, E ⊆ V)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hE : ({a, b, c} : Edge α) ∈ H) :
    Ζax H V ({a, b, c} : Edge α) =
      Ζci (Ζj H V a b c)
        (Ζn H V a b c)
        (Ζu H V a b c)
        (Ζae H V a b c) := by
  have hOrient := Ζjz
    H V a b c hab hac hbc
  have hBudget := Ζgw
    H V a b c hground hab hac hbc hE
  have hAB := Ζeb
    hUniform hground hab hac hbc hE
  have hAC := Ζhr
    hUniform hground hab hac hbc hE
  have hBC := Ζhs
    hUniform hground hab hac hbc hE
  unfold Ζax Ζci
  rw [hOrient, hBudget]
  unfold Ζbx
  rw [hAB, hAC, hBC]
  unfold Ζy
  ring_nf
theorem Ζna
    {H : Family α} {V : Edge α} {a b c x y z : α}
    {r s : ℕ}
    (hH : Admissible H) (hUniform : Uniform 3 H)
    (hground : ∀ E ∈ H, E ⊆ V)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hE : ({a, b, c} : Edge α) ∈ H)
    (hx : x ∈ Ζn H V a b c)
    (hy : y ∈ Ζu H V a b c)
    (hz : z ∈ Ζae H V a b c)
    (hAB : (Ζu H V a b c).filter
      (fun t => (x, t) ∈ (Ζj H V a b c).ab) = {y})
    (hAC : (Ζae H V a b c).filter
      (fun t => (x, t) ∈ (Ζj H V a b c).ac) = {z})
    (hrDegree : Ζf (Ζj H V a b c).ab
      ((Ζn H V a b c).erase x) y = r)
    (hsDegree : Ζf (Ζj H V a b c).ac
      ((Ζn H V a b c).erase x) z = s)
    (hr : 2 ≤ r) (hs : 2 ≤ s)
    (hDisj : Disjoint
      (((Ζn H V a b c).erase x).filter
        (fun t => (t, y) ∈ (Ζj H V a b c).ab))
      (((Ζn H V a b c).erase x).filter
        (fun t => (t, z) ∈ (Ζj H V a b c).ac))) :
    min (Ζl (r + 1)) (Ζl (s + 1)) ≤
      Ζax H V ({a, b, c} : Edge α) := by
  rw [Ζot hUniform hground
    hab hac hbc hE]
  exact Ζtz
    (Ζj H V a b c)
    (Ζn H V a b c)
    (Ζu H V a b c)
    (Ζae H V a b c)
    x y z r s
    (Ζdc
      hH hUniform hab hac hbc)
    hx hy hz hAB hAC hrDegree hsDegree hr hs hDisj
theorem Ζkk
    {H : Family α} {V : Edge α} {a b c : α}
    (hH : Admissible H) (hUniform : Uniform 3 H)
    (hground : ∀ E ∈ H, E ⊆ V)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hE : ({a, b, c} : Edge α) ∈ H) :
    0 ≤ Ζax H V ({a, b, c} : Edge α) := by
  have hPay := Ζqd
    hH hUniform hground hab hac hbc hE
  have hOrient := Ζjz
    H V a b c hab hac hbc
  have hBudget := Ζgw
    H V a b c hground hab hac hbc hE
  unfold Ζax
  rw [hOrient, hBudget]
  linarith
theorem Ζua
    {H : Family α} {V : Edge α}
    (hH : Admissible H) (hUniform : Uniform 3 H)
    (hground : ∀ E ∈ H, E ⊆ V)
    {E : Edge α} (hE : E ∈ H) :
    0 ≤ Ζax H V E := by
  obtain ⟨a, b, c, hab, hac, hbc, hEq⟩ :=
    Finset.card_eq_three.mp (hUniform hE)
  rw [hEq]
  exact Ζkk
    hH hUniform hground hab hac hbc (hEq ▸ hE)
end JSP523.Rank3
end
section
namespace JSP523.Rank3
theorem Ζrj
    (h₁ h₂ : ℕ) (hh₁ : h₁ ≤ 2) (hh₂ : h₂ ≤ 2) :
    (h₁ : ℚ) * (2 - 2 * (h₂ : ℚ) / 3) +
      (h₂ : ℚ) * (2 - 2 * (h₁ : ℚ) / 3) ≤ 4 := by
  interval_cases h₁ <;> interval_cases h₂ <;> norm_num
theorem Ζsz
    (a b c d : ℚ)
    (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b) (hc₀ : 0 ≤ c) (hd₀ : 0 ≤ d)
    (ha₁ : a ≤ 1) (hb₁ : b ≤ 1) (hc₁ : c ≤ 1) (hd₁ : d ≤ 1) :
    max (a + b + c + d - 2) 0 ≤ min a b + min c d := by
  have hAB : a + b - 1 ≤ min a b :=
    le_min (by linarith) (by linarith)
  have hCD : c + d - 1 ≤ min c d :=
    le_min (by linarith) (by linarith)
  have hNonneg : 0 ≤ min a b + min c d := by
    have hMinAB : 0 ≤ min a b := le_min ha₀ hb₀
    have hMinCD : 0 ≤ min c d := le_min hc₀ hd₀
    linarith
  exact max_le_iff.mpr ⟨by linarith, hNonneg⟩
end JSP523.Rank3
end
section
namespace JSP523.Rank3
section ReceiverCapacity
variable {α : Type*} [DecidableEq α]

def Ζh (H : Family α) (V : Edge α) (z x y v : α) : ℚ :=
  if v ∈ (Ζb H V ({x, y} : Edge α)).erase z then
    Ζao H V z x y else 0

noncomputable def Ζcf (p : Edge α) (hp : p.card = 2) : α × α :=
  Classical.choose (show ∃ e : α × α, e.1 ≠ e.2 ∧ p = ({e.1, e.2} : Edge α) from by
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hp
    exact ⟨(x, y), hxy, rfl⟩)

theorem Ζbq (p : Edge α) (hp : p.card = 2) :
    (Ζcf p hp).1 ≠ (Ζcf p hp).2 ∧
      p = ({(Ζcf p hp).1, (Ζcf p hp).2} : Edge α) :=
  Classical.choose_spec (show ∃ e : α × α, e.1 ≠ e.2 ∧
    p = ({e.1, e.2} : Edge α) from by
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hp
      exact ⟨(x, y), hxy, rfl⟩)

noncomputable def Ζw
    (H : Family α) (V : Edge α) (z v : α) (p : Edge α) : ℚ := by
  classical
  by_cases hp : p.card = 2
  · let e := Ζcf p hp
    exact Ζh H V z e.1 e.2 v
  · exact 0

noncomputable def Ζea
    (H : Family α) (V : Edge α) (z v : α) (p : Edge α) : ℚ := by
  classical
  exact if hp : p ∈ Ζaf H V z then
    if hv : v ∈ (Ζb H V p).erase z then
      Ζw H V z v p
    else 0
  else 0

noncomputable def Ζez
    (H : Family α) (V : Edge α) : ℚ := by
  classical
  exact ∑ z ∈ V, ∑ p ∈ Ζaf H V z, ∑ v ∈ V.erase z,
    Ζea H V z v p

noncomputable def Ζhp
    (H : Family α) (V : Edge α) : ℚ := by
  classical
  exact ∑ z ∈ V, ∑ v ∈ V.erase z, ∑ p ∈ Ζaf H V z,
    Ζea H V z v p

theorem Ζuo
    (H : Family α) (V : Edge α) :
    Ζez H V = Ζhp H V := by
  classical
  unfold Ζez Ζhp
  apply Finset.sum_congr rfl
  intro z hz
  exact Finset.sum_comm

theorem Ζlr
    (H : Family α) (V : Edge α) {z x y : α}
    (hsource : ({x, y} : Edge α) ∈ Ζaf H V z)
    (hxy : x ≠ y) :
    Ζq H V z x y < 2 := by
  have hlt := Ζtn H V hsource hxy
  by_cases hnonpos : Ζo H V z x y ≤ 0
  · simp [Ζq, max_eq_right hnonpos]
  · have hpos : 0 < Ζo H V z x y := lt_of_not_ge hnonpos
    simpa [Ζq, max_eq_left (le_of_lt hpos)] using hlt

theorem Ζtp
    {H : Family α} {V : Edge α} {z v x y : α}
    (hH : Admissible H)
    (hzV : z ∈ V)
    (hsource : ({x, y} : Edge α) ∈ Ζaf H V z)
    (hxy : x ≠ y)
    (hv : v ∈ (Ζb H V ({x, y} : Edge α)).erase z)
    (hpositive : 0 < Ζq H V z x y) :
    (Ζc H V ({z, v} : Edge α)).card ≤ 2 :=
  Ζoq hH hzV hsource hxy hv hpositive

theorem Ζsi
    (H : Family α) (V : Edge α) {z v x y : α}
    (hv : v ∈ (Ζb H V ({x, y} : Edge α)).erase z)
    (hdegree : 2 ≤ (Ζb H V ({x, y} : Edge α)).card) :
    Ζh H V z x y v ≤ Ζq H V z x y := by
  have hvN : v ∈ Ζb H V ({x, y} : Edge α) :=
    (Finset.mem_erase.mp hv).2
  have hcharge := Ζao H V z x y
  have hden : 1 ≤
      (Ζb H V ({x, y} : Edge α)).card - 1 := by omega
  have hdenQ : (1 : ℚ) ≤
      ((Ζb H V ({x, y} : Edge α)).card : ℚ) - 1 := by
    have hcast : (2 : ℚ) ≤
        (Ζb H V ({x, y} : Edge α)).card := by
      exact_mod_cast hdegree
    linarith
  have hpos : 0 ≤ Ζq H V z x y := by
    unfold Ζq
    exact le_max_right _ _
  have hdiv : Ζao H V z x y ≤
      Ζq H V z x y := by
    unfold Ζao
    apply (div_le_iff₀ (by linarith :
      0 < ((Ζb H V ({x, y} : Edge α)).card : ℚ) - 1)).mpr
    nlinarith
  simp [Ζh, hv]
  exact hdiv

theorem Ζsj
    (H : Family α) (V : Edge α) {z v x y : α}
    (hsource : ({x, y} : Edge α) ∈ Ζaf H V z)
    (hxy : x ≠ y)
    (hv : v ∈ (Ζb H V ({x, y} : Edge α)).erase z)
    (hdegree : 2 ≤ (Ζb H V ({x, y} : Edge α)).card) :
    Ζh H V z x y v < 2 := by
  have hle := Ζsi H V hv hdegree
  have hweight := Ζlr H V hsource hxy
  exact lt_of_le_of_lt hle hweight

theorem Ζqe (d : ℕ) (hd : 2 ≤ d) :
    1 / ((d : ℚ) - 1) ≤ if 4 ≤ d then (1 : ℚ) / 3 else 1 := by
  by_cases hhigh : 4 ≤ d
  · simp [hhigh]
    have hcast : (4 : ℚ) ≤ d := by exact_mod_cast hhigh
    have hden : (3 : ℚ) ≤ (d : ℚ) - 1 := by linarith
    exact (inv_le_inv₀ (by linarith : (0 : ℚ) < (d : ℚ) - 1)
      (by norm_num : (0 : ℚ) < 3)).2 hden
  · have hlow : d = 2 ∨ d = 3 := by omega
    rcases hlow with h | h
    · subst d
      norm_num
    · subst d
      norm_num

theorem Ζnb
    (H : Family α) (V : Edge α) {z v x y : α}
    (hsource : ({x, y} : Edge α) ∈ Ζaf H V z)
    (hv : v ∈ (Ζb H V ({x, y} : Edge α)).erase z)
    (hlow : (Ζb H V ({z, x} : Edge α)).card < 4) :
    Ζh H V z x y v = 0 := by
  have hxy : x ≠ y := Finset.card_pair_eq_two_iff.mp
    ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hsource).1).2)
  have hnonpos : Ζo H V z x y ≤ 0 := by
    by_contra h
    have hpos : 0 < Ζo H V z x y := lt_of_not_ge h
    have hhigh := Ζmf H V
      hsource hxy hpos
    have hdeg : 4 ≤ (Ζb H V ({z, x} : Edge α)).card := hhigh.1
    omega
  have hzero : Ζq H V z x y = 0 := by
    simp [Ζq, max_eq_right hnonpos]
  simp [Ζh, hv, Ζao, hzero]

theorem Ζdg
    {H : Family α} {V : Edge α} {z v x y : α}
    (hH : Admissible H) (hzV : z ∈ V)
    (hsource : ({x, y} : Edge α) ∈ Ζaf H V z)
    (hxy : x ≠ y)
    (hv : v ∈ (Ζb H V ({x, y} : Edge α)).erase z)
    (hdouble : (Ζc H V ({z, v} : Edge α)).card = 2) :
    Ζh H V z x y v <
      1 / (((Ζb H V ({x, y} : Edge α)).card : ℚ) - 1) := by
  let N := Ζb H V ({x, y} : Edge α)
  have hvN : v ∈ N := (Finset.mem_erase.mp hv).2
  have hzv : z ≠ v := Ne.symm (Finset.mem_erase.mp hv).1
  have hvV : v ∈ V := (Finset.mem_filter.mp hvN).1
  have hzN : z ∈ N := Ζv H V hzV hsource
  have hpair : ({z, v} : Edge α) ⊆ N := by
    intro t ht
    rcases Finset.mem_insert.mp ht with htz | htv
    · exact htz ▸ hzN
    · exact (Finset.mem_singleton.mp htv) ▸ hvN
  have hdegree : 2 ≤ N.card := by
    have hc := Finset.card_le_card hpair
    rw [Finset.card_pair hzv] at hc
    exact hc
  have hsourceLink := Ζhd H V hsource hvN
  have heq : Ζc H V ({z, v} : Edge α) =
      Ζe H V z v := by
    ext p
    exact Ζr H V hzv p
  have hdoubleOrient : (Ζe H V z v).card = 2 := by
    rw [← heq]
    exact hdouble
  have hweight := Ζfd
    hH hzV hvV hzv hxy hsourceLink hdoubleOrient
  have hpositive : Ζq H V z x y < 1 := by
    by_cases hw : Ζo H V z x y ≤ 0
    · simp [Ζq, max_eq_right hw]
    · have hwpos : 0 < Ζo H V z x y := lt_of_not_ge hw
      simpa [Ζq, max_eq_left (le_of_lt hwpos)] using hweight
  have hden : 0 < (N.card : ℚ) - 1 := by
    have hc : (2 : ℚ) ≤ N.card := by exact_mod_cast hdegree
    linarith
  have hdiv := div_lt_div_of_pos_right hpositive hden
  have hcharge : Ζh H V z x y v =
      Ζq H V z x y / ((N.card : ℚ) - 1) := by
    simp [Ζh, Ζao, hv, N]
  rw [hcharge]
  exact hdiv

theorem Ζaz
    {H : Family α} {V : Edge α} {z v x y : α}
    (hH : Admissible H) (hzV : z ∈ V)
    (hsource : ({x, y} : Edge α) ∈ Ζaf H V z)
    (hxy : x ≠ y)
    (hv : v ∈ (Ζb H V ({x, y} : Edge α)).erase z)
    (hdouble : (Ζc H V ({z, v} : Edge α)).card = 2) :
    Ζh H V z x y v ≤
      (if 4 ≤ (Ζb H V ({z, x} : Edge α)).card then
        if 4 ≤ (Ζb H V ({x, y} : Edge α)).card then
          (1 : ℚ) / 3 else 1 else 0) := by
  let N := Ζb H V ({x, y} : Edge α)
  have hvN : v ∈ N := (Finset.mem_erase.mp hv).2
  have hzv : z ≠ v := Ne.symm (Finset.mem_erase.mp hv).1
  have hzN : z ∈ N := Ζv H V hzV hsource
  have hpair : ({z, v} : Edge α) ⊆ N := by
    intro a ha
    rcases Finset.mem_insert.mp ha with haz | hav
    · exact haz ▸ hzN
    · exact (Finset.mem_singleton.mp hav) ▸ hvN
  have hdegree : 2 ≤ N.card := by
    have hc := Finset.card_le_card hpair
    rw [Finset.card_pair hzv] at hc
    exact hc
  have hchargeInv := Ζdg
    hH hzV hsource hxy hv hdouble
  by_cases hroot : 4 ≤ (Ζb H V ({z, x} : Edge α)).card
  · have hInv := Ζqe N.card hdegree
    have hInv' : 1 / ((N.card : ℚ) - 1) ≤
        if 4 ≤ N.card then (1 : ℚ) / 3 else 1 := hInv
    have hle := (le_of_lt hchargeInv).trans hInv'
    simpa [hroot, N] using hle
  · have hzero := Ζnb
      H V hsource hv (by omega :
        (Ζb H V ({z, x} : Edge α)).card < 4)
    simp [hzero, hroot]

theorem Ζhl
    {H : Family α} {V : Edge α} {z v x y : α}
    (hH : Admissible H)
    (hzV : z ∈ V)
    (hsource : ({x, y} : Edge α) ∈ Ζaf H V z)
    (hxy : x ≠ y)
    (hv : v ∈ (Ζb H V ({x, y} : Edge α)).erase z)
    (hdouble : (Ζc H V ({z, v} : Edge α)).card = 2) :
    Ζh H V z x y v < 1 := by
  have hlt := Ζrg
    hH hzV hsource hxy hv hdouble
  simp [Ζh, hv]
  exact hlt

theorem Ζqy
    (H : Family α) (V : Edge α) {z x y : α}
    (hzV : z ∈ V)
    (hsource : ({x, y} : Edge α) ∈ Ζaf H V z)
    (hdegree : 2 ≤ (Ζb H V ({x, y} : Edge α)).card) :
    (∑ v ∈ (Ζb H V ({x, y} : Edge α)).erase z,
      Ζh H V z x y v) =
      Ζq H V z x y := by
  have heq :
      (∑ v ∈ (Ζb H V ({x, y} : Edge α)).erase z,
        Ζh H V z x y v) =
      ∑ v ∈ (Ζb H V ({x, y} : Edge α)).erase z,
        Ζao H V z x y := by
    apply Finset.sum_congr rfl
    intro v hv
    simp [Ζh, hv]
  rw [heq]
  exact Ζth H V hzV hsource hdegree

theorem Ζam
    {H : Family α} {V p : Edge α} {z v : α}
    (_hzv : z ≠ v)
    (hp : p ∈ Ζc H V ({z, v} : Edge α)) :
    p ∈ Ζaf H V z ∧ p ∈ Ζaf H V v := by
  obtain ⟨hpV, a, ha, b, hb, hab, hpq, hpa, hpb⟩ :=
    Finset.mem_filter.mp hp
  have ha' : a = z ∨ a = v := by
    simpa using ha
  have hb' : b = z ∨ b = v := by
    simpa using hb
  have hza : z ∉ p := by
    intro hzp
    have hmeet := (Finset.disjoint_left.mp hpq) hzp (by simp)
    exact hmeet
  have hva : v ∉ p := by
    intro hvp
    have hmeet := (Finset.disjoint_left.mp hpq) hvp (by simp)
    exact hmeet
  have hpz : p ∪ {z} ∈ H := by
    rcases ha' with haZ | haV
    · simpa [haZ] using hpa
    · rcases hb' with hbZ | hbV
      · simpa [hbZ] using hpb
      · exact False.elim (hab (haV.trans hbV.symm))
  have hpv : p ∪ {v} ∈ H := by
    rcases ha' with haZ | haV
    · rcases hb' with hbZ | hbV
      · exact False.elim (hab (haZ.trans hbZ.symm))
      · simpa [hbV] using hpb
    · simpa [haV] using hpa
  exact ⟨Finset.mem_filter.mpr ⟨hpV, hza, hpz⟩,
    Finset.mem_filter.mpr ⟨hpV, hva, hpv⟩⟩

theorem Ζqz
    (H : Family α) (V : Edge α) {z v x y : α}
    (hzV : z ∈ V) (hvV : v ∈ V) (hzv : z ≠ v) (hxy : x ≠ y)
    (hsourceZ : ({x, y} : Edge α) ∈ Ζaf H V z)
    (hsourceV : ({x, y} : Edge α) ∈ Ζaf H V v) :
    Ζh H V z x y v +
      Ζh H V v x y z < 4 := by
  have hvComp : v ∈ Ζb H V ({x, y} : Edge α) :=
    Ζv H V hvV hsourceV
  have hzComp : z ∈ Ζb H V ({x, y} : Edge α) :=
    Ζv H V hzV hsourceZ
  have hvErase : v ∈ (Ζb H V ({x, y} : Edge α)).erase z :=
    Finset.mem_erase.mpr ⟨Ne.symm hzv, hvComp⟩
  have hzErase : z ∈ (Ζb H V ({x, y} : Edge α)).erase v :=
    Finset.mem_erase.mpr ⟨hzv, hzComp⟩
  have hdeg : 2 ≤ (Ζb H V ({x, y} : Edge α)).card := by
    have hp : ({z, v} : Edge α) ⊆ Ζb H V ({x, y} : Edge α) := by
      intro a ha
      rcases Finset.mem_insert.mp ha with h | h
      · exact h ▸ hzComp
      · exact (Finset.mem_singleton.mp h) ▸ hvComp
    have hc := Finset.card_le_card hp
    rw [Finset.card_pair hzv] at hc
    exact hc
  have hfirst := Ζsj H V hsourceZ hxy hvErase hdeg
  have hsecond := Ζsj H V hsourceV hxy hzErase hdeg
  linarith

theorem Ζff
    (H : Family α) (V : Edge α) {p : Edge α} {z v : α}
    (hzV : z ∈ V) (hvV : v ∈ V) (hzv : z ≠ v) :
    (p ∈ Ζaf H V z ∧
      v ∈ (Ζb H V p).erase z) ↔
    p ∈ Ζc H V ({z, v} : Edge α) := by
  constructor
  · rintro ⟨hsource, hv⟩
    have hpV := (Finset.mem_filter.mp hsource).1
    have hzComp : z ∈ Ζb H V p := by
      obtain ⟨_, hznot, hpz⟩ := Finset.mem_filter.mp hsource
      exact Finset.mem_filter.mpr ⟨hzV, hznot, hpz⟩
    have hvComp := Finset.mem_erase.mp hv |>.2
    have hqV : ({z, v} : Edge α) ∈ V.powersetCard 2 := by
      apply Finset.mem_powersetCard.mpr
      exact ⟨by
        intro a ha
        rcases Finset.mem_insert.mp ha with haz | hav
        · exact haz ▸ hzV
        · exact (Finset.mem_singleton.mp hav) ▸ hvV,
        Finset.card_pair hzv⟩
    have hpCells : ({z, v} : Edge α) ∈ Ζis H V p := by
      apply Finset.mem_powersetCard.mpr
      refine ⟨?_, Finset.card_pair hzv⟩
      intro a ha
      rcases Finset.mem_insert.mp ha with haz | hav
      · exact haz ▸ hzComp
      · exact (Finset.mem_singleton.mp hav) ▸ hvComp
    exact (Ζha H V _ _ hqV hpV).2 hpCells
  · intro hp
    have hsrc := Ζam hzv hp
    have hvComp : v ∈ Ζb H V p := by
      obtain ⟨_, hvnot, hpv⟩ := Finset.mem_filter.mp hsrc.2
      exact Finset.mem_filter.mpr ⟨hvV, hvnot, hpv⟩
    exact ⟨hsrc.1, Finset.mem_erase.mpr ⟨Ne.symm hzv, hvComp⟩⟩

noncomputable def Ζoa
    (H : Family α) (V : Edge α) (z v : α) : ℚ := by
  classical
  exact ∑ p ∈ Ζaf H V z, Ζea H V z v p

theorem Ζmm
    (H : Family α) (V : Edge α) {z v : α}
    (hzV : z ∈ V) (hvV : v ∈ V) (hzv : z ≠ v) :
    Ζoa H V z v =
      ∑ p ∈ Ζc H V ({z, v} : Edge α),
        Ζw H V z v p := by
  classical
  let S := Ζaf H V z
  let P : Edge α → Prop := fun p =>
    v ∈ (Ζb H V p).erase z
  have hfilter : S.filter P = Ζc H V ({z, v} : Edge α) := by
    ext p
    simp only [Finset.mem_filter, S, P]
    exact Ζff H V hzV hvV hzv
  unfold Ζoa
  change (∑ p ∈ S, Ζea H V z v p) = _
  calc
    (∑ p ∈ S, Ζea H V z v p) =
        ∑ p ∈ S, if P p then Ζw H V z v p else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      simp [Ζea, S, P, hp]
    _ = ∑ p ∈ S.filter P, Ζw H V z v p := by
      rw [← Finset.sum_filter]
    _ = ∑ p ∈ Ζc H V ({z, v} : Edge α),
        Ζw H V z v p := by rw [hfilter]

noncomputable def Ζbo
    (H : Family α) (V : Edge α) : ℚ := by
  classical
  exact ∑ z ∈ V, ∑ v ∈ V.erase z,
    ∑ p ∈ Ζc H V ({z, v} : Edge α),
      Ζw H V z v p

theorem Ζpj
    (H : Family α) (V : Edge α) :
    Ζhp H V = Ζbo H V := by
  classical
  unfold Ζhp Ζbo
  apply Finset.sum_congr rfl
  intro z hz
  apply Finset.sum_congr rfl
  intro v hv
  have hvV : v ∈ V := (Finset.mem_erase.mp hv).2
  have hzv : z ≠ v := Ne.symm (Finset.mem_erase.mp hv).1
  exact Ζmm H V hz hvV hzv

theorem Ζpk
    (H : Family α) (V : Edge α) :
    Ζez H V = Ζbo H V := by
  rw [← Ζpj H V]
  exact Ζuo H V

theorem Ζtq
    (H : Family α) (V : Edge α) (z v x y : α) :
    Ζh H V z x y v =
      Ζh H V z y x v := by
  have hcomp : Ζb H V ({x, y} : Edge α) =
      Ζb H V ({y, x} : Edge α) := by
    simp only [Finset.pair_comm]
  simp only [Ζh, hcomp, Ζao,
    Ζq, Ζfk]

theorem Ζaa
    (H : Family α) (V p : Edge α) (z v x y : α)
    (hp : p.card = 2) (hpair : p = ({x, y} : Edge α)) :
    Ζw H V z v p = Ζh H V z x y v := by
  classical
  let e := Ζcf p hp
  have he := Ζbq p hp
  have heq : ({e.1, e.2} : Edge α) = ({x, y} : Edge α) :=
    he.2.symm.trans hpair
  have he1 : e.1 = x ∨ e.1 = y := by
    have hm : e.1 ∈ ({x, y} : Edge α) := by
      rw [← heq]
      simp
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hcases : (e.1 = x ∧ e.2 = y) ∨ (e.1 = y ∧ e.2 = x) := by
    rcases he1 with h1 | h1
    · have hm : e.2 ∈ ({x, y} : Edge α) := by
        rw [← heq]
        simp
      rcases (show e.2 = x ∨ e.2 = y by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hm) with h2 | h2
      · exact False.elim (he.1 (h1.trans h2.symm))
      · exact Or.inl ⟨h1, h2⟩
    · have hm : e.2 ∈ ({x, y} : Edge α) := by
        rw [← heq]
        simp
      rcases (show e.2 = x ∨ e.2 = y by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hm) with h2 | h2
      · exact Or.inr ⟨h1, h2⟩
      · exact False.elim (he.1 (h1.trans h2.symm))
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [Ζw, hp, e, h1, h2]
  · rw [Ζtq]
    simp [Ζw, hp, e, h1, h2]

noncomputable def Ζak
    (H : Family α) (V : Edge α) (z v : α) : ℚ := by
  classical
  exact ∑ p ∈ Ζc H V ({z, v} : Edge α),
    (Ζw H V z v p + Ζw H V v z p)

theorem Ζra
    {H : Family α} {V : Edge α} {z v : α}
    (hH : Admissible H) (_hzV : z ∈ V) (_hvV : v ∈ V) (hzv : z ≠ v) :
    (∃ x : α, ∀ p ∈ Ζc H V ({z, v} : Edge α), x ∈ p) ∨
      (Ζc H V ({z, v} : Edge α)).card ≤ 3 := by
  apply Ζic
  · intro p hp
    exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp).1).2
  · intro p hp q hq
    exact Ζfn hH hzv hp hq

theorem Ζle
    {H : Family α} {V p : Edge α} {z v : α}
    (hzV : z ∈ V) (hvV : v ∈ V) (hzv : z ≠ v)
    (hp : p ∈ Ζc H V ({z, v} : Edge α)) :
    Ζw H V z v p + Ζw H V v z p < 4 := by
  have hp2 : p.card = 2 := (Finset.mem_powersetCard.mp
    (Finset.mem_filter.mp hp).1).2
  let e := Ζcf p hp2
  have he := Ζbq p hp2
  have hsrc := Ζam hzv hp
  have hsrcZ : ({e.1, e.2} : Edge α) ∈ Ζaf H V z := by
    rw [← he.2]
    exact hsrc.1
  have hsrcV : ({e.1, e.2} : Edge α) ∈ Ζaf H V v := by
    rw [← he.2]
    exact hsrc.2
  have hbound := Ζqz
    H V hzV hvV hzv he.1 hsrcZ hsrcV
  simpa [Ζw, hp2, e] using hbound

theorem Ζee
    (H : Family α) (V : Edge α) {z v : α} {p₁ p₂ : Edge α}
    (hp₁ : p₁ ∈ Ζc H V ({z, v} : Edge α))
    (hp₂ : p₂ ∈ Ζc H V ({z, v} : Edge α))
    (hne : p₁ ≠ p₂)
    (hcard : (Ζc H V ({z, v} : Edge α)).card = 2) :
    Ζak H V z v =
      (Ζw H V z v p₁ + Ζw H V v z p₁) +
      (Ζw H V z v p₂ + Ζw H V v z p₂) := by
  classical
  have hsub : ({p₁, p₂} : Finset (Edge α)) ⊆
      Ζc H V ({z, v} : Edge α) := by
    intro p hp
    rcases Finset.mem_insert.mp hp with h | h
    · simpa [h] using hp₁
    · exact (Finset.mem_singleton.mp h) ▸ hp₂
  have hpairCard : ({p₁, p₂} : Finset (Edge α)).card = 2 :=
    Finset.card_pair hne
  have hset' : ({p₁, p₂} : Finset (Edge α)) =
      Ζc H V ({z, v} : Edge α) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hpairCard])
  have hset : Ζc H V ({z, v} : Edge α) = {p₁, p₂} := hset'.symm
  unfold Ζak
  rw [hset]
  simp [hne]

theorem Ζpl
    (H : Family α) (V : Edge α) {z v : α}
    (hzV : z ∈ V) (hvV : v ∈ V) (hzv : z ≠ v)
    (hcard : (Ζc H V ({z, v} : Edge α)).card = 1) :
    Ζak H V z v < 4 := by
  classical
  unfold Ζak
  obtain ⟨p₀, hp₀⟩ := Finset.card_eq_one.mp hcard
  have hp₀mem : p₀ ∈ Ζc H V ({z, v} : Edge α) := by
    rw [hp₀]
    exact Finset.mem_singleton_self _
  rw [hp₀]
  simp only [Finset.sum_singleton]
  exact Ζle hzV hvV hzv hp₀mem

theorem Ζdn
    {H : Family α} {V : Edge α} {z v : α}
    (hH : Admissible H) (hzV : z ∈ V) (hvV : v ∈ V)
    (hzv : z ≠ v)
    (hcard : (Ζc H V ({z, v} : Edge α)).card = 2) :
    ∃ x y u : α, x ≠ y ∧ x ≠ u ∧ y ≠ u ∧ y ∈ V ∧ u ∈ V ∧
      ((({x, y} : Edge α) ∈ Ζc H V ({z, v} : Edge α) ∧
       ({x, u} : Edge α) ∈ Ζc H V ({z, v} : Edge α) ∧
       ({v, x} : Edge α) ∈ Ζc H V ({y, u} : Edge α) ∧
       ({z, x} : Edge α) ∈ Ζc H V ({y, u} : Edge α)) ∨
       (({x, y} : Edge α) ∈ Ζc H V ({z, v} : Edge α) ∧
       ({y, u} : Edge α) ∈ Ζc H V ({z, v} : Edge α) ∧
       ({v, y} : Edge α) ∈ Ζc H V ({x, u} : Edge α) ∧
       ({z, y} : Edge α) ∈ Ζc H V ({x, u} : Edge α))) := by
  have htwo := Finset.card_eq_two.mp hcard
  obtain ⟨p, t, hpt, hcells⟩ := htwo
  have hp : p ∈ Ζc H V ({z, v} : Edge α) := by
    rw [hcells]
    simp
  have ht : t ∈ Ζc H V ({z, v} : Edge α) := by
    rw [hcells]
    simp
  have hpOrient := (Ζr H V hzv p).mp hp
  have htOrient := (Ζr H V hzv t).mp ht
  have hpSwap : p ∈ Ζc H V ({v, z} : Edge α) := by
    simpa only [Finset.pair_comm] using hp
  have htSwap : t ∈ Ζc H V ({v, z} : Edge α) := by
    simpa only [Finset.pair_comm] using ht
  have hpRev := (Ζr H V (Ne.symm hzv) p).mp hpSwap
  have htRev := (Ζr H V (Ne.symm hzv) t).mp htSwap
  have hp2 : p.card = 2 :=
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hpOrient).1).2
  obtain ⟨x, y, hxy, hpEq⟩ := Finset.card_eq_two.mp hp2
  subst p
  have hyV : y ∈ V := by
    have hsubset := (Finset.mem_powersetCard.mp
      (Finset.mem_filter.mp hpOrient).1).1
    exact hsubset (by simp)
  have htErase : t ∈ (Ζe H V z v).erase ({x, y} : Edge α) :=
    Finset.mem_erase.mpr ⟨by
      intro heq
      exact hpt heq.symm, htOrient⟩
  have hcovered := Ζds
    hH hzV hvV hzv hxy hpOrient htErase
  rcases Finset.mem_union.mp hcovered with hright | hleft
  · obtain ⟨u, huWeak, htu⟩ := Finset.mem_image.mp hright
    change u ∈ ((Ζk H V z x).erase y).filter _ at huWeak
    have huMem := (Finset.mem_filter.mp huWeak).1
    have huy : u ≠ y := (Finset.mem_erase.mp huMem).1
    have hxu : x ≠ u := by
      intro h
      subst u
      exact Ζpu H V z x (Finset.mem_erase.mp huMem).2
    have h_yu : y ≠ u := Ne.symm huy
    have huV : u ∈ V := Ζhx H V z x
      (Finset.mem_erase.mp huMem).2
    have hxuLink : ({x, u} : Edge α) ∈ Ζe H V z v := by
      rw [htu]
      exact htOrient
    have hrecip := Ζbk H V hvV
      hxy hxu h_yu hpOrient hxuLink
    have hxuLinkRev : ({x, u} : Edge α) ∈ Ζe H V v z := by
      rw [htu]
      exact htRev
    have hrecipRev := Ζbk H V hzV
      hxy hxu h_yu hpRev hxuLinkRev
    have hxuCore : ({x, u} : Edge α) ∈ Ζc H V ({z, v} : Edge α) := by
      rw [htu]
      exact ht
    exact ⟨x, y, u, hxy, hxu, h_yu, hyV, huV,
      Or.inl ⟨hp, hxuCore, hrecip, hrecipRev⟩⟩
  · obtain ⟨u, huWeak, htu⟩ := Finset.mem_image.mp hleft
    change u ∈ ((Ζk H V z y).erase x).filter _ at huWeak
    have huMem := (Finset.mem_filter.mp huWeak).1
    have hux : u ≠ x := (Finset.mem_erase.mp huMem).1
    have hyu : y ≠ u := by
      intro h
      subst u
      exact Ζpu H V z y (Finset.mem_erase.mp huMem).2
    have hxu : x ≠ u := Ne.symm hux
    have huV : u ∈ V := Ζhx H V z y
      (Finset.mem_erase.mp huMem).2
    have hyxSource : ({y, x} : Edge α) ∈ Ζe H V z v := by
      simpa only [Finset.pair_comm] using hpOrient
    have hyuLink : ({y, u} : Edge α) ∈ Ζe H V z v := by
      rw [htu]
      exact htOrient
    have hrecip := Ζbk H V hvV
      (Ne.symm hxy) hyu hxu hyxSource hyuLink
    have hyxSourceRev : ({y, x} : Edge α) ∈ Ζe H V v z := by
      simpa only [Finset.pair_comm] using hpRev
    have hyuLinkRev : ({y, u} : Edge α) ∈ Ζe H V v z := by
      rw [htu]
      exact htRev
    have hrecipRev := Ζbk H V hzV
      (Ne.symm hxy) hyu hxu hyxSourceRev hyuLinkRev
    have hyuCore : ({y, u} : Edge α) ∈ Ζc H V ({z, v} : Edge α) := by
      rw [htu]
      exact ht
    exact ⟨x, y, u, hxy, hxu, hyu, hyV, huV,
      Or.inr ⟨hp, hyuCore, hrecip, hrecipRev⟩⟩

theorem Ζpm
    (d₁ d₂ d₃ d₄ : ℕ) :
    (if 4 ≤ d₁ then (if 4 ≤ d₃ then (1 : ℚ) / 3 else 1) +
        (if 4 ≤ d₄ then (1 : ℚ) / 3 else 1) else 0) +
    (if 4 ≤ d₂ then (if 4 ≤ d₃ then (1 : ℚ) / 3 else 1) +
        (if 4 ≤ d₄ then (1 : ℚ) / 3 else 1) else 0) +
    (if 4 ≤ d₃ then (if 4 ≤ d₁ then (1 : ℚ) / 3 else 1) +
        (if 4 ≤ d₂ then (1 : ℚ) / 3 else 1) else 0) +
    (if 4 ≤ d₄ then (if 4 ≤ d₁ then (1 : ℚ) / 3 else 1) +
        (if 4 ≤ d₂ then (1 : ℚ) / 3 else 1) else 0) ≤ 4 := by
  let h₁ : ℕ := (if 4 ≤ d₁ then 1 else 0) + (if 4 ≤ d₂ then 1 else 0)
  let h₂ : ℕ := (if 4 ≤ d₃ then 1 else 0) + (if 4 ≤ d₄ then 1 else 0)
  have hh₁ : h₁ ≤ 2 := by dsimp [h₁]; split_ifs <;> omega
  have hh₂ : h₂ ≤ 2 := by dsimp [h₂]; split_ifs <;> omega
  have hformula :
      (if 4 ≤ d₁ then (if 4 ≤ d₃ then (1 : ℚ) / 3 else 1) +
          (if 4 ≤ d₄ then (1 : ℚ) / 3 else 1) else 0) +
      (if 4 ≤ d₂ then (if 4 ≤ d₃ then (1 : ℚ) / 3 else 1) +
          (if 4 ≤ d₄ then (1 : ℚ) / 3 else 1) else 0) +
      (if 4 ≤ d₃ then (if 4 ≤ d₁ then (1 : ℚ) / 3 else 1) +
          (if 4 ≤ d₂ then (1 : ℚ) / 3 else 1) else 0) +
      (if 4 ≤ d₄ then (if 4 ≤ d₁ then (1 : ℚ) / 3 else 1) +
          (if 4 ≤ d₂ then (1 : ℚ) / 3 else 1) else 0) =
        (h₁ : ℚ) * (2 - 2 * (h₂ : ℚ) / 3) +
          (h₂ : ℚ) * (2 - 2 * (h₁ : ℚ) / 3) := by
    simp only [h₁, h₂]
    split_ifs <;> norm_num
  rw [hformula]
  exact Ζrj h₁ h₂ hh₁ hh₂

theorem Ζnc
    (d₁ d₂ d₃ d₄ : ℕ)
    (c₁₃ c₁₄ c₂₃ c₂₄ c₃₁ c₃₂ c₄₁ c₄₂ : ℚ)
    (h₁₃ : c₁₃ ≤ if 4 ≤ d₁ then (if 4 ≤ d₃ then (1 : ℚ) / 3 else 1) else 0)
    (h₁₄ : c₁₄ ≤ if 4 ≤ d₁ then (if 4 ≤ d₄ then (1 : ℚ) / 3 else 1) else 0)
    (h₂₃ : c₂₃ ≤ if 4 ≤ d₂ then (if 4 ≤ d₃ then (1 : ℚ) / 3 else 1) else 0)
    (h₂₄ : c₂₄ ≤ if 4 ≤ d₂ then (if 4 ≤ d₄ then (1 : ℚ) / 3 else 1) else 0)
    (h₃₁ : c₃₁ ≤ if 4 ≤ d₃ then (if 4 ≤ d₁ then (1 : ℚ) / 3 else 1) else 0)
    (h₃₂ : c₃₂ ≤ if 4 ≤ d₃ then (if 4 ≤ d₂ then (1 : ℚ) / 3 else 1) else 0)
    (h₄₁ : c₄₁ ≤ if 4 ≤ d₄ then (if 4 ≤ d₁ then (1 : ℚ) / 3 else 1) else 0)
    (h₄₂ : c₄₂ ≤ if 4 ≤ d₄ then (if 4 ≤ d₂ then (1 : ℚ) / 3 else 1) else 0) :
    c₁₃ + c₁₄ + c₂₃ + c₂₄ + c₃₁ + c₃₂ + c₄₁ + c₄₂ ≤ 4 := by
  have hmatrix := Ζpm d₁ d₂ d₃ d₄
  by_cases h₁ : 4 ≤ d₁ <;> by_cases h₂ : 4 ≤ d₂ <;>
    by_cases h₃ : 4 ≤ d₃ <;> by_cases h₄ : 4 ≤ d₄ <;>
    simp_all <;> linarith

theorem Ζga
    {H : Family α} {V : Edge α} {x y u z v : α}
    (hH : Admissible H)
    (hyV : y ∈ V) (huV : u ∈ V)
    (hzV : z ∈ V) (hvV : v ∈ V)
    (hxy : x ≠ y) (hxu : x ≠ u) (hxv : x ≠ v) (hxz : x ≠ z)
    (hzv : z ≠ v) (hyu : y ≠ u)
    (h₁ : ({x, y} : Edge α) ∈ Ζc H V ({z, v} : Edge α))
    (h₂ : ({x, u} : Edge α) ∈ Ζc H V ({z, v} : Edge α))
    (h₃ : ({x, v} : Edge α) ∈ Ζc H V ({y, u} : Edge α))
    (h₄ : ({x, z} : Edge α) ∈ Ζc H V ({y, u} : Edge α))
    (hc₁ : (Ζc H V ({z, v} : Edge α)).card = 2)
    (hc₂ : (Ζc H V ({y, u} : Edge α)).card = 2) :
    Ζak H V z v + Ζak H V y u ≤ 4 := by
  have hs₁ := Ζam hzv h₁
  have hs₂ := Ζam hzv h₂
  have hs₃ := Ζam hyu h₃
  have hs₄ := Ζam hyu h₄
  have hne₁ : ({x, y} : Edge α) ≠ {x, u} := by
    intro heq
    have hyMem : y ∈ ({x, u} : Edge α) := by rw [← heq]; simp
    rcases Finset.mem_insert.mp hyMem with h | h
    · exact hxy h.symm
    · exact hyu (Finset.mem_singleton.mp h)
  have hne₂ : ({x, v} : Edge α) ≠ {x, z} := by
    intro heq
    have hvMem : v ∈ ({x, z} : Edge α) := by rw [← heq]; simp
    rcases Finset.mem_insert.mp hvMem with h | h
    · exact hxv h.symm
    · exact hzv (Finset.mem_singleton.mp h).symm
  have hcell₁ := Ζee H V h₁ h₂ hne₁ hc₁
  have hcell₂ := Ζee H V h₃ h₄ hne₂ hc₂
  have hcard₁ : ({x, y} : Edge α).card = 2 := Finset.card_pair hxy
  have hcard₂ : ({x, u} : Edge α).card = 2 := Finset.card_pair hxu
  have hcard₃ : ({x, v} : Edge α).card = 2 := Finset.card_pair hxv
  have hcard₄ : ({x, z} : Edge α).card = 2 := Finset.card_pair hxz
  have hv₁ : v ∈ (Ζb H V ({x, y} : Edge α)).erase z :=
    Finset.mem_erase.mpr ⟨Ne.symm hzv,
      Ζv H V hvV hs₁.2⟩
  have hz₁ : z ∈ (Ζb H V ({x, y} : Edge α)).erase v :=
    Finset.mem_erase.mpr ⟨hzv, Ζv H V hzV hs₁.1⟩
  have hv₂ : v ∈ (Ζb H V ({x, u} : Edge α)).erase z :=
    Finset.mem_erase.mpr ⟨Ne.symm hzv,
      Ζv H V hvV hs₂.2⟩
  have hz₂ : z ∈ (Ζb H V ({x, u} : Edge α)).erase v :=
    Finset.mem_erase.mpr ⟨hzv, Ζv H V hzV hs₂.1⟩
  have hu₃ : u ∈ (Ζb H V ({x, v} : Edge α)).erase y :=
    Finset.mem_erase.mpr ⟨Ne.symm hyu,
      Ζv H V huV hs₃.2⟩
  have hy₃ : y ∈ (Ζb H V ({x, v} : Edge α)).erase u :=
    Finset.mem_erase.mpr ⟨hyu, Ζv H V hyV hs₃.1⟩
  have hu₄ : u ∈ (Ζb H V ({x, z} : Edge α)).erase y :=
    Finset.mem_erase.mpr ⟨Ne.symm hyu,
      Ζv H V huV hs₄.2⟩
  have hy₄ : y ∈ (Ζb H V ({x, z} : Edge α)).erase u :=
    Finset.mem_erase.mpr ⟨hyu, Ζv H V hyV hs₄.1⟩
  let d₁ := (Ζb H V ({x, z} : Edge α)).card
  let d₂ := (Ζb H V ({x, v} : Edge α)).card
  let d₃ := (Ζb H V ({x, y} : Edge α)).card
  let d₄ := (Ζb H V ({x, u} : Edge α)).card
  have c₁₃ := Ζaz
    hH hzV hs₁.1 hxy hv₁ hc₁
  have c₁₄ := Ζaz
    hH hzV hs₂.1 hxu hv₂ hc₁
  have c₂₃ := Ζaz
    hH hvV hs₁.2 hxy hz₁ (by simpa [Finset.pair_comm] using hc₁)
  have c₂₄ := Ζaz
    hH hvV hs₂.2 hxu hz₂ (by simpa [Finset.pair_comm] using hc₁)
  have c₃₂ := Ζaz
    hH hyV hs₃.1 hxv hu₃ hc₂
  have c₃₁ := Ζaz
    hH hyV hs₄.1 hxz hu₄ hc₂
  have c₄₂ := Ζaz
    hH huV hs₃.2 hxv hy₃ (by simpa [Finset.pair_comm] using hc₂)
  have c₄₁ := Ζaz
    hH huV hs₄.2 hxz hy₄ (by simpa [Finset.pair_comm] using hc₂)
  have c₁₃' : Ζh H V z x y v ≤
      if 4 ≤ d₁ then (if 4 ≤ d₃ then (1 : ℚ) / 3 else 1) else 0 := by
    simpa [d₁, d₃, Finset.pair_comm] using c₁₃
  have c₁₄' : Ζh H V z x u v ≤
      if 4 ≤ d₁ then (if 4 ≤ d₄ then (1 : ℚ) / 3 else 1) else 0 := by
    simpa [d₁, d₄, Finset.pair_comm] using c₁₄
  have c₂₃' : Ζh H V v x y z ≤
      if 4 ≤ d₂ then (if 4 ≤ d₃ then (1 : ℚ) / 3 else 1) else 0 := by
    simpa [d₂, d₃, Finset.pair_comm] using c₂₃
  have c₂₄' : Ζh H V v x u z ≤
      if 4 ≤ d₂ then (if 4 ≤ d₄ then (1 : ℚ) / 3 else 1) else 0 := by
    simpa [d₂, d₄, Finset.pair_comm] using c₂₄
  have c₃₂' : Ζh H V y x v u ≤
      if 4 ≤ d₃ then (if 4 ≤ d₂ then (1 : ℚ) / 3 else 1) else 0 := by
    simpa [d₃, d₂, Finset.pair_comm] using c₃₂
  have c₃₁' : Ζh H V y x z u ≤
      if 4 ≤ d₃ then (if 4 ≤ d₁ then (1 : ℚ) / 3 else 1) else 0 := by
    simpa [d₃, d₁, Finset.pair_comm] using c₃₁
  have c₄₂' : Ζh H V u x v y ≤
      if 4 ≤ d₄ then (if 4 ≤ d₂ then (1 : ℚ) / 3 else 1) else 0 := by
    simpa [d₄, d₂, Finset.pair_comm] using c₄₂
  have c₄₁' : Ζh H V u x z y ≤
      if 4 ≤ d₄ then (if 4 ≤ d₁ then (1 : ℚ) / 3 else 1) else 0 := by
    simpa [d₄, d₁, Finset.pair_comm] using c₄₁
  have hscalar := Ζnc
    d₁ d₂ d₃ d₄ _ _ _ _ _ _ _ _ c₁₃' c₁₄' c₂₃' c₂₄' c₃₁' c₃₂' c₄₁' c₄₂'
  have hrep₁ := Ζaa H V
    ({x, y} : Edge α) z v x y hcard₁ rfl
  have hrep₂ := Ζaa H V
    ({x, u} : Edge α) z v x u hcard₂ rfl
  have hrep₃ := Ζaa H V
    ({x, v} : Edge α) y u x v hcard₃ rfl
  have hrep₄ := Ζaa H V
    ({x, z} : Edge α) y u x z hcard₄ rfl
  have hrep₁b := Ζaa H V
    ({x, y} : Edge α) v z x y hcard₁ rfl
  have hrep₂b := Ζaa H V
    ({x, u} : Edge α) v z x u hcard₂ rfl
  have hrep₃b := Ζaa H V
    ({x, v} : Edge α) u y x v hcard₃ rfl
  have hrep₄b := Ζaa H V
    ({x, z} : Edge α) u y x z hcard₄ rfl
  rw [hcell₁, hcell₂, hrep₁, hrep₂, hrep₃, hrep₄,
    hrep₁b, hrep₂b, hrep₃b, hrep₄b]
  linarith

theorem Ζta (H : Family α) (V : Edge α) (z v : α) :
    Ζak H V z v = Ζak H V v z := by
  classical
  unfold Ζak
  simp only [Finset.pair_comm]
  rw [Finset.sum_congr rfl]
  intro p hp
  ring

noncomputable def Ζp
    (H : Family α) (V : Edge α) (q : Edge α) : ℚ := by
  classical
  if hq : q.card = 2 then
    let e := Ζcf q hq
    exact Ζak H V e.1 e.2
  else exact 0

def Ζad
    (H : Family α) (V : Edge α) (q : Edge α) : Prop :=
  ∃ z v x y u : α, z ∈ V ∧ v ∈ V ∧ x ∈ V ∧ y ∈ V ∧ u ∈ V ∧
    q = ({z, v} : Edge α) ∧
    Ζc H V q = ({({x, y} : Edge α), ({x, u} : Edge α)} : Family α) ∧
    Ζc H V ({y, u} : Edge α) =
      ({({x, z} : Edge α), ({x, v} : Edge α), ({z, v} : Edge α)} : Family α)

noncomputable def Ζgr (H : Family α) (V : Edge α) : ℚ := by
  classical
  exact ∑ q ∈ Ζac H V,
    if Ζad H V q then
      max (Ζp H V q - 2) 0 else 0

theorem Ζht {β : Type*} [DecidableEq β]
    (s : Finset β) {a b : β} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    2 ≤ s.card := by
  have hsub : ({a, b} : Finset β) ⊆ s := by
    intro t ht
    rcases Finset.mem_insert.mp ht with h | h
    · simpa [h] using ha
    · exact (Finset.mem_singleton.mp h) ▸ hb
  have hle := Finset.card_le_card hsub
  rw [Finset.card_pair hab] at hle
  exact hle
end ReceiverCapacity
end JSP523.Rank3
end
section
namespace JSP523.Rank3
variable {α : Type*} [DecidableEq α]
noncomputable def Ζbf
    (H : Family α) (V : Edge α) (z : α) (p : Edge α) : ℚ := by
  classical
  by_cases hp : p.card = 2
  · let e := Ζcf p hp
    exact Ζq H V z e.1 e.2
  · exact 0
theorem Ζin
    (H : Family α) (V : Edge α) (z x y : α) :
    Ζq H V z x y =
      Ζq H V z y x := by
  unfold Ζq
  rw [Ζfk]
theorem Ζfj
    (H : Family α) (V p : Edge α) (z x y : α)
    (hp : p.card = 2) (hpair : p = ({x, y} : Edge α)) :
    Ζbf H V z p =
      Ζq H V z x y := by
  classical
  let e := Ζcf p hp
  have he := Ζbq p hp
  have heq : ({e.1, e.2} : Edge α) = ({x, y} : Edge α) :=
    he.2.symm.trans hpair
  have he1 : e.1 = x ∨ e.1 = y := by
    have hm : e.1 ∈ ({x, y} : Edge α) := by
      rw [← heq]
      simp
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hcases : (e.1 = x ∧ e.2 = y) ∨ (e.1 = y ∧ e.2 = x) := by
    rcases he1 with h1 | h1
    · have hm : e.2 ∈ ({x, y} : Edge α) := by
        rw [← heq]
        simp
      rcases (show e.2 = x ∨ e.2 = y by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hm) with h2 | h2
      · exact False.elim (he.1 (h1.trans h2.symm))
      · exact Or.inl ⟨h1, h2⟩
    · have hm : e.2 ∈ ({x, y} : Edge α) := by
        rw [← heq]
        simp
      rcases (show e.2 = x ∨ e.2 = y by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hm) with h2 | h2
      · exact Or.inr ⟨h1, h2⟩
      · exact False.elim (he.1 (h1.trans h2.symm))
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [Ζbf, hp, e, h1, h2]
  · rw [Ζin]
    simp [Ζbf, hp, e, h1, h2]
private theorem Ζtb
    (H : Family α) (V : Edge α) (z : α) :
    Ζaf H V z ⊆ (V.erase z).powersetCard 2 := by
  intro p hp
  obtain ⟨hpV, hzNot, _⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpSub, hpCard⟩ := Finset.mem_powersetCard.mp hpV
  apply Finset.mem_powersetCard.mpr
  constructor
  · intro t ht
    exact Finset.mem_erase.mpr
      ⟨fun htz => hzNot (htz ▸ ht), hpSub ht⟩
  · exact hpCard
private theorem Ζou
    (H : Family α) (V : Edge α) {z x : α}
    (hx : x ∈ V.erase z) :
    Ζk H V z x =
      ((V.erase z).erase x).filter
        (fun y => ({x, y} : Edge α) ∈ Ζaf H V z) := by
  ext y
  have hxV := (Finset.mem_erase.mp hx).2
  have hzx : z ≠ x := Ne.symm (Finset.mem_erase.mp hx).1
  constructor
  · intro hy
    have hLink := (Ζik H V hxV hzx).mp hy
    obtain ⟨hyV, hyNot, _⟩ := Finset.mem_filter.mp hy
    have hyz : y ≠ z := by
      intro h
      exact hyNot (by simp [h])
    have hyx : y ≠ x := by
      intro h
      exact hyNot (by simp [h])
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr
        ⟨hyx, Finset.mem_erase.mpr ⟨hyz, hyV⟩⟩,
        hLink⟩
  · intro hy
    exact (Ζik H V hxV hzx).mpr
      (Finset.mem_filter.mp hy).2
theorem Ζqf
    (H : Family α) (V : Edge α) :
    Ζbv H V / 2 =
      ∑ z ∈ V, ∑ p ∈ Ζaf H V z,
        Ζbf H V z p := by
  have hRoot (z : α) (hz : z ∈ V) :
      (∑ x ∈ V.erase z,
        ∑ y ∈ Ζk H V z x,
          Ζq H V z x y) =
        2 * (∑ p ∈ Ζaf H V z,
          Ζbf H V z p) := by
    let F : Edge α → ℚ := fun p =>
      if p ∈ Ζaf H V z then Ζbf H V z p else 0
    have hOrdered := Ζem
      (V.erase z) F
    have hLeft :
        (∑ x ∈ V.erase z,
          ∑ y ∈ Ζk H V z x,
            Ζq H V z x y) =
          ∑ x ∈ V.erase z,
            ∑ y ∈ (V.erase z).erase x,
              F ({x, y} : Edge α) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Ζou H V hx]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro y hy
      by_cases hxyLink :
          ({x, y} : Edge α) ∈ Ζaf H V z
      · have hxy : x ≠ y := Ne.symm (Finset.mem_erase.mp hy).1
        simp only [F, hxyLink, ↓reduceIte]
        rw [Ζfj H V
          ({x, y} : Edge α) z x y (Finset.card_pair hxy) rfl]
      · simp [F, hxyLink]
    have hRight :
        (∑ p ∈ (V.erase z).powersetCard 2, F p) =
          ∑ p ∈ Ζaf H V z, Ζbf H V z p := by
      have hSub := Ζtb H V z
      calc
        (∑ p ∈ (V.erase z).powersetCard 2, F p) =
            ∑ p ∈ Ζaf H V z, F p := by
          symm
          apply Finset.sum_subset hSub
          intro p hp hnot
          simp [F, hnot]
        _ = ∑ p ∈ Ζaf H V z,
              Ζbf H V z p := by
          apply Finset.sum_congr rfl
          intro p hp
          simp [F, hp]
    rw [← hLeft, hRight] at hOrdered
    exact hOrdered
  have hSum :
      Ζbv H V =
        2 * (∑ z ∈ V, ∑ p ∈ Ζaf H V z,
          Ζbf H V z p) := by
    unfold Ζbv
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z hz
    exact hRoot z hz
  rw [hSum]
  ring
theorem Ζnd
    (H : Family α) (V p : Edge α) {z : α}
    (hp : p ∈ Ζaf H V z) :
    (∑ v ∈ V.erase z, Ζea H V z v p) =
      ∑ v ∈ (Ζb H V p).erase z,
        Ζw H V z v p := by
  classical
  have hSub : (Ζb H V p).erase z ⊆ V.erase z := by
    intro v hv
    obtain ⟨hvz, hvN⟩ := Finset.mem_erase.mp hv
    exact Finset.mem_erase.mpr
      ⟨hvz, Ζgg H V p hvN⟩
  calc
    (∑ v ∈ V.erase z, Ζea H V z v p) =
        ∑ v ∈ V.erase z,
          if v ∈ (Ζb H V p).erase z then
            Ζw H V z v p else 0 := by
      apply Finset.sum_congr rfl
      intro v hv
      simp [Ζea, hp]
    _ = ∑ v ∈ (Ζb H V p).erase z,
          Ζw H V z v p := by
      rw [← Finset.sum_filter]
      congr 1
      ext v
      simp only [Finset.mem_filter]
      constructor
      · intro hv
        exact hv.2
      · intro hv
        exact ⟨hSub hv, hv⟩
theorem Ζub
    (H : Family α) (V p : Edge α) {z : α}
    (hzV : z ∈ V) (hp : p ∈ Ζaf H V z) :
    Ζbf H V z p =
      (if (Ζb H V p).card = 1 then
        Ζbf H V z p else 0) +
      ∑ v ∈ V.erase z, Ζea H V z v p := by
  classical
  have hp2 : p.card = 2 :=
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp).1).2
  let e := Ζcf p hp2
  have he := Ζbq p hp2
  have hsource : ({e.1, e.2} : Edge α) ∈ Ζaf H V z := by
    rw [← he.2]
    exact hp
  have hzN : z ∈ Ζb H V p := by
    rw [he.2]
    exact Ζv H V hzV hsource
  have hPos : 0 < (Ζb H V p).card :=
    Finset.card_pos.mpr ⟨z, hzN⟩
  have hSent := Ζnd H V p hp
  by_cases hOne : (Ζb H V p).card = 1
  · have hEraseCard : ((Ζb H V p).erase z).card = 0 := by
      have hCard := Finset.card_erase_add_one hzN
      omega
    have hEraseEmpty : (Ζb H V p).erase z = ∅ :=
      Finset.card_eq_zero.mp hEraseCard
    rw [hSent, hEraseEmpty]
    simp [hOne]
  · have hAtLeastTwo : 2 ≤ (Ζb H V p).card := by omega
    have hAtLeastTwo' :
        2 ≤ (Ζb H V ({e.1, e.2} : Edge α)).card := by
      exact he.2 ▸ hAtLeastTwo
    have hConserve := Ζqy
      H V hzV hsource hAtLeastTwo'
    have hWeight : Ζbf H V z p =
        Ζq H V z e.1 e.2 :=
      Ζfj H V p z e.1 e.2 hp2 he.2
    have hCharges :
        (∑ v ∈ (Ζb H V p).erase z,
          Ζw H V z v p) =
        ∑ v ∈ (Ζb H V ({e.1, e.2} : Edge α)).erase z,
          Ζh H V z e.1 e.2 v := by
      have hN : Ζb H V p =
          Ζb H V ({e.1, e.2} : Edge α) := by
        rw [he.2]
      rw [hN]
      apply Finset.sum_congr rfl
      intro v hv
      exact Ζaa
        H V p z v e.1 e.2 hp2 he.2
    rw [hSent, hCharges, hConserve, hWeight]
    simp [hOne]
noncomputable def Ζdh
    (H : Family α) (V : Edge α) : ℚ := by
  classical
  exact ∑ z ∈ V, ∑ p ∈ Ζaf H V z,
    if (Ζb H V p).card = 1 then
      Ζbf H V z p else 0
theorem Ζnt
    (H : Family α) (V : Edge α) :
    (∑ z ∈ V, ∑ p ∈ Ζaf H V z,
      Ζbf H V z p) =
      Ζdh H V +
        Ζez H V := by
  classical
  calc
    (∑ z ∈ V, ∑ p ∈ Ζaf H V z,
      Ζbf H V z p) =
        ∑ z ∈ V, ∑ p ∈ Ζaf H V z,
          ((if (Ζb H V p).card = 1 then
              Ζbf H V z p else 0) +
            ∑ v ∈ V.erase z, Ζea H V z v p) := by
      apply Finset.sum_congr rfl
      intro z hz
      apply Finset.sum_congr rfl
      intro p hp
      exact Ζub H V p hz hp
    _ = Ζdh H V +
          Ζez H V := by
      simp [Ζdh, Ζez,
        Finset.sum_add_distrib]
theorem Ζpn
    (H : Family α) (V : Edge α) :
    Ζbv H V / 2 =
      Ζdh H V +
        Ζbo H V := by
  rw [Ζqf,
    Ζnt,
    Ζpk]
theorem Ζne
    (H : Family α) (V p : Edge α) {z : α}
    (hp : p ∈ Ζaf H V z) :
    Ζbf H V z p < 2 := by
  have hp2 : p.card = 2 :=
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp).1).2
  let e := Ζcf p hp2
  have he := Ζbq p hp2
  have hsource : ({e.1, e.2} : Edge α) ∈ Ζaf H V z := by
    rw [← he.2]
    exact hp
  rw [Ζfj H V p z e.1 e.2 hp2 he.2]
  exact Ζlr H V hsource he.1
theorem Ζkt
    (H : Family α) (V : Edge α)
    (hU : Uniform 3 H)
    (hGround : ∀ E ∈ H, E ⊆ V) :
    Ζdh H V ≤
      2 * ((Ζca H V).card : ℚ) := by
  classical
  have hSwap :
      Ζdh H V =
        ∑ p ∈ V.powersetCard 2,
          ∑ z ∈ Ζb H V p,
            if (Ζb H V p).card = 1 then
              Ζbf H V z p else 0 := by
    unfold Ζdh
    apply Finset.sum_comm'
    intro z p
    simp only [Ζaf, Ζb, Finset.mem_filter]
    tauto
  have hFilter :
      (V.powersetCard 2).filter
        (fun p => (Ζb H V p).card = 1) =
          Ζca H V := by
    ext p
    simp only [Finset.mem_filter, Ζca]
    constructor
    · rintro ⟨hpV, hd1⟩
      have hPos : 0 < (Ζb H V p).card := by omega
      have hNonempty : (Ζb H V p).Nonempty :=
        Finset.card_pos.mp hPos
      exact ⟨(Ζfg
        H V p hU hGround hpV).mpr hNonempty, hd1⟩
    · rintro ⟨hpUsed, hd1⟩
      exact ⟨Ζhj H V hpUsed, hd1⟩
  calc
    Ζdh H V =
        ∑ p ∈ V.powersetCard 2,
          if (Ζb H V p).card = 1 then
            ∑ z ∈ Ζb H V p,
              Ζbf H V z p else 0 := by
        rw [hSwap]
        apply Finset.sum_congr rfl
        intro p hp
        split_ifs <;> simp_all
    _ = ∑ p ∈ Ζca H V,
          ∑ z ∈ Ζb H V p,
            Ζbf H V z p := by
        rw [← Finset.sum_filter, hFilter]
    _ ≤ ∑ p ∈ Ζca H V, (2 : ℚ) := by
        apply Finset.sum_le_sum
        intro p hp
        have hpV : p ∈ V.powersetCard 2 :=
          Ζhj H V (Finset.mem_filter.mp hp).1
        have hd1 : (Ζb H V p).card = 1 :=
          (Finset.mem_filter.mp hp).2
        obtain ⟨z, hN⟩ :=
          Finset.card_eq_one.mp hd1
        have hzN : z ∈ Ζb H V p := hN.symm ▸ (by simp)
        have hroot : p ∈ Ζaf H V z :=
          Finset.mem_filter.mpr
            ⟨hpV, (Finset.mem_filter.mp hzN).2⟩
        rw [hN]
        simp
        exact (Ζne H V p hroot).le
    _ = 2 * ((Ζca H V).card : ℚ) := by
        simp
        ring
theorem Ζlm
    (H : Family α) (V : Edge α)
    (hU : Uniform 3 H)
    (hGround : ∀ E ∈ H, E ⊆ V)
    (hIncoming :
      Ζbo H V ≤
        4 * ((Ζcb H V).card : ℚ) +
        2 * ((Ζau H V).card : ℚ) +
        Ζgr H V) :
    Ζbv H V / 2 ≤
      2 * ((Ζca H V).card : ℚ) +
      4 * ((Ζcb H V).card : ℚ) +
      2 * ((Ζau H V).card : ℚ) +
      Ζgr H V := by
  have hConserve := Ζpn H V
  have hRetained :=
    Ζkt H V hU hGround
  linarith
theorem Ζcj
    (H : Family α) (V : Edge α) {z v : α}
    (hzv : z ≠ v) :
    Ζp H V ({z, v} : Edge α) =
      Ζak H V z v := by
  classical
  let q : Edge α := {z, v}
  have hq2 : q.card = 2 := Finset.card_pair hzv
  let e := Ζcf q hq2
  have he := Ζbq q hq2
  have heq : ({e.1, e.2} : Edge α) = ({z, v} : Edge α) := by
    simpa [q] using he.2.symm
  have he1 : e.1 = z ∨ e.1 = v := by
    have hm : e.1 ∈ ({z, v} : Edge α) := by
      rw [← heq]
      simp
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hcases : (e.1 = z ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = z) := by
    rcases he1 with h1 | h1
    · have hm : e.2 ∈ ({z, v} : Edge α) := by
        rw [← heq]
        simp
      rcases (show e.2 = z ∨ e.2 = v by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hm) with h2 | h2
      · exact False.elim (he.1 (h1.trans h2.symm))
      · exact Or.inl ⟨h1, h2⟩
    · have hm : e.2 ∈ ({z, v} : Edge α) := by
        rw [← heq]
        simp
      rcases (show e.2 = z ∨ e.2 = v by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hm) with h2 | h2
      · exact Or.inr ⟨h1, h2⟩
      · exact False.elim (he.1 (h1.trans h2.symm))
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [Ζp, hq2, q, e, h1, h2]
  · have hComm := Ζta H V v z
    simp [Ζp, hq2, q, e, h1, h2] at hComm ⊢
    exact hComm
theorem Ζqg
    (H : Family α) (V : Edge α) :
    Ζbo H V =
      ∑ q ∈ Ζac H V, Ζp H V q := by
  classical
  let F : α → α → ℚ := fun z v =>
    ∑ p ∈ Ζc H V ({z, v} : Edge α),
      Ζw H V z v p
  let G : Edge α → ℚ := Ζp H V
  have hPair (z v : α) (hzv : z ≠ v) :
      G ({z, v} : Edge α) = F z v + F v z := by
    change Ζp H V ({z, v} : Edge α) =
      (∑ p ∈ Ζc H V ({z, v} : Edge α),
        Ζw H V z v p) +
      (∑ p ∈ Ζc H V ({v, z} : Edge α),
        Ζw H V v z p)
    rw [Ζcj H V hzv]
    unfold Ζak
    rw [Finset.sum_add_distrib]
    simp only [Finset.pair_comm]
  have hOrdered := Ζem V G
  have hSwap :
      (∑ z ∈ V, ∑ v ∈ V.erase z, F v z) =
        ∑ z ∈ V, ∑ v ∈ V.erase z, F z v := by
    apply Finset.sum_comm'
    intro z v
    constructor
    · rintro ⟨hzV, hv⟩
      obtain ⟨hvz, hvV⟩ := Finset.mem_erase.mp hv
      exact ⟨Finset.mem_erase.mpr ⟨hvz.symm, hzV⟩, hvV⟩
    · rintro ⟨hz, hvV⟩
      obtain ⟨hzv, hzV⟩ := Finset.mem_erase.mp hz
      exact ⟨hzV, Finset.mem_erase.mpr ⟨hzv.symm, hvV⟩⟩
  have hExpand :
      (∑ z ∈ V, ∑ v ∈ V.erase z,
        G ({z, v} : Edge α)) =
        2 * (∑ z ∈ V, ∑ v ∈ V.erase z, F z v) := by
    calc
      (∑ z ∈ V, ∑ v ∈ V.erase z,
        G ({z, v} : Edge α)) =
          ∑ z ∈ V, ∑ v ∈ V.erase z,
            (F z v + F v z) := by
        apply Finset.sum_congr rfl
        intro z hz
        apply Finset.sum_congr rfl
        intro v hv
        exact hPair z v (Ne.symm (Finset.mem_erase.mp hv).1)
      _ = 2 * (∑ z ∈ V, ∑ v ∈ V.erase z, F z v) := by
        simp only [Finset.sum_add_distrib, ← hSwap]
        ring
  have hAll :
      Ζbo H V =
        ∑ q ∈ V.powersetCard 2, G q := by
    unfold Ζbo
    change (∑ z ∈ V, ∑ v ∈ V.erase z, F z v) = _
    rw [hExpand] at hOrdered
    linarith
  calc
    Ζbo H V =
        ∑ q ∈ V.powersetCard 2, G q := hAll
    _ = ∑ q ∈ Ζac H V, G q := by
      symm
      apply Finset.sum_subset (Ζbr H V)
      intro q hqV hqNot
      have hEmpty : Ζc H V q = ∅ := by
        by_contra h
        have hNonempty : (Ζc H V q).Nonempty :=
          Finset.nonempty_iff_ne_empty.mpr h
        exact hqNot ((Ζas H V q).mpr
          ⟨hqV, hNonempty⟩)
      have hq2 := (Finset.mem_powersetCard.mp hqV).2
      let e := Ζcf q hq2
      have he := Ζbq q hq2
      have hLinkEmpty :
          Ζc H V ({e.1, e.2} : Edge α) = ∅ :=
        he.2.symm ▸ hEmpty
      simp only [G, Ζp, Ζom hq2]
      change Ζak H V e.1 e.2 = 0
      simp [Ζak, hLinkEmpty]
end JSP523.Rank3
end
section
namespace JSP523.Rank3
variable {α : Type*} [DecidableEq α]
theorem Ζlx
    (H : Family α) (V : Edge α) (Ξ : ℚ)
    (hU : Uniform 3 H) (hAdm : Admissible H)
    (hGround : ∀ E ∈ H, E ⊆ V)
    (hCapacity :
      Ζbv H V / 2 ≤
        2 * ((Ζca H V).card : ℚ) +
        4 * ((Ζcb H V).card : ℚ) +
        2 * ((Ζau H V).card : ℚ) + Ξ) :
    6 * (2 * (H.card : ℚ) -
      ((Ζbp H V).card : ℚ) -
      ((Ζac H V).card : ℚ)) ≤
      Ξ - ∑ E ∈ H, Ζax H V E := by
  have hLedger := Ζvg H V hU hGround
  have hPayment := Ζmh
    V hAdm hU hGround
  linarith
theorem Ζlf
    (H : Family α) (V : Edge α) (Ξ : ℚ)
    (hU : Uniform 3 H) (hAdm : Admissible H)
    (hGround : ∀ E ∈ H, E ⊆ V)
    (hCapacity :
      Ζbv H V / 2 ≤
        2 * ((Ζca H V).card : ℚ) +
        4 * ((Ζcb H V).card : ℚ) +
        2 * ((Ζau H V).card : ℚ) + Ξ)
    (hPaid : Ξ ≤ ∑ E ∈ H, Ζax H V E) :
    2 * H.card ≤
      (Ζbp H V).card + (Ζac H V).card := by
  have hDefect := Ζlx
    H V Ξ hU hAdm hGround hCapacity
  have hRational : 2 * (H.card : ℚ) ≤
      ((Ζbp H V).card : ℚ) +
      ((Ζac H V).card : ℚ) := by
    linarith
  exact_mod_cast hRational
end JSP523.Rank3
end
section
namespace JSP523.Rank3
section ReceiverCapacityExtended
variable {α : Type*} [DecidableEq α]

theorem Ζov
    {H : Family α} {V : Edge α} {z v x y u : α}
    (hH : Admissible H) (hzV : z ∈ V) (hvV : v ∈ V)
    (hzv : z ≠ v) (hxy : x ≠ y) (hxu : x ≠ u) (hyu : y ≠ u)
    (h₁ : ({x, y} : Edge α) ∈ Ζc H V ({z, v} : Edge α))
    (h₂ : ({x, u} : Edge α) ∈ Ζc H V ({z, v} : Edge α))
    (hcard : (Ζc H V ({z, v} : Edge α)).card = 2)
    (hrecipStar : ∀ p ∈ Ζc H V ({y, u} : Edge α), x ∈ p)
    (hrecipLarge : 3 ≤ (Ζc H V ({y, u} : Edge α)).card) :
    Ζak H V z v ≤ 2 := by
  have h₁rev : ({x, y} : Edge α) ∈ Ζc H V ({v, z} : Edge α) := by
    simpa only [Finset.pair_comm] using h₁
  have h₂rev : ({x, u} : Edge α) ∈ Ζc H V ({v, z} : Edge α) := by
    simpa only [Finset.pair_comm] using h₂
  have h₁or := (Ζr H V hzv _).mp h₁
  have h₂or := (Ζr H V hzv _).mp h₂
  have h₁revOr := (Ζr H V (Ne.symm hzv) _).mp h₁rev
  have h₂revOr := (Ζr H V (Ne.symm hzv) _).mp h₂rev
  have hpv := Ζbk H V hvV hxy hxu hyu h₁or h₂or
  have hpz := Ζbk H V hzV hxy hxu hyu h₁revOr h₂revOr
  have hpv' : ({x, v} : Edge α) ∈ Ζc H V ({y, u} : Edge α) := by
    simpa only [Finset.pair_comm] using hpv
  have hpz' : ({x, z} : Edge α) ∈ Ζc H V ({y, u} : Edge α) := by
    simpa only [Finset.pair_comm] using hpz
  have hpvNePz : ({x, v} : Edge α) ≠ ({x, z} : Edge α) := by
    intro he
    have hv : v ∈ ({x, z} : Edge α) := by rw [← he]; simp
    rcases Finset.mem_insert.mp hv with hvx | hvz
    · have hxv : x ≠ v := Finset.card_pair_eq_two_iff.mp
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hpv').1).2
      exact hxv hvx.symm
    · exact hzv (Finset.mem_singleton.mp hvz).symm
  have hnotSub : ¬ Ζc H V ({y, u} : Edge α) ⊆
      ({({x, v} : Edge α), ({x, z} : Edge α)} : Family α) := by
    intro hsub
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hpvNePz] at hle
    omega
  obtain ⟨p, hp, hpnot⟩ := Finset.not_subset.mp hnotSub
  have hpneqv : p ≠ ({x, v} : Edge α) := by
    intro he
    apply hpnot
    rw [he]
    simp
  have hpneqz : p ≠ ({x, z} : Edge α) := by
    intro he
    apply hpnot
    rw [he]
    simp
  have hpx : x ∈ p := hrecipStar p hp
  obtain ⟨a, b, hab, hpEq⟩ :=
    Finset.card_eq_two.mp ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp).1).2)
  have hxa : x = a ∨ x = b := by
    have hxmem : x ∈ ({a, b} : Edge α) := by simpa [hpEq] using hpx
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hxmem
  let t : α := if x = a then b else a
  have hxt : x ≠ t := by
    dsimp [t]
    split_ifs with h
    · intro hxb
      exact hab (h.symm.trans hxb)
    · exact h
  have hpPair : p = ({x, t} : Edge α) := by
    rw [hpEq]
    dsimp [t]
    split_ifs with h
    · simp [h]
    · have hb : x = b := by
        rcases hxa with h' | h'
        · exact (h h').elim
        · exact h'
      simp [Finset.pair_comm, h, hb]
  obtain ⟨_, _, _, _, _, hdis, _, _⟩ := (Finset.mem_filter.mp hp).2
  have hty : t ≠ y := by
    intro h
    have htmem : t ∈ p := by rw [hpPair]; simp
    exact (Finset.disjoint_left.mp hdis) htmem (by simp [h])
  have htu : t ≠ u := by
    intro h
    have htmem : t ∈ p := by rw [hpPair]; simp
    exact (Finset.disjoint_left.mp hdis) htmem (by simp [h])
  have htv : t ≠ v := by
    intro h
    apply hpneqv
    rw [hpPair, h]
  have htz : t ≠ z := by
    intro h
    apply hpneqz
    rw [hpPair, h]
  have hs₁ := Ζam hzv h₁
  have hs₂ := Ζam hzv h₂
  have htSource : ({x, t} : Edge α) ∈ Ζaf H V y := by
    have hroot := Ζam hyu hp
    simpa only [hpPair] using hroot.1
  have hrootT := Finset.mem_filter.mp htSource
  have htV : t ∈ V :=
    (Finset.mem_powersetCard.mp hrootT.1).1 (by simp)
  have hTriple : ({x, y} : Edge α) ∪ {t} ∈ H := by
    have heq : ({x, y} : Edge α) ∪ {t} = ({x, t} : Edge α) ∪ {y} := by
      ext w
      simp [Finset.mem_union, Finset.mem_insert, or_comm, or_left_comm, or_assoc]
    rw [heq]
    exact hrootT.2.2
  have htXY : t ∈ Ζb H V ({x, y} : Edge α) := by
    apply Finset.mem_filter.mpr
    constructor
    · exact htV
    · constructor
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        intro ht
        rcases (show t = x ∨ t = y by
          simpa only [Finset.mem_insert, Finset.mem_singleton] using ht) with htx | hty'
        · exact hxt htx.symm
        · exact hty hty'
      · exact hTriple
  have hTripleU : ({x, u} : Edge α) ∪ {t} ∈ H := by
    have hrootU := Ζam hyu hp
    have hm := Finset.mem_filter.mp hrootU.2
    rw [hpPair] at hm
    have heq : ({x, u} : Edge α) ∪ {t} = ({x, t} : Edge α) ∪ {u} := by
      ext w
      simp [Finset.mem_union, Finset.mem_insert, or_comm, or_left_comm, or_assoc]
    rw [heq]
    exact hm.2.2
  have htXU : t ∈ Ζb H V ({x, u} : Edge α) := by
    apply Finset.mem_filter.mpr
    constructor
    · exact htV
    · constructor
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        intro ht
        rcases (show t = x ∨ t = u by
          simpa only [Finset.mem_insert, Finset.mem_singleton] using ht) with htx | htu'
        · exact hxt htx.symm
        · exact htu htu'
      · exact hTripleU
  have hdegXY : 3 ≤ (Ζb H V ({x, y} : Edge α)).card := by
    have hsub : ({z, v, t} : Finset α) ⊆ Ζb H V ({x, y} : Edge α) := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact Ζv H V hzV hs₁.1
      · exact Ζv H V hvV hs₁.2
      · exact htXY
    have hcard3 : ({z, v, t} : Finset α).card = 3 := by
      simp [hzv, Ne.symm hzv, htz, Ne.symm htz, htv, Ne.symm htv]
    rw [← hcard3]
    exact Finset.card_le_card hsub
  have hdegXU : 3 ≤ (Ζb H V ({x, u} : Edge α)).card := by
    have hsub : ({z, v, t} : Finset α) ⊆ Ζb H V ({x, u} : Edge α) := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact Ζv H V hzV hs₂.1
      · exact Ζv H V hvV hs₂.2
      · exact htXU
    have hcard3 : ({z, v, t} : Finset α).card = 3 := by
      simp [hzv, Ne.symm hzv, htz, Ne.symm htz, htv, Ne.symm htv]
    rw [← hcard3]
    exact Finset.card_le_card hsub
  have hvXY : v ∈ (Ζb H V ({x, y} : Edge α)).erase z :=
    Finset.mem_erase.mpr ⟨Ne.symm hzv,
      Ζv H V hvV hs₁.2⟩
  have hzXY : z ∈ (Ζb H V ({x, y} : Edge α)).erase v :=
    Finset.mem_erase.mpr ⟨hzv, Ζv H V hzV hs₁.1⟩
  have hvXU : v ∈ (Ζb H V ({x, u} : Edge α)).erase z :=
    Finset.mem_erase.mpr ⟨Ne.symm hzv,
      Ζv H V hvV hs₂.2⟩
  have hzXU : z ∈ (Ζb H V ({x, u} : Edge α)).erase v :=
    Finset.mem_erase.mpr ⟨hzv, Ζv H V hzV hs₂.1⟩
  have hcharge₁ := Ζdg hH hzV hs₁.1 hxy hvXY hcard
  have hcharge₂ := Ζdg hH hvV hs₁.2 hxy hzXY
    (by simpa only [Finset.pair_comm] using hcard)
  have hcharge₃ := Ζdg hH hzV hs₂.1 hxu hvXU hcard
  have hcharge₄ := Ζdg hH hvV hs₂.2 hxu hzXU
    (by simpa only [Finset.pair_comm] using hcard)
  have hdenXY : 1 / (((Ζb H V ({x, y} : Edge α)).card : ℚ) - 1) ≤ 1 / 2 := by
    have hd : (3 : ℚ) ≤ (Ζb H V ({x, y} : Edge α)).card := by exact_mod_cast hdegXY
    have hdpos : (0 : ℚ) < ((Ζb H V ({x, y} : Edge α)).card : ℚ) - 1 := by linarith
    apply (div_le_iff₀ hdpos).2
    norm_num
    linarith
  have hdenXU : 1 / (((Ζb H V ({x, u} : Edge α)).card : ℚ) - 1) ≤ 1 / 2 := by
    have hd : (3 : ℚ) ≤ (Ζb H V ({x, u} : Edge α)).card := by exact_mod_cast hdegXU
    have hdpos : (0 : ℚ) < ((Ζb H V ({x, u} : Edge α)).card : ℚ) - 1 := by linarith
    apply (div_le_iff₀ hdpos).2
    norm_num
    linarith
  have hne : ({x, y} : Edge α) ≠ ({x, u} : Edge α) := by
    intro he
    have hyMem : y ∈ ({x, u} : Edge α) := by rw [← he]; simp
    rcases Finset.mem_insert.mp hyMem with h | h
    · exact hxy h.symm
    · exact hyu (Finset.mem_singleton.mp h)
  have hcell := Ζee H V h₁ h₂ hne hcard
  have hxyCard : ({x, y} : Edge α).card = 2 := Finset.card_pair hxy
  have hxuCard : ({x, u} : Edge α).card = 2 := Finset.card_pair hxu
  have hrep₁ := Ζaa H V
    ({x, y} : Edge α) z v x y hxyCard rfl
  have hrep₂ := Ζaa H V
    ({x, y} : Edge α) v z x y hxyCard rfl
  have hrep₃ := Ζaa H V
    ({x, u} : Edge α) z v x u hxuCard rfl
  have hrep₄ := Ζaa H V
    ({x, u} : Edge α) v z x u hxuCard rfl
  rw [hcell, hrep₁, hrep₂, hrep₃, hrep₄]
  linarith [hcharge₁, hcharge₂, hcharge₃, hcharge₄, hdenXY, hdenXU]

theorem Ζkl
    {H : Family α} {V : Edge α} {z v x y u : α}
    (hH : Admissible H) (hzV : z ∈ V) (hvV : v ∈ V)
    (hyV : y ∈ V) (huV : u ∈ V)
    (hzv : z ≠ v) (hxy : x ≠ y) (hxu : x ≠ u) (hyu : y ≠ u)
    (h₁ : ({x, y} : Edge α) ∈ Ζc H V ({z, v} : Edge α))
    (h₂ : ({x, u} : Edge α) ∈ Ζc H V ({z, v} : Edge α))
    (hcard : (Ζc H V ({z, v} : Edge α)).card = 2)
    (hrecipLarge : 3 ≤ (Ζc H V ({y, u} : Edge α)).card)
    (hnocenter : ¬ ∃ a : α, ∀ p ∈ Ζc H V ({y, u} : Edge α), a ∈ p) :
    Ζad H V ({z, v} : Edge α) := by
  have h₁rev : ({x, y} : Edge α) ∈ Ζc H V ({v, z} : Edge α) := by
    simpa only [Finset.pair_comm] using h₁
  have h₂rev : ({x, u} : Edge α) ∈ Ζc H V ({v, z} : Edge α) := by
    simpa only [Finset.pair_comm] using h₂
  have h₁or := (Ζr H V hzv _).mp h₁
  have h₂or := (Ζr H V hzv _).mp h₂
  have h₁revOr := (Ζr H V (Ne.symm hzv) _).mp h₁rev
  have h₂revOr := (Ζr H V (Ne.symm hzv) _).mp h₂rev
  have hpv := Ζbk H V hvV hxy hxu hyu h₁or h₂or
  have hpz := Ζbk H V hzV hxy hxu hyu h₁revOr h₂revOr
  have hpv' : ({x, v} : Edge α) ∈ Ζc H V ({y, u} : Edge α) := by
    simpa only [Finset.pair_comm] using hpv
  have hpz' : ({x, z} : Edge α) ∈ Ζc H V ({y, u} : Edge α) := by
    simpa only [Finset.pair_comm] using hpz
  have hxv : x ≠ v := by
    have hc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hpv').1).2
    exact Finset.card_pair_eq_two_iff.mp hc
  have hxz : x ≠ z := by
    have hc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hpz').1).2
    exact Finset.card_pair_eq_two_iff.mp hc
  have hthird : ∃ p ∈ Ζc H V ({y, u} : Edge α), x ∉ p := by
    by_contra h
    apply hnocenter
    refine ⟨x, ?_⟩
    intro p hp
    by_contra hpx
    exact h ⟨p, hp, hpx⟩
  obtain ⟨p, hp, hpx⟩ := hthird
  have hpy : y ≠ u := hyu
  have hpCard : p.card = 2 :=
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp).1).2
  have hvp : v ∈ p := by
    by_contra hvp
    apply Ζfn hH hyu hp hpv'
    apply Finset.disjoint_left.mpr
    intro a ha hpair
    rcases Finset.mem_insert.mp hpair with hax | hav
    · exact hpx (hax ▸ ha)
    · exact hvp ((Finset.mem_singleton.mp hav) ▸ ha)
  have hzp : z ∈ p := by
    by_contra hzp
    apply Ζfn hH hyu hp hpz'
    apply Finset.disjoint_left.mpr
    intro a ha hpair
    rcases Finset.mem_insert.mp hpair with hax | haz
    · exact hpx (hax ▸ ha)
    · exact hzp ((Finset.mem_singleton.mp haz) ▸ ha)
  have hsub : ({z, v} : Edge α) ⊆ p := by
    intro a ha
    rcases Finset.mem_insert.mp ha with haz | hav
    · exact haz ▸ hzp
    · exact (Finset.mem_singleton.mp hav) ▸ hvp
  have hpEq : p = ({z, v} : Edge α) := by
    symm
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_pair hzv, hpCard]
  have hp3 : ({z, v} : Edge α) ∈ Ζc H V ({y, u} : Edge α) := by
    rw [← hpEq]
    exact hp
  have hpair₁ : ({x, z} : Edge α) ≠ ({x, v} : Edge α) := by
    intro he
    have hzm : z ∈ ({x, v} : Edge α) := by rw [← he]; simp
    rcases Finset.mem_insert.mp hzm with hzx | hzv'
    · exact hxz hzx.symm
    · exact hzv (Finset.mem_singleton.mp hzv')
  have hpair₂ : ({z, v} : Edge α) ≠ ({x, z} : Edge α) := by
    intro he
    have hvm : v ∈ ({x, z} : Edge α) := by rw [← he]; simp
    rcases Finset.mem_insert.mp hvm with hvx | hvz
    · exact hxv hvx.symm
    · exact hzv (Finset.mem_singleton.mp hvz).symm
  have hpair₃ : ({z, v} : Edge α) ≠ ({x, v} : Edge α) := by
    intro he
    have hzm : z ∈ ({x, v} : Edge α) := by rw [← he]; simp
    rcases Finset.mem_insert.mp hzm with hzx | hzv'
    · exact hxz hzx.symm
    · exact hzv (Finset.mem_singleton.mp hzv')
  have htriCard :
      ({({x, z} : Edge α), ({x, v} : Edge α), ({z, v} : Edge α)} : Family α).card = 3 := by
    have houter : ({x, z} : Edge α) ∉
        ({({x, v} : Edge α), ({z, v} : Edge α)} : Family α) := by
      simp [hpair₁, Ne.symm hpair₂]
    have hinner : ({x, v} : Edge α) ∉ ({({z, v} : Edge α)} : Family α) := by
      simp [Ne.symm hpair₃]
    rw [Finset.card_insert_of_notMem houter,
      Finset.card_insert_of_notMem hinner]
    simp
  have hCLCard : (Ζc H V ({y, u} : Edge α)).card = 3 := by
    have hclass := Ζra hH hyV huV hyu
    rcases hclass with ⟨a, hstar⟩ | hsmall
    · exact False.elim (hnocenter ⟨a, hstar⟩)
    · omega
  have htriSub :
      ({({x, z} : Edge α), ({x, v} : Edge α), ({z, v} : Edge α)} : Family α) ⊆
        Ζc H V ({y, u} : Edge α) := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with hq | hq | hq
    · simpa [hq] using hpz'
    · simpa [hq] using hpv'
    · simpa [hq] using hp3
  have htriEq : Ζc H V ({y, u} : Edge α) =
      ({({x, z} : Edge α), ({x, v} : Edge α), ({z, v} : Edge α)} : Family α) := by
    symm
    apply Finset.eq_of_subset_of_card_le htriSub
    rw [htriCard, hCLCard]
  have hneCores : ({x, y} : Edge α) ≠ ({x, u} : Edge α) := by
    intro he
    have hyMem : y ∈ ({x, u} : Edge α) := by rw [← he]; simp
    rcases Finset.mem_insert.mp hyMem with h | h
    · exact hxy h.symm
    · exact hyu (Finset.mem_singleton.mp h)
  have hsourceCard :
      ({({x, y} : Edge α), ({x, u} : Edge α)} : Family α).card = 2 :=
    Finset.card_pair hneCores
  have hsourceSub :
      ({({x, y} : Edge α), ({x, u} : Edge α)} : Family α) ⊆
        Ζc H V ({z, v} : Edge α) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with hp | hp
    · simpa [hp] using h₁
    · simpa [hp] using h₂
  have hsourceEq : Ζc H V ({z, v} : Edge α) =
      ({({x, y} : Edge α), ({x, u} : Edge α)} : Family α) := by
    symm
    apply Finset.eq_of_subset_of_card_le hsourceSub
    rw [hsourceCard, hcard]
  have hxV : x ∈ V := by
    have hpV := (Finset.mem_filter.mp h₁).1
    exact (Finset.mem_powersetCard.mp hpV).1 (by simp)
  exact ⟨z, v, x, y, u, hzV, hvV, hxV, hyV, huV, rfl, hsourceEq, htriEq⟩
end ReceiverCapacityExtended
end JSP523.Rank3
end
section
namespace JSP523.Rank3
theorem Ζnf
    {β : Type*} [DecidableEq β]
    (S : Finset β) (R : β → β) (f : β → ℚ)
    (hMap : ∀ q ∈ S, R q ∈ S)
    (hInv : ∀ q ∈ S, R (R q) = q)
    (hPair : ∀ q ∈ S, f q + f (R q) ≤ 4) :
    ∑ q ∈ S, f q ≤ 2 * (S.card : ℚ) := by
  have hSwap : (∑ q ∈ S, f (R q)) = ∑ q ∈ S, f q := by
    apply Finset.sum_bij (fun q _ => R q)
    · intro q hq
      exact hMap q hq
    · intro q hq r hr heq
      calc
        q = R (R q) := (hInv q hq).symm
        _ = R (R r) := by rw [heq]
        _ = r := hInv r hr
    · intro r hr
      exact ⟨R r, hMap r hr, hInv r hr⟩
    · intro q hq
      rfl
  have hSum : (∑ q ∈ S, (f q + f (R q))) ≤
      ∑ q ∈ S, (4 : ℚ) := by
    apply Finset.sum_le_sum
    intro q hq
    exact hPair q hq
  rw [Finset.sum_add_distrib, hSwap] at hSum
  simp only [Finset.sum_const, nsmul_eq_mul] at hSum
  nlinarith
end JSP523.Rank3
end
section
open scoped symmDiff
namespace JSP523.Rank3
section ReceiverGlobalCapacity
variable {α : Type*} [DecidableEq α]

theorem Ζhm
    {H : Family α} {V : Edge α} {z v x y : α}
    (hzV : z ∈ V) (hsource : ({x, y} : Edge α) ∈ Ζaf H V z)
    (hrecv : v ∈ (Ζb H V ({x, y} : Edge α)).erase z) :
    0 ≤ Ζh H V z x y v := by
  have hzcomp := Ζv H V hzV hsource
  have hrecv' := (Finset.mem_erase.mp hrecv).2
  have hne := (Finset.mem_erase.mp hrecv).1
  have hsub : ({z, v} : Edge α) ⊆ Ζb H V ({x, y} : Edge α) := by
    intro a ha
    rcases Finset.mem_insert.mp ha with haz | hav
    · exact haz ▸ hzcomp
    · exact (Finset.mem_singleton.mp hav) ▸ hrecv'
  have hdegree := Finset.card_le_card hsub
  have htwo : 2 ≤ ({z, v} : Edge α).card := by simp [Ne.symm hne]
  have hdegree' : 2 ≤ (Ζb H V ({x, y} : Edge α)).card := htwo.trans hdegree
  have hden : (0 : ℚ) < ((Ζb H V ({x, y} : Edge α)).card : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (Ζb H V ({x, y} : Edge α)).card := by exact_mod_cast hdegree'
    linarith
  simp [Ζh, hrecv, Ζao]
  exact div_nonneg (le_max_right _ _) (le_of_lt hden)

theorem Ζsk
    {p r a b : Edge α} (hpr : p ≠ r) (_hab : a ≠ b)
    (hset : ({p, r} : Family α) = {a, b}) :
    p ∆ r = a ∆ b := by
  have hp : p = a ∨ p = b := by
    have hm : p ∈ ({a, b} : Family α) := by rw [← hset]; simp
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  rcases hp with hpa | hpb
  · have hr : r = b := by
      have hm : r ∈ ({a, b} : Family α) := by rw [← hset]; simp
      rcases (show r = a ∨ r = b by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hm) with h | h
      · exact False.elim (hpr (hpa.trans h.symm))
      · exact h
    simp [hpa, hr]
  · have hr : r = a := by
      have hm : r ∈ ({a, b} : Family α) := by rw [← hset]; simp
      rcases (show r = a ∨ r = b by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hm) with h | h
      · exact h
      · exact False.elim (hpr (hpb.trans h.symm))
    ext w
    simp [Finset.mem_symmDiff, hpb, hr, or_comm]

noncomputable def Ζab (H : Family α) (V : Edge α) (q : Edge α) : Edge α := by
  classical
  if hc : (Ζc H V q).card = 2 then
    let e := Ζcf (Ζc H V q) hc
    exact e.1 ∆ e.2
  else exact ∅

theorem Ζaj
    (H : Family α) (V q : Edge α)
    (hc : (Ζc H V q).card = 2)
    {p r : Edge α} (hp : p ∈ Ζc H V q)
    (hr : r ∈ Ζc H V q) (hpr : p ≠ r) :
    Ζab H V q = p ∆ r := by
  classical
  have hset : ({p, r} : Family α) = Ζc H V q := by
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      rcases Finset.mem_insert.mp ht with h | h
      · simpa [h] using hp
      · exact (Finset.mem_singleton.mp h) ▸ hr
    · rw [Finset.card_pair hpr, hc]
  let e := Ζcf (Ζc H V q) hc
  have he := Ζbq (Ζc H V q) hc
  have hpair : ({p, r} : Family α) = ({e.1, e.2} : Family α) := by
    rw [hset, he.2]
  have hresult := Ζsk hpr he.1 hpair
  simpa [Ζab, hc, e] using hresult.symm

theorem Ζay {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, c} : Edge α) ∆ ({b, c} : Edge α) = {a, b} := by
  ext w
  by_cases hwa : w = a
  · subst w
    simp [Finset.mem_symmDiff, hab, hac]
  · by_cases hwb : w = b
    · subst w
      simp [Finset.mem_symmDiff, hab.symm, hbc]
    · by_cases hwc : w = c
      · subst w
        simp [Finset.mem_symmDiff, hac.symm, hbc.symm]
      · simp [Finset.mem_symmDiff, hwa, hwb, hwc]

theorem Ζhg
    {H : Family α} {V q : Edge α}
    (hH : Admissible H) (hq : q ∈ Ζau H V)
    (hrecip : Ζab H V q ∈ Ζau H V) :
    Ζab H V (Ζab H V q) = q := by
  classical
  have hqUsed := (Finset.mem_filter.mp hq).1
  have hqCard := (Finset.mem_filter.mp hq).2
  have hq2 : q.card = 2 :=
    (Finset.mem_powersetCard.mp (Ζbr H V hqUsed)).2
  let e := Ζcf q hq2
  have he := Ζbq q hq2
  have hqCardRep :
      (Ζc H V ({e.1, e.2} : Edge α)).card = 2 := by
    rw [← he.2]
    exact hqCard
  have hsub := (Finset.mem_powersetCard.mp (Ζbr H V hqUsed)).1
  have hsub' : ({e.1, e.2} : Edge α) ⊆ V := by rw [← he.2]; exact hsub
  have heV : e.1 ∈ V ∧ e.2 ∈ V :=
    ⟨hsub' (by simp), hsub' (by simp)⟩
  have hzv : e.1 ≠ e.2 := he.1
  have hrecipCard := (Finset.mem_filter.mp hrecip).2
  have hrecipUsed := (Finset.mem_filter.mp hrecip).1
  obtain ⟨x, y, u, hxy, hxu, hyu, hyV, huV, hcases⟩ :=
    Ζdn hH heV.1 heV.2 hzv
      hqCardRep
  have hcaseMap :
      Ζab H V q = ({y, u} : Edge α) ∨
      Ζab H V q = ({x, u} : Edge α) := by
    rcases hcases with ⟨hp, hr, _, _⟩ | ⟨hp, hr, _, _⟩
    ·
      have hne : ({x, y} : Edge α) ≠ ({x, u} : Edge α) := by
        intro hh
        have hyMem : y ∈ ({x, u} : Edge α) := by rw [← hh]; simp
        rcases Finset.mem_insert.mp hyMem with hyx | hyu'
        · exact hxy hyx.symm
        · exact hyu (Finset.mem_singleton.mp hyu')
      have hmap := Ζaj H V
        ({e.1, e.2} : Edge α) hqCardRep hp hr hne
      left
      rw [he.2, hmap]
      simpa only [Finset.pair_comm] using
        (Ζay hyu (Ne.symm hxy) (Ne.symm hxu))
    ·
      have hne : ({x, y} : Edge α) ≠ ({y, u} : Edge α) := by
        intro hh
        have hxMem : x ∈ ({y, u} : Edge α) := by rw [← hh]; simp
        rcases Finset.mem_insert.mp hxMem with hxy' | hxu'
        · exact hxy hxy'
        · exact hxu (Finset.mem_singleton.mp hxu')
      have hmap := Ζaj H V
        ({e.1, e.2} : Edge α) hqCardRep hp hr hne
      right
      rw [he.2, hmap]
      simpa only [Finset.pair_comm] using
        (Ζay hxu hxy (Ne.symm hyu))
  rcases hcaseMap with hq' | hq'
  ·
    have htargetCard : (Ζc H V ({y, u} : Edge α)).card = 2 := by
      rw [← hq']
      exact hrecipCard
    rcases hcases with ⟨_, _, hp, hr⟩ | ⟨hpOther, hrOther, _, _⟩
    · have hpc : ({e.2, x} : Edge α) ∈ Ζc H V ({y, u} : Edge α) := by
        simpa only [Finset.pair_comm] using hp
      have hrc : ({e.1, x} : Edge α) ∈ Ζc H V ({y, u} : Edge α) := by
        simpa only [Finset.pair_comm] using hr
      have hne : ({e.2, x} : Edge α) ≠ ({e.1, x} : Edge α) := by
        intro hh
        have hvMem : e.2 ∈ ({e.1, x} : Edge α) := by rw [← hh]; simp
        rcases Finset.mem_insert.mp hvMem with hvz | hvx
        · exact hzv hvz.symm
        · have hxv : x ≠ e.2 := by
            have hc := (Finset.mem_powersetCard.mp
              (Finset.mem_filter.mp hpc).1).2
            exact Ne.symm (Finset.card_pair_eq_two_iff.mp hc)
          exact hxv (Finset.mem_singleton.mp hvx).symm
      have hback := Ζaj H V
        ({y, u} : Edge α) htargetCard hpc hrc hne
      rw [hq', hback]
      have he2x : e.2 ≠ x := Finset.card_pair_eq_two_iff.mp
        ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hpc).1).2)
      have he1x : e.1 ≠ x := Finset.card_pair_eq_two_iff.mp
        ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hrc).1).2)
      calc
        ({e.2, x} : Edge α) ∆ {e.1, x} = {e.2, e.1} :=
          Ζay (Ne.symm hzv) he2x he1x
        _ = ({e.1, e.2} : Edge α) := Finset.pair_comm e.2 e.1
        _ = q := he.2.symm
    · have hother : Ζab H V q = ({x, u} : Edge α) := by
        have hne' : ({x, y} : Edge α) ≠ ({y, u} : Edge α) := by
          intro hh
          have hxMem : x ∈ ({y, u} : Edge α) := by rw [← hh]; simp
          rcases Finset.mem_insert.mp hxMem with hxy' | hxu'
          · exact hxy hxy'
          · exact hxu (Finset.mem_singleton.mp hxu')
        have hm := Ζaj H V
          ({e.1, e.2} : Edge α) hqCardRep hpOther hrOther hne'
        rw [he.2, hm]
        simpa only [Finset.pair_comm] using
          (Ζay hxu hxy (Ne.symm hyu))
      have : False := by
        have htarget : ({x, u} : Edge α) = ({y, u} : Edge α) := hother.symm.trans hq'
        have hxMem : x ∈ ({y, u} : Edge α) := by rw [← htarget]; simp
        rcases Finset.mem_insert.mp hxMem with hxy' | hxu'
        · exact hxy hxy'
        · exact hxu (Finset.mem_singleton.mp hxu')
      exact this.elim
  ·
    have htargetCard : (Ζc H V ({x, u} : Edge α)).card = 2 := by
      rw [← hq']
      exact hrecipCard
    rcases hcases with ⟨hpOther, hrOther, _, _⟩ | ⟨_, _, hp, hr⟩
    · have hother : Ζab H V q = ({y, u} : Edge α) := by
        have hne' : ({x, y} : Edge α) ≠ ({x, u} : Edge α) := by
          intro hh
          have hyMem : y ∈ ({x, u} : Edge α) := by rw [← hh]; simp
          rcases Finset.mem_insert.mp hyMem with hxy' | hyu'
          · exact hxy hxy'.symm
          · exact hyu (Finset.mem_singleton.mp hyu')
        have hm := Ζaj H V
          ({e.1, e.2} : Edge α) hqCardRep hpOther hrOther hne'
        rw [he.2, hm]
        simpa only [Finset.pair_comm] using
          (Ζay hyu (Ne.symm hxy) (Ne.symm hxu))
      have : False := by
        have htarget : ({y, u} : Edge α) = ({x, u} : Edge α) := hother.symm.trans hq'
        have hyMem : y ∈ ({x, u} : Edge α) := by rw [← htarget]; simp
        rcases Finset.mem_insert.mp hyMem with hxy' | hyu'
        · exact hxy hxy'.symm
        · exact hyu (Finset.mem_singleton.mp hyu')
      exact this.elim
    · have hpc : ({e.2, y} : Edge α) ∈ Ζc H V ({x, u} : Edge α) := by
        simpa only [Finset.pair_comm] using hp
      have hrc : ({e.1, y} : Edge α) ∈ Ζc H V ({x, u} : Edge α) := by
        simpa only [Finset.pair_comm] using hr
      have hne : ({e.2, y} : Edge α) ≠ ({e.1, y} : Edge α) := by
        intro hh
        have hvMem : e.2 ∈ ({e.1, y} : Edge α) := by rw [← hh]; simp
        rcases Finset.mem_insert.mp hvMem with hvz | hvy
        · exact hzv hvz.symm
        · have hyv : y ≠ e.2 := by
            have hc := (Finset.mem_powersetCard.mp
              (Finset.mem_filter.mp hpc).1).2
            exact Ne.symm (Finset.card_pair_eq_two_iff.mp hc)
          exact hyv (Finset.mem_singleton.mp hvy).symm
      have hback := Ζaj H V
        ({x, u} : Edge α) htargetCard hpc hrc hne
      rw [hq', hback]
      have he2y : e.2 ≠ y := Finset.card_pair_eq_two_iff.mp
        ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hpc).1).2)
      have he1y : e.1 ≠ y := Finset.card_pair_eq_two_iff.mp
        ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hrc).1).2)
      calc
        ({e.2, y} : Edge α) ∆ {e.1, y} = {e.2, e.1} :=
          Ζay (Ne.symm hzv) he2y he1y
        _ = ({e.1, e.2} : Edge α) := Finset.pair_comm e.2 e.1
        _ = q := he.2.symm

theorem Ζgx
    {H : Family α} {V q : Edge α} (hH : Admissible H)
    (hq : q ∈ Ζau H V) :
    2 ≤ (Ζc H V (Ζab H V q)).card := by
  classical
  have hqUsed := (Finset.mem_filter.mp hq).1
  have hqCard := (Finset.mem_filter.mp hq).2
  have hq2 : q.card = 2 := (Finset.mem_powersetCard.mp
    (Ζbr H V hqUsed)).2
  let e := Ζcf q hq2
  have he := Ζbq q hq2
  have hqCardRep :
      (Ζc H V ({e.1, e.2} : Edge α)).card = 2 := by
    rw [← he.2]
    exact hqCard
  have hsub := (Finset.mem_powersetCard.mp (Ζbr H V hqUsed)).1
  have hsub' : ({e.1, e.2} : Edge α) ⊆ V := by rw [← he.2]; exact hsub
  have heV : e.1 ∈ V ∧ e.2 ∈ V :=
    ⟨hsub' (by simp), hsub' (by simp)⟩
  obtain ⟨x, y, u, hxy, hxu, hyu, hyV, huV, hcases⟩ :=
    Ζdn hH heV.1 heV.2 he.1 hqCardRep
  rcases hcases with ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩
  · have hne : ({x, y} : Edge α) ≠ ({x, u} : Edge α) := by
      intro hh
      have hyMem : y ∈ ({x, u} : Edge α) := by rw [← hh]; simp
      rcases Finset.mem_insert.mp hyMem with hyx | hyu'
      · exact hxy hyx.symm
      · exact hyu (Finset.mem_singleton.mp hyu')
    have hmap := Ζaj H V
      ({e.1, e.2} : Edge α) hqCardRep h₁ h₂ hne
    have htarget : Ζab H V q = ({y, u} : Edge α) := by
      rw [he.2, hmap]
      simpa only [Finset.pair_comm] using
        (Ζay hyu (Ne.symm hxy) (Ne.symm hxu))
    have hp : ({e.2, x} : Edge α) ∈ Ζc H V ({y, u} : Edge α) := by
      simpa only [Finset.pair_comm] using h₃
    have hr : ({e.1, x} : Edge α) ∈ Ζc H V ({y, u} : Edge α) := by
      simpa only [Finset.pair_comm] using h₄
    have hne' : ({e.2, x} : Edge α) ≠ ({e.1, x} : Edge α) := by
      intro hh
      have he2mem : e.2 ∈ ({e.1, x} : Edge α) := by rw [← hh]; simp
      rcases Finset.mem_insert.mp he2mem with heq | heq
      · exact he.1 heq.symm
      · have hc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp).1).2
        have hxne : x ≠ e.2 := Ne.symm (Finset.card_pair_eq_two_iff.mp hc)
        exact hxne (Finset.mem_singleton.mp heq).symm
    have hcard := Ζht
      (Ζc H V ({y, u} : Edge α)) hp hr hne'
    rw [htarget]
    exact hcard
  · have hne : ({x, y} : Edge α) ≠ ({y, u} : Edge α) := by
      intro hh
      have hxMem : x ∈ ({y, u} : Edge α) := by rw [← hh]; simp
      rcases Finset.mem_insert.mp hxMem with hxy' | hxu'
      · exact hxy hxy'
      · exact hxu (Finset.mem_singleton.mp hxu')
    have hmap := Ζaj H V
      ({e.1, e.2} : Edge α) hqCardRep h₁ h₂ hne
    have htarget : Ζab H V q = ({x, u} : Edge α) := by
      rw [he.2, hmap]
      simpa only [Finset.pair_comm] using
        (Ζay hxu hxy (Ne.symm hyu))
    have hp : ({e.2, y} : Edge α) ∈ Ζc H V ({x, u} : Edge α) := by
      simpa only [Finset.pair_comm] using h₃
    have hr : ({e.1, y} : Edge α) ∈ Ζc H V ({x, u} : Edge α) := by
      simpa only [Finset.pair_comm] using h₄
    have hne' : ({e.2, y} : Edge α) ≠ ({e.1, y} : Edge α) := by
      intro hh
      have he2mem : e.2 ∈ ({e.1, y} : Edge α) := by rw [← hh]; simp
      rcases Finset.mem_insert.mp he2mem with heq | heq
      · exact he.1 heq.symm
      · have hc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp).1).2
        have hyne : y ≠ e.2 := Ne.symm (Finset.card_pair_eq_two_iff.mp hc)
        exact hyne (Finset.mem_singleton.mp heq).symm
    have hcard := Ζht
      (Ζc H V ({x, u} : Edge α)) hp hr hne'
    rw [htarget]
    exact hcard

noncomputable def Ζba
    (H : Family α) (V : Edge α) : Family α := by
  classical
  exact (Ζau H V).filter
    (fun q => Ζab H V q ∈ Ζau H V)

theorem Ζuc
    {H : Family α} {V : Edge α} (hH : Admissible H) (q : Edge α)
    (hq : q ∈ Ζba H V) :
    Ζab H V q ∈ Ζba H V := by
  classical
  have hdouble := (Finset.mem_filter.mp hq).1
  have htarget := (Finset.mem_filter.mp hq).2
  have hback := Ζhg hH hdouble htarget
  apply Finset.mem_filter.mpr
  exact ⟨htarget, hback.symm ▸ hdouble⟩

theorem Ζrb
    {H : Family α} {V : Edge α} (hH : Admissible H) (q : Edge α)
    (hq : q ∈ Ζba H V) :
    Ζab H V (Ζab H V q) = q := by
  classical
  exact Ζhg
    hH (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2

theorem Ζow
    {H : Family α} {V q : Edge α} (hH : Admissible H)
    (hq : q ∈ Ζba H V) :
    Ζp H V q +
      Ζp H V (Ζab H V q) ≤ 4 := by
  classical
  have hdouble := (Finset.mem_filter.mp hq).1
  have hrecipDouble := (Finset.mem_filter.mp hq).2
  have hqUsed := (Finset.mem_filter.mp hdouble).1
  have hqCard := (Finset.mem_filter.mp hdouble).2
  have hq2 : q.card = 2 := (Finset.mem_powersetCard.mp
    (Ζbr H V hqUsed)).2
  let e := Ζcf q hq2
  have he := Ζbq q hq2
  have hqCardRep :
      (Ζc H V ({e.1, e.2} : Edge α)).card = 2 := by
    rw [← he.2]
    exact hqCard
  have hsub := (Finset.mem_powersetCard.mp (Ζbr H V hqUsed)).1
  have hsub' : ({e.1, e.2} : Edge α) ⊆ V := by rw [← he.2]; exact hsub
  have heV : e.1 ∈ V ∧ e.2 ∈ V :=
    ⟨hsub' (by simp), hsub' (by simp)⟩
  have hchargeQ : Ζp H V q =
      Ζak H V e.1 e.2 := by
    rw [he.2]
    exact Ζcj H V he.1
  have hrecipCard := (Finset.mem_filter.mp hrecipDouble).2
  obtain ⟨x, y, u, hxy, hxu, hyu, hyV, huV, hcases⟩ :=
    Ζdn hH heV.1 heV.2 he.1 hqCardRep
  rcases hcases with ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩
  · have hne : ({x, y} : Edge α) ≠ ({x, u} : Edge α) := by
      intro hh
      have hyMem : y ∈ ({x, u} : Edge α) := by rw [← hh]; simp
      rcases Finset.mem_insert.mp hyMem with hyx | hyu'
      · exact hxy hyx.symm
      · exact hyu (Finset.mem_singleton.mp hyu')
    have hmap := Ζaj H V
      ({e.1, e.2} : Edge α) hqCardRep h₁ h₂ hne
    have htarget : Ζab H V q = ({y, u} : Edge α) := by
      rw [he.2, hmap]
      simpa only [Finset.pair_comm] using
        (Ζay hyu (Ne.symm hxy) (Ne.symm hxu))
    have htargetCard : (Ζc H V ({y, u} : Edge α)).card = 2 := by
      rw [← htarget]
      exact hrecipCard
    have h₃ : ({x, e.2} : Edge α) ∈ Ζc H V ({y, u} : Edge α) := by
      simpa only [Finset.pair_comm] using h₃
    have h₄ : ({x, e.1} : Edge α) ∈ Ζc H V ({y, u} : Edge α) := by
      simpa only [Finset.pair_comm] using h₄
    have hxv : x ≠ e.2 := Finset.card_pair_eq_two_iff.mp
      ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp h₃).1).2)
    have hxz : x ≠ e.1 := Finset.card_pair_eq_two_iff.mp
      ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp h₄).1).2)
    have hxV : x ∈ V := by
      exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h₁).1).1 (by simp)
    have hcap := Ζga hH
      hyV huV heV.1 heV.2 hxy hxu hxv hxz he.1 hyu h₁ h₂ h₃ h₄
      hqCardRep htargetCard
    have hchargeR : Ζp H V (Ζab H V q) =
        Ζak H V y u := by
      rw [htarget]
      exact Ζcj H V hyu
    rw [hchargeQ, hchargeR]
    exact hcap
  · have hne : ({x, y} : Edge α) ≠ ({y, u} : Edge α) := by
      intro hh
      have hxMem : x ∈ ({y, u} : Edge α) := by rw [← hh]; simp
      rcases Finset.mem_insert.mp hxMem with hxy' | hxu'
      · exact hxy hxy'
      · exact hxu (Finset.mem_singleton.mp hxu')
    have hmap := Ζaj H V
      ({e.1, e.2} : Edge α) hqCardRep h₁ h₂ hne
    have htarget : Ζab H V q = ({x, u} : Edge α) := by
      rw [he.2, hmap]
      simpa only [Finset.pair_comm] using
        (Ζay hxu hxy (Ne.symm hyu))
    have htargetCard : (Ζc H V ({x, u} : Edge α)).card = 2 := by
      rw [← htarget]
      exact hrecipCard
    have h₃ : ({y, e.2} : Edge α) ∈ Ζc H V ({x, u} : Edge α) := by
      simpa only [Finset.pair_comm] using h₃
    have h₄ : ({y, e.1} : Edge α) ∈ Ζc H V ({x, u} : Edge α) := by
      simpa only [Finset.pair_comm] using h₄
    have hyv : y ≠ e.2 := Finset.card_pair_eq_two_iff.mp
      ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp h₃).1).2)
    have hyz : y ≠ e.1 := Finset.card_pair_eq_two_iff.mp
      ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp h₄).1).2)
    have hxV : x ∈ V := by
      exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h₁).1).1 (by simp)
    have hcap := Ζga hH
      hxV huV heV.1 heV.2 (Ne.symm hxy) hyu hyv hyz he.1 hxu
      (by simpa only [Finset.pair_comm] using h₁) h₂
      h₃ h₄ hqCardRep htargetCard
    have hchargeR : Ζp H V (Ζab H V q) =
        Ζak H V x u := by
      rw [htarget]
      exact Ζcj H V hxu
    rw [hchargeQ, hchargeR]
    exact hcap

theorem Ζmn
    (H : Family α) (V : Edge α) (hH : Admissible H)
    :
    (∑ q ∈ Ζba H V,
      Ζp H V q) ≤
      2 * ((Ζba H V).card : ℚ) := by
  apply Ζnf
    (Ζba H V) (Ζab H V)
    (Ζp H V)
  · exact Ζuc hH
  · exact Ζrb hH
  · intro q hq
    exact Ζow hH hq

theorem Ζgn
    {H : Family α} {V : Edge α} {z v : α} {p : Edge α}
    (hH : Admissible H) (hzV : z ∈ V) (hvV : v ∈ V) (hzv : z ≠ v)
    (hp : p ∈ Ζc H V ({z, v} : Edge α))
    (hpositive : 0 < Ζw H V z v p) :
    (Ζc H V ({z, v} : Edge α)).card ≤ 2 := by
  have hp2 : p.card = 2 := (Finset.mem_powersetCard.mp
    (Finset.mem_filter.mp hp).1).2
  let e := Ζcf p hp2
  have he := Ζbq p hp2
  have hpZ : ({e.1, e.2} : Edge α) ∈ Ζaf H V z := by
    rw [← he.2]
    exact (Ζam hzv hp).1
  have hrecv := (Ζff H V hzV hvV hzv).2 hp
  have hrecv' : v ∈ (Ζb H V ({e.1, e.2} : Edge α)).erase z := by
    rw [← he.2]
    exact hrecv.2
  have hcharge : 0 < Ζh H V z e.1 e.2 v := by
    simpa [Ζw, hp2, e] using hpositive
  have hweight : 0 < Ζq H V z e.1 e.2 := by
    have hden : (0 : ℚ) < ((Ζb H V ({e.1, e.2} : Edge α)).card : ℚ) - 1 := by
      have hzcomp := Ζv H V hzV hpZ
      have hvcomp := (Finset.mem_erase.mp hrecv').2
      have hsub : ({z, v} : Edge α) ⊆ Ζb H V ({e.1, e.2} : Edge α) := by
        intro a ha
        rcases Finset.mem_insert.mp ha with haz | hav
        · exact haz ▸ hzcomp
        · exact (Finset.mem_singleton.mp hav) ▸ hvcomp
      have hdegree := Finset.card_le_card hsub
      have htwo : 2 ≤ ({z, v} : Edge α).card := by simp [hzv]
      have hdegree' : 2 ≤ (Ζb H V ({e.1, e.2} : Edge α)).card := htwo.trans hdegree
      have hcast : (2 : ℚ) ≤ (Ζb H V ({e.1, e.2} : Edge α)).card := by
        exact_mod_cast hdegree'
      linarith
    have hcharge' : 0 < Ζao H V z e.1 e.2 := by
      simpa [Ζh, hrecv'] using hcharge
    unfold Ζao at hcharge'
    rcases (div_pos_iff.mp hcharge') with h | h
    · exact h.1
    · linarith
  exact Ζtp hH hzV hpZ he.1 hrecv' hweight

theorem Ζjd
    {H : Family α} {V : Edge α} (hH : Admissible H)
    {q : Edge α} (hq : q ∈ Ζac H V)
    (hlarge : 3 ≤ (Ζc H V q).card) :
    Ζp H V q = 0 := by
  classical
  have hq2 : q.card = 2 := (Finset.mem_powersetCard.mp
    (Ζbr H V hq)).2
  let e := Ζcf q hq2
  have he := Ζbq q hq2
  have heV : e.1 ∈ V ∧ e.2 ∈ V := by
    have hsub := (Finset.mem_powersetCard.mp (Ζbr H V hq)).1
    have hsub' : ({e.1, e.2} : Edge α) ⊆ V := by
      rw [← he.2]
      exact hsub
    exact ⟨hsub' (by simp), hsub' (by simp)⟩
  have hcellZero : Ζak H V e.1 e.2 = 0 := by
    unfold Ζak
    apply Finset.sum_eq_zero
    intro p hp
    have h₁ : Ζw H V e.1 e.2 p = 0 := by
      by_contra hne
      have hpos : 0 < Ζw H V e.1 e.2 p := by
        have hnon : 0 ≤ Ζw H V e.1 e.2 p := by
          by_cases hp' : p.card = 2
          · let f := Ζcf p hp'
            have hf := Ζbq p hp'
            have hsource : ({f.1, f.2} : Edge α) ∈ Ζaf H V e.1 := by
              rw [← hf.2]
              exact (Ζam he.1 hp).1
            have hrecv := (Ζff H V heV.1 heV.2 he.1).2 hp
            have hrecv' : e.2 ∈ (Ζb H V ({f.1, f.2} : Edge α)).erase e.1 := by
              rw [← hf.2]
              exact hrecv.2
            simpa [Ζw, hp', f] using
              Ζhm heV.1 hsource hrecv'
          · simp [Ζw, hp']
        have hpositive' : 0 < Ζw H V e.1 e.2 p := lt_of_le_of_ne hnon (Ne.symm hne)
        exact hpositive'
      have hbound := Ζgn hH
        heV.1 heV.2 he.1 hp hpos
      have hlarge' : 3 ≤ (Ζc H V ({e.1, e.2} : Edge α)).card := by
        rw [← he.2]
        exact hlarge
      omega
    have h₂ : Ζw H V e.2 e.1 p = 0 := by
      by_contra hne
      have hpos : 0 < Ζw H V e.2 e.1 p := by
        have hnon : 0 ≤ Ζw H V e.2 e.1 p := by
          by_cases hp' : p.card = 2
          · let f := Ζcf p hp'
            have hf := Ζbq p hp'
            have hsource : ({f.1, f.2} : Edge α) ∈ Ζaf H V e.2 := by
              rw [← hf.2]
              exact (Ζam he.1 hp).2
            have hp'cell : p ∈ Ζc H V ({e.2, e.1} : Edge α) := by
              simpa only [Finset.pair_comm] using hp
            have hrecv := (Ζff H V heV.2 heV.1 (Ne.symm he.1)).2 hp'cell
            have hrecv' : e.1 ∈ (Ζb H V ({f.1, f.2} : Edge α)).erase e.2 := by
              rw [← hf.2]
              exact hrecv.2
            simpa [Ζw, hp', f] using
              Ζhm heV.2 hsource hrecv'
          · simp [Ζw, hp']
        have hpositive' : 0 < Ζw H V e.2 e.1 p := lt_of_le_of_ne hnon (Ne.symm hne)
        exact hpositive'
      have hp' : p ∈ Ζc H V ({e.2, e.1} : Edge α) := by
        simpa only [Finset.pair_comm] using hp
      have hbound := Ζgn hH
        heV.2 heV.1 (Ne.symm he.1) hp' hpos
      have hlarge' : 3 ≤ (Ζc H V ({e.2, e.1} : Edge α)).card := by
        calc
          3 ≤ (Ζc H V q).card := hlarge
          _ = (Ζc H V ({e.2, e.1} : Edge α)).card := by
            rw [he.2, Finset.pair_comm]
      omega
    simp [h₁, h₂]
  simpa [Ζp, hq2, e] using hcellZero

def Ζjo (H : Family α) (V : Edge α) : Family α :=
  (Ζac H V).filter (fun q => 3 ≤ (Ζc H V q).card)

theorem Ζka
    {H : Family α} {V q : Edge α} (hq : q ∈ Ζcb H V) :
    Ζp H V q < 4 := by
  have hused := (Finset.mem_filter.mp hq).1
  have hc := (Finset.mem_filter.mp hq).2
  have hq2 : q.card = 2 := (Finset.mem_powersetCard.mp
    (Ζbr H V hused)).2
  let e := Ζcf q hq2
  have he := Ζbq q hq2
  have hsub := (Finset.mem_powersetCard.mp (Ζbr H V hused)).1
  have hsub' : ({e.1, e.2} : Edge α) ⊆ V := by rw [← he.2]; exact hsub
  have heV : e.1 ∈ V ∧ e.2 ∈ V :=
    ⟨hsub' (by simp), hsub' (by simp)⟩
  have hdisplay : Ζp H V q =
      Ζak H V e.1 e.2 := by
    rw [he.2]
    exact Ζcj H V he.1
  rw [hdisplay]
  have hc' : (Ζc H V ({e.1, e.2} : Edge α)).card = 1 := by
    rw [← he.2]
    exact hc
  exact Ζpl H V heV.1 heV.2 he.1 hc'

theorem Ζtj
    (H : Family α) (V : Edge α) :
    (∑ q ∈ Ζcb H V, Ζp H V q) ≤
      4 * (Ζcb H V).card := by
  calc
    _ ≤ ∑ q ∈ Ζcb H V, (4 : ℚ) := by
      apply Finset.sum_le_sum
      intro q hq
      exact (Ζka hq).le
    _ = 4 * (Ζcb H V).card := by
      simp
      ring

theorem Ζrc
    (H : Family α) (V : Edge α) (hH : Admissible H) :
    (∑ q ∈ Ζjo H V, Ζp H V q) = 0 := by
  apply Finset.sum_eq_zero
  intro q hq
  exact Ζjd hH
    (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2

theorem Ζrk
    (H : Family α) (V : Edge α) :
    (∑ q ∈ Ζac H V, Ζp H V q) =
      (∑ q ∈ Ζcb H V, Ζp H V q) +
      (∑ q ∈ Ζau H V, Ζp H V q) +
      (∑ q ∈ Ζjo H V, Ζp H V q) := by
  classical
  have hpoint : ∀ q ∈ Ζac H V,
      Ζp H V q =
        (if (Ζc H V q).card = 1 then Ζp H V q else 0) +
        (if (Ζc H V q).card = 2 then Ζp H V q else 0) +
        (if 3 ≤ (Ζc H V q).card then Ζp H V q else 0) := by
    intro q hq
    have hpos : 0 < (Ζc H V q).card := Finset.card_pos.mpr
      ((Ζas H V q).mp hq).2
    by_cases h1 : (Ζc H V q).card = 1
    · simp [h1]
    · by_cases h2 : (Ζc H V q).card = 2
      · simp [h1, h2]
      · have h3 : 3 ≤ (Ζc H V q).card := by omega
        simp [h1, h2, h3]
  calc
    _ = ∑ q ∈ Ζac H V,
        ((if (Ζc H V q).card = 1 then Ζp H V q else 0) +
         (if (Ζc H V q).card = 2 then Ζp H V q else 0) +
         (if 3 ≤ (Ζc H V q).card then Ζp H V q else 0)) := by
      apply Finset.sum_congr rfl
      intro q hq
      exact hpoint q hq
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_filter,
      Ζcb, Ζau, Ζjo]

noncomputable def Ζck
    (H : Family α) (V : Edge α) (q : Edge α) : ℚ := by
  classical
  exact if Ζad H V q then
    max (Ζp H V q - 2) 0 else 0

theorem Ζrl
    (H : Family α) (V : Edge α) :
    Ζgr H V = ∑ q ∈ Ζac H V, Ζck H V q := by
  classical
  simp [Ζgr, Ζck]

theorem Ζtc
    (H : Family α) (V : Edge α) (q : Edge α) :
    0 ≤ Ζck H V q := by
  classical
  by_cases hq : Ζad H V q
  · simp [Ζck, hq]
  · simp [Ζck, hq]

theorem Ζly
    (H : Family α) (V : Edge α) (q : Edge α)
    (hordinary : ¬ Ζad H V q →
      Ζp H V q ≤ 2) :
    Ζp H V q ≤ 2 + Ζck H V q := by
  classical
  by_cases hq : Ζad H V q
  · simp [Ζck, hq]
    have hmax : Ζp H V q - 2 ≤
        max (Ζp H V q - 2) 0 := le_max_left _ _
    linarith
  · have h := hordinary hq
    simpa [Ζck, hq] using h
end ReceiverGlobalCapacity
end JSP523.Rank3
end
section
namespace JSP523.Rank3
variable {α : Type*} [DecidableEq α]
theorem Ζgk
    {H : Family α} {V : Edge α} {z v x y u : α}
    (hH : Admissible H)
    (hzV : z ∈ V) (hvV : v ∈ V)
    (hyV : y ∈ V) (huV : u ∈ V)
    (hzv : z ≠ v) (hxy : x ≠ y) (hxu : x ≠ u) (hyu : y ≠ u)
    (h₁ : ({x, y} : Edge α) ∈ Ζc H V ({z, v} : Edge α))
    (h₂ : ({x, u} : Edge α) ∈ Ζc H V ({z, v} : Edge α))
    (hcard : (Ζc H V ({z, v} : Edge α)).card = 2)
    (hlarge : 3 ≤ (Ζc H V ({y, u} : Edge α)).card)
    (hordinary : ¬ Ζad H V ({z, v} : Edge α)) :
    Ζak H V z v ≤ 2 := by
  by_cases hcenter : ∃ a : α,
      ∀ p ∈ Ζc H V ({y, u} : Edge α), a ∈ p
  · obtain ⟨a, ha⟩ := hcenter
    have h₁or := (Ζr H V hzv _).mp h₁
    have h₂or := (Ζr H V hzv _).mp h₂
    have h₁rev : ({x, y} : Edge α) ∈
        Ζc H V ({v, z} : Edge α) := by
      simpa only [Finset.pair_comm] using h₁
    have h₂rev : ({x, u} : Edge α) ∈
        Ζc H V ({v, z} : Edge α) := by
      simpa only [Finset.pair_comm] using h₂
    have h₁revOr := (Ζr H V (Ne.symm hzv) _).mp h₁rev
    have h₂revOr := (Ζr H V (Ne.symm hzv) _).mp h₂rev
    have hpv := Ζbk H V hvV hxy hxu hyu h₁or h₂or
    have hpz := Ζbk H V hzV hxy hxu hyu h₁revOr h₂revOr
    have hav : a ∈ ({x, v} : Edge α) := by
      apply ha
      simpa only [Finset.pair_comm] using hpv
    have haz : a ∈ ({x, z} : Edge α) := by
      apply ha
      simpa only [Finset.pair_comm] using hpz
    have hax : a = x := by
      have hv : a = x ∨ a = v := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hav
      have hz : a = x ∨ a = z := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using haz
      rcases hv with h | h
      · exact h
      · rcases hz with h' | h'
        · exact h'
        · exact False.elim (hzv (h'.symm.trans h))
    have hxCenter : ∀ p ∈ Ζc H V ({y, u} : Edge α), x ∈ p := by
      intro p hp
      rw [← hax]
      exact ha p hp
    exact Ζov hH hzV hvV hzv hxy hxu hyu
      h₁ h₂ hcard hxCenter hlarge
  · exact False.elim (hordinary
      (Ζkl
        hH hzV hvV hyV huV hzv hxy hxu hyu h₁ h₂ hcard hlarge hcenter))
end JSP523.Rank3
end
section
namespace JSP523.Rank3
variable {α : Type*} [DecidableEq α]
theorem Ζln
    {H : Family α} {V : Edge α} {z v : α}
    (hH : Admissible H) (hzV : z ∈ V) (hvV : v ∈ V)
    (hzv : z ≠ v)
    (hcard : (Ζc H V ({z, v} : Edge α)).card = 2)
    (hlarge : 3 ≤
      (Ζc H V (Ζab H V ({z, v} : Edge α))).card)
    (hordinary : ¬ Ζad H V ({z, v} : Edge α)) :
    Ζak H V z v ≤ 2 := by
  obtain ⟨x, y, u, hxy, hxu, hyu, hyV, huV, hcases⟩ :=
    Ζdn hH hzV hvV hzv hcard
  rcases hcases with ⟨hp, hr, _, _⟩ | ⟨hp, hr, _, _⟩
  · have hne : ({x, y} : Edge α) ≠ ({x, u} : Edge α) := by
      intro he
      have hyMem : y ∈ ({x, u} : Edge α) := by rw [← he]; simp
      rcases Finset.mem_insert.mp hyMem with hyx | hyu'
      · exact hxy hyx.symm
      · exact hyu (Finset.mem_singleton.mp hyu')
    have hmap := Ζaj H V
      ({z, v} : Edge α) hcard hp hr hne
    have hmap' : Ζab H V ({z, v} : Edge α) =
        ({y, u} : Edge α) := by
      rw [hmap]
      simpa only [Finset.pair_comm] using
        (Ζay hyu (Ne.symm hxy) (Ne.symm hxu))
    have hlarge' : 3 ≤ (Ζc H V ({y, u} : Edge α)).card := by
      rw [← hmap']
      exact hlarge
    exact Ζgk hH
      hzV hvV hyV huV hzv hxy hxu hyu hp hr hcard hlarge' hordinary
  · have hne : ({x, y} : Edge α) ≠ ({y, u} : Edge α) := by
      intro he
      have hxMem : x ∈ ({y, u} : Edge α) := by rw [← he]; simp
      rcases Finset.mem_insert.mp hxMem with hxy' | hxu'
      · exact hxy hxy'
      · exact hxu (Finset.mem_singleton.mp hxu')
    have hmap := Ζaj H V
      ({z, v} : Edge α) hcard hp hr hne
    have hmap' : Ζab H V ({z, v} : Edge α) =
        ({x, u} : Edge α) := by
      rw [hmap]
      simpa only [Finset.pair_comm] using
        (Ζay hxu hxy (Ne.symm hyu))
    have hlarge' : 3 ≤ (Ζc H V ({x, u} : Edge α)).card := by
      rw [← hmap']
      exact hlarge
    have hxV : x ∈ V :=
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp).1).1 (by simp)
    have hp' : ({y, x} : Edge α) ∈ Ζc H V ({z, v} : Edge α) := by
      simpa only [Finset.pair_comm] using hp
    exact Ζgk hH
      hzV hvV hxV huV hzv (Ne.symm hxy) hyu hxu hp' hr hcard
      hlarge' hordinary
theorem Ζlo
    {H : Family α} {V q : Edge α}
    (hH : Admissible H)
    (hq : q ∈ Ζau H V)
    (hlarge : 3 ≤ (Ζc H V (Ζab H V q)).card)
    (hordinary : ¬ Ζad H V q) :
    Ζp H V q ≤ 2 := by
  classical
  have hqUsed := (Finset.mem_filter.mp hq).1
  have hqCard := (Finset.mem_filter.mp hq).2
  have hq2 : q.card = 2 :=
    (Finset.mem_powersetCard.mp (Ζbr H V hqUsed)).2
  let e := Ζcf q hq2
  have he := Ζbq q hq2
  have hsub := (Finset.mem_powersetCard.mp (Ζbr H V hqUsed)).1
  have hsub' : ({e.1, e.2} : Edge α) ⊆ V := by
    rw [← he.2]
    exact hsub
  have heV : e.1 ∈ V ∧ e.2 ∈ V :=
    ⟨hsub' (by simp), hsub' (by simp)⟩
  have hcard' : (Ζc H V ({e.1, e.2} : Edge α)).card = 2 := by
    rw [← he.2]
    exact hqCard
  have hlarge' : 3 ≤
      (Ζc H V (Ζab H V ({e.1, e.2} : Edge α))).card := by
    rw [← he.2]
    exact hlarge
  have hordinary' : ¬ Ζad H V
      ({e.1, e.2} : Edge α) := by
    rw [← he.2]
    exact hordinary
  have hpoint := Ζln
    hH heV.1 heV.2 he.1 hcard' hlarge' hordinary'
  simpa [Ζp, hq2, e] using hpoint
end JSP523.Rank3
end
section
namespace JSP523.Rank3
section ReciprocalUsedCell
variable {α : Type*} [DecidableEq α]
theorem Ζlp
    {H : Family α} {V q : Edge α} (hH : Admissible H)
    (hq : q ∈ Ζau H V) :
    Ζab H V q ∈ Ζac H V := by
  classical
  have hqUsed := (Finset.mem_filter.mp hq).1
  have hqCard := (Finset.mem_filter.mp hq).2
  have hq2 : q.card = 2 :=
    (Finset.mem_powersetCard.mp (Ζbr H V hqUsed)).2
  let e := Ζcf q hq2
  have he := Ζbq q hq2
  have hqCardRep :
      (Ζc H V ({e.1, e.2} : Edge α)).card = 2 := by
    rw [← he.2]
    exact hqCard
  have hsub := (Finset.mem_powersetCard.mp (Ζbr H V hqUsed)).1
  have hsub' : ({e.1, e.2} : Edge α) ⊆ V := by rw [← he.2]; exact hsub
  have heV : e.1 ∈ V ∧ e.2 ∈ V :=
    ⟨hsub' (by simp), hsub' (by simp)⟩
  obtain ⟨x, y, u, hxy, hxu, hyu, hyV, huV, hcases⟩ :=
    Ζdn hH heV.1 heV.2 he.1 hqCardRep
  have hxV : x ∈ V := by
    rcases hcases with ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩
    · have hpV := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h₁).1).1
      exact hpV (by simp)
    · have hpV := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h₁).1).1
      exact hpV (by simp)
  have htarget : Ζab H V q = ({y, u} : Edge α) ∨
      Ζab H V q = ({x, u} : Edge α) := by
    rcases hcases with ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩
    · have hne : ({x, y} : Edge α) ≠ ({x, u} : Edge α) := by
        intro hh
        have hyMem : y ∈ ({x, u} : Edge α) := by rw [← hh]; simp
        rcases Finset.mem_insert.mp hyMem with hyx | hyu'
        · exact hxy hyx.symm
        · exact hyu (Finset.mem_singleton.mp hyu')
      have hmap := Ζaj H V
        ({e.1, e.2} : Edge α) hqCardRep h₁ h₂ hne
      left
      rw [he.2, hmap]
      simpa only [Finset.pair_comm] using
        (Ζay hyu (Ne.symm hxy) (Ne.symm hxu))
    · have hne : ({x, y} : Edge α) ≠ ({y, u} : Edge α) := by
        intro hh
        have hxMem : x ∈ ({y, u} : Edge α) := by rw [← hh]; simp
        rcases Finset.mem_insert.mp hxMem with hxy' | hxu'
        · exact hxy hxy'
        · exact hxu (Finset.mem_singleton.mp hxu')
      have hmap := Ζaj H V
        ({e.1, e.2} : Edge α) hqCardRep h₁ h₂ hne
      right
      rw [he.2, hmap]
      simpa only [Finset.pair_comm] using
        (Ζay hxu hxy (Ne.symm hyu))
  have hcard := Ζgx hH hq
  have hcommon : (Ζc H V (Ζab H V q)).Nonempty := by
    exact Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hcard)
  apply (Ζas H V _).mpr
  refine ⟨?_, hcommon⟩
  rcases htarget with htarget | htarget
  · rw [htarget]
    apply Finset.mem_powersetCard.mpr
    constructor
    · intro a ha
      rcases Finset.mem_insert.mp ha with hay | hau
      · exact hay ▸ hyV
      · exact (Finset.mem_singleton.mp hau) ▸ huV
    · simp [hyu]
  · rw [htarget]
    apply Finset.mem_powersetCard.mpr
    constructor
    · intro a ha
      rcases Finset.mem_insert.mp ha with hax | hau
      · exact hax ▸ hxV
      · exact (Finset.mem_singleton.mp hau) ▸ huV
    · simp [hxu]
end ReciprocalUsedCell
end JSP523.Rank3
end
section
namespace JSP523.Rank3
variable {α : Type*} [DecidableEq α]
noncomputable def Ζbh
    (H : Family α) (V : Edge α) : Family α := by
  classical
  exact (Ζau H V).filter
    (fun q => Ζab H V q ∉ Ζau H V)
theorem Ζgy
    (H : Family α) (V : Edge α) :
    Ζbh H V ⊆ Ζau H V := by
  intro q hq
  exact (Finset.mem_filter.mp hq).1
theorem Ζmr
    (H : Family α) (V : Edge α) :
    (∑ q ∈ Ζau H V, Ζp H V q) =
      (∑ q ∈ Ζba H V,
        Ζp H V q) +
      (∑ q ∈ Ζbh H V,
        Ζp H V q) := by
  classical
  simpa only [Ζba,
    Ζbh] using
    (Finset.sum_filter_add_sum_filter_not
      (Ζau H V)
      (fun q => Ζab H V q ∈ Ζau H V)
      (Ζp H V)).symm
theorem Ζpo
    (H : Family α) (V : Edge α) :
    (Ζau H V).card =
      (Ζba H V).card +
      (Ζbh H V).card := by
  classical
  simpa only [Ζba,
    Ζbh] using
    ((Ζau H V).card_filter_add_card_filter_not
      (fun q => Ζab H V q ∈ Ζau H V)).symm
theorem Ζpp
    {H : Family α} {V : Edge α} (hH : Admissible H)
    {q : Edge α} (hq : q ∈ Ζbh H V) :
    3 ≤ (Ζc H V (Ζab H V q)).card := by
  have hdouble := (Finset.mem_filter.mp hq).1
  have hnotDouble := (Finset.mem_filter.mp hq).2
  have htwo := Ζgx hH hdouble
  have hused := Ζlp hH hdouble
  have hnotTwo : (Ζc H V (Ζab H V q)).card ≠ 2 := by
    intro hcard
    exact hnotDouble (Finset.mem_filter.mpr ⟨hused, hcard⟩)
  omega
theorem Ζlg
    (H : Family α) (V : Edge α) (hH : Admissible H)
    (hLarge : ∀ q ∈ Ζbh H V,
      3 ≤ (Ζc H V (Ζab H V q)).card) :
    (∑ q ∈ Ζbh H V,
      Ζp H V q) ≤
      2 * ((Ζbh H V).card : ℚ) +
        Ζgr H V := by
  classical
  let N := Ζbh H V
  have hPoint (q : Edge α) (hq : q ∈ N) :
      Ζp H V q ≤
        2 + Ζck H V q := by
    apply Ζly
    intro hordinary
    have hdouble := Ζgy H V hq
    exact Ζlo
      hH hdouble (hLarge q hq) hordinary
  have hSum : (∑ q ∈ N, Ζp H V q) ≤
      2 * (N.card : ℚ) + ∑ q ∈ N, Ζck H V q := by
    calc
      (∑ q ∈ N, Ζp H V q) ≤
          ∑ q ∈ N, (2 + Ζck H V q) := by
        apply Finset.sum_le_sum
        exact hPoint
      _ = 2 * (N.card : ℚ) + ∑ q ∈ N, Ζck H V q := by
        simp [Finset.sum_add_distrib]
        ring
  have hSub : N ⊆ Ζac H V := by
    exact (Ζgy H V).trans
      (Finset.filter_subset _ _)
  have hExcess : (∑ q ∈ N, Ζck H V q) ≤ Ζgr H V := by
    rw [Ζrl]
    exact Finset.sum_le_sum_of_subset_of_nonneg hSub
      (fun q _ _ => Ζtc H V q)
  linarith
theorem Ζkb
    (H : Family α) (V : Edge α) (hH : Admissible H)
    (hRegular :
      (∑ q ∈ Ζba H V,
        Ζp H V q) ≤
        2 * ((Ζba H V).card : ℚ))
    (hLarge : ∀ q ∈ Ζbh H V,
      3 ≤ (Ζc H V (Ζab H V q)).card) :
    Ζbo H V ≤
      4 * ((Ζcb H V).card : ℚ) +
      2 * ((Ζau H V).card : ℚ) + Ζgr H V := by
  have hPartition := Ζrk H V
  have hIncoming := Ζqg H V
  have hSingleton := Ζtj H V
  have hZero := Ζrc H V hH
  have hDouble := Ζlg
    H V hH hLarge
  have hSplit := Ζmr H V
  have hCard := Ζpo H V
  rw [hIncoming, hPartition, hSplit, hZero]
  rw [hCard]
  norm_num only [Nat.cast_add]
  linarith
theorem Ζqh
    (H : Family α) (V : Edge α) (hH : Admissible H) :
    Ζbo H V ≤
      4 * ((Ζcb H V).card : ℚ) +
      2 * ((Ζau H V).card : ℚ) + Ζgr H V := by
  exact Ζkb H V hH
    (Ζmn H V hH)
    (fun q hq => Ζpp hH hq)
end JSP523.Rank3
end
section
namespace JSP523.Rank3
variable {α : Type*} [DecidableEq α]
private theorem Ζud
    (H : Family α) (V : Edge α) (z x y : α) :
    Ζm H V z x y = Ζm H V z y x := by
  ext t
  simp [Ζm, and_left_comm, and_comm]
def Ζih (H : JSP523.Family α) : Prop :=
  ∀ S : Edge α, S.card = 5 →
    let n := (Finset.filter (fun E : Edge α => E ⊆ S) H).card
    n ≠ 9 ∧ n ≠ 10
def Ζgl (a b c x u : α) : Family α :=
  {{a, b, c}, {a, b, u}, {a, c, x}, {a, x, u}, {b, c, x},
    {b, x, u}, {a, c, u}, {a, b, x}, {c, x, u}}
private def Ζvo : Finset (Finset (Fin 5)) :=
  {{0, 1, 2}, {0, 1, 4}, {0, 2, 3}, {0, 3, 4}, {1, 2, 3},
    {1, 3, 4}, {0, 2, 4}, {0, 1, 3}, {2, 3, 4}}
private theorem Ζvt : Ζvo.card = 9 := by
  decide
private def Ζvu (a b c x u : α) (i : Fin 5) : α :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c
    else if i = 3 then x else u
theorem Ζsl
    {a b c x u : α}
    (hab : a ≠ b) (hac : a ≠ c) (hax : a ≠ x) (hau : a ≠ u)
    (hbc : b ≠ c) (hbx : b ≠ x) (hbu : b ≠ u)
    (hcx : c ≠ x) (hcu : c ≠ u) (hxu : x ≠ u) :
    (Ζgl a b c x u).card = 9 := by
  let f : Fin 5 → α := Ζvu a b c x u
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f, Ζvu]
  have hset : Ζgl a b c x u =
      Ζvo.image (fun e => e.image f) := by
    ext e
    simp [Ζgl, Ζvo, f, Ζvu]
  rw [hset, Finset.card_image_of_injective _ (Finset.image_injective hf)]
  exact Ζvt
structure Ζkc (H : JSP523.Family α) (V : Edge α)
    (a b c x u y v : α) : Prop where
  ab : Ζe H V b a = ({{x, c}, {x, u}} : Family α)
  cu : Ζe H V c u = ({{a, b}, {a, x}, {b, x}} : Family α)
  ac : Ζe H V c a = ({{y, b}, {y, v}} : Family α)
  bv : Ζe H V b v = ({{a, c}, {a, y}, {c, y}} : Family α)
private theorem Ζes
    {H : Family α} {V : Edge α} {z v : α} {p : Edge α}
    (hp : p ∈ Ζe H V z v) : p ∪ {z} ∈ H :=
  (Finset.mem_filter.mp hp).2.2.1
private theorem Ζcr
    {H : Family α} {V : Edge α} {z v : α} {p : Edge α}
    (hp : p ∈ Ζe H V z v) : p ∪ {v} ∈ H :=
  (Finset.mem_filter.mp hp).2.2.2
theorem Ζux
    {H : Family α} {V : Edge α} {a b c x u v : α}
    (hH : Admissible H) (hax : a ≠ x)
    (hbc : b ≠ c) (hcu : c ≠ u)
    (hbv : b ≠ v)
    (hbuLink : ({b, u} : Edge α) ∈ Ζe H V a x)
    (hcvLink : ({c, v} : Edge α) ∈ Ζe H V a x) :
    u = v := by
  by_contra huv
  have hmeet := Ζdu hH hax hbuLink hcvLink
  apply hmeet
  apply Finset.disjoint_left.mpr
  intro t htB htC
  have htB' : t = b ∨ t = u := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using htB
  have htC' : t = c ∨ t = v := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using htC
  rcases htB' with htb | htu <;> rcases htC' with htc | htv
  · exact hbc (htb.symm.trans htc)
  · exact hbv (htb.symm.trans htv)
  · exact hcu (htc.symm.trans htu)
  · exact huv (htu.symm.trans htv)
theorem Ζrz
    {H : Family α} {V : Edge α} {a b c x u v : α}
    (hH : Admissible H)
    (hBook : Ζkc H V a b c x u x v)
    (hvV : v ∈ V)
    (hab : a ≠ b) (hac : a ≠ c) (hax : a ≠ x)
    (hbx : b ≠ x) (hcx : c ≠ x) (hbc : b ≠ c)
    (hbu : b ≠ u) (hau : a ≠ u) (hxu : x ≠ u)
    (hcv : c ≠ v) (hav : a ≠ v) (hxv : x ≠ v)
    (hcu : c ≠ u) (hbv : b ≠ v) :
    u = v := by
  have habCu : ({a, b} : Edge α) ∈ Ζe H V c u := by
    rw [hBook.cu]
    simp
  have hxuBa : ({x, u} : Edge α) ∈ Ζe H V b a := by
    rw [hBook.ab]
    simp
  have hacBv : ({a, c} : Edge α) ∈ Ζe H V b v := by
    rw [hBook.bv]
    simp
  have hcxBv : ({c, x} : Edge α) ∈ Ζe H V b v := by
    rw [hBook.bv]
    simp
  have habu : ({a, b} : Edge α) ∪ {u} ∈ H :=
    Ζcr habCu
  have hbxu : ({x, u} : Edge α) ∪ {b} ∈ H :=
    Ζes hxuBa
  have hacv : ({a, c} : Edge α) ∪ {v} ∈ H :=
    Ζcr hacBv
  have hcxv : ({c, x} : Edge α) ∪ {v} ∈ H :=
    Ζcr hcxBv
  have hbV : b ∈ V := by
    exact (Finset.mem_powersetCard.mp
      (Finset.mem_filter.mp habCu).1).1 (by simp)
  have huV : u ∈ V := by
    exact (Finset.mem_powersetCard.mp
      (Finset.mem_filter.mp hxuBa).1).1 (by simp)
  have hcV : c ∈ V := by
    exact (Finset.mem_powersetCard.mp
      (Finset.mem_filter.mp hacBv).1).1 (by simp)
  have hbuV : ({b, u} : Edge α) ∈ V.powersetCard 2 := by
    apply Finset.mem_powersetCard.mpr
    constructor
    · intro t ht
      rcases Finset.mem_insert.mp ht with htb | htu
      · exact htb ▸ hbV
      · exact (Finset.mem_singleton.mp htu) ▸ huV
    · exact Finset.card_pair hbu
  have hcvV : ({c, v} : Edge α) ∈ V.powersetCard 2 := by
    apply Finset.mem_powersetCard.mpr
    constructor
    · intro t ht
      rcases Finset.mem_insert.mp ht with htc | htv
      · exact htc ▸ hcV
      · exact (Finset.mem_singleton.mp htv) ▸ hvV
    · exact Finset.card_pair hcv
  have hdisBu : Disjoint ({b, u} : Edge α) ({a, x} : Edge α) := by
    apply Finset.disjoint_left.mpr
    intro t ht hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht hp
    rcases ht with htb | htu <;> rcases hp with hta | htx
    · exact hab (hta.symm.trans htb)
    · exact hbx (htb.symm.trans htx)
    · exact hau (hta.symm.trans htu)
    · exact hxu (htx.symm.trans htu)
  have hdisCv : Disjoint ({c, v} : Edge α) ({a, x} : Edge α) := by
    apply Finset.disjoint_left.mpr
    intro t ht hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht hp
    rcases ht with htc | htv <;> rcases hp with hta | htx
    · exact hac (hta.symm.trans htc)
    · exact hcx (htc.symm.trans htx)
    · exact hav (hta.symm.trans htv)
    · exact hxv (htx.symm.trans htv)
  have hbuA : ({b, u} : Edge α) ∪ {a} = ({a, b} : Edge α) ∪ {u} := by
    ext t
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hbuX : ({b, u} : Edge α) ∪ {x} = ({x, u} : Edge α) ∪ {b} := by
    ext t
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hcvA : ({c, v} : Edge α) ∪ {a} = ({a, c} : Edge α) ∪ {v} := by
    ext t
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hcvX : ({c, v} : Edge α) ∪ {x} = ({c, x} : Edge α) ∪ {v} := by
    ext t
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hbuLink : ({b, u} : Edge α) ∈ Ζe H V a x :=
    Finset.mem_filter.mpr ⟨hbuV, hdisBu,
      hbuA.symm ▸ habu, hbuX.symm ▸ hbxu⟩
  have hcvLink : ({c, v} : Edge α) ∈ Ζe H V a x :=
    Finset.mem_filter.mpr ⟨hcvV, hdisCv,
      hcvA.symm ▸ hacv, hcvX.symm ▸ hcxv⟩
  exact Ζux hH hax hbc hcu hbv hbuLink hcvLink
theorem Ζgz
    {H : Family α} {V : Edge α} {z x y center : α}
    (hzV : z ∈ V) (hzx : z ≠ x) (hzy : z ≠ y) (hxy : x ≠ y)
    (hmu : 2 ≤ (Ζm H V z x y).card)
    (hcenter : ∀ p ∈ Ζc H V ({x, y} : Edge α), center ∈ p) :
    center = z := by
  have hfiber := Ζaq H V hzV hzx hzy hxy
  have hbig : 1 < (Ζcu H V ({x, y} : Edge α) z).card := by
    rw [← hfiber]
    omega
  obtain ⟨t₁, ht₁, t₂, ht₂, htNe⟩ := Finset.one_lt_card.mp hbig
  have hpair₁ : ({z, t₁} : Edge α) ∈ Ζc H V ({x, y} : Edge α) :=
    (Finset.mem_filter.mp ht₁).2
  have hpair₂ : ({z, t₂} : Edge α) ∈ Ζc H V ({x, y} : Edge α) :=
    (Finset.mem_filter.mp ht₂).2
  have hznot₁ : t₁ ≠ z := by
    intro heq
    have hcard : ({z, t₁} : Edge α).card = 2 := by
      exact (Finset.mem_powersetCard.mp
        (Finset.mem_filter.mp hpair₁).1).2
    simp [heq] at hcard
  have hznot₂ : t₂ ≠ z := by
    intro heq
    have hcard : ({z, t₂} : Edge α).card = 2 := by
      exact (Finset.mem_powersetCard.mp
        (Finset.mem_filter.mp hpair₂).1).2
    simp [heq] at hcard
  have hc₁ := hcenter _ hpair₁
  have hc₂ := hcenter _ hpair₂
  by_contra hcz
  have hct₁ : center = t₁ := by
    have hmem : center = z ∨ center = t₁ := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hc₁
    rcases hmem with h | h
    · exact False.elim (hcz h)
    · exact h
  have hct₂ : center = t₂ := by
    have hmem : center = z ∨ center = t₂ := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hc₂
    rcases hmem with h | h
    · exact False.elim (hcz h)
    · exact h
  exact htNe (hct₁.symm.trans hct₂)
theorem Ζrm
    {H : Family α} {V : Edge α} {b c x y : α}
    (hH : Admissible H)
    (hbV : b ∈ V) (hcV : c ∈ V) (hxV : x ∈ V) (hyV : y ∈ V)
    (hbc : b ≠ c) (hbx : b ≠ x) (hby : b ≠ y)
    (hcx : c ≠ x) (hcy : c ≠ y) (hxy : x ≠ y)
    (hB : 4 ≤ (Ζm H V b x y).card)
    (hC : 4 ≤ (Ζm H V c x y).card) : False := by
  have hq : ({x, y} : Edge α) ∈ V.powersetCard 2 := by
    apply Finset.mem_powersetCard.mpr
    constructor
    · intro t ht
      rcases Finset.mem_insert.mp ht with htx | hty
      · exact htx ▸ hxV
      · exact (Finset.mem_singleton.mp hty) ▸ hyV
    · exact Finset.card_pair hxy
  have hBfiber := Ζaq H V hbV
    hbx hby hxy
  have hClarge : 3 < (Ζc H V ({x, y} : Edge α)).card := by
    have hle := Ζcv
      H V ({x, y} : Edge α) b
    rw [← hBfiber] at hle
    omega
  obtain ⟨center, hcenter, hunique⟩ :=
    Ζgu hH hq hClarge
  have hcenterB := Ζgz
    hbV hbx hby hxy (by omega) hcenter
  have hcenterC := Ζgz
    hcV hcx hcy hxy (by omega) hcenter
  exact hbc (hcenterB.symm.trans hcenterC)
theorem Ζet
    {H : Family α} {V : Edge α} {z x c u y : α}
    (hsource : ({x, c} : Edge α) ∈ Ζaf H V z)
    (hxc : x ≠ c) (hpositive : 0 < Ζo H V z x c)
    (huWeak : u ∈ Ζav H V z x c)
    (hcy : ({c, y} : Edge α) ∈ Ζaf H V z)
    (hyx : y ≠ x) :
    4 ≤ (Ζm H V z x y).card := by
  by_contra hlarge
  have hsmall : (Ζm H V z x y).card ≤ 3 := by omega
  have hcyNe : c ≠ y := by
    intro h
    have hcard : ({c, y} : Edge α).card = 2 :=
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hcy).1).2
    simp [h] at hcard
  have hyNeighbor : y ∈ Ζk H V z c :=
    (Ζeh H V hcy hcyNe).1
  have hyWeak : y ∈ Ζbs H V z x c := by
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_erase.mpr ⟨hyx, hyNeighbor⟩
    · exact hsmall
  have hleft : 0 < (Ζbs H V z x c).card :=
    Finset.card_pos.mpr ⟨y, hyWeak⟩
  have hright : 0 < (Ζav H V z x c).card :=
    Finset.card_pos.mpr ⟨u, huWeak⟩
  have hcount := Ζkh
    H V hsource hxc hpositive
  omega
theorem Ζoj
    {H : Family α} {V : Edge α} {a b c x u y v : α}
    (hH : Admissible H)
    (hBook : Ζkc H V a b c x u y v)
    (haV : a ∈ V) (hbV : b ∈ V) (hcV : c ∈ V)
    (hxV : x ∈ V) (hyV : y ∈ V)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxb : x ≠ b) (hxc : x ≠ c)
    (huc : u ≠ c) (hxu : x ≠ u)
    (hyb : y ≠ b) (hyc : y ≠ c) (hxy : x ≠ y)
    (hvb : v ≠ b) (hyv : y ≠ v)
    (hposB : 0 < Ζo H V b x c)
    (hposC : 0 < Ζo H V c y b) : False := by
  have hxcLink : ({x, c} : Edge α) ∈ Ζe H V b a := by
    rw [hBook.ab]
    simp
  have hxuLink : ({x, u} : Edge α) ∈ Ζe H V b a := by
    rw [hBook.ab]
    simp
  have hybLink : ({y, b} : Edge α) ∈ Ζe H V c a := by
    rw [hBook.ac]
    simp
  have hyvLink : ({y, v} : Edge α) ∈ Ζe H V c a := by
    rw [hBook.ac]
    simp
  have hcyLink : ({c, y} : Edge α) ∈ Ζe H V b v := by
    rw [hBook.bv]
    simp
  have hbxLink : ({b, x} : Edge α) ∈ Ζe H V c u := by
    rw [hBook.cu]
    simp
  have hxcRoot : ({x, c} : Edge α) ∈ Ζaf H V b :=
    Ζat H V hxcLink
  have hybRoot : ({y, b} : Edge α) ∈ Ζaf H V c :=
    Ζat H V hybLink
  have hcyRoot : ({c, y} : Edge α) ∈ Ζaf H V b :=
    Ζat H V hcyLink
  have hbxRoot : ({b, x} : Edge α) ∈ Ζaf H V c :=
    Ζat H V hbxLink
  have huWeak : u ∈ Ζav H V b x c :=
    Ζdj hH hbV haV
      (Ne.symm hab) hxc hxu (Ne.symm huc) hxcLink hxuLink
  have hvWeak : v ∈ Ζav H V c y b :=
    Ζdj hH hcV haV
      (Ne.symm hac) hyb hyv (Ne.symm hvb) hybLink hyvLink
  have hmuB : 4 ≤ (Ζm H V b x y).card :=
    Ζet
      hxcRoot hxc hposB huWeak hcyRoot (Ne.symm hxy)
  have hmuC : 4 ≤ (Ζm H V c y x).card :=
    Ζet
      hybRoot hyb hposC hvWeak hbxRoot hxy
  have hmuC' : 4 ≤ (Ζm H V c x y).card := by
    simpa only [Ζud] using hmuC
  exact Ζrm hH hbV hcV hxV hyV
    hbc (Ne.symm hxb) (Ne.symm hyb) (Ne.symm hxc) (Ne.symm hyc)
    hxy hmuB hmuC'
theorem Ζqi
    {H : Family α} {V : Edge α} {a b c x u y v : α}
    (hH : Admissible H) (hUniform : Uniform 3 H)
    (hNoBlock : Ζih H)
    (hBook : Ζkc H V a b c x u y v)
    (haV : a ∈ V) (hbV : b ∈ V) (hcV : c ∈ V)
    (hxV : x ∈ V) (_huV : u ∈ V) (hyV : y ∈ V) (hvV : v ∈ V)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hax : a ≠ x) (hbx : b ≠ x) (hcx : c ≠ x)
    (hau : a ≠ u) (hbu : b ≠ u) (hcu : c ≠ u) (hxu : x ≠ u)
    (hya : y ≠ a) (hyb : y ≠ b) (hyc : y ≠ c)
    (hva : v ≠ a) (hvb : v ≠ b) (hvc : v ≠ c) (hyv : y ≠ v)
    (hposB : 0 < Ζo H V b x c)
    (hposC : 0 < Ζo H V c y b) : False := by
  by_cases hxyEq : x = y
  · subst y
    have huv : u = v := Ζrz hH hBook hvV
      hab hac hax hbx hcx hbc hbu hau hxu (Ne.symm hvc)
      (Ne.symm hva) hyv hcu (Ne.symm hvb)
    subst v
    have hOverlapTripleCard : (Ζgl a b c x u).card = 9 :=
      Ζsl hab hac hax hau hbc hbx hbu hcx hcu hxu
    have h_ab_c : ({a, b} : Edge α) ∈ Ζe H V c u := by
      rw [hBook.cu]
      simp
    have h_ab_u := Ζcr h_ab_c
    have h_ax_c : ({a, x} : Edge α) ∈ Ζe H V c u := by
      rw [hBook.cu]
      simp
    have h_ax_u := Ζcr h_ax_c
    have h_bx_c : ({b, x} : Edge α) ∈ Ζe H V c u := by
      rw [hBook.cu]
      simp
    have h_bx_u := Ζcr h_bx_c
    have h_ac_v : ({a, c} : Edge α) ∈ Ζe H V b u := by
      rw [hBook.bv]
      simp
    have h_ax_v : ({a, x} : Edge α) ∈ Ζe H V b u := by
      rw [hBook.bv]
      simp
    have h_cx_v : ({c, x} : Edge α) ∈ Ζe H V b u := by
      rw [hBook.bv]
      simp
    have h₁ : ({a, b, c} : Edge α) ∈ H := by
      simpa using Ζes h_ab_c
    have h₂ : ({a, b, u} : Edge α) ∈ H := by
      simpa using h_ab_u
    have h₃ : ({a, c, x} : Edge α) ∈ H := by
      have hs : ({a, x} : Edge α) ∪ {c} = {a, c, x} := by
        ext t
        simp [or_comm]
      rw [← hs]
      exact Ζes h_ax_c
    have h₄ : ({a, x, u} : Edge α) ∈ H := by
      simpa using h_ax_u
    have h₅ : ({b, c, x} : Edge α) ∈ H := by
      have hs : ({b, x} : Edge α) ∪ {c} = {b, c, x} := by
        ext t
        simp [or_comm]
      rw [← hs]
      exact Ζes h_bx_c
    have h₆ : ({b, x, u} : Edge α) ∈ H := by
      simpa using h_bx_u
    have h₇ : ({a, c, u} : Edge α) ∈ H := by
      simpa using Ζcr h_ac_v
    have h₈ : ({a, b, x} : Edge α) ∈ H := by
      have hs : ({a, x} : Edge α) ∪ {b} = {a, b, x} := by
        ext t
        simp [or_comm]
      rw [← hs]
      exact Ζes h_ax_v
    have h₉ : ({c, x, u} : Edge α) ∈ H := by
      simpa using Ζcr h_cx_v
    let S : Edge α := {a, b, c, x, u}
    let T : Family α :=
      {{a, b, c}, {a, b, u}, {a, c, x}, {a, x, u}, {b, c, x},
        {b, x, u}, {a, c, u}, {a, b, x}, {c, x, u}}
    have hScard : S.card = 5 := by
      simp [S, hab, hac, hbc, hax, hbx, hcx, hau, hbu, hcu, hxu]
    have hTcard : T.card = 9 := by
      simpa [T, Ζgl] using hOverlapTripleCard
    have tripleSubset (r s t : α) (hr : r ∈ S) (hs : s ∈ S) (ht : t ∈ S) :
        ({r, s, t} : Edge α) ⊆ S := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with hw | hw | hw
      · exact hw ▸ hr
      · exact hw ▸ hs
      · exact hw ▸ ht
    have hTsub : T ⊆ (Finset.filter (fun E : Edge α => E ⊆ S) H) := by
      intro E hE
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hE
      rcases hE with hE | hE | hE | hE | hE | hE | hE | hE | hE
      · subst E; exact Finset.mem_filter.mpr ⟨h₁, tripleSubset a b c (by simp [S]) (by simp [S]) (by simp [S])⟩
      · subst E; exact Finset.mem_filter.mpr ⟨h₂, tripleSubset a b u (by simp [S]) (by simp [S]) (by simp [S])⟩
      · subst E; exact Finset.mem_filter.mpr ⟨h₃, tripleSubset a c x (by simp [S]) (by simp [S]) (by simp [S])⟩
      · subst E; exact Finset.mem_filter.mpr ⟨h₄, tripleSubset a x u (by simp [S]) (by simp [S]) (by simp [S])⟩
      · subst E; exact Finset.mem_filter.mpr ⟨h₅, tripleSubset b c x (by simp [S]) (by simp [S]) (by simp [S])⟩
      · subst E; exact Finset.mem_filter.mpr ⟨h₆, tripleSubset b x u (by simp [S]) (by simp [S]) (by simp [S])⟩
      · subst E; exact Finset.mem_filter.mpr ⟨h₇, tripleSubset a c u (by simp [S]) (by simp [S]) (by simp [S])⟩
      · subst E; exact Finset.mem_filter.mpr ⟨h₈, tripleSubset a b x (by simp [S]) (by simp [S]) (by simp [S])⟩
      · subst E; exact Finset.mem_filter.mpr ⟨h₉, tripleSubset c x u (by simp [S]) (by simp [S]) (by simp [S])⟩
    have hCountLower : 9 ≤ (Finset.filter (fun E : Edge α => E ⊆ S) H).card := by
      rw [← hTcard]
      exact Finset.card_le_card hTsub
    have hFilteredSub : Finset.filter (fun E : Edge α => E ⊆ S) H ⊆
        S.powersetCard 3 := by
      intro E hE
      obtain ⟨hEH, hES⟩ := Finset.mem_filter.mp hE
      exact Finset.mem_powersetCard.mpr ⟨hES, hUniform hEH⟩
    have hCountUpper : (Finset.filter (fun E : Edge α => E ⊆ S) H).card ≤ 10 := by
      calc
        (Finset.filter (fun E : Edge α => E ⊆ S) H).card ≤ (S.powersetCard 3).card :=
          Finset.card_le_card hFilteredSub
        _ = 10 := by rw [Finset.card_powersetCard, hScard]; norm_num [Nat.choose]
    have hne := hNoBlock S hScard
    dsimp at hne
    omega
  · have hxy : x ≠ y := fun heq => hxyEq heq
    exact Ζoj hH hBook haV hbV hcV hxV hyV
      hab hac hbc (Ne.symm hbx) (Ne.symm hcx) (Ne.symm hcu) hxu hyb hyc hxy hvb hyv
      hposB hposC
end JSP523.Rank3
end
section
namespace JSP523.Rank3
variable {α : Type*} [DecidableEq α]

private theorem Ζfp
    (H : Family α) (V : Edge α) {z v : α} (hzv : z ≠ v) :
    Ζc H V ({z, v} : Edge α) = Ζe H V z v := by
  ext p
  exact Ζr H V hzv p

private theorem Ζtd
    {a b c z v : α}
    (hzv : z ≠ v)
    (hsub : ({z, v} : Edge α) ⊆ {a, b, c})
    (hne : ({z, v} : Edge α) ≠ {a, b}) :
    ({z, v} : Edge α) = {a, c} ∨ ({z, v} : Edge α) = {b, c} := by
  have hz : z = a ∨ z = b ∨ z = c := by
    have hm : z ∈ ({a, b, c} : Edge α) := hsub (by simp)
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hv : v = a ∨ v = b ∨ v = c := by
    have hm : v ∈ ({a, b, c} : Edge α) := hsub (by simp)
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  rcases hz with hza | hzb | hzc <;>
    rcases hv with hva | hvb | hvc
  · exact False.elim (hzv (hza.trans hva.symm))
  · exact False.elim (hne (by ext t; simp [hza, hvb]))
  · left; ext t; simp [hza, hvc]
  · exact False.elim (hne (by ext t; simp [hzb, hva]; tauto))
  · exact False.elim (hzv (hzb.trans hvb.symm))
  · right; ext t; simp [hzb, hvc]
  · left; ext t; simp [hzc, hva, or_comm]
  · right; ext t; simp [hzc, hvb, or_comm]
  · exact False.elim (hzv (hzc.trans hvc.symm))

private theorem Ζuy
    {a b c d : α} (hcd : c ≠ d)
    (hpair : ({a, b} : Edge α) = {c, d}) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha : a = c ∨ a = d := by
    have hm : a ∈ ({c, d} : Edge α) := by rw [← hpair]; simp
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  rcases ha with hac | had
  · left
    refine ⟨hac, ?_⟩
    have hm : d ∈ ({a, b} : Edge α) := by rw [hpair]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with hda | hdb
    · exact False.elim (hcd (hac ▸ hda).symm)
    · exact hdb.symm
  · right
    refine ⟨had, ?_⟩
    have hm : c ∈ ({a, b} : Edge α) := by rw [hpair]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with hca | hcb
    · exact False.elim (hcd (hca.trans had))
    · exact hcb.symm

structure Ζt
    (H : Family α) (V : Edge α) (q : Edge α) where
  z : α
  v : α
  x : α
  y : α
  u : α
  hzV : z ∈ V
  hvV : v ∈ V
  hxV : x ∈ V
  hyV : y ∈ V
  huV : u ∈ V
  hq : q = ({z, v} : Edge α)
  hbook : Ζc H V q =
    ({({x, y} : Edge α), ({x, u} : Edge α)} : Family α)
  hreciprocal : Ζc H V ({y, u} : Edge α) =
    ({({x, z} : Edge α), ({x, v} : Edge α), ({z, v} : Edge α)} : Family α)

def Ζbg
    {H : Family α} {V q : Edge α}
    (d : Ζt H V q) :
    Ζt H V q := by
  refine ⟨d.v, d.z, d.x, d.y, d.u, d.hvV, d.hzV, d.hxV, d.hyV, d.huV, ?_, ?_, ?_⟩
  · simpa [Finset.pair_comm] using d.hq
  · rw [d.hbook]
  · rw [d.hreciprocal]
    ext p
    simp [Finset.pair_comm, or_comm, or_left_comm, or_assoc]

def Ζby
    {H : Family α} {V q : Edge α}
    (d : Ζt H V q) :
    Ζt H V q := by
  refine ⟨d.z, d.v, d.x, d.u, d.y, d.hzV, d.hvV, d.hxV, d.huV, d.hyV,
    d.hq, ?_, ?_⟩
  · rw [d.hbook]
    ext p
    simp [Finset.pair_comm, or_comm]
  · have hp : ({d.u, d.y} : Edge α) = {d.y, d.u} := by
      simp [Finset.pair_comm]
    rw [hp, d.hreciprocal]

noncomputable def Ζah
    (H : Family α) (V : Edge α) (q : Edge α)
    (hq : Ζad H V q) :
    Ζt H V q := by
  classical
  exact Classical.choice (show Nonempty (Ζt H V q) from by
    rcases hq with ⟨z, v, x, y, u, hzV, hvV, hxV, hyV, huV, hqEq,
      hbook, hreciprocal⟩
    exact ⟨⟨z, v, x, y, u, hzV, hvV, hxV, hyV, huV, hqEq,
      hbook, hreciprocal⟩⟩)

noncomputable def Ζx
    (H : Family α) (V : Edge α) (q E : Edge α) : ℚ := by
  classical
  by_cases hq : Ζad H V q
  · let d := Ζah H V q hq
    exact if E = ({d.z, d.v, d.y} : Edge α) then
      min (Ζh H V d.z d.x d.y d.v)
        (Ζh H V d.v d.x d.y d.z)
    else if E = ({d.z, d.v, d.u} : Edge α) then
      min (Ζh H V d.z d.x d.u d.v)
        (Ζh H V d.v d.x d.u d.z)
    else 0
  · exact 0

theorem Ζag
    {H : Family α} {V q : Edge α}
    (d : Ζt H V q) :
    d.z ≠ d.v ∧ d.x ≠ d.y ∧ d.x ≠ d.u ∧ d.y ≠ d.u := by
  have hp : ({d.x, d.y} : Edge α) ∈ Ζc H V q := by
    rw [d.hbook]
    simp
  have hpCard : ({d.x, d.y} : Edge α).card = 2 :=
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp).1).2
  have hxy : d.x ≠ d.y := Finset.card_pair_eq_two_iff.mp hpCard
  have hqDistinct : d.z ≠ d.v := by
    obtain ⟨s, hs, t, ht, hst, _, _, _⟩ := (Finset.mem_filter.mp hp).2
    have hs' : s = d.z ∨ s = d.v := by
      rw [d.hq] at hs
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hs
    have ht' : t = d.z ∨ t = d.v := by
      rw [d.hq] at ht
      simpa only [Finset.mem_insert, Finset.mem_singleton] using ht
    rcases hs' with hsZ | hsV <;> rcases ht' with htZ | htV
    · exact False.elim (hst (hsZ.trans htZ.symm))
    · intro hEq
      exact hst (hsZ.trans (hEq.trans htV.symm))
    · intro hEq
      exact hst (hsV.trans (hEq.symm.trans htZ.symm))
    · exact False.elim (hst (hsV.trans htV.symm))
  have hpU : ({d.x, d.u} : Edge α) ∈ Ζc H V q := by
    rw [d.hbook]
    simp
  have huCard : ({d.x, d.u} : Edge α).card = 2 :=
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hpU).1).2
  have hxu : d.x ≠ d.u := Finset.card_pair_eq_two_iff.mp huCard
  have hpRecip : ({d.z, d.v} : Edge α) ∈
      Ζc H V ({d.y, d.u} : Edge α) := by
    rw [d.hreciprocal]
    simp
  have hyu : d.y ≠ d.u := by
    obtain ⟨s, hs, t, ht, hst, _, _, _⟩ := (Finset.mem_filter.mp hpRecip).2
    have hs' : s = d.y ∨ s = d.u := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hs
    have ht' : t = d.y ∨ t = d.u := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using ht
    rcases hs' with hsY | hsU <;> rcases ht' with htY | htU
    · exact False.elim (hst (hsY.trans htY.symm))
    · intro hEq
      exact hst (hsY.trans (hEq.trans htU.symm))
    · intro hEq
      exact hst (hsU.trans (hEq.symm.trans htY.symm))
    · exact False.elim (hst (hsU.trans htU.symm))
  exact ⟨hqDistinct, hxy, hxu, hyu⟩

private theorem Ζkg
    {a b c d : α} (h : Disjoint ({a, b} : Edge α) ({c, d} : Edge α)) :
    a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  have hdis := Finset.disjoint_left.mp h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro he
    subst c
    have hna : a ∉ ({a, d} : Edge α) := hdis (a := a) (by simp)
    exact hna (by simp)
  · intro he
    subst d
    have hna : a ∉ ({c, a} : Edge α) := hdis (a := a) (by simp)
    exact hna (by simp)
  · intro he
    subst c
    have hnb : b ∉ ({b, d} : Edge α) := hdis (a := b) (by simp)
    exact hnb (by simp)
  · intro he
    subst d
    have hnb : b ∉ ({c, b} : Edge α) := hdis (a := b) (by simp)
    exact hnb (by simp)

theorem Ζan
    {H : Family α} {V q : Edge α}
    (d : Ζt H V q) :
    d.z ≠ d.v ∧ d.z ≠ d.x ∧ d.z ≠ d.y ∧ d.z ≠ d.u ∧
    d.v ≠ d.x ∧ d.v ≠ d.y ∧ d.v ≠ d.u ∧
    d.x ≠ d.y ∧ d.x ≠ d.u ∧ d.y ≠ d.u := by
  obtain ⟨hzv, hxy, hxu, hyu⟩ := Ζag d
  have hxyLink : ({d.x, d.y} : Edge α) ∈ Ζc H V q := by
    rw [d.hbook]
    simp
  have hxuLink : ({d.x, d.u} : Edge α) ∈ Ζc H V q := by
    rw [d.hbook]
    simp
  have hxzRecip : ({d.x, d.z} : Edge α) ∈
      Ζc H V ({d.y, d.u} : Edge α) := by
    rw [d.hreciprocal]
    simp
  have hxvRecip : ({d.x, d.v} : Edge α) ∈
      Ζc H V ({d.y, d.u} : Edge α) := by
    rw [d.hreciprocal]
    simp
  obtain ⟨_, _, _, _, _, hbookXY, _, _⟩ := (Finset.mem_filter.mp hxyLink).2
  obtain ⟨_, _, _, _, _, hbookXU, _, _⟩ := (Finset.mem_filter.mp hxuLink).2
  obtain ⟨_, _, _, _, _, hrecipXZ, _, _⟩ := (Finset.mem_filter.mp hxzRecip).2
  obtain ⟨_, _, _, _, _, hrecipXV, _, _⟩ := (Finset.mem_filter.mp hxvRecip).2
  have hbookXY' : Disjoint ({d.x, d.y} : Edge α) ({d.z, d.v} : Edge α) := by
    simpa only [d.hq] using hbookXY
  have hbookXU' : Disjoint ({d.x, d.u} : Edge α) ({d.z, d.v} : Edge α) := by
    simpa only [d.hq] using hbookXU
  have hbxy := Ζkg hbookXY'
  have hbxu := Ζkg hbookXU'
  have hrxz := Ζkg hrecipXZ
  have hrxv := Ζkg hrecipXV
  exact ⟨hzv, hbxy.1.symm, hrxz.2.2.1, hrxz.2.2.2,
    hbxy.2.1.symm, hrxv.2.2.1, hrxv.2.2.2,
    hxy, hxu, hyu⟩

theorem Ζlz
    {H : Family α} {V q₁ q₂ : Edge α}
    (d₁ : Ζt H V q₁)
    (d₂ : Ζt H V q₂)
    (hneq : q₁ ≠ q₂)
    (hsub : q₂ ⊆ ({d₁.z, d₁.v, d₁.y} : Edge α)) :
    ({d₂.z, d₂.v} : Edge α) = {d₁.z, d₁.y} ∨
      ({d₂.z, d₂.v} : Edge α) = {d₁.v, d₁.y} := by
  have hsub' : ({d₂.z, d₂.v} : Edge α) ⊆
      ({d₁.z, d₁.v, d₁.y} : Edge α) := by
    simpa only [d₂.hq] using hsub
  have hne : ({d₂.z, d₂.v} : Edge α) ≠ ({d₁.z, d₁.v} : Edge α) := by
    intro he
    apply hneq
    simpa only [d₁.hq, d₂.hq] using he.symm
  have hzv := (Ζag d₂).1
  exact Ζtd hzv hsub' hne

theorem Ζpq
    {H : Family α} {V q₁ q₂ : Edge α}
    (d₁ : Ζt H V q₁)
    (d₂ : Ζt H V q₂)
    (hneq : q₁ ≠ q₂)
    (hsub : q₂ ⊆ ({d₁.z, d₁.v, d₁.y} : Edge α)) :
    (d₂.z = d₁.z ∧ d₂.v = d₁.y) ∨
    (d₂.z = d₁.y ∧ d₂.v = d₁.z) ∨
    (d₂.z = d₁.v ∧ d₂.v = d₁.y) ∨
    (d₂.z = d₁.y ∧ d₂.v = d₁.v) := by
  have hzv := (Ζag d₂).1
  rcases Ζlz d₁ d₂ hneq hsub with hleft | hright
  · have hzy : d₁.z ≠ d₁.y := by
      intro heq
      have hcard := congrArg Finset.card hleft
      rw [heq] at hcard
      simp [Finset.card_pair hzv] at hcard
    rcases Ζuy hzy hleft with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · have hvy : d₁.v ≠ d₁.y := by
      intro heq
      have hcard := congrArg Finset.card hright
      rw [heq] at hcard
      simp [Finset.card_pair hzv] at hcard
    rcases Ζuy hvy hright with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

theorem Ζhh
    {H : Family α} {V q : Edge α}
    (d : Ζt H V q) :
    (Ζc H V q).card = 2 := by
  obtain ⟨_, hxy, hxu, hyu⟩ := Ζag d
  rw [d.hbook]
  apply Finset.card_pair
  intro he
  have hyMem : d.y ∈ ({d.x, d.u} : Edge α) := by
    rw [← he]
    simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hyMem
  rcases hyMem with hyx | hyu'
  · exact hxy hyx.symm
  · exact hyu hyu'

theorem Ζhu
    {H : Family α} {V q₁ q₂ : Edge α} {a b c x u y v : α}
    (d₁ : Ζt H V q₁)
    (d₂ : Ζt H V q₂)
    (hq₁ : q₁ = ({a, b} : Edge α))
    (hq₂ : q₂ = ({a, c} : Edge α))
    (hz₁ : d₁.z = a) (hv₁ : d₁.v = b) (hx₁ : d₁.x = x)
    (hy₁ : d₁.y = c) (hu₁ : d₁.u = u)
    (hz₂ : d₂.z = a) (hv₂ : d₂.v = c) (hx₂ : d₂.x = y)
    (hy₂ : d₂.y = b) (hu₂ : d₂.u = v) :
    Ζkc H V a b c x u y v := by
  have hab : a ≠ b := by
    simpa [hz₁, hv₁] using (Ζan d₁).1
  have hac : a ≠ c := by
    simpa [hz₂, hv₂] using (Ζan d₂).1
  have hcu : c ≠ u := by
    rcases Ζan d₁ with
      ⟨_, _, _, _, _, _, _, _, _, hyu⟩
    simpa [hy₁, hu₁] using hyu
  have h₁ : Ζc H V ({a, b} : Edge α) =
      ({{x, c}, {x, u}} : Family α) := by
    calc
      Ζc H V ({a, b} : Edge α) = Ζc H V q₁ := by rw [← hq₁]
      _ = ({{d₁.x, d₁.y}, {d₁.x, d₁.u}} : Family α) := d₁.hbook
      _ = ({{x, c}, {x, u}} : Family α) := by simp [hx₁, hy₁, hu₁]
  have h₂ : Ζc H V ({c, u} : Edge α) =
      ({{a, b}, {a, x}, {b, x}} : Family α) := by
    calc
      Ζc H V ({c, u} : Edge α) =
          Ζc H V ({d₁.y, d₁.u} : Edge α) := by simp [hy₁, hu₁]
      _ = ({{a, b}, {a, x}, {b, x}} : Family α) := by
        rw [d₁.hreciprocal]
        ext p
        simp [Finset.pair_comm, hz₁, hv₁, hx₁]; tauto
  have h₃ : Ζc H V ({a, c} : Edge α) =
      ({{y, b}, {y, v}} : Family α) := by
    calc
      Ζc H V ({a, c} : Edge α) = Ζc H V q₂ := by rw [← hq₂]
      _ = ({{d₂.x, d₂.y}, {d₂.x, d₂.u}} : Family α) := d₂.hbook
      _ = ({{y, b}, {y, v}} : Family α) := by simp [hx₂, hy₂, hu₂]
  have h₄ : Ζc H V ({b, v} : Edge α) =
      ({{a, c}, {a, y}, {c, y}} : Family α) := by
    calc
      Ζc H V ({b, v} : Edge α) =
          Ζc H V ({d₂.y, d₂.u} : Edge α) := by simp [hy₂, hu₂]
      _ = ({{a, c}, {a, y}, {c, y}} : Family α) := by
        rw [d₂.hreciprocal]
        ext p
        simp [Finset.pair_comm, hz₂, hv₂, hx₂]; tauto
  have hab' : Ζc H V ({a, b} : Edge α) =
      Ζe H V b a := by
    calc
      Ζc H V ({a, b} : Edge α) = Ζc H V ({b, a} : Edge α) := by
        simp [Finset.pair_comm]
      _ = Ζe H V b a := Ζfp H V hab.symm
  have hcu' : Ζc H V ({c, u} : Edge α) =
      Ζe H V c u := Ζfp H V hcu
  have hac' : Ζc H V ({a, c} : Edge α) =
      Ζe H V c a := by
    calc
      Ζc H V ({a, c} : Edge α) = Ζc H V ({c, a} : Edge α) := by
        simp [Finset.pair_comm]
      _ = Ζe H V c a := Ζfp H V hac.symm
  have hbv' : Ζc H V ({b, v} : Edge α) =
    Ζe H V b v := by
    have hne : b ≠ v := by
      rcases Ζan d₂ with
        ⟨_, _, _, _, _, _, _, _, _, hne⟩
      simpa [hy₂, hu₂] using hne
    exact Ζfp H V hne
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hab']
    exact h₁
  · rw [← hcu']
    simpa [Finset.pair_comm] using h₂
  · rw [← hac']
    exact h₃
  · rw [← hbv']
    exact h₄

theorem Ζma
    {H : Family α} {V q : Edge α}
    (d : Ζt H V q) :
    Ζp H V q = Ζak H V d.z d.v := by
  obtain ⟨hzv, _, _, _⟩ := Ζag d
  simpa only [d.hq] using Ζcj H V hzv

theorem Ζkm
    {H : Family α} {V q : Edge α}
    (d : Ζt H V q) :
    Ζak H V d.z d.v =
      (Ζw H V d.z d.v ({d.x, d.y} : Edge α) +
        Ζw H V d.v d.z ({d.x, d.y} : Edge α)) +
      (Ζw H V d.z d.v ({d.x, d.u} : Edge α) +
        Ζw H V d.v d.z ({d.x, d.u} : Edge α)) := by
  obtain ⟨_, hxy, hxu, hyu⟩ := Ζag d
  have hp₁ : ({d.x, d.y} : Edge α) ∈ Ζc H V q := by
    rw [d.hbook]
    simp
  have hp₂ : ({d.x, d.u} : Edge α) ∈ Ζc H V q := by
    rw [d.hbook]
    simp
  have hpNe : ({d.x, d.y} : Edge α) ≠ ({d.x, d.u} : Edge α) := by
    intro he
    have hyMem : d.y ∈ ({d.x, d.u} : Edge α) := by
      rw [← he]
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hyMem
    rcases hyMem with hyx | hyu'
    · exact hxy hyx.symm
    · exact hyu hyu'
  have hp₁' : ({d.x, d.y} : Edge α) ∈
      Ζc H V ({d.z, d.v} : Edge α) := by
    simpa only [d.hq] using hp₁
  have hp₂' : ({d.x, d.u} : Edge α) ∈
      Ζc H V ({d.z, d.v} : Edge α) := by
    simpa only [d.hq] using hp₂
  have hcard' : (Ζc H V ({d.z, d.v} : Edge α)).card = 2 := by
    simpa only [d.hq] using Ζhh d
  exact Ζee H V hp₁' hp₂' hpNe hcard'

theorem Ζjp
    {H : Family α} {V q : Edge α}
    (d : Ζt H V q) :
    Ζp H V q =
      (Ζh H V d.z d.x d.y d.v +
        Ζh H V d.v d.x d.y d.z) +
      (Ζh H V d.z d.x d.u d.v +
        Ζh H V d.v d.x d.u d.z) := by
  rw [Ζma,
    Ζkm]
  obtain ⟨_, hxy, hxu, _⟩ := Ζag d
  have h₁ := Ζaa H V
    ({d.x, d.y} : Edge α) d.z d.v d.x d.y (Finset.card_pair hxy) rfl
  have h₂ := Ζaa H V
    ({d.x, d.y} : Edge α) d.v d.z d.x d.y (Finset.card_pair hxy) rfl
  have h₃ := Ζaa H V
    ({d.x, d.u} : Edge α) d.z d.v d.x d.u (Finset.card_pair hxu) rfl
  have h₄ := Ζaa H V
    ({d.x, d.u} : Edge α) d.v d.z d.x d.u (Finset.card_pair hxu) rfl
  rw [h₁, h₂, h₃, h₄]

theorem Ζup
    (H : Family α) (V : Edge α) (q E : Edge α)
    (hpos : 0 < Ζx H V q E) :
    ∃ d : Ζt H V q,
      (E = ({d.z, d.v, d.y} : Edge α) ∧
        0 < Ζh H V d.z d.x d.y d.v ∧
        0 < Ζh H V d.v d.x d.y d.z) ∨
      (E = ({d.z, d.v, d.u} : Edge α) ∧
        0 < Ζh H V d.z d.x d.u d.v ∧
        0 < Ζh H V d.v d.x d.u d.z) := by
  classical
  by_cases hq : Ζad H V q
  · let d := Ζah H V q hq
    simp only [Ζx, Ζom hq] at hpos
    change 0 < (if E = ({d.z, d.v, d.y} : Edge α) then
      min (Ζh H V d.z d.x d.y d.v)
        (Ζh H V d.v d.x d.y d.z)
      else if E = ({d.z, d.v, d.u} : Edge α) then
        min (Ζh H V d.z d.x d.u d.v)
          (Ζh H V d.v d.x d.u d.z)
      else 0) at hpos
    by_cases hy : E = ({d.z, d.v, d.y} : Edge α)
    · rw [Ζie hy] at hpos
      exact ⟨d, Or.inl ⟨hy, (lt_min_iff.mp hpos).1,
        (lt_min_iff.mp hpos).2⟩⟩
    · by_cases hu : E = ({d.z, d.v, d.u} : Edge α)
      · rw [Ζdp hy, Ζie hu] at hpos
        exact ⟨d, Or.inr ⟨hu, (lt_min_iff.mp hpos).1,
          (lt_min_iff.mp hpos).2⟩⟩
      · rw [Ζdp hy, Ζdp hu] at hpos
        norm_num at hpos
  · simp [Ζx, hq] at hpos

theorem Ζng
    (H : Family α) (V : Edge α) (z x y v : α)
    (hpos : 0 < Ζh H V z x y v) :
    0 < Ζq H V z x y := by
  classical
  let N := Ζb H V ({x, y} : Edge α)
  have hv : v ∈ N.erase z := by
    by_contra hvNot
    simp [Ζh, N, hvNot] at hpos
  have hvN : v ∈ N := (Finset.mem_erase.mp hv).2
  have hcardPos : 0 < N.card := Finset.card_pos.mpr ⟨v, hvN⟩
  have hdegree : 2 ≤ N.card := by
    by_contra h
    have hcardOne : N.card = 1 := by omega
    have hzero : Ζh H V z x y v = 0 := by
      simp [Ζh, Ζao, hv, N, hcardOne]
    rw [hzero] at hpos
    norm_num at hpos
  have hden : 0 < (N.card : ℚ) - 1 := by
    have hcast : (2 : ℚ) ≤ N.card := by exact_mod_cast hdegree
    linarith
  have hw : 0 < Ζq H V z x y := by
    apply (div_pos_iff_of_pos_right hden).mp
    simpa [Ζh, Ζao, hv, N] using hpos
  exact hw

theorem Ζbl
    (H : Family α) (V : Edge α) (z x y v : α)
    (hpos : 0 < Ζh H V z x y v) :
    0 < Ζo H V z x y := by
  have hw := Ζng H V z x y v hpos
  simpa [Ζq, max_eq_left (le_of_lt hw)] using hw

theorem Ζrn
    (H : Family α) (V : Edge α) (q E : Edge α)
    (hpos : 0 < Ζx H V q E) :
    ∃ d : Ζt H V q,
      (E = ({d.z, d.v, d.y} : Edge α) ∧
        0 < Ζo H V d.z d.x d.y ∧
        0 < Ζo H V d.v d.x d.y) ∨
      (E = ({d.z, d.v, d.u} : Edge α) ∧
        0 < Ζo H V d.z d.x d.u ∧
        0 < Ζo H V d.v d.x d.u) := by
  obtain ⟨d, hcases⟩ := Ζup H V q E hpos
  rcases hcases with ⟨hE, hz, hv⟩ | ⟨hE, hz, hv⟩
  · exact ⟨d, Or.inl ⟨hE,
      Ζbl H V _ _ _ _ hz,
      Ζbl H V _ _ _ _ hv⟩⟩
  · exact ⟨d, Or.inr ⟨hE,
      Ζbl H V _ _ _ _ hz,
      Ζbl H V _ _ _ _ hv⟩⟩

theorem Ζio
    (H : Family α) (V : Edge α) (q E : Edge α)
    (hpos : 0 < Ζx H V q E) :
    ∃ d : Ζt H V q,
      E = ({d.z, d.v, d.y} : Edge α) ∧
        0 < Ζo H V d.z d.x d.y ∧
        0 < Ζo H V d.v d.x d.y := by
  obtain ⟨d, hcases⟩ := Ζrn H V q E hpos
  rcases hcases with ⟨hE, hz, hv⟩ | ⟨hE, hz, hv⟩
  · exact ⟨d, hE, hz, hv⟩
  · refine ⟨Ζby d, ?_, ?_, ?_⟩
    · simpa [Ζby] using hE
    · simpa [Ζby] using hz
    · simpa [Ζby] using hv

theorem Ζox
    (H : Family α) (V : Edge α) (q₁ q₂ E : Edge α)
    (hpos₁ : 0 < Ζx H V q₁ E)
    (hpos₂ : 0 < Ζx H V q₂ E)
    (hneq : q₁ ≠ q₂) :
    ∃ d₁ : Ζt H V q₁,
    ∃ d₂ : Ζt H V q₂,
      E = ({d₁.z, d₁.v, d₁.y} : Edge α) ∧
      E = ({d₂.z, d₂.v, d₂.y} : Edge α) ∧
      0 < Ζo H V d₁.z d₁.x d₁.y ∧
      0 < Ζo H V d₁.v d₁.x d₁.y ∧
      0 < Ζo H V d₂.z d₂.x d₂.y ∧
      0 < Ζo H V d₂.v d₂.x d₂.y ∧
      ((d₂.z = d₁.z ∧ d₂.v = d₁.y) ∨
       (d₂.z = d₁.y ∧ d₂.v = d₁.z) ∨
       (d₂.z = d₁.v ∧ d₂.v = d₁.y) ∨
       (d₂.z = d₁.y ∧ d₂.v = d₁.v)) := by
  obtain ⟨d₁, hE₁, h₁z, h₁v⟩ :=
    Ζio H V q₁ E hpos₁
  obtain ⟨d₂, hE₂, h₂z, h₂v⟩ :=
    Ζio H V q₂ E hpos₂
  have htriple : ({d₂.z, d₂.v, d₂.y} : Edge α) =
      {d₁.z, d₁.v, d₁.y} := hE₂.symm.trans hE₁
  have hsub' : ({d₂.z, d₂.v} : Edge α) ⊆
      ({d₁.z, d₁.v, d₁.y} : Edge α) := by
    rw [← htriple]
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
    rcases ht with h | h <;> simp [h]
  have hsub : q₂ ⊆ ({d₁.z, d₁.v, d₁.y} : Edge α) := by
    simpa only [d₂.hq] using hsub'
  have hOrient := Ζpq d₁ d₂ hneq hsub
  exact ⟨d₁, d₂, hE₁, hE₂, h₁z, h₁v, h₂z, h₂v, hOrient⟩

private theorem Ζgf
    {a b c d e f : α}
    (hab : a ≠ b) (hbc : b ≠ c)
    (hda : d = a) (hec : e = c)
    (htriple : ({a, b, c} : Edge α) = {d, e, f}) : f = b := by
  have hb : b ∈ ({d, e, f} : Edge α) := by rw [← htriple]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with hbd | hbe | hbf
  · exact False.elim (hab (hda.symm.trans hbd.symm))
  · exact False.elim (hbc (hbe.trans hec))
  · exact hbf.symm

private theorem Ζiy (a b c : α) :
    ({b, a, c} : Edge α) = {a, b, c} := by
  ext t
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem Ζpr
    (H : Family α) (V : Edge α) (q₁ q₂ E : Edge α)
    (hpos₁ : 0 < Ζx H V q₁ E)
    (hpos₂ : 0 < Ζx H V q₂ E)
    (hneq : q₁ ≠ q₂) :
    ∃ d₁ : Ζt H V q₁,
    ∃ d₂ : Ζt H V q₂,
      d₁.z = d₂.z ∧ d₁.y = d₂.v ∧ d₁.v = d₂.y ∧
      0 < Ζo H V d₁.z d₁.x d₁.y ∧
      0 < Ζo H V d₁.v d₁.x d₁.y ∧
      0 < Ζo H V d₂.z d₂.x d₂.y ∧
      0 < Ζo H V d₂.v d₂.x d₂.y := by
  obtain ⟨d₁, d₂, hE₁, hE₂, h₁z, h₁v, h₂z, h₂v, hOrient⟩ :=
    Ζox H V q₁ q₂ E hpos₁ hpos₂ hneq
  rcases hOrient with h₁ | h₂ | h₃ | h₄
  · rcases Ζan d₁ with
      ⟨hab, _, _, _, _, hbc, _, _, _, _⟩
    have hmiss := Ζgf hab hbc h₁.1 h₁.2
      (hE₁.symm.trans hE₂)
    exact ⟨d₁, d₂, h₁.1.symm, h₁.2.symm, hmiss.symm,
      h₁z, h₁v, h₂z, h₂v⟩
  · let e₂ := Ζbg d₂
    have he₂ : E = ({e₂.z, e₂.v, e₂.y} : Edge α) := by
      calc
        E = ({d₂.z, d₂.v, d₂.y} : Edge α) := hE₂
        _ = ({d₂.v, d₂.z, d₂.y} : Edge α) :=
          (Ζiy d₂.z d₂.v d₂.y).symm
    have hda : e₂.z = d₁.z := by
      simpa [e₂, Ζbg] using h₂.2
    have hec : e₂.v = d₁.y := by
      simpa [e₂, Ζbg] using h₂.1
    rcases Ζan d₁ with
      ⟨hab, _, _, _, _, hbc, _, _, _, _⟩
    have hmiss := Ζgf hab hbc hda hec
      (hE₁.symm.trans he₂)
    exact ⟨d₁, e₂, hda.symm, hec.symm, hmiss.symm,
      h₁z, h₁v, h₂v, h₂z⟩
  · let e₁ := Ζbg d₁
    have he₁ : E = ({e₁.z, e₁.v, e₁.y} : Edge α) := by
      calc
        E = ({d₁.z, d₁.v, d₁.y} : Edge α) := hE₁
        _ = ({d₁.v, d₁.z, d₁.y} : Edge α) :=
          (Ζiy d₁.z d₁.v d₁.y).symm
    have hda : d₂.z = e₁.z := by
      simpa [e₁, Ζbg] using h₃.1
    have hec : d₂.v = e₁.y := by
      simpa [e₁, Ζbg] using h₃.2
    rcases Ζan d₁ with
      ⟨hab, _, hAc, _, _, _, _, _, _, _⟩
    have hmiss := Ζgf hab.symm hAc hda hec
      (he₁.symm.trans hE₂)
    exact ⟨e₁, d₂, hda.symm, hec.symm, hmiss.symm,
      h₁v, h₁z, h₂z, h₂v⟩
  · let e₁ := Ζbg d₁
    let e₂ := Ζbg d₂
    have he₁ : E = ({e₁.z, e₁.v, e₁.y} : Edge α) := by
      calc
        E = ({d₁.z, d₁.v, d₁.y} : Edge α) := hE₁
        _ = ({d₁.v, d₁.z, d₁.y} : Edge α) :=
          (Ζiy d₁.z d₁.v d₁.y).symm
    have he₂ : E = ({e₂.z, e₂.v, e₂.y} : Edge α) := by
      calc
        E = ({d₂.z, d₂.v, d₂.y} : Edge α) := hE₂
        _ = ({d₂.v, d₂.z, d₂.y} : Edge α) :=
          (Ζiy d₂.z d₂.v d₂.y).symm
    have hda : e₂.z = e₁.z := by
      simpa [e₁, e₂, Ζbg] using h₄.2
    have hec : e₂.v = e₁.y := by
      simpa [e₁, e₂, Ζbg] using h₄.1
    rcases Ζan d₁ with
      ⟨hab, _, hAc, _, _, _, _, _, _, _⟩
    have hmiss := Ζgf hab.symm hAc hda hec
      (he₁.symm.trans he₂)
    exact ⟨e₁, e₂, hda.symm, hec.symm, hmiss.symm,
      h₁v, h₁z, h₂v, h₂z⟩

theorem Ζok
    (H : Family α) (V : Edge α) (q₁ q₂ E : Edge α)
    (hpos₁ : 0 < Ζx H V q₁ E)
    (hpos₂ : 0 < Ζx H V q₂ E)
    (hneq : q₁ ≠ q₂) :
    ∃ d₁ : Ζt H V q₁,
    ∃ d₂ : Ζt H V q₂,
      Ζkc H V d₁.z d₁.v d₁.y d₁.x d₁.u d₂.x d₂.u ∧
      d₁.z = d₂.z ∧ d₁.y = d₂.v ∧ d₁.v = d₂.y ∧
      0 < Ζo H V d₁.v d₁.x d₁.y ∧
      0 < Ζo H V d₂.v d₂.x d₂.y := by
  obtain ⟨d₁, d₂, hza, hyc, hbc, h₁z, h₁v, h₂z, h₂v⟩ :=
    Ζpr H V q₁ q₂ E hpos₁ hpos₂ hneq
  have hq₂ : q₂ = ({d₁.z, d₁.y} : Edge α) := by
    calc
      q₂ = ({d₂.z, d₂.v} : Edge α) := d₂.hq
      _ = ({d₁.z, d₁.y} : Edge α) := by simp [hza, hyc]
  have hBook := Ζhu
    d₁ d₂ d₁.hq hq₂ rfl rfl rfl rfl rfl hza.symm hyc.symm rfl hbc.symm rfl
  exact ⟨d₁, d₂, hBook, hza, hyc, hbc, h₁v, h₂v⟩

theorem Ζqj
    {H : Family α} {V : Edge α}
    (hH : Admissible H) (hUniform : Uniform 3 H)
    (hNoBlock : Ζih H)
    {q₁ q₂ E : Edge α}
    (hpos₁ : 0 < Ζx H V q₁ E)
    (hpos₂ : 0 < Ζx H V q₂ E)
    (hneq : q₁ ≠ q₂) : False := by
  obtain ⟨d₁, d₂, hBook, hza, hpage, hbcAlign, hposB, hposC⟩ :=
    Ζok H V q₁ q₂ E hpos₁ hpos₂ hneq
  rcases Ζan d₁ with
    ⟨hab, hax, hac, hau, hbx, hbc, hbu, hcx', hxu, hcu⟩
  have hcx : d₁.y ≠ d₁.x := hcx'.symm
  rcases Ζan d₂ with
    ⟨_, hzx, _, hzu, hvx, _, hvu, hxy, hxu₂, hyu⟩
  have hya : d₂.x ≠ d₂.z := hzx.symm
  have hva : d₂.u ≠ d₂.z := hzu.symm
  have hyb : d₂.x ≠ d₂.y := hxy
  have hyc : d₂.x ≠ d₂.v := hvx.symm
  have hvb : d₂.u ≠ d₂.y := hyu.symm
  have hvc : d₂.u ≠ d₂.v := hvu.symm
  have hyv : d₂.x ≠ d₂.u := hxu₂
  have hposC' : 0 < Ζo H V d₁.y d₂.x d₁.v := by
    simpa only [← hpage, ← hbcAlign] using hposC
  have hya' : d₂.x ≠ d₁.z := by
    intro he
    exact hya (he.trans hza)
  have hyc' : d₂.x ≠ d₁.y := by
    intro he
    exact hyc (he.trans hpage)
  have hva' : d₂.u ≠ d₁.z := by
    intro he
    exact hva (he.trans hza)
  have hyb' : d₂.x ≠ d₁.v := by
    intro he
    exact hyb (he.trans hbcAlign)
  have hvb' : d₂.u ≠ d₁.v := by
    intro he
    exact hvb (he.trans hbcAlign)
  have hvc' : d₂.u ≠ d₁.y := by
    intro he
    exact hvc (he.trans hpage)
  exact Ζqi hH hUniform hNoBlock hBook
    d₁.hzV d₁.hvV d₁.hyV d₁.hxV d₁.huV d₂.hxV d₂.huV
    hab hac hbc hax hbx hcx hau hbu hcu hxu
    hya' hyb' hyc' hva' hvb' hvc' hyv hposB hposC'

theorem Ζte
    {H : Family α} {V : Edge α}
    (hH : Admissible H) (hUniform : Uniform 3 H)
    (hNoBlock : Ζih H)
    (E : Edge α) (_hE : E ∈ H)
    (q₁ q₂ : Edge α) (_hq₁ : q₁ ∈ Ζac H V)
    (_hq₂ : q₂ ∈ Ζac H V)
    (hpos₁ : 0 < Ζx H V q₁ E)
    (hpos₂ : 0 < Ζx H V q₂ E) : q₁ = q₂ := by
  by_contra hneq
  exact False.elim (Ζqj hH hUniform hNoBlock
    hpos₁ hpos₂ hneq)

noncomputable def Ζfy
    (H : Family α) (V : Edge α) (E : Edge α) : ℚ := by
  classical
  exact ∑ q ∈ Ζac H V, Ζx H V q E

noncomputable def Ζmb (H : Family α) (V : Edge α) : ℚ := by
  classical
  exact ∑ E ∈ H, Ζfy H V E
end JSP523.Rank3
end
section
namespace JSP523.Rank3
variable {α : Type*} [DecidableEq α]

private theorem Ζob
    {H : Family α} {V : Edge α} {z v x y : α}
    (hzV : z ∈ V)
    (hsource : ({x, y} : Edge α) ∈ Ζaf H V z)
    (hrecv : v ∈ (Ζb H V ({x, y} : Edge α)).erase z) :
    0 ≤ Ζh H V z x y v := by
  have hzComp := Ζv H V hzV hsource
  have hvComp := (Finset.mem_erase.mp hrecv).2
  have hzv : z ≠ v := Ne.symm (Finset.mem_erase.mp hrecv).1
  have hsub : ({z, v} : Edge α) ⊆ Ζb H V ({x, y} : Edge α) := by
    intro a ha
    rcases Finset.mem_insert.mp ha with haz | hav
    · exact haz ▸ hzComp
    · exact (Finset.mem_singleton.mp hav) ▸ hvComp
  have hdegree : 2 ≤ (Ζb H V ({x, y} : Edge α)).card := by
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hzv] at hc
    exact hc
  have hden : (0 : ℚ) <
      ((Ζb H V ({x, y} : Edge α)).card : ℚ) - 1 := by
    have hc : (2 : ℚ) ≤ (Ζb H V ({x, y} : Edge α)).card := by
      exact_mod_cast hdegree
    linarith
  simp [Ζh, hrecv, Ζao]
  exact div_nonneg (le_max_right _ _) (le_of_lt hden)

theorem Ζeo
    {H : Family α} {V q : Edge α}
    (hH : Admissible H) (d : Ζt H V q)
    {w : α} (hxw : d.x ≠ w)
    (hp : ({d.x, w} : Edge α) ∈ Ζc H V q) :
    0 ≤ Ζh H V d.z d.x w d.v ∧
    Ζh H V d.z d.x w d.v ≤ 1 ∧
    0 ≤ Ζh H V d.v d.x w d.z ∧
    Ζh H V d.v d.x w d.z ≤ 1 := by
  obtain ⟨hzv, _, _, _⟩ := Ζag d
  have hp' : ({d.x, w} : Edge α) ∈
      Ζc H V ({d.z, d.v} : Edge α) := by
    simpa only [d.hq] using hp
  have hsrc := Ζam hzv hp'
  have hvComp := Ζv H V d.hvV hsrc.2
  have hzComp := Ζv H V d.hzV hsrc.1
  have hvRecv : d.v ∈
      (Ζb H V ({d.x, w} : Edge α)).erase d.z :=
    Finset.mem_erase.mpr ⟨Ne.symm hzv, hvComp⟩
  have hzRecv : d.z ∈
      (Ζb H V ({d.x, w} : Edge α)).erase d.v :=
    Finset.mem_erase.mpr ⟨hzv, hzComp⟩
  have hcard : (Ζc H V ({d.z, d.v} : Edge α)).card = 2 := by
    simpa only [d.hq] using Ζhh d
  have hcardRev : (Ζc H V ({d.v, d.z} : Edge α)).card = 2 := by
    simpa only [Finset.pair_comm] using hcard
  exact ⟨Ζob d.hzV hsrc.1 hvRecv,
    (Ζhl hH d.hzV hsrc.1 hxw hvRecv hcard).le,
    Ζob d.hvV hsrc.2 hzRecv,
    (Ζhl hH d.hvV hsrc.2 hxw hzRecv hcardRev).le⟩

theorem Ζsm
    (H : Family α) (V q E : Edge α) (hH : Admissible H) :
    0 ≤ Ζx H V q E := by
  classical
  by_cases hq : Ζad H V q
  · let d := Ζah H V q hq
    obtain ⟨_, hxy, hxu, _⟩ := Ζag d
    have hpY : ({d.x, d.y} : Edge α) ∈ Ζc H V q := by
      rw [d.hbook]
      simp
    have hpU : ({d.x, d.u} : Edge α) ∈ Ζc H V q := by
      rw [d.hbook]
      simp
    obtain ⟨ha0, _, hb0, _⟩ :=
      Ζeo hH d hxy hpY
    obtain ⟨hc0, _, hd0, _⟩ :=
      Ζeo hH d hxu hpU
    have hY : 0 ≤ min (Ζh H V d.z d.x d.y d.v)
        (Ζh H V d.v d.x d.y d.z) := le_min ha0 hb0
    have hU : 0 ≤ min (Ζh H V d.z d.x d.u d.v)
        (Ζh H V d.v d.x d.u d.z) := le_min hc0 hd0
    simp only [Ζx, Ζom hq]
    change 0 ≤ (if E = ({d.z, d.v, d.y} : Edge α) then
      min (Ζh H V d.z d.x d.y d.v)
        (Ζh H V d.v d.x d.y d.z)
      else if E = ({d.z, d.v, d.u} : Edge α) then
        min (Ζh H V d.z d.x d.u d.v)
          (Ζh H V d.v d.x d.u d.z)
      else 0)
    by_cases hEy : E = ({d.z, d.v, d.y} : Edge α)
    · rw [Ζie hEy]
      exact hY
    · rw [Ζdp hEy]
      by_cases hEu : E = ({d.z, d.v, d.u} : Edge α)
      · rw [Ζie hEu]
        exact hU
      · rw [Ζdp hEu]
  · simp [Ζx, hq]

theorem Ζko
    {H : Family α} {V q : Edge α}
    (d : Ζt H V q) :
    ({d.z, d.v, d.y} : Edge α) ∈ H ∧
    ({d.z, d.v, d.u} : Edge α) ∈ H ∧
    ({d.z, d.v, d.y} : Edge α) ≠ ({d.z, d.v, d.u} : Edge α) := by
  obtain ⟨_, _, _, hyu⟩ := Ζag d
  have hp : ({d.z, d.v} : Edge α) ∈
      Ζc H V ({d.y, d.u} : Edge α) := by
    rw [d.hreciprocal]
    simp
  have hsrc := Ζam hyu hp
  have hY : ({d.z, d.v} : Edge α) ∪ {d.y} ∈ H :=
    (Finset.mem_filter.mp hsrc.1).2.2
  have hU : ({d.z, d.v} : Edge α) ∪ {d.u} ∈ H :=
    (Finset.mem_filter.mp hsrc.2).2.2
  have hdis : Disjoint ({d.z, d.v} : Edge α) ({d.y, d.u} : Edge α) := by
    obtain ⟨_, _, _, _, _, hd, _, _⟩ := (Finset.mem_filter.mp hp).2
    exact hd
  have hyNot : d.y ∉ ({d.z, d.v} : Edge α) := by
    intro hm
    exact (Finset.disjoint_left.mp hdis) hm (by simp)
  have hyNot' : d.y ≠ d.z ∧ d.y ≠ d.v := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hyNot
  have hYEq : ({d.z, d.v} : Edge α) ∪ {d.y} =
      ({d.z, d.v, d.y} : Edge α) := by
    ext t
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hUEq : ({d.z, d.v} : Edge α) ∪ {d.u} =
      ({d.z, d.v, d.u} : Edge α) := by
    ext t
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  refine ⟨hYEq ▸ hY, hUEq ▸ hU, ?_⟩
  intro he
  have hyMem : d.y ∈ ({d.z, d.v, d.u} : Edge α) := by
    rw [← he]
    simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hyMem
  rcases hyMem with hyz | hyv | hyu'
  · exact hyNot'.1 hyz
  · exact hyNot'.2 hyv
  · exact hyu hyu'

theorem Ζms
    (H : Family α) (V q E : Edge α)
    (hq : Ζad H V q)
    (hY : E ≠ ({(Ζah H V q hq).z,
      (Ζah H V q hq).v,
      (Ζah H V q hq).y} : Edge α))
    (hU : E ≠ ({(Ζah H V q hq).z,
      (Ζah H V q hq).v,
      (Ζah H V q hq).u} : Edge α)) :
    Ζx H V q E = 0 := by
  simp [Ζx, hq, hY, hU]

theorem Ζnu
    {H : Family α} {V q : Edge α}
    (hH : Admissible H) (d : Ζt H V q) :
    max (Ζp H V q - 2) 0 ≤
      min (Ζh H V d.z d.x d.y d.v)
        (Ζh H V d.v d.x d.y d.z) +
      min (Ζh H V d.z d.x d.u d.v)
        (Ζh H V d.v d.x d.u d.z) := by
  classical
  obtain ⟨_, hxy, hxu, _⟩ := Ζag d
  have hpY : ({d.x, d.y} : Edge α) ∈ Ζc H V q := by
    rw [d.hbook]
    simp
  have hpU : ({d.x, d.u} : Edge α) ∈ Ζc H V q := by
    rw [d.hbook]
    simp
  obtain ⟨ha0, ha1, hb0, hb1⟩ :=
    Ζeo hH d hxy hpY
  obtain ⟨hc0, hc1, hd0, hd1⟩ :=
    Ζeo hH d hxu hpU
  rw [Ζjp d]
  let a := Ζh H V d.z d.x d.y d.v
  let b := Ζh H V d.v d.x d.y d.z
  let c := Ζh H V d.z d.x d.u d.v
  let e := Ζh H V d.v d.x d.u d.z
  change max ((a + b) + (c + e) - 2) 0 ≤ min a b + min c e
  have hAssoc : (a + b) + (c + e) - 2 = a + b + c + e - 2 := by ring
  rw [hAssoc]
  exact Ζsz a b c e
    ha0 hb0 hc0 hd0 ha1 hb1 hc1 hd1

theorem Ζlh
    {H : Family α} {V q : Edge α}
    (hH : Admissible H)
    (hq : Ζad H V q) :
    let d := Ζah H V q hq
    max (Ζp H V q - 2) 0 ≤
      Ζx H V q ({d.z, d.v, d.y} : Edge α) +
      Ζx H V q ({d.z, d.v, d.u} : Edge α) := by
  classical
  let d := Ζah H V q hq
  have hEne := (Ζko d).2.2
  have hFirst : Ζx H V q ({d.z, d.v, d.y} : Edge α) =
      min (Ζh H V d.z d.x d.y d.v)
        (Ζh H V d.v d.x d.y d.z) := by
    simp only [Ζx, Ζom hq]
    change (if ({d.z, d.v, d.y} : Edge α) = {d.z, d.v, d.y} then
      min (Ζh H V d.z d.x d.y d.v)
        (Ζh H V d.v d.x d.y d.z) else
      if ({d.z, d.v, d.y} : Edge α) = {d.z, d.v, d.u} then
        min (Ζh H V d.z d.x d.u d.v)
          (Ζh H V d.v d.x d.u d.z) else 0) = _
    simp
  have hSecond : Ζx H V q ({d.z, d.v, d.u} : Edge α) =
      min (Ζh H V d.z d.x d.u d.v)
        (Ζh H V d.v d.x d.u d.z) := by
    have hNe : ({d.z, d.v, d.u} : Edge α) ≠
        ({d.z, d.v, d.y} : Edge α) := Ne.symm hEne
    simp only [Ζx, Ζom hq]
    change (if ({d.z, d.v, d.u} : Edge α) = {d.z, d.v, d.y} then
      min (Ζh H V d.z d.x d.y d.v)
        (Ζh H V d.v d.x d.y d.z) else
      if ({d.z, d.v, d.u} : Edge α) = {d.z, d.v, d.u} then
        min (Ζh H V d.z d.x d.u d.v)
          (Ζh H V d.v d.x d.u d.z) else 0) = _
    simp [hNe]
  change max (Ζp H V q - 2) 0 ≤
    Ζx H V q ({d.z, d.v, d.y} : Edge α) +
    Ζx H V q ({d.z, d.v, d.u} : Edge α)
  rw [hFirst, hSecond]
  exact Ζnu hH d

theorem Ζnv
    {H : Family α} {V q : Edge α}
    (hq : Ζad H V q) :
    let d := Ζah H V q hq
    (∑ E ∈ H, Ζx H V q E) =
      Ζx H V q ({d.z, d.v, d.y} : Edge α) +
      Ζx H V q ({d.z, d.v, d.u} : Edge α) := by
  classical
  let d := Ζah H V q hq
  obtain ⟨hY, hU, hNe⟩ := Ζko d
  have hSub : ({({d.z, d.v, d.y} : Edge α),
      ({d.z, d.v, d.u} : Edge α)} : Family α) ⊆ H := by
    intro E hE
    rcases Finset.mem_insert.mp hE with h | h
    · exact h ▸ hY
    · exact (Finset.mem_singleton.mp h) ▸ hU
  have hReduce : (∑ E ∈ H, Ζx H V q E) =
      ∑ E ∈ ({({d.z, d.v, d.y} : Edge α),
        ({d.z, d.v, d.u} : Edge α)} : Family α),
        Ζx H V q E := by
    symm
    apply Finset.sum_subset hSub
    intro E hEH hEout
    have hEY : E ≠ ({d.z, d.v, d.y} : Edge α) := by
      intro he
      exact hEout (by simp [he])
    have hEU : E ≠ ({d.z, d.v, d.u} : Edge α) := by
      intro he
      exact hEout (by simp [he])
    exact Ζms H V q E hq hEY hEU
  change (∑ E ∈ H, Ζx H V q E) =
    Ζx H V q ({d.z, d.v, d.y} : Edge α) +
    Ζx H V q ({d.z, d.v, d.u} : Edge α)
  rw [hReduce]
  simp [hNe]

theorem Ζro
    (H : Family α) (V : Edge α) (hH : Admissible H) :
    Ζgr H V ≤ Ζmb H V := by
  classical
  have hLocal (q : Edge α) (hqUsed : q ∈ Ζac H V) :
      (if Ζad H V q then
        max (Ζp H V q - 2) 0 else 0) ≤
        ∑ E ∈ H, Ζx H V q E := by
    by_cases hq : Ζad H V q
    · simp only [hq, ↓reduceIte]
      let d := Ζah H V q hq
      have hExcess := Ζlh hH hq
      have hSum := Ζnv hq
      dsimp only at hExcess hSum
      rw [hSum]
      exact hExcess
    · have hZero : ∀ E : Edge α, Ζx H V q E = 0 := by
        intro E
        simp [Ζx, hq]
      simp [hq, hZero]
  calc
    Ζgr H V ≤
        ∑ q ∈ Ζac H V, ∑ E ∈ H, Ζx H V q E := by
      unfold Ζgr
      apply Finset.sum_le_sum
      intro q hq
      exact hLocal q hq
    _ = Ζmb H V := by
      rw [Finset.sum_comm]
      rfl
end JSP523.Rank3
end
section
namespace JSP523.Rank3
variable {α : Type*} [DecidableEq α]
theorem Ζku
    (H : Family α) (V : Edge α)
    (hH : Admissible H) (hU : Uniform 3 H)
    (hGround : ∀ E ∈ H, E ⊆ V)
    (hUnique : ∀ E ∈ H, ∀ q₁ ∈ Ζac H V, ∀ q₂ ∈ Ζac H V,
      0 < Ζx H V q₁ E →
      0 < Ζx H V q₂ E → q₁ = q₂)
    (hPaid : ∀ E ∈ H, ∀ q ∈ Ζac H V,
      0 < Ζx H V q E →
      Ζx H V q E ≤ Ζax H V E)
    {E : Edge α} (hE : E ∈ H) :
    Ζfy H V E ≤ Ζax H V E := by
  classical
  by_cases hSome : ∃ q ∈ Ζac H V, 0 < Ζx H V q E
  · obtain ⟨q, hq, hpos⟩ := hSome
    have hOthers (q' : Edge α) (hq' : q' ∈ Ζac H V)
        (hneq : q' ≠ q) : Ζx H V q' E = 0 := by
      have hnon := Ζsm H V q' E hH
      have hnot : ¬ 0 < Ζx H V q' E := by
        intro hpos'
        exact hneq (hUnique E hE q' hq' q hq hpos' hpos)
      linarith
    have hSingle : Ζfy H V E =
        Ζx H V q E := by
      unfold Ζfy
      exact Finset.sum_eq_single_of_mem q hq
        (fun q' hq' hneq => hOthers q' hq' hneq)
    rw [hSingle]
    exact hPaid E hE q hq hpos
  · have hZero (q : Edge α) (hq : q ∈ Ζac H V) :
        Ζx H V q E = 0 := by
      have hnon := Ζsm H V q E hH
      have hnot : ¬ 0 < Ζx H V q E := by
        intro hp
        exact hSome ⟨q, hq, hp⟩
      linarith
    have hDemandZero : Ζfy H V E = 0 := by
      unfold Ζfy
      exact Finset.sum_eq_zero (fun q hq => hZero q hq)
    rw [hDemandZero]
    exact Ζua hH hU hGround hE
theorem Ζii
    (H : Family α) (V : Edge α)
    (hH : Admissible H) (hU : Uniform 3 H)
    (hGround : ∀ E ∈ H, E ⊆ V)
    (hUnique : ∀ E ∈ H, ∀ q₁ ∈ Ζac H V, ∀ q₂ ∈ Ζac H V,
      0 < Ζx H V q₁ E →
      0 < Ζx H V q₂ E → q₁ = q₂)
    (hPaid : ∀ E ∈ H, ∀ q ∈ Ζac H V,
      0 < Ζx H V q E →
      Ζx H V q E ≤ Ζax H V E) :
    Ζgr H V ≤ ∑ E ∈ H, Ζax H V E := by
  calc
    Ζgr H V ≤ Ζmb H V :=
      Ζro H V hH
    _ ≤ ∑ E ∈ H, Ζax H V E := by
      unfold Ζmb
      apply Finset.sum_le_sum
      intro E hE
      exact Ζku
        H V hH hU hGround hUnique hPaid hE
end JSP523.Rank3
end
section
namespace JSP523.Rank3
variable {α : Type*} [DecidableEq α]
private theorem Ζsn
    (G : Ζs α) (A B C : Finset α)
    (x y : α) (hMixed : Ζz G A B C)
    (hx : x ∈ A) (hy : y ∈ B)
    (hABEdge : (x, y) ∈ G.ab)
    (hACPos : 0 < Ζi G.ac C x) :
    B.filter (fun t => (x, t) ∈ G.ab) = {y} := by
  have hABPos : 0 < Ζi G.ab B x := by
    exact Finset.card_pos.mpr
      ⟨y, Finset.mem_filter.mpr ⟨hy, hABEdge⟩⟩
  have hOne := (hMixed.1 x hx hABPos hACPos).1
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hOne
  have hyMem : y ∈ B.filter (fun t => (x, t) ∈ G.ab) :=
    Finset.mem_filter.mpr ⟨hy, hABEdge⟩
  rw [hz] at hyMem
  have hyz : y = z := by simpa using hyMem
  simpa [hyz] using hz
private theorem Ζsa
    (G : Ζs α) (A B C : Finset α)
    (x z : α) (hMixed : Ζz G A B C)
    (hx : x ∈ A) (hz : z ∈ C)
    (hACEdge : (x, z) ∈ G.ac)
    (hABPos : 0 < Ζi G.ab B x) :
    C.filter (fun t => (x, t) ∈ G.ac) = {z} := by
  have hACPos : 0 < Ζi G.ac C x := by
    exact Finset.card_pos.mpr
      ⟨z, Finset.mem_filter.mpr ⟨hz, hACEdge⟩⟩
  have hOne := (hMixed.1 x hx hABPos hACPos).2
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hOne
  have hzMem : z ∈ C.filter (fun t => (x, t) ∈ G.ac) :=
    Finset.mem_filter.mpr ⟨hz, hACEdge⟩
  rw [hw] at hzMem
  have hzw : z = w := by simpa using hzMem
  simpa [hzw] using hw
theorem Ζqk
    {H : Family α} {V : Edge α} {a b c d x : α}
    (hUniform : Uniform 3 H)
    (hBook : Ζe H V b c =
      ({{d, a}, {d, x}} : Family α)) :
    Disjoint
      (((Ζn H V a b c).erase x).filter
        (fun u => (u, d) ∈ (Ζj H V a b c).ab))
      (((Ζn H V a b c).erase x).filter
        (fun u => (u, d) ∈ (Ζj H V a b c).ac)) := by
  apply Finset.disjoint_left.mpr
  intro u huAB huAC
  have huAErase := (Finset.mem_filter.mp huAB).1
  have huA : u ∈ Ζn H V a b c :=
    (Finset.mem_erase.mp huAErase).2
  have hux : u ≠ x := (Finset.mem_erase.mp huAErase).1
  have huData := Ζcd.mp huA
  have hABData := Ζcc.mp (Finset.mem_filter.mp huAB).2
  have hACData := Ζcy.mp (Finset.mem_filter.mp huAC).2
  have hdB := Ζbi.mp hABData.2.1
  have hdC := Ζdf.mp hACData.2.1
  have hdu : d ≠ u := by
    intro hEq
    have hCard := hUniform hABData.2.2
    rw [hEq] at hCard
    have hTwo : ({c, u} : Edge α).card ≤ 2 :=
      Finset.card_insert_le c {u}
    simp at hCard
    omega
  have hPair : ({d, u} : Edge α) ∈ Ζe H V b c := by
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_powersetCard.mpr
      refine ⟨?_, Finset.card_pair hdu⟩
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact hdB.1
      · exact (Finset.mem_singleton.mp ht) ▸ huData.1
    · refine ⟨?_, ?_, ?_⟩
      · apply Finset.disjoint_left.mpr
        intro t ht hbc
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht hbc
        rcases ht with htd | htu
        · rcases hbc with htb | htc
          · exact hdB.2.2.1 (htd.symm.trans htb)
          · exact hdB.2.2.2.1 (htd.symm.trans htc)
        · rcases hbc with htb | htc
          · exact huData.2.2.1 (htu.symm.trans htb)
          · exact huData.2.2.2.1 (htu.symm.trans htc)
      · have hSet : ({d, u} : Edge α) ∪ {b} = {b, u, d} := by
          ext t
          simp only [Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton]
          tauto
        rw [hSet]
        exact hACData.2.2
      · have hSet : ({d, u} : Edge α) ∪ {c} = {c, u, d} := by
          ext t
          simp only [Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton]
          tauto
        rw [hSet]
        exact hABData.2.2
  rw [hBook] at hPair
  simp only [Finset.mem_insert, Finset.mem_singleton] at hPair
  rcases hPair with hda | hdx
  · have huIn : u ∈ ({d, a} : Edge α) := by
      rw [← hda]
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at huIn
    rcases huIn with hud | hua
    · exact hdu hud.symm
    · exact huData.2.1 hua
  · have huIn : u ∈ ({d, x} : Edge α) := by
      rw [← hdx]
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at huIn
    rcases huIn with hud | hux'
    · exact hdu hud.symm
    · exact hux hux'
theorem Ζso
    {H : Family α} {V : Edge α} {a b c d x : α} {r s : ℕ}
    (hH : Admissible H) (hUniform : Uniform 3 H)
    (hground : ∀ E ∈ H, E ⊆ V)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hE : ({a, b, c} : Edge α) ∈ H)
    (hx : x ∈ Ζn H V a b c)
    (hdB : d ∈ Ζu H V a b c)
    (hdC : d ∈ Ζae H V a b c)
    (hABEdge : (x, d) ∈ (Ζj H V a b c).ab)
    (hACEdge : (x, d) ∈ (Ζj H V a b c).ac)
    (hBook : Ζe H V b c =
      ({{d, a}, {d, x}} : Family α))
    (hrDegree : Ζf (Ζj H V a b c).ab
      ((Ζn H V a b c).erase x) d = r)
    (hsDegree : Ζf (Ζj H V a b c).ac
      ((Ζn H V a b c).erase x) d = s)
    (hr : 2 ≤ r) (hs : 2 ≤ s) :
    min (Ζl (r + 1)) (Ζl (s + 1)) ≤
      Ζax H V ({a, b, c} : Edge α) := by
  let G := Ζj H V a b c
  let A := Ζn H V a b c
  let B := Ζu H V a b c
  let C := Ζae H V a b c
  have hMixed : Ζz G A B C :=
    Ζdc hH hUniform hab hac hbc
  have hABPos : 0 < Ζi G.ab B x :=
    Finset.card_pos.mpr
      ⟨d, Finset.mem_filter.mpr ⟨hdB, hABEdge⟩⟩
  have hACPos : 0 < Ζi G.ac C x :=
    Finset.card_pos.mpr
      ⟨d, Finset.mem_filter.mpr ⟨hdC, hACEdge⟩⟩
  have hAB := Ζsn
    G A B C x d hMixed hx hdB hABEdge hACPos
  have hAC := Ζsa
    G A B C x d hMixed hx hdC hACEdge hABPos
  have hDisj := Ζqk
    hUniform hBook
  exact Ζna
    hH hUniform hground hab hac hbc hE
    hx hdB hdC hAB hAC hrDegree hsDegree hr hs hDisj
end JSP523.Rank3
end
section
namespace JSP523.Rank3
variable {α : Type*} [DecidableEq α]

private theorem Ζoc
    {H : Family α} {V : Edge α} {z x y : α}
    (hground : ∀ E ∈ H, E ⊆ V)
    (hE : ({z, x, y} : Edge α) ∈ H)
    (hzx : z ≠ x) (hzy : z ≠ y) (hxy : x ≠ y) :
    ({x, y} : Edge α) ∈ Ζaf H V z := by
  have hxMem : x ∈ ({z, x, y} : Edge α) := by simp
  have hyMem : y ∈ ({z, x, y} : Edge α) := by simp
  have hxV := hground _ hE hxMem
  have hyV := hground _ hE hyMem
  apply Finset.mem_filter.mpr
  constructor
  · apply Finset.mem_powersetCard.mpr
    constructor
    · intro t ht
      rcases Finset.mem_insert.mp ht with htx | hty
      · exact htx ▸ hxV
      · exact (Finset.mem_singleton.mp hty) ▸ hyV
    · exact Finset.card_pair (by
        intro h
        exact hxy h)
  · constructor
    · simp [hzx, hzy]
    · have heq : ({x, y} : Edge α) ∪ {z} = {z, x, y} := by
        ext t
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        tauto
      rw [heq]
      exact hE

private theorem Ζfl
    {H : Family α} {V : Edge α} {z x y : α}
    (hground : ∀ E ∈ H, E ⊆ V)
    (hzx : z ≠ x) (hzy : z ≠ y) (hxy : x ≠ y)
    (hE : ({z, x, y} : Edge α) ∈ H) :
    y ∈ Ζk H V z x := by
  have hyV : y ∈ V := hground _ hE (by simp)
  have hyOut : y ∉ ({z, x} : Edge α) := by
    intro hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with hyz | hyx
    · exact hzy hyz.symm
    · exact hxy hyx.symm
  apply Finset.mem_filter.mpr
  refine ⟨hyV, hyOut, ?_⟩
  · have heq : ({z, x} : Edge α) ∪ {y} = {z, x, y} := by
      ext q
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [heq]
    exact hE

theorem Ζiz
    {H : Family α} {V : Edge α} {a t b c x : α}
    (hground : ∀ E ∈ H, E ⊆ V)
    (hab : a ≠ b) (hac : a ≠ c) (hat : a ≠ t)
    (hbc : b ≠ c) (hbt : b ≠ t) (hbx : b ≠ x)
    (hct : c ≠ t) (hcx : c ≠ x) (htx : t ≠ x)
    (hBridge : ({a, c, t} : Edge α) ∈ H)
    (hBook : Ζe H V a t =
      ({{b, c}, {b, x}} : Family α)) :
    t ∈ (Ζk H V a c).erase b ∧
      x ∈ (Ζk H V a b).erase c ∧
      ({a, b, c} : Edge α) ∈ H ∧
      ({a, b, x} : Edge α) ∈ H := by
  have hBC : ({b, c} : Edge α) ∈ Ζe H V a t := by
    rw [hBook]
    simp
  have hBX : ({b, x} : Edge α) ∈ Ζe H V a t := by
    rw [hBook]
    simp
  obtain ⟨_, _, hABC, _⟩ := Finset.mem_filter.mp hBC
  obtain ⟨_, _, hABX, _⟩ := Finset.mem_filter.mp hBX
  have hDisj : Disjoint ({b, x} : Edge α) ({a, t} : Edge α) :=
    (Finset.mem_filter.mp hBX).2.1
  have hax : a ≠ x := by
    intro h
    have haP : a ∈ ({b, x} : Edge α) := by simpa [h]
    have haQ : a ∈ ({a, t} : Edge α) := by simp
    exact (Finset.disjoint_left.mp hDisj) haP haQ
  have hABC' : ({a, b, c} : Edge α) ∈ H := by
    have heq : ({b, c} : Edge α) ∪ {a} = {a, b, c} := by
      ext q
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [heq] at hABC
    exact hABC
  have hABX' : ({a, b, x} : Edge α) ∈ H := by
    have heq : ({b, x} : Edge α) ∪ {a} = {a, b, x} := by
      ext q
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [heq] at hABX
    exact hABX
  constructor
  · apply Finset.mem_erase.mpr
    refine ⟨Ne.symm hbt, Ζfl hground hac hat hct hBridge⟩
  constructor
  · apply Finset.mem_erase.mpr
    refine ⟨Ne.symm hcx, Ζfl hground hab hax
      hbx hABX'⟩
  exact ⟨hABC', hABX'⟩

theorem Ζol
    {H : Family α} {V : Edge α} {a t b c x : α}
    (hground : ∀ E ∈ H, E ⊆ V)
    (hab : a ≠ b) (hac : a ≠ c) (hat : a ≠ t)
    (hbc : b ≠ c) (hbt : b ≠ t) (hbx : b ≠ x)
    (hct : c ≠ t) (hcx : c ≠ x) (htx : t ≠ x)
    (hBridge : ({a, c, t} : Edge α) ∈ H)
    (hBook : Ζe H V a t =
      ({{b, c}, {b, x}} : Family α)) :
    2 ≤ (Ζb H V ({b, c} : Edge α)).card := by
  have hPage : ({b, c} : Edge α) ∈ Ζe H V a t := by
    rw [hBook]
    simp
  obtain ⟨_, _, hABC, hTBC⟩ := Finset.mem_filter.mp hPage
  have hABC' : ({a, b, c} : Edge α) ∈ H := by
    have heq : ({b, c} : Edge α) ∪ {a} = {a, b, c} := by
      ext q
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [heq] at hABC
    exact hABC
  have hTBC' : ({t, b, c} : Edge α) ∈ H := by
    have heq : ({b, c} : Edge α) ∪ {t} = {t, b, c} := by
      ext q
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [heq] at hTBC
    exact hTBC
  have hBridgeV := hground _ hBridge
  have haV : a ∈ V := hBridgeV (by simp)
  have htV : t ∈ V := hBridgeV (by simp)
  have haComp : a ∈ Ζb H V ({b, c} : Edge α) := by
    apply Finset.mem_filter.mpr
    refine ⟨haV, ?_, ?_⟩
    · simp [hab, hac]
    · have heq : ({b, c} : Edge α) ∪ {a} = {a, b, c} := by
        ext q
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        tauto
      rw [heq]
      exact hABC'
  have htComp : t ∈ Ζb H V ({b, c} : Edge α) := by
    apply Finset.mem_filter.mpr
    refine ⟨htV, ?_, ?_⟩
    · simp [hbt.symm, hct.symm]
    · have heq : ({b, c} : Edge α) ∪ {t} = {t, b, c} := by
        ext q
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        tauto
      rw [heq]
      exact hTBC'
  have hat' : a ≠ t := hat
  have hpair : ({a, t} : Edge α) ⊆ Ζb H V ({b, c} : Edge α) := by
    intro q hq
    rcases Finset.mem_insert.mp hq with hqa | hqt
    · exact hqa ▸ haComp
    · exact (Finset.mem_singleton.mp hqt) ▸ htComp
  have hcard := Finset.card_le_card hpair
  rw [Finset.card_pair hat'] at hcard
  exact hcard

theorem Ζja
    {H : Family α} {V : Edge α} {a t b c x : α}
    (hH : Admissible H)
    (haV : a ∈ V) (hbV : b ∈ V) (htV : t ∈ V)
    (hcV : c ∈ V) (hxV : x ∈ V)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (hac : a ≠ c) (hax : a ≠ x) (hcx : c ≠ x)
    (htc : t ≠ c) (htx : t ≠ x)
    (hBook : Ζe H V c x =
      ({{a, b}, {a, t}, {b, t}} : Family α)) :
    (Ζm H V a c x).card = 2 ∧
      (Ζm H V t c x).card = 2 := by
  have hCommon : Ζc H V ({c, x} : Edge α) =
      ({{a, b}, {a, t}, {b, t}} : Family α) := by
    ext p
    exact (Ζr H V hcx p).trans
      (by rw [hBook])
  have hCell : ({c, x} : Edge α) ∈ V.powersetCard 2 := by
    apply Finset.mem_powersetCard.mpr
    refine ⟨?_, Finset.card_pair hcx⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with hqc | hqx
    · exact hqc ▸ hcV
    · exact (Finset.mem_singleton.mp hqx) ▸ hxV
  have hpbt : ({b, t} : Edge α) ∈ Ζc H V ({c, x} : Edge α) := by
    exact (Ζr H V hcx _).2
      (by rw [hBook]; simp)
  have hpab : ({a, b} : Edge α) ∈ Ζc H V ({c, x} : Edge α) := by
    exact (Ζr H V hcx _).2
      (by rw [hBook]; simp)
  have hpat : ({a, t} : Edge α) ∈ Ζc H V ({c, x} : Edge α) := by
    exact (Ζr H V hcx _).2
      (by rw [hBook]; simp)
  have hFiberA : Ζcu H V ({c, x} : Edge α) a = {b, t} := by
    have haNot : a ∉ ({b, t} : Edge α) := by
      intro ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with hab' | hat'
      · exact hab hab'
      · exact hat hat'
    apply Finset.Subset.antisymm
    · exact Ζhn hH hCell hpbt haNot
    · intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with hqb | hqt
      · subst q
        unfold Ζcu
        exact Finset.mem_filter.mpr ⟨hbV, hpab⟩
      · subst q
        unfold Ζcu
        exact Finset.mem_filter.mpr ⟨htV, hpat⟩
  have hFiberT : Ζcu H V ({c, x} : Edge α) t = {a, b} := by
    apply Finset.Subset.antisymm
    · exact Ζhn hH hCell hpab
        (by simp [Ne.symm hat, hbt.symm])
    · intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with hqa | hqb
      · subst q
        unfold Ζcu
        exact Finset.mem_filter.mpr
          ⟨haV, by simpa [Finset.pair_comm] using hpat⟩
      · subst q
        unfold Ζcu
        exact Finset.mem_filter.mpr
          ⟨hbV, by simpa [Finset.pair_comm] using hpbt⟩
  have hA := Ζaq H V
    haV hac hax hcx
  have hT := Ζaq H V
    htV htc htx hcx
  rw [hA, hFiberA, hT, hFiberT]
  constructor
  · rw [Finset.card_pair hbt]
  · rw [Finset.card_pair hab]

private theorem Ζcs
    {p : Edge α} {u v : α}
    (hp : p.card = 2) (hu : u ∈ p) (hv : v ∈ p) (huv : u ≠ v) :
  p = {u, v} := by
  have hsub : ({u, v} : Edge α) ⊆ p := by
    intro q hq
    rcases Finset.mem_insert.mp hq with hqu | hqv
    · exact hqu ▸ hu
    · exact (Finset.mem_singleton.mp hqv) ▸ hv
  have hcard : p.card ≤ ({u, v} : Edge α).card := by
    rw [hp, Finset.card_pair huv]
  exact (Finset.eq_of_subset_of_card_le hsub hcard).symm

theorem Ζhi
    {H : Family α} {V : Edge α} {a t b c x : α} {r : ℕ}
    (hH : Admissible H) (hUniform : Uniform 3 H)
    (hground : ∀ E ∈ H, E ⊆ V)
    (hab : a ≠ b) (hac : a ≠ c) (hat : a ≠ t)
    (hbc : b ≠ c) (hbt : b ≠ t) (hct : c ≠ t)
    (hBridge : ({a, c, t} : Edge α) ∈ H)
    (hBook : Ζe H V a t =
      ({{b, c}, {b, x}} : Family α))
    (hx : x ∈ Ζn H V c a t)
    (hrDegree : Ζf (Ζj H V c a t).ac
      ((Ζn H V c a t).erase x) b = r)
    (hr : 2 ≤ r) :
    (Ζc H V ({b, t} : Edge α)).card ≤ r + 2 := by
  let A := Ζn H V c a t
  let B := Ζu H V c a t
  let C := Ζae H V c a t
  let G := Ζj H V c a t
  have hBCPage : ({b, c} : Edge α) ∈ Ζe H V a t := by
    rw [hBook]
    simp
  have hBXPage : ({b, x} : Edge α) ∈ Ζe H V a t := by
    rw [hBook]
    simp
  obtain ⟨_, _, hABC, hTBC⟩ := Finset.mem_filter.mp hBCPage
  obtain ⟨_, _, hABX, hTBX⟩ := Finset.mem_filter.mp hBXPage
  have hSrc : ({a, b, c} : Edge α) ∈ H := by
    have heq : ({b, c} : Edge α) ∪ {a} = {a, b, c} := by
      ext q
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [heq] at hABC
    exact hABC
  have hTBX' : ({t, b, x} : Edge α) ∈ H := by
    have heq : ({b, x} : Edge α) ∪ {t} = {t, b, x} := by
      ext q
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [heq] at hTBX
    exact hTBX
  have hbV : b ∈ V := hground _ hSrc (by simp)
  have hcV : c ∈ V := hground _ hSrc (by simp)
  have htV : t ∈ V := hground _ hBridge (by simp)
  have haV : a ∈ V := hground _ hBridge (by simp)
  have hCell : ({b, t} : Edge α) ∈ V.powersetCard 2 := by
    apply Finset.mem_powersetCard.mpr
    refine ⟨?_, Finset.card_pair hbt⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with hqb | hqt
    · exact hqb ▸ hbV
    · exact (Finset.mem_singleton.mp hqt) ▸ htV
  have hCenter : ({a, c} : Edge α) ∈ Ζc H V ({b, t} : Edge α) := by
    apply Finset.mem_filter.mpr
    refine ⟨?_, ?_⟩
    · apply Finset.mem_powersetCard.mpr
      refine ⟨?_, Finset.card_pair hac⟩
      intro q hq
      rcases Finset.mem_insert.mp hq with hqa | hqc
      · exact hqa ▸ haV
      · exact (Finset.mem_singleton.mp hqc) ▸ hcV
    · refine ⟨b, by simp, t, by simp, hbt, ?_, ?_, ?_⟩
      · apply Finset.disjoint_left.mpr
        intro q hqP hqCell
        simp only [Finset.mem_insert, Finset.mem_singleton] at hqP hqCell
        rcases hqP with hqa | hqc <;>
          rcases hqCell with hqb | hqt
        · exact hab (hqa.symm.trans hqb)
        · exact hat (hqa.symm.trans hqt)
        · exact hbc.symm (hqc.symm.trans hqb)
        · exact hct (hqc.symm.trans hqt)
      · have heq : ({a, c} : Edge α) ∪ {b} = {a, b, c} := by
          ext q
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          tauto
        rw [heq]
        exact hSrc
      · have heq : ({a, c} : Edge α) ∪ {t} = {a, c, t} := by
          ext q
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          tauto
        rw [heq]
        exact hBridge
  have hBookNotAB : ({a, b, x} : Edge α) ∈ H := by
    have heq : ({b, x} : Edge α) ∪ {a} = {a, b, x} := by
      ext q
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [heq] at hABX
    exact hABX
  have hbC : b ∈ C := by
    change b ∈ Ζae H V c a t
    apply Ζdf.mpr
    refine ⟨hbV, ?_, ?_, ?_, ?_⟩
    · exact hbc
    · exact hab.symm
    · exact hbt
    · have heq : ({c, a, b} : Edge α) = ({a, b, c} : Edge α) := by
        ext q
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
      rw [heq]
      exact hSrc
  have hbB : b ∈ B := by
    change b ∈ Ζu H V c a t
    apply Ζbi.mpr
    refine ⟨hbV, ?_, ?_, ?_, ?_⟩
    · exact hbc
    · exact hab.symm
    · exact hbt
    · have heq : ({c, t, b} : Edge α) = ({b, c} : Edge α) ∪ {t} := by
        ext q
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        tauto
      rw [heq]
      exact hTBC
  have hABedge : (x, b) ∈ G.ab := by
    change (x, b) ∈ (Ζj H V c a t).ab
    apply Ζcc.mpr
    refine ⟨hx, hbB, ?_⟩
    have heq : ({t, b, x} : Edge α) = ({t, x, b} : Edge α) := by
      ext q
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [← heq]
    exact hTBX'
  have hACedge : (x, b) ∈ G.ac := by
    change (x, b) ∈ (Ζj H V c a t).ac
    apply Ζcy.mpr
    refine ⟨hx, hbC, ?_⟩
    have heq : ({a, b, x} : Edge α) = ({a, x, b} : Edge α) := by
      ext q
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [← heq]
    exact hBookNotAB
  have hMixed : Ζz G A B C :=
    Ζdc hH hUniform
      hac.symm hct hat
  have hABpos : 0 < Ζi G.ab B x := by
    exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hbB, hABedge⟩⟩
  have hACpos : 0 < Ζi G.ac C x := by
    exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hbC, hACedge⟩⟩
  have hACone : C.filter (fun z => (x, z) ∈ G.ac) = {b} := by
    have hCard : (C.filter (fun z => (x, z) ∈ G.ac)).card = 1 :=
      (hMixed.1 x hx hABpos hACpos).2
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hCard
    have hbmem : b ∈ C.filter (fun z => (x, z) ∈ G.ac) :=
      Finset.mem_filter.mpr ⟨hbC, hACedge⟩
    rw [hz] at hbmem
    have hbz : b = z := by simpa using hbmem
    simpa [hbz] using hz
  have hFullDegree : Ζf G.ac A b = r + 1 := by
    have h := Ζbw
      G.ac A C x b hx hACone
    rw [hrDegree] at h
    exact h
  have hBCzero : Ζf G.bc B b = 0 := by
    by_contra hne
    have hpos : 0 < Ζf G.bc B b := Nat.pos_of_ne_zero hne
    have hOne := hMixed.2.2 b hbC
      (by rw [hFullDegree]; omega) hpos
    omega
  let N := A.filter (fun u => (u, b) ∈ G.ac)
  let T := insert ({a, c} : Edge α)
    (N.image fun u => ({a, u} : Edge α))
  have hJsub : Ζc H V ({b, t} : Edge α) ⊆ T := by
    intro p hp
    by_cases hpCenter : p = ({a, c} : Edge α)
    · rw [hpCenter]
      exact Finset.mem_insert.mpr (Or.inl rfl)
    · obtain ⟨hpV, hpCert⟩ := Finset.mem_filter.mp hp
      obtain ⟨u, hu, v, hv, huv, hpDisj, hpu, hpv⟩ := hpCert
      have huCases : u = b ∨ u = t := by simpa using hu
      have hvCases : v = b ∨ v = t := by simpa using hv
      have hpb : p ∪ {b} ∈ H := by
        rcases huCases with rfl | rfl
        · rcases hvCases with rfl | rfl
          · exact False.elim (huv rfl)
          · exact hpu
        · rcases hvCases with rfl | rfl
          · exact hpv
          · exact False.elim (huv rfl)
      have hpt : p ∪ {t} ∈ H := by
        rcases huCases with rfl | rfl
        · rcases hvCases with rfl | rfl
          · exact False.elim (huv rfl)
          · exact hpv
        · rcases hvCases with rfl | rfl
          · exact hpu
          · exact False.elim (huv rfl)
      have hhit : ¬ Disjoint p ({a, c} : Edge α) :=
        Ζdw hH hCell hp hCenter
      have hACmem : a ∈ p ∨ c ∈ p := by
        by_contra h
        apply hhit
        apply Finset.disjoint_left.mpr
        intro q hqP hqAC
        simp only [Finset.mem_insert, Finset.mem_singleton] at hqAC
        rcases hqAC with hqa | hqc
        · exact (not_or.mp h).1 (hqa ▸ hqP)
        · exact (not_or.mp h).2 (hqc ▸ hqP)
      have hpCard : p.card = 2 :=
        (Finset.mem_powersetCard.mp hpV).2
      have hcNot : c ∉ p := by
        intro hcP
        have haNot : a ∉ p := by
          intro haP
          exact hpCenter (Ζcs hpCard haP hcP hac)
        have hMore : (p.erase c).Nonempty := by
          apply Finset.card_pos.mp
          have hErase := Finset.card_erase_add_one hcP
          omega
        obtain ⟨u, huErase⟩ := hMore
        have hcu : u ≠ c := (Finset.mem_erase.mp huErase).1
        have huP : u ∈ p := (Finset.mem_erase.mp huErase).2
        have huNeA : u ≠ a := by
          intro hEq
          exact hpCenter (by
            rw [Ζcs hpCard hcP huP hcu.symm]
            simp [hEq, Finset.pair_comm])
        have huNeT : u ≠ t := by
          intro hEq
          have htP : t ∈ p := hEq ▸ huP
          exact (Finset.disjoint_left.mp hpDisj) htP (by simp)
        have huNeB : u ≠ b := by
          intro hEq
          have hbP : b ∈ p := hEq ▸ huP
          exact (Finset.disjoint_left.mp hpDisj) hbP (by simp)
        have huV : u ∈ V :=
          (Finset.mem_powersetCard.mp hpV).1 huP
        have huB : u ∈ B := by
          change u ∈ Ζu H V c a t
          apply Ζbi.mpr
          refine ⟨huV, hcu, huNeA, huNeT, ?_⟩
          have hpEq : p = ({c, u} : Edge α) :=
            Ζcs hpCard hcP huP hcu.symm
          have hpT : p ∪ {t} ∈ H := hpt
          have heq' : p ∪ {t} = {c, t, u} := by
            rw [hpEq]
            ext q
            simp [or_comm, or_left_comm, or_assoc]
          rw [← heq']
          exact hpT
        have huBC : (u, b) ∈ G.bc := by
          change (u, b) ∈ (Ζj H V c a t).bc
          apply Ζhq.mpr
          refine ⟨huB, hbC, ?_⟩
          have hpEq : p = ({c, u} : Edge α) :=
            Ζcs hpCard hcP huP hcu.symm
          have heq : p ∪ {b} = ({c, u, b} : Edge α) := by
            rw [hpEq]
            ext q
            simp
          rw [← heq]
          exact hpb
        have hposB : 0 < Ζf G.bc B b := by
          exact Finset.card_pos.mpr
            ⟨u, Finset.mem_filter.mpr ⟨huB, huBC⟩⟩
        exact (Nat.ne_of_gt hposB) hBCzero
      have haP := hACmem.resolve_right hcNot
      have hMore : (p.erase a).Nonempty := by
        apply Finset.card_pos.mp
        have hErase := Finset.card_erase_add_one haP
        omega
      obtain ⟨u, huErase⟩ := hMore
      have hau : a ≠ u := (Finset.mem_erase.mp huErase).1.symm
      have huP : u ∈ p := (Finset.mem_erase.mp huErase).2
      have huNeC : u ≠ c := by
        intro hEq
        exact hpCenter (by
          rw [Ζcs hpCard haP huP hau]
          simp [hEq, Finset.pair_comm])
      have huNeT : u ≠ t := by
        intro hEq
        have htP : t ∈ p := hEq ▸ huP
        exact (Finset.disjoint_left.mp hpDisj) htP (by simp)
      have huNeB : u ≠ b := by
        intro hEq
        have hbP : b ∈ p := hEq ▸ huP
        exact (Finset.disjoint_left.mp hpDisj) hbP (by simp)
      have huV : u ∈ V := (Finset.mem_powersetCard.mp hpV).1 huP
      have huA : u ∈ A := by
        change u ∈ Ζn H V c a t
        apply Ζcd.mpr
        refine ⟨huV, huNeC, Ne.symm hau, huNeT, ?_⟩
        have hpEq : p = ({a, u} : Edge α) :=
          Ζcs hpCard haP huP hau
        have heq : p ∪ {t} = ({a, t, u} : Edge α) := by
          rw [hpEq]
          ext q
          simp [or_comm, or_left_comm]
        rw [← heq]
        exact hpt
      have huAC : (u, b) ∈ G.ac := by
        change (u, b) ∈ (Ζj H V c a t).ac
        apply Ζcy.mpr
        refine ⟨huA, hbC, ?_⟩
        have hpEq : p = ({a, u} : Edge α) :=
          Ζcs hpCard haP huP hau
        have heq : p ∪ {b} = ({a, u, b} : Edge α) := by
          rw [hpEq]
          ext q
          simp
        rw [← heq]
        exact hpb
      have huN : u ∈ N := Finset.mem_filter.mpr ⟨huA, huAC⟩
      have hpEq : p = ({a, u} : Edge α) :=
        Ζcs hpCard haP huP hau
      rw [hpEq]
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨u, huN, rfl⟩))
  have hCard : (Ζc H V ({b, t} : Edge α)).card ≤ T.card :=
    Finset.card_le_card hJsub
  have hTCard : T.card ≤ N.card + 1 := by
    dsimp [T]
    calc
      (insert ({a, c} : Edge α) (N.image fun u => ({a, u} : Edge α))).card ≤
          (N.image fun u => ({a, u} : Edge α)).card + 1 :=
        Finset.card_insert_le _ _
      _ ≤ N.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
  have hNCard : N.card = r + 1 := by
    change (Finset.filter (fun u => (u, b) ∈ G.ac) A).card = r + 1
    exact hFullDegree
  rw [hNCard] at hTCard
  omega

private theorem Ζuq
    (H : Family α) (V : Edge α) {a t : α} (hat : a ≠ t) :
    Ζe H V t a = Ζe H V a t := by
  unfold Ζe
  ext p
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hpV, hpDisj, hpt, hpa⟩
    refine ⟨hpV, ?_, hpa, hpt⟩
    simpa only [Finset.pair_comm] using hpDisj
  · rintro ⟨hpV, hpDisj, hpa, hpt⟩
    refine ⟨hpV, ?_, hpt, hpa⟩
    simpa only [Finset.pair_comm] using hpDisj

private theorem Ζnw
    (H : Family α) (V : Edge α) (a c t : α) :
    Ζn H V c t a =
      Ζn H V c a t := by
  rw [Ζap,
    Ζap]
  simp [Finset.pair_comm]

private theorem Ζvm
    (H : Family α) (V : Edge α) (a c t : α) :
    Ζae H V c t a =
      Ζu H V c a t := by
  rw [Ζcg,
    Ζbd]

private theorem Ζvj
    (H : Family α) (V : Edge α) (a c t : α) :
    (Ζj H V c t a).ac =
      (Ζj H V c a t).ab := by
  ext e
  rcases e with ⟨u, v⟩
  rw [Ζcy, Ζcc,
    Ζnw H V a c t,
    Ζvm H V a c t]

theorem Ζkv
    {H : Family α} {V : Edge α} {a t b c x : α} {s : ℕ}
    (hH : Admissible H) (hUniform : Uniform 3 H)
    (hground : ∀ E ∈ H, E ⊆ V)
    (hab : a ≠ b) (hac : a ≠ c) (hat : a ≠ t)
    (hbc : b ≠ c) (hbt : b ≠ t) (hct : c ≠ t)
    (hBridge : ({a, c, t} : Edge α) ∈ H)
    (hBook : Ζe H V a t =
      ({{b, c}, {b, x}} : Family α))
    (hx : x ∈ Ζn H V c a t)
    (hsDegree : Ζf (Ζj H V c a t).ab
      ((Ζn H V c a t).erase x) b = s)
    (hs : 2 ≤ s) :
    (Ζc H V ({a, b} : Edge α)).card ≤ s + 2 := by
  have hBookSwap : Ζe H V t a =
      ({{b, c}, {b, x}} : Family α) := by
    rw [Ζuq H V hat, hBook]
  have hBridgeSwap : ({t, c, a} : Edge α) ∈ H := by
    have heq : ({t, c, a} : Edge α) = ({a, c, t} : Edge α) := by
      ext q
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [heq]
    exact hBridge
  have hxSwap : x ∈ Ζn H V c t a := by
    rw [Ζnw H V a c t]
    exact hx
  have hDegSwap : Ζf (Ζj H V c t a).ac
      ((Ζn H V c t a).erase x) b = s := by
    rw [Ζvj H V a c t,
      Ζnw H V a c t]
    exact hsDegree
  simpa [Finset.pair_comm] using Ζhi
    (H := H) (V := V) (a := t) (t := a) (b := b) (c := c) (x := x)
    (hH := hH) (hUniform := hUniform) (hground := hground)
    (hab := hbt.symm) (hac := hct.symm) (hat := hat.symm)
    (hbc := hbc) (hbt := hab.symm) (hct := hac.symm)
    (hBridge := hBridgeSwap) (hBook := hBookSwap) (hx := hxSwap)
    (hrDegree := hDegSwap) (hr := hs)

theorem Ζej
    (H : Family α) (V : Edge α) {z x y u v : α} {k : ℕ}
    (hxy : ({x, y} : Edge α) ∈ Ζaf H V z)
    (hxyNe : x ≠ y)
    (hu : u ∈ (Ζk H V z y).erase x)
    (hv : v ∈ (Ζk H V z x).erase y)
    (huCount : (Ζm H V z x u).card = 2)
    (hvCount : (Ζm H V z y v).card ≤ k) :
    Ζo H V z x y ≤ Ζg k := by
  let dx := (Ζk H V z x).card
  let dy := (Ζk H V z y).card
  have hDef1 : Ζg dx - Ζg 2 ≤
      (∑ q ∈ (Ζk H V z y).erase x,
        (Ζg dx -
          Ζg (Ζm H V z x q).card)) := by
    have hAt : Ζg dx - Ζg 2 =
        Ζg dx -
          Ζg (Ζm H V z x u).card := by
      rw [huCount]
    rw [hAt]
    exact Finset.single_le_sum
      (f := fun q => Ζg dx -
        Ζg (Ζm H V z x q).card)
      (fun q hq => sub_nonneg.mpr (Ζdi (Finset.card_le_card
        (Ζbc H V z x q)))) hu
  have hDef2 : Ζg dy - Ζg k ≤
      (∑ q ∈ (Ζk H V z x).erase y,
        (Ζg dy -
          Ζg (Ζm H V z y q).card)) := by
    have hAtV : Ζg dy - Ζg k ≤
        Ζg dy -
          Ζg (Ζm H V z y v).card := by
      exact sub_le_sub_left (Ζdi hvCount) _
    exact hAtV.trans (Finset.single_le_sum
      (f := fun q => Ζg dy -
        Ζg (Ζm H V z y q).card)
      (fun q hq => sub_nonneg.mpr (Ζdi
        (Finset.card_le_card
          (Ζbc H V z y q)))) hv)
  have hDef : Ζg dx + Ζg dy -
      (Ζg 2 + Ζg k) ≤
      Ζeq H V z x y := by
    unfold Ζeq
    have := add_le_add hDef1 hDef2
    dsimp [dx, dy] at this ⊢
    linarith
  have hEq := Ζdr H V hxy hxyNe
  have hBase := Ζfr dx dy
  have hMin : 2 * min (Ζg dx) (Ζg dy) ≤
      Ζg dx + Ζg dy := by
    have h₁ := min_le_left (Ζg dx) (Ζg dy)
    have h₂ := min_le_right (Ζg dx) (Ζg dy)
    linarith
  have h2 : Ζg 2 = 0 := by norm_num [Ζg]
  have hkNonneg := Ζek k
  rw [h2] at hDef
  rw [hEq]
  have hTarget : Ζg dx + Ζg dy -
      (Ζg dx + Ζg dy - Ζg k) ≤
      Ζg k := by linarith
  linarith

theorem Ζeu
    (H : Family α) (V : Edge α) {z x y u v : α} {r : ℕ}
    (hxy : ({x, y} : Edge α) ∈ Ζaf H V z)
    (hxyNe : x ≠ y)
    (hu : u ∈ (Ζk H V z y).erase x)
    (hv : v ∈ (Ζk H V z x).erase y)
    (huCount : (Ζm H V z x u).card = 2)
    (hvCount : (Ζm H V z y v).card ≤ r + 2) :
    Ζo H V z x y ≤ Ζl (r + 1) := by
  have h := Ζej
    H V hxy hxyNe hu hv huCount hvCount
  simpa [Ζl, Nat.add_assoc] using h

set_option maxHeartbeats 800000 in
theorem Ζsp
    {H : Family α} {V : Edge α} {a t b c x : α} {r s : ℕ}
    (hH : Admissible H) (hUniform : Uniform 3 H)
    (hground : ∀ E ∈ H, E ⊆ V)
    (hab : a ≠ b) (hac : a ≠ c) (hat : a ≠ t)
    (hbc : b ≠ c) (hbt : b ≠ t) (hbx : b ≠ x)
    (hct : c ≠ t) (hcx : c ≠ x) (htx : t ≠ x)
    (hax : a ≠ x)
    (hBridge : ({a, c, t} : Edge α) ∈ H)
    (hBookAt : Ζe H V a t =
      ({{b, c}, {b, x}} : Family α))
    (hBookCx : Ζe H V c x =
      ({{a, b}, {a, t}, {b, t}} : Family α))
    (hx : x ∈ Ζn H V c a t)
    (hrDegree : Ζf (Ζj H V c a t).ac
      ((Ζn H V c a t).erase x) b = r)
    (hsDegree : Ζf (Ζj H V c a t).ab
      ((Ζn H V c a t).erase x) b = s)
    (hr : 2 ≤ r) (hs : 2 ≤ s) :
    min
      (Ζq H V a c b /
        (((Ζb H V ({b, c} : Edge α)).card : ℚ) - 1))
      (Ζq H V t c b /
        (((Ζb H V ({b, c} : Edge α)).card : ℚ) - 1))
      ≤ Ζax H V ({a, c, t} : Edge α) := by
  have hAlt := Ζiz hground hab hac hat
    hbc hbt hbx hct hcx htx hBridge hBookAt
  have hPageBC : ({b, c} : Edge α) ∈ Ζe H V a t := by
    rw [hBookAt]
    simp
  have hPageBX : ({b, x} : Edge α) ∈ Ζe H V a t := by
    rw [hBookAt]
    simp
  obtain ⟨_, _, hABC, hTBC⟩ := Finset.mem_filter.mp hPageBC
  obtain ⟨_, _, hABX, hTBX⟩ := Finset.mem_filter.mp hPageBX
  have hABC' : ({a, b, c} : Edge α) ∈ H := by
    have heq : ({b, c} : Edge α) ∪ {a} = {a, b, c} := by
      ext q
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    exact heq.symm ▸ hABC
  have hTBC' : ({t, b, c} : Edge α) ∈ H := by
    have heq : ({b, c} : Edge α) ∪ {t} = {t, b, c} := by
      ext q
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    exact heq.symm ▸ hTBC
  have hABX' : ({a, b, x} : Edge α) ∈ H := by
    have heq : ({b, x} : Edge α) ∪ {a} = {a, b, x} := by
      ext q
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    exact heq.symm ▸ hABX
  have hTBX' : ({t, b, x} : Edge α) ∈ H := by
    have heq : ({b, x} : Edge α) ∪ {t} = {t, b, x} := by
      ext q
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    exact heq.symm ▸ hTBX
  have hxb : x ∈ (Ζk H V a b).erase c := hAlt.2.1
  have hta : t ∈ (Ζk H V a c).erase b := hAlt.1
  have hxt : x ∈ (Ζk H V t b).erase c := by
    apply Finset.mem_erase.mpr
    refine ⟨hcx.symm, ?_⟩
    exact Ζfl hground hbt.symm htx hbx hTBX'
  have hatN : a ∈ (Ζk H V t c).erase b := by
    apply Finset.mem_erase.mpr
    refine ⟨hab, ?_⟩
    have hBridgeTCA : ({t, c, a} : Edge α) ∈ H := by
      have heq : ({t, c, a} : Edge α) = ({a, c, t} : Edge α) := by
        ext q
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
      exact heq ▸ hBridge
    exact Ζfl hground hct.symm hat.symm hac.symm hBridgeTCA
  have haV : a ∈ V := hground _ hBridge (by simp)
  have htV : t ∈ V := hground _ hBridge (by simp)
  have hcV : c ∈ V := hground _ hBridge (by simp)
  have hbV : b ∈ V := by
    have hmem := (Finset.mem_filter.mp hPageBC).1
    exact (Finset.mem_powersetCard.mp hmem).1 (by simp)
  have hxV : x ∈ V := by
    have hmem := (Finset.mem_filter.mp hPageBX).1
    exact (Finset.mem_powersetCard.mp hmem).1 (by simp)
  have hCounts := Ζja hH haV hbV htV hcV hxV
    hab hat hbt hac hax hcx hct.symm htx hBookCx
  have hCardBT : (Ζc H V ({b, t} : Edge α)).card ≤ r + 2 := by
    simpa [Finset.pair_comm] using
      Ζhi hH hUniform hground
        hab hac hat hbc hbt hct hBridge hBookAt hx hrDegree hr
  have hCardBA : (Ζc H V ({b, a} : Edge α)).card ≤ s + 2 := by
    simpa [Finset.pair_comm] using
      Ζkv hH hUniform hground
        hab hac hat hbc hbt hct hBridge hBookAt hx hsDegree hs
  have hCommonA : (Ζm H V a b t).card ≤ r + 2 := by
    have heq := Ζaq H V haV hab hat hbt
    rw [heq]
    exact (Ζcv H V {b, t} a).trans hCardBT
  have hCommonT : (Ζm H V t b a).card ≤ s + 2 := by
    have heq := Ζaq H V htV hbt.symm
      hat.symm hab.symm
    rw [heq]
    exact (Ζcv H V {b, a} t).trans hCardBA
  have hACB : ({a, c, b} : Edge α) ∈ H := by
    have heq : ({a, c, b} : Edge α) = ({a, b, c} : Edge α) := by
      ext q
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    exact heq ▸ hABC'
  have hTCB : ({t, c, b} : Edge α) ∈ H := by
    have heq : ({t, c, b} : Edge α) = ({t, b, c} : Edge α) := by
      ext q
      simp [or_comm, or_left_comm]
    exact heq ▸ hTBC'
  have hRootA := Ζoc (z := a) (x := c) (y := b)
    hground hACB hac hab hbc.symm
  have hRootT := Ζoc (z := t) (x := c) (y := b)
    hground hTCB hct.symm hbt.symm hbc.symm
  have hWeightA := Ζeu
    H V hRootA hbc.symm hxb hta hCounts.1 hCommonA
  have hWeightT := Ζeu
    H V hRootT hbc.symm hxt hatN hCounts.2 hCommonT
  have hPositiveA : Ζq H V a c b ≤ Ζl (r + 1) := by
    unfold Ζq
    exact max_le hWeightA (Ζdy _)
  have hPositiveT : Ζq H V t c b ≤ Ζl (s + 1) := by
    unfold Ζq
    exact max_le hWeightT (Ζdy _)
  have hdeg := Ζol hground hab hac hat
    hbc hbt hbx hct hcx htx hBridge hBookAt
  have hden : 1 ≤
      ((Ζb H V ({b, c} : Edge α)).card : ℚ) - 1 := by
    have hq : (2 : ℚ) ≤ (Ζb H V ({b, c} : Edge α)).card := by
      exact_mod_cast hdeg
    linarith
  have hPayA : Ζq H V a c b /
      (((Ζb H V ({b, c} : Edge α)).card : ℚ) - 1) ≤
      Ζl (r + 1) := by
    apply (div_le_iff₀ (by linarith : 0 <
      ((Ζb H V ({b, c} : Edge α)).card : ℚ) - 1)).mpr
    have hnonneg : 0 ≤ Ζq H V a c b := by
      unfold Ζq
      exact le_max_right _ _
    nlinarith
  have hPayT : Ζq H V t c b /
      (((Ζb H V ({b, c} : Edge α)).card : ℚ) - 1) ≤
      Ζl (s + 1) := by
    apply (div_le_iff₀ (by linarith : 0 <
      ((Ζb H V ({b, c} : Edge α)).card : ℚ) - 1)).mpr
    have hnonneg : 0 ≤ Ζq H V t c b := by
      unfold Ζq
      exact le_max_right _ _
    nlinarith
  have hPartB : b ∈ Ζu H V c a t := by
    apply Ζbi.mpr
    refine ⟨hbV, hbc, hab.symm, hbt, ?_⟩
    have heq : ({c, t, b} : Edge α) = ({t, b, c} : Edge α) := by
      ext q
      simp [or_comm, or_left_comm]
    exact heq ▸ hTBC'
  have hPartC : b ∈ Ζae H V c a t := by
    apply Ζdf.mpr
    refine ⟨hbV, hbc, hab.symm, hbt, ?_⟩
    have heq : ({c, a, b} : Edge α) = ({a, c, b} : Edge α) := by
      ext q
      simp [or_comm, or_left_comm]
    exact heq ▸ hACB
  have hTBXCanon : ({t, x, b} : Edge α) ∈ H := by
    have heq : ({t, x, b} : Edge α) = ({t, b, x} : Edge α) := by
      ext q
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    exact heq ▸ hTBX'
  have hABXCanon : ({a, x, b} : Edge α) ∈ H := by
    have heq : ({a, x, b} : Edge α) = ({a, b, x} : Edge α) := by
      ext q
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    exact heq ▸ hABX'
  have hBridgeCAT : ({c, a, t} : Edge α) ∈ H := by
    have heq : ({c, a, t} : Edge α) = ({a, c, t} : Edge α) := by
      ext q
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    exact heq ▸ hBridge
  have hGain := Ζso
    (H := H) (V := V) (a := c) (b := a) (c := t) (d := b) (x := x)
    (r := s) (s := r)
    hH hUniform hground hac.symm hct hat hBridgeCAT hx hPartB hPartC
    (by
      apply Ζcc.mpr
      exact ⟨hx, hPartB, hTBXCanon⟩)
    (by
      apply Ζcy.mpr
      exact ⟨hx, hPartC, hABXCanon⟩)
    hBookAt hsDegree hrDegree hs hr
  have hMin : min (Ζl (r + 1)) (Ζl (s + 1)) ≤
      Ζax H V ({a, c, t} : Edge α) := by
    have hEdge : ({c, a, t} : Edge α) = ({a, c, t} : Edge α) := by
      ext q
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    simpa [hEdge, min_comm] using hGain
  exact (min_le_min hPayA hPayT).trans hMin
end JSP523.Rank3
end
section
namespace JSP523.Rank3
variable {α : Type*} [DecidableEq α]
private theorem Ζip
    (H : Family α) (V : Edge α) {z v : α} (hzv : z ≠ v) :
    Ζc H V ({z, v} : Edge α) = Ζe H V z v := by
  ext p
  exact Ζr H V hzv p
theorem Ζkp
    {H : Family α} {V q : Edge α}
    (d : Ζt H V q) :
    Ζe H V d.z d.v =
        ({{d.x, d.y}, {d.x, d.u}} : Family α) ∧
      Ζe H V d.y d.u =
        ({{d.x, d.z}, {d.x, d.v}, {d.z, d.v}} : Family α) := by
  obtain ⟨hzv, hxy, hxu, hyu⟩ := Ζag d
  have hq' : q = ({d.z, d.v} : Edge α) := d.hq
  constructor
  · calc
      Ζe H V d.z d.v = Ζc H V ({d.z, d.v} : Edge α) :=
        (Ζip H V hzv).symm
      _ = ({{d.x, d.y}, {d.x, d.u}} : Family α) := by simpa [hq'] using d.hbook
  · calc
      Ζe H V d.y d.u = Ζc H V ({d.y, d.u} : Edge α) :=
        (Ζip H V hyu).symm
      _ = ({{d.x, d.z}, {d.x, d.v}, {d.z, d.v}} : Family α) := by
        simpa [Finset.pair_comm] using d.hreciprocal
theorem Ζps
    {H : Family α} {V q : Edge α}
    (d : Ζt H V q) :
    ({d.z, d.v, d.y} : Edge α) ∈ H ∧
      ({d.z, d.v, d.u} : Edge α) ∈ H := by
  obtain ⟨_, _, _, _⟩ := Ζag d
  have hPages := Ζkp d
  have hPage : ({d.z, d.v} : Edge α) ∈ Ζe H V d.y d.u := by
    rw [hPages.2]
    simp
  obtain ⟨_, _, hy, hu⟩ := Finset.mem_filter.mp hPage
  constructor
  · have heq : ({d.z, d.v} : Edge α) ∪ {d.y} =
        ({d.z, d.v, d.y} : Edge α) := by
      ext w
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    exact heq ▸ hy
  · have heq : ({d.z, d.v} : Edge α) ∪ {d.u} =
        ({d.z, d.v, d.u} : Edge α) := by
      ext w
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    exact heq ▸ hu
theorem Ζli
    (H : Family α) (V : Edge α) {a c b t : α}
    (N₁ N₂ : Finset α)
    (hSplit : ∀ p ∈ Ζc H V ({b, t} : Edge α),
      p ≠ ({a, c} : Edge α) →
        (∃ u ∈ N₁, p = ({a, u} : Edge α)) ∨
        (∃ u ∈ N₂, p = ({c, u} : Edge α))) :
    (Ζc H V ({b, t} : Edge α)).card ≤ N₁.card + N₂.card + 1 := by
  let S := insert ({a, c} : Edge α)
    ((N₁.image fun u => ({a, u} : Edge α)) ∪
      (N₂.image fun u => ({c, u} : Edge α)))
  have hSub : Ζc H V ({b, t} : Edge α) ⊆ S := by
    intro p hp
    by_cases heq : p = ({a, c} : Edge α)
    · exact Finset.mem_insert.mpr (Or.inl heq)
    · rcases hSplit p hp heq with ⟨u, hu, heq⟩ | ⟨u, hu, heq⟩
      · apply Finset.mem_insert.mpr
        right
        apply Finset.mem_union.mpr
        left
        apply Finset.mem_image.mpr
        exact ⟨u, hu, heq.symm⟩
      · apply Finset.mem_insert.mpr
        right
        apply Finset.mem_union.mpr
        right
        apply Finset.mem_image.mpr
        exact ⟨u, hu, heq.symm⟩
  have hCard := Finset.card_le_card hSub
  have hS : S.card ≤ N₁.card + N₂.card + 1 := by
    dsimp [S]
    calc
      (insert ({a, c} : Edge α)
        ((N₁.image fun u => ({a, u} : Edge α)) ∪
          (N₂.image fun u => ({c, u} : Edge α)))).card ≤
        ((N₁.image fun u => ({a, u} : Edge α)) ∪
          (N₂.image fun u => ({c, u} : Edge α))).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ (N₁.image fun u => ({a, u} : Edge α)).card +
          (N₂.image fun u => ({c, u} : Edge α)).card + 1 := by
          exact Nat.add_le_add_right
            (Finset.card_union_le
              (N₁.image fun u => ({a, u} : Edge α))
              (N₂.image fun u => ({c, u} : Edge α))) 1
      _ ≤ N₁.card + N₂.card + 1 := by
          exact Nat.add_le_add_right
            (Nat.add_le_add Finset.card_image_le Finset.card_image_le) 1
  exact hCard.trans hS
private theorem Ζct
    {p : Edge α} {u v : α}
    (hp : p.card = 2) (hu : u ∈ p) (hv : v ∈ p) (huv : u ≠ v) :
    p = {u, v} := by
  have hsub : ({u, v} : Edge α) ⊆ p := by
    intro q hq
    rcases Finset.mem_insert.mp hq with hqu | hqv
    · exact hqu ▸ hu
    · exact (Finset.mem_singleton.mp hqv) ▸ hv
  have hcard : p.card ≤ ({u, v} : Edge α).card := by
    rw [hp, Finset.card_pair huv]
  exact (Finset.eq_of_subset_of_card_le hsub hcard).symm
theorem Ζkw
    {H : Family α} {V : Edge α} {a t b c x : α}
    (hH : Admissible H) (hground : ∀ E ∈ H, E ⊆ V)
    (hab : a ≠ b) (hac : a ≠ c) (hat : a ≠ t)
    (hbc : b ≠ c) (hbt : b ≠ t) (hct : c ≠ t)
    (hBridge : ({a, c, t} : Edge α) ∈ H)
    (hBook : Ζe H V a t =
      ({{b, c}, {b, x}} : Family α))
    (hx : x ∈ Ζn H V c a t) :
    (Ζc H V ({b, t} : Edge α)).card ≤
      Ζf (Ζj H V c a t).ac
        (Ζn H V c a t) b +
      Ζf (Ζj H V c a t).bc
        (Ζu H V c a t) b + 1 := by
  let A := Ζn H V c a t
  let B := Ζu H V c a t
  let C := Ζae H V c a t
  let G := Ζj H V c a t
  have hPageBC : ({b, c} : Edge α) ∈ Ζe H V a t := by
    rw [hBook]; simp
  have hPageBX : ({b, x} : Edge α) ∈ Ζe H V a t := by
    rw [hBook]; simp
  obtain ⟨_, _, hABC, hTBC⟩ := Finset.mem_filter.mp hPageBC
  obtain ⟨_, _, hABX, hTBX⟩ := Finset.mem_filter.mp hPageBX
  have hSrc : ({a, b, c} : Edge α) ∈ H := by
    have heq : ({b, c} : Edge α) ∪ {a} = {a, b, c} := by
      ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [heq] at hABC; exact hABC
  have hTBX' : ({t, b, x} : Edge α) ∈ H := by
    have heq : ({b, x} : Edge α) ∪ {t} = {t, b, x} := by
      ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [heq] at hTBX; exact hTBX
  have hbV : b ∈ V := hground _ hSrc (by simp)
  have hcV : c ∈ V := hground _ hSrc (by simp)
  have htV : t ∈ V := hground _ hBridge (by simp)
  have haV : a ∈ V := hground _ hBridge (by simp)
  have hCell : ({b, t} : Edge α) ∈ V.powersetCard 2 := by
    apply Finset.mem_powersetCard.mpr
    refine ⟨?_, Finset.card_pair hbt⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with hqb | hqt
    · exact hqb ▸ hbV
    · exact (Finset.mem_singleton.mp hqt) ▸ htV
  have hCenter : ({a, c} : Edge α) ∈ Ζc H V ({b, t} : Edge α) := by
    apply Finset.mem_filter.mpr
    refine ⟨?_, ?_⟩
    · apply Finset.mem_powersetCard.mpr
      refine ⟨?_, Finset.card_pair hac⟩
      intro q hq
      rcases Finset.mem_insert.mp hq with hqa | hqc
      · exact hqa ▸ haV
      · exact (Finset.mem_singleton.mp hqc) ▸ hcV
    · refine ⟨b, by simp, t, by simp, hbt, ?_, ?_, ?_⟩
      · apply Finset.disjoint_left.mpr
        intro q hqP hqCell
        simp only [Finset.mem_insert, Finset.mem_singleton] at hqP hqCell
        rcases hqP with hqa | hqc <;> rcases hqCell with hqb | hqt
        · exact hab (hqa.symm.trans hqb)
        · exact hat (hqa.symm.trans hqt)
        · exact hbc.symm (hqc.symm.trans hqb)
        · exact hct (hqc.symm.trans hqt)
      · have heq : ({a, c} : Edge α) ∪ {b} = {a, b, c} := by
          ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
        rw [heq]; exact hSrc
      · have heq : ({a, c} : Edge α) ∪ {t} = {a, c, t} := by
          ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
        rw [heq]; exact hBridge
  have hbB : b ∈ B := by
    change b ∈ Ζu H V c a t
    apply Ζbi.mpr
    refine ⟨hbV, hbc, hab.symm, hbt, ?_⟩
    have heq : ({c, t, b} : Edge α) = ({b, c} : Edge α) ∪ {t} := by
      ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [heq]; exact hTBC
  have hbC : b ∈ C := by
    change b ∈ Ζae H V c a t
    apply Ζdf.mpr
    refine ⟨hbV, hbc, hab.symm, hbt, ?_⟩
    have heq : ({c, a, b} : Edge α) = ({a, b, c} : Edge α) := by
      ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [heq]; exact hSrc
  have hABX' : ({a, b, x} : Edge α) ∈ H := by
    have heq : ({b, x} : Edge α) ∪ {a} = {a, b, x} := by
      ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [heq] at hABX; exact hABX
  have hABedge : (x, b) ∈ G.ab := by
    change (x, b) ∈ (Ζj H V c a t).ab
    apply Ζcc.mpr
    refine ⟨hx, hbB, ?_⟩
    have heq : ({t, b, x} : Edge α) = ({t, x, b} : Edge α) := by
      ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [← heq]; exact hTBX'
  have hACedge : (x, b) ∈ G.ac := by
    change (x, b) ∈ (Ζj H V c a t).ac
    apply Ζcy.mpr
    refine ⟨hx, hbC, ?_⟩
    have heq : ({a, b, x} : Edge α) = ({a, x, b} : Edge α) := by
      ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [← heq]; exact hABX'
  let N₁ := A.filter (fun u => (u, b) ∈ G.ac)
  let N₂ := B.filter (fun u => (u, b) ∈ G.bc)
  have hSplit : ∀ p ∈ Ζc H V ({b, t} : Edge α),
      p ≠ ({a, c} : Edge α) →
        (∃ u ∈ N₁, p = ({a, u} : Edge α)) ∨
        (∃ u ∈ N₂, p = ({c, u} : Edge α)) := by
    intro p hp hpNe
    obtain ⟨hpV, hpCert⟩ := Finset.mem_filter.mp hp
    obtain ⟨v₁, hv₁, v₂, hv₂, hvne, hpDisj, hpB, hpT⟩ := hpCert
    have hhit : ¬ Disjoint p ({a, c} : Edge α) :=
      Ζdw hH hCell hp hCenter
    have hp2 : p.card = 2 := (Finset.mem_powersetCard.mp hpV).2
    have hmeet : a ∈ p ∨ c ∈ p := by
      by_contra h
      apply hhit
      apply Finset.disjoint_left.mpr
      intro q hqp hqac
      simp only [Finset.mem_insert, Finset.mem_singleton] at hqac
      rcases hqac with hqa | hqc
      · exact (not_or.mp h).1 (hqa ▸ hqp)
      · exact (not_or.mp h).2 (hqc ▸ hqp)
    have hPB : p ∪ {b} ∈ H := by
      have hc₁ : v₁ = b ∨ v₁ = t := by simpa using hv₁
      have hc₂ : v₂ = b ∨ v₂ = t := by simpa using hv₂
      rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl
      · exact False.elim (hvne rfl)
      · exact hpB
      · exact hpT
      · exact False.elim (hvne rfl)
    have hPT : p ∪ {t} ∈ H := by
      have hc₁ : v₁ = b ∨ v₁ = t := by simpa using hv₁
      have hc₂ : v₂ = b ∨ v₂ = t := by simpa using hv₂
      rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl
      · exact False.elim (hvne rfl)
      · exact hpT
      · exact hpB
      · exact False.elim (hvne rfl)
    rcases hmeet with haP | hcP
    · have huNeC : c ∉ p := by
        intro hcP'
        exact hpNe (Ζct hp2 haP hcP' hac)
      have hrest : (p.erase a).Nonempty := by
        apply Finset.card_pos.mp
        have hErase := Finset.card_erase_add_one haP
        omega
      obtain ⟨u, huErase⟩ := hrest
      have hau : a ≠ u := (Finset.mem_erase.mp huErase).1.symm
      have huP : u ∈ p := (Finset.mem_erase.mp huErase).2
      have huV : u ∈ V := (Finset.mem_powersetCard.mp hpV).1 huP
      have huA : u ∈ A := by
        change u ∈ Ζn H V c a t
        apply Ζcd.mpr
        refine ⟨huV, ?_, Ne.symm hau, ?_, ?_⟩
        · intro he; subst u; exact huNeC huP
        · intro he; subst u; exact (Finset.disjoint_left.mp hpDisj) huP (by simp)
        · have heq : p ∪ {t} = ({a, t, u} : Edge α) := by
            rw [Ζct hp2 haP huP hau]
            ext q; simp [or_comm]
          rw [← heq]; exact hPT
      have huAC : (u, b) ∈ G.ac := by
        change (u, b) ∈ (Ζj H V c a t).ac
        apply Ζcy.mpr
        refine ⟨huA, hbC, ?_⟩
        have heq : p ∪ {b} = ({a, u, b} : Edge α) := by
          rw [Ζct hp2 haP huP hau]
          ext q; simp [or_comm]
        rw [heq] at hPB
        simpa [or_comm, or_left_comm] using hPB
      left
      exact ⟨u, by change u ∈ A.filter (fun u => (u, b) ∈ G.ac); exact Finset.mem_filter.mpr ⟨huA, huAC⟩,
        Ζct hp2 haP huP hau⟩
    · have huNeA : a ∉ p := by
        intro haP'
        exact hpNe (by simpa [Finset.pair_comm] using Ζct hp2 hcP haP' hac.symm)
      have hrest : (p.erase c).Nonempty := by
        apply Finset.card_pos.mp
        have hErase := Finset.card_erase_add_one hcP
        omega
      obtain ⟨u, huErase⟩ := hrest
      have hcu : c ≠ u := (Finset.mem_erase.mp huErase).1.symm
      have huP : u ∈ p := (Finset.mem_erase.mp huErase).2
      have huV : u ∈ V := (Finset.mem_powersetCard.mp hpV).1 huP
      have huB : u ∈ B := by
        change u ∈ Ζu H V c a t
        apply Ζbi.mpr
        refine ⟨huV, Ne.symm hcu, ?_, ?_, ?_⟩
        · intro he; subst u; exact huNeA huP
        · intro he; subst u
          exact (Finset.disjoint_left.mp hpDisj) huP (by simp)
        · have heq : p ∪ {t} = ({c, t, u} : Edge α) := by
            rw [Ζct hp2 hcP huP hcu]
            ext q; simp [or_comm]
          rw [← heq]; exact hPT
      have huBC : (u, b) ∈ G.bc := by
        change (u, b) ∈ (Ζj H V c a t).bc
        apply Ζhq.mpr
        refine ⟨huB, hbC, ?_⟩
        have heq : p ∪ {b} = ({c, u, b} : Edge α) := by
          rw [Ζct hp2 hcP huP hcu]
          ext q; simp [or_comm]
        rw [heq] at hPB
        simpa [or_comm, or_left_comm] using hPB
      right
      exact ⟨u, by change u ∈ B.filter (fun u => (u, b) ∈ G.bc); exact Finset.mem_filter.mpr ⟨huB, huBC⟩,
        Ζct hp2 hcP huP hcu⟩
  have hCard := Ζli H V N₁ N₂ hSplit
  simpa [N₁, N₂, Ζf, Ζi, A, B, G] using hCard
theorem Ζiq
    {H : Family α} {V : Edge α} {a t b c x : α}
    (hH : Admissible H) (hground : ∀ E ∈ H, E ⊆ V)
    (hab : a ≠ b) (hac : a ≠ c) (hat : a ≠ t)
    (hbc : b ≠ c) (hbt : b ≠ t) (hbx : b ≠ x)
    (hct : c ≠ t) (hcx : c ≠ x) (htx : t ≠ x) (hax : a ≠ x)
    (hBridge : ({a, c, t} : Edge α) ∈ H)
    (hBookAt : Ζe H V a t =
      ({{b, c}, {b, x}} : Family α))
    (hBookCx : Ζe H V c x =
      ({{a, b}, {a, t}, {b, t}} : Family α))
    (hx : x ∈ Ζn H V c a t)
    (hpositive : 0 < Ζo H V a c b) :
    3 ≤ Ζf (Ζj H V c a t).ac
        (Ζn H V c a t) b +
      Ζf (Ζj H V c a t).bc
        (Ζu H V c a t) b := by
  have hAlt := Ζiz hground hab hac hat
    hbc hbt hbx hct hcx htx hBridge hBookAt
  have hPageBC : ({b, c} : Edge α) ∈ Ζe H V a t := by
    rw [hBookAt]; simp
  have hPageBX : ({b, x} : Edge α) ∈ Ζe H V a t := by
    rw [hBookAt]; simp
  obtain ⟨_, _, hABC, hTBC⟩ := Finset.mem_filter.mp hPageBC
  have hABC' : ({a, b, c} : Edge α) ∈ H := by
    have heq : ({b, c} : Edge α) ∪ {a} = {a, b, c} := by
      ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    exact heq.symm ▸ hABC
  have haV : a ∈ V := hground _ hBridge (by simp)
  have htV : t ∈ V := hground _ hBridge (by simp)
  have hcV : c ∈ V := hground _ hBridge (by simp)
  have hbV : b ∈ V := by
    have hmem := (Finset.mem_filter.mp hPageBC).1
    exact (Finset.mem_powersetCard.mp hmem).1 (by simp)
  have hxV : x ∈ V := by
    have hmem := (Finset.mem_filter.mp hPageBX).1
    exact (Finset.mem_powersetCard.mp hmem).1 (by simp)
  have hCounts := Ζja hH haV hbV htV hcV hxV
    hab hat hbt hac hax hcx hct.symm htx hBookCx
  have hCardBT := Ζkw
    hH hground hab hac hat hbc hbt hct hBridge hBookAt hx
  have hCommonA : (Ζm H V a b t).card ≤
      Ζf (Ζj H V c a t).ac
        (Ζn H V c a t) b +
      Ζf (Ζj H V c a t).bc
        (Ζu H V c a t) b + 1 := by
    have heq := Ζaq H V haV hab hat hbt
    rw [heq]
    exact (Ζcv H V {b, t} a).trans hCardBT
  have hRoot : ({c, b} : Edge α) ∈ Ζaf H V a := by
    simpa [Finset.pair_comm] using Ζat H V hPageBC
  have hWeight := Ζej
    H V hRoot hbc.symm hAlt.2.1 hAlt.1 hCounts.1 hCommonA
  let D := Ζf (Ζj H V c a t).ac
        (Ζn H V c a t) b +
      Ζf (Ζj H V c a t).bc
        (Ζu H V c a t) b
  have hWeightD : Ζo H V a c b ≤ Ζg (D + 1) := by
    dsimp [D] at hWeight ⊢
    exact hWeight
  have hFractionPos : 0 < Ζg (D + 1) := lt_of_lt_of_le hpositive hWeightD
  by_contra hD
  have hSmall : D + 1 ≤ 3 := by omega
  rw [Ζdk hSmall] at hFractionPos
  norm_num at hFractionPos
theorem Ζep
    {H : Family α} {V : Edge α} {a t b c x : α}
    (hH : Admissible H) (hUniform : Uniform 3 H)
    (hground : ∀ E ∈ H, E ⊆ V)
    (hab : a ≠ b) (hac : a ≠ c) (hat : a ≠ t)
    (hbc : b ≠ c) (hbt : b ≠ t) (hbx : b ≠ x)
    (hct : c ≠ t) (hcx : c ≠ x) (htx : t ≠ x) (hax : a ≠ x)
    (hBridge : ({a, c, t} : Edge α) ∈ H)
    (hBookAt : Ζe H V a t =
      ({{b, c}, {b, x}} : Family α))
    (hBookCx : Ζe H V c x =
      ({{a, b}, {a, t}, {b, t}} : Family α))
    (hx : x ∈ Ζn H V c a t)
    (hpositive : 0 < Ζo H V a c b) :
    2 ≤ Ζf (Ζj H V c a t).ac
      ((Ζn H V c a t).erase x) b := by
  let A := Ζn H V c a t
  let B := Ζu H V c a t
  let C := Ζae H V c a t
  let G := Ζj H V c a t
  have hTotal := Ζiq
    hH hground hab hac hat hbc hbt hbx hct hcx htx hax hBridge
    hBookAt hBookCx hx hpositive
  have hPageBC : ({b, c} : Edge α) ∈ Ζe H V a t := by
    rw [hBookAt]; simp
  have hPageBX : ({b, x} : Edge α) ∈ Ζe H V a t := by
    rw [hBookAt]; simp
  obtain ⟨_, _, hABC, hTBC⟩ := Finset.mem_filter.mp hPageBC
  obtain ⟨_, _, hABX, hTBX⟩ := Finset.mem_filter.mp hPageBX
  have hABC' : ({a, b, c} : Edge α) ∈ H := by
    have heq : ({b, c} : Edge α) ∪ {a} = {a, b, c} := by
      ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    exact heq.symm ▸ hABC
  have hTBX' : ({t, b, x} : Edge α) ∈ H := by
    have heq : ({b, x} : Edge α) ∪ {t} = {t, b, x} := by
      ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    exact heq.symm ▸ hTBX
  have hbV : b ∈ V := hground _ hABC' (by simp)
  have htV : t ∈ V := hground _ hBridge (by simp)
  have haV : a ∈ V := hground _ hBridge (by simp)
  have hbB : b ∈ B := by
    apply Ζbi.mpr
    refine ⟨hbV, hbc, hab.symm, hbt, ?_⟩
    have heq : ({c, t, b} : Edge α) = ({b, c} : Edge α) ∪ {t} := by
      ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [heq]; exact hTBC
  have hbC : b ∈ C := by
    apply Ζdf.mpr
    refine ⟨hbV, hbc, hab.symm, hbt, ?_⟩
    have heq : ({c, a, b} : Edge α) = ({a, b, c} : Edge α) := by
      ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [heq]; exact hABC'
  have hABX' : ({a, b, x} : Edge α) ∈ H := by
    have heq : ({b, x} : Edge α) ∪ {a} = {a, b, x} := by
      ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    exact heq.symm ▸ hABX
  have hABedge : (x, b) ∈ G.ab := by
    apply Ζcc.mpr
    refine ⟨hx, hbB, ?_⟩
    have heq : ({t, b, x} : Edge α) = ({t, x, b} : Edge α) := by
      ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [← heq]; exact hTBX'
  have hACedge : (x, b) ∈ G.ac := by
    apply Ζcy.mpr
    refine ⟨hx, hbC, ?_⟩
    have heq : ({a, b, x} : Edge α) = ({a, x, b} : Edge α) := by
      ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [← heq]; exact hABX'
  have hMixed : Ζz G A B C :=
    Ζdc hH hUniform hac.symm hct hat
  have hABpos : 0 < Ζi G.ab B x :=
    Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hbB, hABedge⟩⟩
  have hACposX : 0 < Ζi G.ac C x :=
    Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hbC, hACedge⟩⟩
  have hACone : C.filter (fun z => (x, z) ∈ G.ac) = {b} := by
    have hCard : (C.filter (fun z => (x, z) ∈ G.ac)).card = 1 :=
      (hMixed.1 x hx hABpos hACposX).2
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hCard
    have hbmem : b ∈ C.filter (fun z => (x, z) ∈ G.ac) :=
      Finset.mem_filter.mpr ⟨hbC, hACedge⟩
    rw [hz] at hbmem
    have hbz : b = z := by simpa using hbmem
    simpa [hbz] using hz
  have hACpos : 0 < Ζf G.ac A b := by
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hACedge⟩⟩
  have hBCzero : Ζf G.bc B b = 0 := by
    by_contra hzero
    have hBCpos : 0 < Ζf G.bc B b := Nat.pos_of_ne_zero hzero
    have hOne := hMixed.2.2 b hbC hACpos hBCpos
    rcases hOne with ⟨hAConeB, hBConeB⟩
    rw [hAConeB, hBConeB] at hTotal
    omega
  have hACgeThree : 3 ≤ Ζf G.ac A b := by
    rw [hBCzero] at hTotal
    exact hTotal
  have hACerase : Ζf G.ac A b =
      Ζf G.ac (A.erase x) b + 1 :=
    Ζbw G.ac A C x b hx hACone
  rw [hACerase] at hACgeThree
  change 3 ≤ Ζf G.ac (A.erase x) b + 1 at hACgeThree
  change 2 ≤ Ζf G.ac (A.erase x) b
  omega
private theorem Ζje
    (H : Family α) (V : Edge α) (a c t : α) :
    Ζn H V c t a = Ζn H V c a t := by
  rw [Ζap,
    Ζap]
  simp [Finset.pair_comm]
private theorem Ζue
    (H : Family α) (V : Edge α) (a c t : α) :
    Ζae H V c t a = Ζu H V c a t := by
  rw [Ζcg,
    Ζbd]
private theorem Ζtr
    (H : Family α) (V : Edge α) (a c t : α) :
    (Ζj H V c t a).ac =
      (Ζj H V c a t).ab := by
  ext e
  rcases e with ⟨u, v⟩
  rw [Ζcy, Ζcc,
    Ζje H V a c t,
    Ζue H V a c t]
private theorem Ζkd
    (H : Family α) (V : Edge α) {a t : α} :
    Ζe H V t a = Ζe H V a t := by
  unfold Ζe
  ext p
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hpV, hpDisj, hpt, hpa⟩
    refine ⟨hpV, ?_, hpa, hpt⟩
    simpa only [Finset.pair_comm] using hpDisj
  · rintro ⟨hpV, hpDisj, hpa, hpt⟩
    refine ⟨hpV, ?_, hpt, hpa⟩
    simpa only [Finset.pair_comm] using hpDisj
theorem Ζir
    {H : Family α} {V : Edge α} {a t b c x : α}
    (hH : Admissible H) (hUniform : Uniform 3 H)
    (hground : ∀ E ∈ H, E ⊆ V)
    (hab : a ≠ b) (hac : a ≠ c) (hat : a ≠ t)
    (hbc : b ≠ c) (hbt : b ≠ t) (hbx : b ≠ x)
    (hct : c ≠ t) (hcx : c ≠ x) (htx : t ≠ x) (hax : a ≠ x)
    (hBridge : ({a, c, t} : Edge α) ∈ H)
    (hBookAt : Ζe H V a t =
      ({{b, c}, {b, x}} : Family α))
    (hBookCx : Ζe H V c x =
      ({{a, b}, {a, t}, {b, t}} : Family α))
    (hx : x ∈ Ζn H V c a t)
    (hpositiveA : 0 < Ζo H V a c b)
    (hpositiveT : 0 < Ζo H V t c b) :
    2 ≤ Ζf (Ζj H V c a t).ac
        ((Ζn H V c a t).erase x) b ∧
      2 ≤ Ζf (Ζj H V c a t).ab
        ((Ζn H V c a t).erase x) b := by
  have hA := Ζep
    hH hUniform hground hab hac hat hbc hbt hbx hct hcx htx hax hBridge
    hBookAt hBookCx hx hpositiveA
  have hBookSwap : Ζe H V t a =
      ({{b, c}, {b, x}} : Family α) := by
    rw [Ζkd H V, hBookAt]
  have hBridgeSwap : ({t, c, a} : Edge α) ∈ H := by
    have heq : ({t, c, a} : Edge α) = ({a, c, t} : Edge α) := by
      ext q; simp [or_comm, or_left_comm]
    exact heq ▸ hBridge
  have hxSwap : x ∈ Ζn H V c t a := by
    rw [Ζje H V a c t]
    exact hx
  have hBookCxSwap : Ζe H V c x =
      ({{t, b}, {t, a}, {b, a}} : Family α) := by
    rw [hBookCx]
    ext p
    simp [Finset.pair_comm]
    tauto
  have hT := Ζep
    (H := H) (V := V) (a := t) (t := a) (b := b) (c := c) (x := x)
    hH hUniform hground hbt.symm hct.symm hat.symm hbc hab.symm hbx
    hac.symm hcx hax htx hBridgeSwap hBookSwap hBookCxSwap hxSwap hpositiveT
  constructor
  · exact hA
  · simpa [Ζtr H V a c t,
      Ζje H V a c t] using hT
theorem Ζjq
    {H : Family α} {V : Edge α} {a t b c x : α}
    (hH : Admissible H) (hUniform : Uniform 3 H)
    (hground : ∀ E ∈ H, E ⊆ V)
    (hab : a ≠ b) (hac : a ≠ c) (hat : a ≠ t)
    (hbc : b ≠ c) (hbt : b ≠ t) (hbx : b ≠ x)
    (hct : c ≠ t) (hcx : c ≠ x) (htx : t ≠ x) (hax : a ≠ x)
    (hBridge : ({a, c, t} : Edge α) ∈ H)
    (hBookAt : Ζe H V a t =
      ({{b, c}, {b, x}} : Family α))
    (hBookCx : Ζe H V c x =
      ({{a, b}, {a, t}, {b, t}} : Family α))
    (hx : x ∈ Ζn H V c a t)
    (hpositiveA : 0 < Ζo H V a c b)
    (hpositiveT : 0 < Ζo H V t c b) :
    min
      (Ζq H V a c b /
        (((Ζb H V ({b, c} : Edge α)).card : ℚ) - 1))
      (Ζq H V t c b /
        (((Ζb H V ({b, c} : Edge α)).card : ℚ) - 1))
      ≤ Ζax H V ({a, c, t} : Edge α) := by
  have hdeg := Ζir
    hH hUniform hground hab hac hat hbc hbt hbx hct hcx htx hax hBridge
    hBookAt hBookCx hx hpositiveA hpositiveT
  let r := Ζf (Ζj H V c a t).ac
      ((Ζn H V c a t).erase x) b
  let s := Ζf (Ζj H V c a t).ab
      ((Ζn H V c a t).erase x) b
  have hr : 2 ≤ r := by exact hdeg.1
  have hs : 2 ≤ s := by exact hdeg.2
  have hPaid := Ζsp hH hUniform hground
    hab hac hat hbc hbt hbx hct hcx htx hax hBridge hBookAt hBookCx hx
    (by rfl) (by rfl) hr hs
  exact hPaid
theorem Ζjb
    {H : Family α} {V q : Edge α}
    (d : Ζt H V q)
    (hH : Admissible H) (hUniform : Uniform 3 H)
    (hground : ∀ E ∈ H, E ⊆ V)
    (hpositiveZ : 0 < Ζo H V d.z d.x d.y)
    (hpositiveV : 0 < Ζo H V d.v d.x d.y) :
    min (Ζh H V d.z d.x d.y d.v)
      (Ζh H V d.v d.x d.y d.z) ≤
      Ζax H V ({d.z, d.v, d.y} : Edge α) := by
  obtain ⟨hzv, hxy, hxu, hyu⟩ := Ζag d
  obtain ⟨_, hzx, hzy, hzu, hvx, hvy, hvu, _, _, _⟩ :=
    Ζan d
  have hPages := Ζkp d
  have hBridgePair := Ζps d
  have hBridge := hBridgePair.1
  have hBridgeX := hBridgePair.2
  have hxA : d.u ∈ Ζn H V d.y d.z d.v := by
    apply Ζcd.mpr
    refine ⟨d.huV, ?_, ?_, ?_, hBridgeX⟩
    · exact hyu.symm
    · exact hzu.symm
    · exact hvu.symm
  have hBookAt := hPages.1
  have hBookCx := hPages.2
  have hBridgeY : ({d.z, d.y, d.v} : Edge α) ∈ H := by
    have heq : ({d.z, d.y, d.v} : Edge α) =
        ({d.z, d.v, d.y} : Edge α) := by
      ext q
      simp [or_comm]
    exact heq ▸ hBridge
  have hBookCx' : Ζe H V d.y d.u =
      ({{d.z, d.x}, {d.z, d.v}, {d.x, d.v}} : Family α) := by
    rw [hBookCx]
    ext p
    simp [Finset.pair_comm]
  have hPay := Ζjq
    (H := H) (V := V) (a := d.z) (t := d.v) (b := d.x) (c := d.y) (x := d.u)
    hH hUniform hground hzx hzy hzv hxy hvx.symm hxu
    hvy.symm hyu hvu hzu hBridgeY hBookAt hBookCx' hxA
    (by simpa [Ζfk] using hpositiveZ)
    (by simpa [Ζfk] using hpositiveV)
  have hRootZ : ({d.x, d.y} : Edge α) ∈ Ζaf H V d.z := by
    have hp : ({d.x, d.y} : Edge α) ∈ Ζe H V d.z d.v := by
      rw [hBookAt]; simp
    exact Ζat H V hp
  have hBookSwap : Ζe H V d.v d.z =
      Ζe H V d.z d.v := Ζkd H V
  have hRootV : ({d.x, d.y} : Edge α) ∈ Ζaf H V d.v := by
    have hp : ({d.x, d.y} : Edge α) ∈ Ζe H V d.v d.z := by
      rw [hBookSwap, hBookAt]; simp
    exact Ζat H V hp
  have hzComp : d.z ∈ Ζb H V ({d.x, d.y} : Edge α) :=
    Ζv H V d.hzV hRootZ
  have hvComp : d.v ∈ Ζb H V ({d.x, d.y} : Edge α) :=
    Ζv H V d.hvV hRootV
  have hvErase : d.v ∈
      (Ζb H V ({d.x, d.y} : Edge α)).erase d.z :=
    Finset.mem_erase.mpr ⟨hzv.symm, hvComp⟩
  have hzErase : d.z ∈
      (Ζb H V ({d.x, d.y} : Edge α)).erase d.v :=
    Finset.mem_erase.mpr ⟨hzv, hzComp⟩
  have hChargeZ : Ζh H V d.z d.x d.y d.v =
      Ζq H V d.z d.x d.y /
        (((Ζb H V ({d.x, d.y} : Edge α)).card : ℚ) - 1) := by
    simp [Ζh, hvErase, Ζao]
  have hChargeV : Ζh H V d.v d.x d.y d.z =
      Ζq H V d.v d.x d.y /
        (((Ζb H V ({d.x, d.y} : Edge α)).card : ℚ) - 1) := by
    simp [Ζh, hzErase, Ζao]
  rw [hChargeZ, hChargeV]
  rw [Ζin H V d.z d.x d.y,
    Ζin H V d.v d.x d.y]
  have hEdge : ({d.z, d.y, d.v} : Edge α) =
      ({d.z, d.v, d.y} : Edge α) := by
    ext q
    simp [or_comm]
  rw [hEdge] at hPay
  exact hPay
theorem Ζke
    (H : Family α) (V : Edge α) (q E : Edge α)
    (hH : Admissible H) (hUniform : Uniform 3 H)
    (hground : ∀ F ∈ H, F ⊆ V) (_hE : E ∈ H)
    (hDemand : 0 < Ζx H V q E) :
    Ζx H V q E ≤ Ζax H V E := by
  classical
  by_cases hq : Ζad H V q
  · let d := Ζah H V q hq
    have hFormula : Ζx H V q E =
        if E = ({d.z, d.v, d.y} : Edge α) then
          min (Ζh H V d.z d.x d.y d.v)
            (Ζh H V d.v d.x d.y d.z)
        else if E = ({d.z, d.v, d.u} : Edge α) then
          min (Ζh H V d.z d.x d.u d.v)
            (Ζh H V d.v d.x d.u d.z)
        else 0 := by
      simp [Ζx, hq, d]
    by_cases hEy : E = ({d.z, d.v, d.y} : Edge α)
    · have hMinPos : 0 < min
          (Ζh H V d.z d.x d.y d.v)
          (Ζh H V d.v d.x d.y d.z) := by
        rw [hFormula, Ζie hEy] at hDemand
        exact hDemand
      have hsrcZ : 0 < Ζo H V d.z d.x d.y :=
        Ζbl H V _ _ _ _ (lt_min_iff.mp hMinPos).1
      have hsrcV : 0 < Ζo H V d.v d.x d.y :=
        Ζbl H V _ _ _ _ (lt_min_iff.mp hMinPos).2
      have hPaid := Ζjb d hH hUniform hground
        hsrcZ hsrcV
      have hEdge : ({d.z, d.v, d.y} : Edge α) = E := hEy.symm
      rw [hFormula, Ζie hEy, ← hEdge]
      exact hPaid
    · by_cases hEu : E = ({d.z, d.v, d.u} : Edge α)
      · have hMinPos : 0 < min
            (Ζh H V d.z d.x d.u d.v)
            (Ζh H V d.v d.x d.u d.z) := by
          rw [hFormula, Ζdp hEy, Ζie hEu] at hDemand
          exact hDemand
        let d' := Ζby d
        have hsrcZ : 0 < Ζo H V d'.z d'.x d'.y := by
          simpa [d', Ζby] using
            Ζbl H V d.z d.x d.u d.v
              (lt_min_iff.mp hMinPos).1
        have hsrcV : 0 < Ζo H V d'.v d'.x d'.y := by
          simpa [d', Ζby] using
            Ζbl H V d.v d.x d.u d.z
              (lt_min_iff.mp hMinPos).2
        have hPaid := Ζjb d' hH hUniform hground
          hsrcZ hsrcV
        have hDemandEq : Ζx H V q E =
            min (Ζh H V d'.z d'.x d'.y d'.v)
              (Ζh H V d'.v d'.x d'.y d'.z) := by
          rw [hFormula, Ζdp hEy, Ζie hEu]
          simp [d', Ζby]
        have hEdge : ({d'.z, d'.v, d'.y} : Edge α) = E := by
          simpa [d', Ζby] using hEu.symm
        rw [hDemandEq, ← hEdge]
        exact hPaid
      · rw [hFormula, Ζdp hEy, Ζdp hEu] at hDemand
        norm_num at hDemand
  · simp [Ζx, hq] at hDemand
end JSP523.Rank3
end
section
namespace JSP523.Rank3
variable {α : Type*} [DecidableEq α]
theorem Ζkf
    (H : Family α) (V : Edge α)
    (hU : Uniform 3 H)
    (hGround : ∀ E ∈ H, E ⊆ V)
    (hFree : ∀ A : Edge α, A ⊆ V → ¬ Ζar H A) :
    Ζih H := by
  intro S hScard
  let B := Ζfq H S
  have hBound : B.card ≤ 8 := by
    by_cases hSV : S ⊆ V
    · have hNot := hFree S hSV
      have hNotDense : ¬ 9 ≤ B.card := by
        intro hDense
        exact hNot ⟨hScard, hDense⟩
      omega
    · have hOut : (S \ V).Nonempty := by
        by_contra h
        exact hSV (Finset.sdiff_eq_empty_iff_subset.mp
          (Finset.not_nonempty_iff_eq_empty.mp h))
      obtain ⟨x, hxOut⟩ := hOut
      have hxS : x ∈ S := (Finset.mem_sdiff.mp hxOut).1
      have hxV : x ∉ V := (Finset.mem_sdiff.mp hxOut).2
      have hEraseCard : (S.erase x).card = 4 := by
        have hCard := Finset.card_erase_add_one hxS
        omega
      have hSub : B ⊆ (S.erase x).powersetCard 3 := by
        intro E hEB
        obtain ⟨hEH, hES⟩ := Finset.mem_filter.mp hEB
        have hxE : x ∉ E := fun h => hxV (hGround E hEH h)
        apply Finset.mem_powersetCard.mpr
        constructor
        · intro y hy
          exact Finset.mem_erase.mpr
            ⟨fun h => hxE (h ▸ hy), hES hy⟩
        · exact hU hEH
      have hCard := Finset.card_le_card hSub
      rw [Finset.card_powersetCard, hEraseCard] at hCard
      norm_num at hCard
      omega
  change B.card ≠ 9 ∧ B.card ≠ 10
  omega
end JSP523.Rank3
end
section
namespace JSP523.Rank3
variable {α : Type*} [DecidableEq α]
theorem Ζnh
    (H : Family α) (V : Edge α)
    (hU : Uniform 3 H) (hAdm : Admissible H)
    (hGround : ∀ E ∈ H, E ⊆ V)
    (hFree : ∀ A : Edge α, A ⊆ V → ¬ Ζar H A) :
    Ζgr H V ≤ ∑ E ∈ H, Ζax H V E := by
  have hNoBlock := Ζkf
    H V hU hGround hFree
  apply Ζii
    H V hAdm hU hGround
  · intro E hE q₁ hq₁ q₂ hq₂ hpos₁ hpos₂
    exact Ζte hAdm hU hNoBlock
      E hE q₁ q₂ hq₁ hq₂ hpos₁ hpos₂
  · intro E hE q hq hpos
    exact Ζke
      H V q E hAdm hU hGround hE hpos
theorem Ζsb
    (H : Family α) (V : Edge α)
    (hU : Uniform 3 H) (hAdm : Admissible H)
    (hGround : ∀ E ∈ H, E ⊆ V) :
    2 * H.card ≤ (Ζbp H V).card + (Ζac H V).card := by
  apply Ζqn H V hU hAdm hGround
  intro K hUK hAdmK hGroundK hFreeK
  have hIncoming := Ζqh K V hAdmK
  have hCapacity := Ζlm
    K V hUK hGroundK hIncoming
  have hPaid := Ζnh
    K V hUK hAdmK hGroundK hFreeK
  exact Ζlf
    K V (Ζgr K V) hUK hAdmK hGroundK hCapacity hPaid
theorem Ζni
    (H : Family α) (V : Edge α) :
    (Ζbp H V).card + (Ζac H V).card ≤
      2 * V.card.choose 2 := by
  have hPairs := Finset.card_le_card (Ζhj H V)
  have hCells := Finset.card_le_card (Ζbr H V)
  rw [Finset.card_powersetCard] at hPairs hCells
  omega
theorem Ζuf
    (H : Family α) (V : Edge α)
    (hU : Uniform 3 H) (hAdm : Admissible H)
    (hGround : ∀ E ∈ H, E ⊆ V) :
    2 * H.card ≤ (Ζbp H V).card + (Ζac H V).card ∧
    (Ζbp H V).card + (Ζac H V).card ≤
      2 * V.card.choose 2 ∧
    H.card ≤ V.card.choose 2 := by
  have hFirst := Ζsb H V hU hAdm hGround
  have hSecond := Ζni H V
  exact ⟨hFirst, hSecond, by omega⟩
end JSP523.Rank3
end
section
namespace JSP523
variable {α : Type*} [DecidableEq α]
end JSP523
end
section
namespace JSP523.Rank3
variable {α : Type*} [DecidableEq α]
end JSP523.Rank3
end

theorem OMA.rank1 : OMA.R_Erdos643_erdos_643_parts_ii_R1.H1 := by
  intro n
  unfold Hypergraph.extremalNumber
  refine Finset.sup_le fun H hH => ?_
  obtain ⟨hsub, hfree⟩ := (@Finset.mem_filter _ (fun H : Finset (Finset (Fin n)) => ¬ H.HasRepeatedDisjointUnion)
    (fun _ => Classical.propDecidable _) _ _).mp hH
  rw [Finset.mem_powerset] at hsub
  have hUniform : JSP523.Uniform 3 H := by
    intro E hE
    exact (Finset.mem_powersetCard.mp (hsub hE)).2
  have hGround : ∀ E ∈ H, E ⊆ (Finset.univ : Finset (Fin n)) := fun E _ => Finset.subset_univ E
  have hAdm : JSP523.Admissible H := by
    intro A B C D hA hB hC hD hq
    exact hfree ⟨A, hA, B, hB, C, hC, D, hD, hq.disjAB, hq.disjCD, hq.sameUnion,
      hq.distinct.ab, hq.distinct.cd, hq.distinct.ac, hq.distinct.ad, hq.distinct.bc,
      hq.distinct.bd⟩
  have h := (JSP523.Rank3.Ζuf H (Finset.univ : Finset (Fin n))
    hUniform hAdm hGround).2.2
  simpa using h

/-!
# Erdős Problem 643 (part ii, rank at least four)

Complete proof of `OMA.R_Erdos643_erdos_643_parts_ii_R1.H2` following Huang, Ma, and Yang
(arXiv:2609.37744).

- Local starification (`OMA_LocalStar`): original elementary proof via intersecting-link
  covered-triangle dichotomy and Erdős–Ko–Rado matching bound.
- Near-star reduction (`OMA_NearStar`): from merged `reductions/Erdos643.erdos_643.parts.ii.R1.H2.R1.lean`
  by @MrSeizy (Apache-2.0).
- Stability reduction and star-deficit bound (`OMA_Stab`, `OMA_Deficit`): from merged
  `reductions/Erdos643.erdos_643.parts.ii.R1.H2.R1.H1.R1.lean` and
  `proofs/Erdos643.erdos_643.parts.ii.R1.H2.R1.H2.lean` by @justusklocke-cloud (Apache-2.0),
  with the path-mass hypothesis generalized to `(2 * t - 1) * m ≤ 2 * t * H.card`.
- Local-center alignment (`OMA_DL`, `OMA_H2`, `OMA_Align`): from merged
  `proofs/Erdos643.erdos_643.parts.ii.R1.H2.R1.H1.R1.H2.lean` by @peyton-thalman (Apache-2.0).
-/

section NearStarSec

/-!
# Erdős 643 in rank at least four

A missing-face count gives a finite upper bound after finding a star with
sufficiently small quadratic deficit. The swap and deficit method is adapted
from Huang, Ma, and Yang, arXiv:2609.37744, Section 3.
-/

open Finset
open Filter (atTop eventually_ge_atTop)

namespace OMA_NearStar

variable {α : Type*} [DecidableEq α]

private def missing (V : Finset α) (F : Finset (Finset α)) (c : α) (r : ℕ) :
    Finset (Finset α) :=
  (V.powersetCard (r - 1)).filter fun W => insert c W ∉ F

private def offStar (F : Finset (Finset α)) (c : α) : Finset (Finset α) :=
  F.filter fun E => c ∉ E

private def misses (M : Finset (Finset α)) (T : Finset α) : Finset (Finset α) :=
  M.filter fun W => T ⊆ W

private theorem swap {F : Finset (Finset α)} {c : α} {E G K : Finset α}
    (hfree : ¬ F.HasRepeatedDisjointUnion) (hE : E ∈ F) (hG : G ∈ F)
    (hEG : E ≠ G) (hEc : c ∉ E) (hGc : c ∉ G) (hKc : c ∈ K)
    (hK : Disjoint K (E ∪ G)) (hT : K ∪ (E \ G) ∈ F)
    (hU : K ∪ (G \ E) ∈ F) : False := by
  have hcT : c ∈ K ∪ (E \ G) := mem_union_left _ hKc
  have hcU : c ∈ K ∪ (G \ E) := mem_union_left _ hKc
  have hcross {A B : Finset α} (ha : c ∈ A) (hb : c ∉ B) : A ≠ B :=
    fun h => hb (h ▸ ha)
  have hd₁ : Disjoint E (K ∪ (G \ E)) := by
    rw [Finset.disjoint_union_right]
    exact ⟨(Finset.disjoint_union_right.mp hK).1.symm, Finset.disjoint_left.mpr fun _ hx => fun hy => (mem_sdiff.mp hy).2 hx⟩
  have hd₂ : Disjoint G (K ∪ (E \ G)) := by
    rw [Finset.disjoint_union_right]
    exact ⟨(Finset.disjoint_union_right.mp hK).2.symm, Finset.disjoint_left.mpr fun _ hx => fun hy => (mem_sdiff.mp hy).2 hx⟩
  have hu : E ∪ (K ∪ (G \ E)) = G ∪ (K ∪ (E \ G)) := by
    ext x
    simp only [mem_union, mem_sdiff]
    tauto
  have hTU : K ∪ (G \ E) ≠ K ∪ (E \ G) := by
    intro hh
    apply hEG
    ext x
    have hdis : x ∈ K → x ∉ E ∪ G := fun hx => Finset.disjoint_left.mp hK hx
    have heq : x ∈ K ∪ (G \ E) ↔ x ∈ K ∪ (E \ G) := by rw [hh]
    simp only [mem_union, mem_sdiff] at hdis heq
    tauto
  exact hfree ⟨E, hE, K ∪ (G \ E), hU, G, hG, K ∪ (E \ G), hT,
    hd₁, hd₂, hu, (hcross hcU hEc).symm, (hcross hcT hGc).symm,
    hEG, (hcross hcT hEc).symm, hcross hcU hGc, hTU⟩

/-- Each completion of the two residual sets outside the two edges yields a
missing star edge on at least one side. -/
private theorem sub_card_of_swap {V : Finset α} {F : Finset (Finset α)}
    {c : α} {r : ℕ} {E G : Finset α} (hfree : ¬ F.HasRepeatedDisjointUnion)
    (hcV : c ∉ V) (hE : E ∈ F) (hG : G ∈ F) (hEv : E ⊆ V) (hGv : G ⊆ V)
    (he : E.card = r) (hg : G.card = r) (hEG : E ≠ G)
    (hi : (E ∩ G).Nonempty) :
    (V.card - 2 * r).choose ((E ∩ G).card - 1) ≤
      (misses (missing V F c r) (E \ G)).card +
      (misses (missing V F c r) (G \ E)).card := by
  let T := E \ G
  let U := G \ E
  let M := missing V F c r
  let D := (V \ (E ∪ G)).powersetCard ((E ∩ G).card - 1)
  have hT : T.card + (E ∩ G).card = r := by
    change (E \ G).card + (E ∩ G).card = r
    rw [Finset.card_sdiff_add_card_inter, he]
  have hU : U.card + (E ∩ G).card = r := by
    change (G \ E).card + (E ∩ G).card = r
    rw [inter_comm E G, Finset.card_sdiff_add_card_inter, hg]
  have hcT : 0 < (E ∩ G).card := Finset.card_pos.mpr hi
  have hp {W : Finset α} (hW : W ∈ D) (A : Finset α) (hA : A ⊆ E ∪ G)
      (ha : A.card + (E ∩ G).card = r) (hm : insert c (W ∪ A) ∉ F) :
      W ∪ A ∈ misses M A := by
    obtain ⟨hWs, hWc⟩ := mem_powersetCard.mp hW
    have hWA : Disjoint W A := by
      apply Finset.disjoint_left.mpr
      exact fun x hx hy => (mem_sdiff.mp (hWs hx)).2 (hA hy)
    have hs : W ∪ A ⊆ V :=
      union_subset (hWs.trans sdiff_subset) (hA.trans (union_subset hEv hGv))
    have hca : (W ∪ A).card = r - 1 := by
      rw [card_union_of_disjoint hWA, hWc]
      omega
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hs, hca⟩, hm⟩,
      subset_union_right⟩
  have hsubT : T ⊆ E ∪ G := sdiff_subset.trans subset_union_left
  have hsubU : U ⊆ E ∪ G := sdiff_subset.trans subset_union_right
  let f (W : Finset α) : Finset α ⊕ Finset α :=
    if insert c (W ∪ T) ∈ F then Sum.inr (W ∪ U) else Sum.inl (W ∪ T)
  have hmaps : Set.MapsTo f D ((misses M T).disjSum (misses M U)) := by
    intro W hW
    have hw : W ⊆ V \ (E ∪ G) := (mem_powersetCard.mp (show W ∈ D from hW)).1
    have hK : Disjoint (insert c W) (E ∪ G) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      rcases mem_insert.mp hx with rfl | hx
      · exact hcV (union_subset hEv hGv hy)
      · exact (mem_sdiff.mp (hw hx)).2 hy
    by_cases ht : insert c (W ∪ T) ∈ F
    · have hu : insert c (W ∪ U) ∉ F := by
        intro hu
        have hct : c ∉ E := fun h => hcV (hEv h)
        have hcu : c ∉ G := fun h => hcV (hGv h)
        exact swap hfree hE hG hEG hct hcu (mem_insert_self _ _) hK
          (by simpa only [insert_union, T] using ht)
          (by simpa only [insert_union, U] using hu)
      simpa [f, ht] using hp hW U hsubU hU hu
    · simpa [f, ht] using hp hW T hsubT hT ht
  have hinj : (D : Set (Finset α)).InjOn f := by
    intro A hA B hB hab
    have recover {Y Z Q : Finset α} (hy : Y ∈ D) (hz : Z ∈ D)
        (hq : Q ⊆ E ∪ G) (heq : Y ∪ Q = Z ∪ Q) : Y = Z := by
      have hy' := (mem_powersetCard.mp hy).1
      have hz' := (mem_powersetCard.mp hz).1
      ext a
      have h1 : a ∈ Y → a ∉ Q := fun h hq' => (mem_sdiff.mp (hy' h)).2 (hq hq')
      have h2 : a ∈ Z → a ∉ Q := fun h hq' => (mem_sdiff.mp (hz' h)).2 (hq hq')
      have heq' := Finset.ext_iff.mp heq a
      simp only [mem_union] at heq'
      tauto
    by_cases h1 : insert c (A ∪ T) ∈ F <;>
      by_cases h2 : insert c (B ∪ T) ∈ F <;>
      simp [f, h1, h2] at hab
    · exact recover hA hB hsubU hab
    · exact recover hA hB hsubT hab
  have hcnt := card_le_card_of_injOn f hmaps hinj
  rw [card_disjSum] at hcnt
  have hbase : V.card - 2 * r ≤ (V \ (E ∪ G)).card := by
    rw [card_sdiff_of_subset (union_subset hEv hGv)]
    have hu := card_union_le E G
    omega
  have hD : (V.card - 2 * r).choose ((E ∩ G).card - 1) ≤ D.card := by
    rw [show D.card = (V \ (E ∪ G)).card.choose ((E ∩ G).card - 1) from card_powersetCard _ _]
    exact Nat.choose_le_choose _ hbase
  exact hD.trans hcnt

private theorem choose_mono_small {n k l : ℕ} (hkl : k ≤ l) (hl : l ≤ n / 2) :
    n.choose k ≤ n.choose l := by
  induction hkl with
  | refl => exact le_rfl
  | step hj ih =>
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

private def bad (V : Finset α) (M : Finset (Finset α)) (r t : ℕ) :
    Finset (Finset α) :=
  (V.powersetCard t).filter fun T =>
    (V.card - 2 * r).choose (r - 1 - t) ≤ 2 * (misses M T).card

private theorem sum_misses_le {V : Finset α} {M B : Finset (Finset α)} {r t : ℕ}
    (hM : M ⊆ V.powersetCard (r - 1)) (hB : B ⊆ V.powersetCard t) :
    (∑ T ∈ B, (misses M T).card) ≤ M.card * (r - 1).choose t := by
  classical
  calc
    _ = ∑ T ∈ B, ∑ W ∈ M, if T ⊆ W then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro T _
      rw [misses, Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ W ∈ M, ∑ T ∈ B, if T ⊆ W then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ _W ∈ M, (r - 1).choose t := by
      apply Finset.sum_le_sum
      intro W hW
      rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones,
        ← (mem_powersetCard.mp (hM hW)).2, ← card_powersetCard]
      exact card_le_card fun T hT =>
        mem_powersetCard.mpr ⟨(mem_filter.mp hT).2, (mem_powersetCard.mp (hB (mem_filter.mp hT).1)).2⟩
    _ = _ := by simp

/-- Count the incidences of low-degree residual sets with missing star faces. -/
private theorem bad_bound {V : Finset α} {M : Finset (Finset α)} {r t : ℕ}
    (hM : M ⊆ V.powersetCard (r - 1)) :
    (bad V M r t).card * (V.card - 2 * r).choose (r - 1 - t) ≤
      2 * (M.card * (r - 1).choose t) := by
  calc
    _ = ∑ _T ∈ bad V M r t, (V.card - 2 * r).choose (r - 1 - t) := by simp
    _ ≤ ∑ T ∈ bad V M r t, 2 * (misses M T).card :=
      Finset.sum_le_sum fun T hT => (mem_filter.mp hT).2
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left 2 (sum_misses_le hM fun _ hT => (mem_filter.mp hT).1)

private theorem count_star {V : Finset α} {F : Finset (Finset α)} {c : α} {r : ℕ}
    (hc : c ∉ V) (hF : ∀ E ∈ F, E ⊆ insert c V ∧ E.card = r) :
    F.card + (missing V F c r).card = V.card.choose (r - 1) + (offStar F c).card := by
  classical
  let S := (V.powersetCard (r - 1)).filter fun W => insert c W ∈ F
  have hpart := Finset.card_filter_add_card_filter_not (s := V.powersetCard (r - 1))
    (p := fun W => insert c W ∈ F)
  have hpartF := Finset.card_filter_add_card_filter_not (s := F) (p := fun E => c ∈ E)
  have hb : S.card = (F.filter fun E => c ∈ E).card := by
    apply Finset.card_bij (fun W _ => insert c W)
    · intro W hW
      exact mem_filter.mpr ⟨(mem_filter.mp hW).2, mem_insert_self _ _⟩
    · intro W hW Z hZ h
      have hw : c ∉ W := fun hw => hc ((mem_powersetCard.mp (mem_filter.mp hW).1).1 hw)
      have hz : c ∉ Z := fun hz => hc ((mem_powersetCard.mp (mem_filter.mp hZ).1).1 hz)
      simpa [erase_insert hw, erase_insert hz] using congrArg (fun T : Finset α => T.erase c) h
    · intro E hE
      obtain ⟨he, hce⟩ := mem_filter.mp hE
      have hsub : E.erase c ⊆ V := by
        intro x hx
        obtain ⟨hne, hxe⟩ := mem_erase.mp hx
        exact (mem_insert.mp ((hF E he).1 hxe)).resolve_left hne
      have hceq : (E.erase c).card = r - 1 := by rw [card_erase_of_mem hce, (hF E he).2]
      have hrec : insert c (E.erase c) = E := insert_erase hce
      exact ⟨E.erase c, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hsub, hceq⟩, hrec.symm ▸ he⟩, hrec⟩
  change S.card + (missing V F c r).card = _ at hpart
  change (F.filter fun E => c ∈ E).card + (offStar F c).card = _ at hpartF
  rw [card_powersetCard, hb] at hpart
  omega

private theorem card_of_disjoint_residuals {V T : Finset α} {J : Finset (Finset α)}
    (hne : ∀ E ∈ J, (E \ T).Nonempty) (hV : ∀ E ∈ J, E ⊆ V)
    (hd : ∀ E ∈ J, ∀ G ∈ J, E ≠ G → Disjoint (E \ T) (G \ T)) :
    J.card ≤ V.card := by
  classical
  let f (E : J) : α := Classical.choose (hne E.1 E.2)
  have hf (E : J) : f E ∈ E.1 \ T := Classical.choose_spec (hne E.1 E.2)
  let g (E : J) : V := ⟨f E, hV E.1 E.2 (mem_sdiff.mp (hf E)).1⟩
  apply Finset.card_le_card_of_injective (f := g)
  intro E G heq
  apply Subtype.ext
  by_contra h
  have hfg : f E = f G := congrArg Subtype.val heq
  exact Finset.disjoint_left.mp (hd E.1 E.2 G.1 G.2 h) (hf E) (hfg.symm ▸ hf G)

/-- Bound the family using a quadratic bound on the deficit of a fixed star. -/
private theorem finite_near_star {V : Finset α} {F : Finset (Finset α)} {c : α} {r : ℕ}
    (hr : 4 ≤ r) (hn : 4 * r ≤ V.card) (hc : c ∉ V)
    (hF : ∀ E ∈ F, E ⊆ insert c V ∧ E.card = r)
    (hfree : ¬ F.HasRepeatedDisjointUnion)
    (hm : 2 * (missing V F c r).card < (V.card - 2 * r).choose 2) :
    F.card ≤ V.card.choose (r - 1) + V.card + 4 * (r - 1) * (missing V F c r).card := by
  classical
  let M := missing V F c r
  let H := offStar F c
  let B := bad V M r (r - 2)
  have hoff {E : Finset α} (hE : E ∈ H) : E ∈ F ∧ E ⊆ V ∧ E.card = r := by
    obtain ⟨he, hec⟩ := mem_filter.mp hE
    refine ⟨he, fun x hx => (mem_insert.mp ((hF E he).1 hx)).resolve_left ?_, (hF E he).2⟩
    rintro rfl
    exact hec hx
  have hswap {E G : Finset α} (hE : E ∈ H) (hG : G ∈ H) (hne : E ≠ G)
      (hi : (E ∩ G).Nonempty) :
      (V.card - 2 * r).choose ((E ∩ G).card - 1) ≤
        (misses M (E \ G)).card + (misses M (G \ E)).card :=
    sub_card_of_swap hfree hc (hoff hE).1 (hoff hG).1 (hoff hE).2.1 (hoff hG).2.1
      (hoff hE).2.2 (hoff hG).2.2 hne hi
  have hsmall {E G : Finset α} (hE : E ∈ H) (hG : G ∈ H) (hne : E ≠ G) :
      (E ∩ G).card ≤ 2 := by
    by_contra! h
    have hle := card_le_card (inter_subset_left (s₁ := E) (s₂ := G))
    have hEr := (hoff hE).2.2
    have hchoose : (V.card - 2 * r).choose 2 ≤
        (V.card - 2 * r).choose ((E ∩ G).card - 1) :=
      choose_mono_small (by omega) (by omega)
    have hbound := hchoose.trans (hswap hE hG hne (card_pos.mp (by omega)))
    have hT : (misses M (E \ G)).card ≤ M.card := card_le_card (filter_subset _ _)
    have hU : (misses M (G \ E)).card ≤ M.card := card_le_card (filter_subset _ _)
    change 2 * M.card < _ at hm
    omega
  -- A missing face is in at most one off-star edge. A low-degree residual set
  -- can occur in several off-star edges, but their complements are disjoint.
  let cover (T : Finset α) := H.filter fun E => T ⊆ E
  have hcoverM : ∀ T ∈ M, (cover T).card ≤ 1 := by
    intro T hT
    have hTc := (mem_powersetCard.mp (mem_filter.mp hT).1).2
    apply Finset.card_le_one.mpr
    intro E hE G hG
    by_contra hne
    have := hsmall (mem_filter.mp hE).1 (mem_filter.mp hG).1 hne
    have := card_le_card (subset_inter (mem_filter.mp hE).2 (mem_filter.mp hG).2)
    omega
  have hcoverB : ∀ T ∈ B, (cover T).card ≤ V.card := by
    intro T hT
    have hTc := (mem_powersetCard.mp (mem_filter.mp hT).1).2
    apply card_of_disjoint_residuals (T := T)
    · intro E hE
      have hEt := (mem_filter.mp hE).2
      have hEr := (hoff (mem_filter.mp hE).1).2.2
      apply card_pos.mp
      rw [card_sdiff_of_subset hEt]
      omega
    · exact fun E hE => (hoff (mem_filter.mp hE).1).2.1
    · intro E hE G hG hne
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨hxE, hxT⟩ := mem_sdiff.mp hx
      have hxG := (mem_sdiff.mp hy).1
      have hsub : insert x T ⊆ E ∩ G :=
        insert_subset_iff.mpr ⟨mem_inter.mpr ⟨hxE, hxG⟩,
          subset_inter (mem_filter.mp hE).2 (mem_filter.mp hG).2⟩
      have hh := card_le_card hsub
      rw [card_insert_of_notMem hxT] at hh
      have := hsmall (mem_filter.mp hE).1 (mem_filter.mp hG).1 hne
      omega
  -- Off-star edges avoiding both types of residual set form a matching.
  let J := H \ ((M.biUnion cover) ∪ (B.biUnion cover))
  have hJ : J.card ≤ V.card := by
    apply card_of_disjoint_residuals (T := ∅)
    · intro E hE
      have hEr := (hoff (mem_sdiff.mp hE).1).2.2
      simpa using (card_pos.mp (show 0 < E.card by omega))
    · exact fun E hE => (hoff (mem_sdiff.mp hE).1).2.1
    · intro E hE G hG hne
      simp only [sdiff_empty]
      by_contra hdis
      have hi : (E ∩ G).Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr fun h => hdis (Finset.disjoint_iff_inter_eq_empty.mpr h)
      obtain ⟨heH, heNo⟩ := mem_sdiff.mp hE
      obtain ⟨hgH, hgNo⟩ := mem_sdiff.mp hG
      have hi₁ := card_pos.mpr hi
      have hi₂ := hsmall heH hgH hne
      have ht := hswap heH hgH hne hi
      have hTc := card_sdiff_add_card_inter E G
      have hUc := card_sdiff_add_card_inter G E
      rw [inter_comm G E, (hoff hgH).2.2] at hUc
      rw [(hoff heH).2.2] at hTc
      have htm : E \ G ∉ M := fun h =>
        heNo (mem_union_left _ (mem_biUnion.mpr ⟨_, h, mem_filter.mpr ⟨heH, sdiff_subset⟩⟩))
      have hum : G \ E ∉ M := fun h =>
        hgNo (mem_union_left _ (mem_biUnion.mpr ⟨_, h, mem_filter.mpr ⟨hgH, sdiff_subset⟩⟩))
      have htb : E \ G ∉ B := fun h =>
        heNo (mem_union_right _ (mem_biUnion.mpr ⟨_, h, mem_filter.mpr ⟨heH, sdiff_subset⟩⟩))
      have hub : G \ E ∉ B := fun h =>
        hgNo (mem_union_right _ (mem_biUnion.mpr ⟨_, h, mem_filter.mpr ⟨hgH, sdiff_subset⟩⟩))
      rcases (show (E ∩ G).card = 1 ∨ (E ∩ G).card = 2 by omega) with h | h
      · have hzero {S : Finset α} (hS : S.card = r - 1) (hS' : S ∉ M) :
            (misses M S).card = 0 := by
          apply card_eq_zero.mpr
          apply eq_empty_iff_forall_notMem.mpr
          intro W hW
          obtain ⟨hw, hsub⟩ := mem_filter.mp hW
          have hwc := (mem_powersetCard.mp (mem_filter.mp hw).1).2
          exact hS' (Finset.eq_of_subset_of_card_le hsub (by omega) ▸ hw)
        rw [h, Nat.sub_self, Nat.choose_zero_right,
          hzero (by omega) htm, hzero (by omega) hum] at ht
        omega
      · have hlt {S : Finset α} (hS : S ⊆ V) (hSc : S.card = r - 2) (hSb : S ∉ B) :
            2 * (misses M S).card < V.card - 2 * r := by
          by_contra! hh
          have heq : r - 1 - (r - 2) = 1 := by omega
          apply hSb
          refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hS, hSc⟩, ?_⟩
          rwa [heq, Nat.choose_one_right]
        have htlt := hlt (sdiff_subset.trans (hoff heH).2.1) (by omega) htb
        have hult := hlt (sdiff_subset.trans (hoff hgH).2.1) (by omega) hub
        rw [h, show 2 - 1 = 1 by decide, Nat.choose_one_right] at ht
        omega
  have hcovM : (M.biUnion cover).card ≤ M.card := by
    calc
      _ ≤ ∑ T ∈ M, (cover T).card := card_biUnion_le
      _ ≤ ∑ _T ∈ M, 1 := Finset.sum_le_sum hcoverM
      _ = _ := by simp
  have hcovB : (B.biUnion cover).card ≤ B.card * V.card := by
    calc
      _ ≤ ∑ T ∈ B, (cover T).card := card_biUnion_le
      _ ≤ ∑ _T ∈ B, V.card := Finset.sum_le_sum hcoverB
      _ = _ := by simp
  have hboundH : H.card ≤ M.card + B.card * V.card + V.card := by
    have hsub : H ⊆ ((M.biUnion cover) ∪ (B.biUnion cover)) ∪ J := by
      intro E hE
      by_cases h : E ∈ (M.biUnion cover) ∪ (B.biUnion cover)
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hE, h⟩)
    have h₁ := card_le_card hsub
    have h₂ := card_union_le ((M.biUnion cover) ∪ (B.biUnion cover)) J
    have h₃ := card_union_le (M.biUnion cover) (B.biUnion cover)
    omega
  have hboundB : B.card * (V.card - 2 * r) ≤ 2 * (M.card * (r - 1)) := by
    have h := bad_bound (V := V) (M := M) (r := r) (t := r - 2) (filter_subset _ _)
    have heq : r - 1 - (r - 2) = 1 := by omega
    have hs := Nat.choose_symm (n := r - 1) (k := r - 2) (by omega)
    rw [heq, Nat.choose_one_right] at hs
    rwa [heq, Nat.choose_one_right, ← hs] at h
  have hBV : B.card * V.card ≤ 4 * (r - 1) * M.card := by
    calc
      _ ≤ B.card * (2 * (V.card - 2 * r)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (B.card * (V.card - 2 * r)) := by ring
      _ ≤ 2 * (2 * (M.card * (r - 1))) := Nat.mul_le_mul_left _ hboundB
      _ = _ := by ring
  have hcard := count_star hc hF
  change F.card + M.card = V.card.choose (r - 1) + H.card at hcard
  change F.card ≤ _ + _ + _ * M.card
  omega

/-- Qualitative stability for families at least as large as a full star.
    Huang, Ma, and Yang, Theorem 1.3. -/
def H1 : Prop :=
  ∀ r : ℕ, 4 ≤ r → ∀ a : ℕ, 0 < a → ∀ᶠ n : ℕ in atTop,
    ∀ F : Finset (Finset (Fin n)), F.IsUniform r → ¬ F.HasRepeatedDisjointUnion →
      (n - 1).choose (r - 1) ≤ F.card →
      ∃ c : Fin n,
        let m := (((Finset.univ.erase c).powersetCard (r - 1)).filter
          fun W => insert c W ∉ F).card
        a * m ≤ (n - 1).choose (r - 1)

/-- A quadratic deficit threshold for a nearly full star.
    Huang, Ma, and Yang, Claim 3.8 gives the stronger bound `n log n`. -/
def H2 : Prop :=
  ∀ r : ℕ, 4 ≤ r → ∃ a : ℕ, 0 < a ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (F : Finset (Finset (Fin n))) (c : Fin n),
      F.IsUniform r → ¬ F.HasRepeatedDisjointUnion →
      (n - 1).choose (r - 1) ≤ F.card →
      let m := (((Finset.univ.erase c).powersetCard (r - 1)).filter
        fun W => insert c W ∉ F).card
      a * m ≤ (n - 1).choose (r - 1) →
      4 * r * m < (n - 1 - 2 * r).choose 2

theorem main : H1 → H2 → OMA.R_Erdos643_erdos_643_parts_ii_R1.H2 := by
  intro hstab himprove r hr
  classical
  obtain ⟨a, ha, happly⟩ := himprove r hr
  filter_upwards [hstab r hr a ha, happly, eventually_ge_atTop (4 * r + 1)] with
    n hstabn himproven hn
  unfold Hypergraph.extremalNumber
  refine Finset.sup_le fun F hF => ?_
  obtain ⟨hSub, hfree⟩ :=
    (@Finset.mem_filter _ (fun F : Finset (Finset (Fin n)) => ¬ F.HasRepeatedDisjointUnion)
      (fun _ => Classical.propDecidable _) _ _).mp hF
  have hu : F.IsUniform r := fun E hE =>
    (mem_powersetCard.mp (mem_powerset.mp hSub hE)).2
  by_cases hcard : (n - 1).choose (r - 1) ≤ F.card
  · obtain ⟨c, hnear⟩ := hstabn F hu hfree hcard
    have hm := himproven F c hu hfree hcard hnear
    let V := (Finset.univ : Finset (Fin n)).erase c
    have hc : c ∉ V := notMem_erase _ _
    have hV : V.card = n - 1 := by simp [V]
    have hG (E : Finset (Fin n)) (he : E ∈ F) : E ⊆ insert c V ∧ E.card = r := by
      refine ⟨?_, hu E he⟩
      simp [V, insert_erase (Finset.mem_univ c)]
    change 4 * r * (missing V F c r).card < (n - 1 - 2 * r).choose 2 at hm
    have hmass : 2 * (missing V F c r).card < (V.card - 2 * r).choose 2 := by
      rw [hV]
      exact (Nat.mul_le_mul_right _ (show 2 ≤ 4 * r by omega)).trans_lt hm
    have hb := finite_near_star hr (by omega : 4 * r ≤ V.card) hc hG hfree hmass
    rw [hV] at hb
    have he : 4 * (r - 1) * (missing V F c r).card ≤ (n - 1).choose (r - 2) := by
      calc
        _ ≤ 4 * r * (missing V F c r).card :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
        _ ≤ (n - 1 - 2 * r).choose 2 := hm.le
        _ ≤ (n - 1).choose 2 := Nat.choose_le_choose _ (by omega)
        _ ≤ _ := choose_mono_small (by omega) (by omega)
    have hp : n.choose (r - 1) = (n - 1).choose (r - 1) + (n - 1).choose (r - 2) := by
      have h := Nat.choose_succ_succ' (n - 1) (r - 2)
      rwa [show n - 1 + 1 = n by omega, show r - 2 + 1 = r - 1 by omega, add_comm] at h
    omega
  · have hle := Nat.choose_le_choose (r - 1) (show n - 1 ≤ n by omega)
    omega

end OMA_NearStar

end NearStarSec

section StabSec

/-!
# Erdős 643: reduction of the asymptotic stability hypothesis

Local starification, alignment of the local centers, and the star-deficit
bound imply stability at the full-star size threshold. The proof takes the
error tolerance to be the reciprocal of the claimed integral multiplier.
See Huang, Ma, and Yang, arXiv:2609.37744, Sections 2–3.

Credit: @justusklocke-cloud
-/

namespace OMA_Stab

open Filter
open scoped Topology

private theorem power_le_binomial_multiple {n k : ℕ} (hn : 0 < n) (hlarge : 2 * k ≤ n) :
    (n : ℝ) ^ k ≤ (2 : ℝ) ^ k * (k.factorial : ℝ) * (((n - 1).choose k : ℕ) : ℝ) := by
  have hbase : n ≤ 2 * (n - k) := by omega
  have hpow : (n - k) ^ k ≤ (n - 1).descFactorial k := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ n by omega)] using
      (n - 1).pow_sub_le_descFactorial k
  have hnat : n ^ k ≤ 2 ^ k * k.factorial * (n - 1).choose k := by
    calc
      n ^ k ≤ (2 * (n - k)) ^ k := Nat.pow_le_pow_left hbase k
      _ = 2 ^ k * (n - k) ^ k := mul_pow _ _ _
      _ ≤ 2 ^ k * (n - 1).descFactorial k := Nat.mul_le_mul_left _ hpow
      _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose, mul_assoc]
  exact_mod_cast hnat

/-- A single small density coefficient controls the exceptional set, the
density loss and the logarithmic comparison for all large natural orders. -/
private theorem stability_scales {t : ℕ} (ht : 4 ≤ t) {δ K : ℝ} (hδ : 0 < δ) (hK : 0 < K) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {ε u m : ℝ}, ε ≤ ε₀ → 0 ≤ u → u ≤ ε * (n : ℝ) →
        let S : ℝ := ((n - 1).choose (t - 1) : ℕ)
        δ * S < m →
        u ≤ (n : ℝ) / (50 * (t : ℝ) ^ (4 * t + 3)) ∧
        K * u ^ (t - 1) ≤ m ∧ ε * S ≤ m / (2 * (t : ℝ)) ∧
        (n : ℝ) * Real.log n < m := by
  let k := t - 1
  let D : ℝ := (2 : ℝ) ^ k * (k.factorial : ℝ)
  let A : ℝ := 50 * (t : ℝ) ^ (4 * t + 3)
  let B : ℝ := 2 * (t : ℝ)
  let ε₀ : ℝ := min 1 (min (1 / A) (min (δ / B) (δ / (K * D))))
  have htreal : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hD : 0 < D := by dsimp [D]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hε₀ : 0 < ε₀ := by
    exact lt_min (by norm_num) (lt_min (one_div_pos.mpr hA)
      (lt_min (div_pos hδ hB) (div_pos hδ (mul_pos hK hD))))
  have hεone : ε₀ ≤ 1 := min_le_left _ _
  have hεA : ε₀ ≤ 1 / A := (min_le_right _ _).trans (min_le_left _ _)
  have hεinner : ε₀ ≤ min (δ / B) (δ / (K * D)) := (min_le_right _ _).trans (min_le_right _ _)
  have hεB : ε₀ ≤ δ / B := hεinner.trans (min_le_left _ _)
  have hεKD : ε₀ ≤ δ / (K * D) := hεinner.trans (min_le_right _ _)
  have hk : 2 ≤ k := by dsimp [k]; omega
  have hεpow : ε₀ ^ k ≤ ε₀ := pow_le_of_le_one hε₀.le hεone (by omega)
  have hlim : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa only [mul_one, one_mul, add_zero, pow_one] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
  have hlog : ∀ᶠ n : ℕ in atTop, Real.log n / (n : ℝ) < δ / D :=
    (hlim.comp tendsto_natCast_atTop_atTop).eventually (Iio_mem_nhds (div_pos hδ hD))
  refine ⟨ε₀, hε₀, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * k), hlog] with n hnlarge hnlog
  intro ε u m hε hu hUn
  let S : ℝ := (((n - 1).choose k : ℕ) : ℝ)
  change δ * S < m → u ≤ (n : ℝ) / A ∧
    K * u ^ k ≤ m ∧ ε * S ≤ m / B ∧ (n : ℝ) * Real.log n < m
  intro hdeficit
  have hn : 0 < n := by omega
  have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := zero_lt_one.trans_le hnreal
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hUn' : u ≤ ε₀ * (n : ℝ) := hUn.trans (mul_le_mul_of_nonneg_right hε hnpos.le)
  have hpow := power_le_binomial_multiple hn hnlarge
  change (n : ℝ) ^ k ≤ D * S at hpow
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      u ≤ ε₀ * (n : ℝ) := hUn'
      _ ≤ (1 / A) * (n : ℝ) := mul_le_mul_of_nonneg_right hεA hnpos.le
      _ = (n : ℝ) / A := by ring
  · calc
      K * u ^ k ≤ K * (ε₀ * (n : ℝ)) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu hUn' _) hK.le
      _ = (K * ε₀ ^ k) * (n : ℝ) ^ k := by rw [mul_pow, mul_assoc]
      _ ≤ (K * ε₀) * (n : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hεpow hK.le) (by positivity)
      _ ≤ (K * ε₀) * (D * S) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (ε₀ * (K * D)) * S := by ring
      _ ≤ δ * S :=
        mul_le_mul_of_nonneg_right ((le_div_iff₀ (mul_pos hK hD)).mp hεKD) hS
      _ ≤ m := hdeficit.le
  · apply (le_div_iff₀ hB).mpr
    calc
      (ε * S) * B ≤ (ε₀ * S) * B :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hε hS) hB.le
      _ = (ε₀ * B) * S := by ring
      _ ≤ δ * S := mul_le_mul_of_nonneg_right ((le_div_iff₀ hB).mp hεB) hS
      _ ≤ m := hdeficit.le
  · have hlogn := (div_lt_iff₀ hnpos).mp hnlog
    calc
      (n : ℝ) * Real.log n < (n : ℝ) * ((δ / D) * (n : ℝ)) :=
        mul_lt_mul_of_pos_left hlogn hnpos
      _ = (δ / D) * (n : ℝ) ^ 2 := by ring
      _ ≤ (δ / D) * (n : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hnreal hk) (div_nonneg hδ.le hD.le)
      _ ≤ (δ / D) * (D * S) := mul_le_mul_of_nonneg_left hpow (div_nonneg hδ.le hD.le)
      _ = δ * S := by field_simp
      _ < m := hdeficit


/-- Outside the exceptional set, an off-star link has at most one completion. -/
private theorem outside_neighbors_card_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : Finset (Finset V)} {W : Finset V}
    {v : V} {t : ℕ}
    (halign : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∀ S : Finset V, S.card = t - 1 →
      x ∉ S → y ∉ S → insert x S ∈ G → insert y S ∈ G → v ∈ S) :
    let U := Finset.univ.erase v \ W
    let H := G.filter (fun E => v ∉ E)
    ∀ S : Finset V, S.card = t - 1 →
      ((Finset.univ.filter (fun x => x ∉ S ∧ insert x S ∈ H)) \ U).card ≤ 1 := by
  intro U H S hS
  let neighbors := (Finset.univ.filter (fun x => x ∉ S ∧ insert x S ∈ H)) \ U
  change neighbors.card ≤ 1
  have hmem {x} (hx : x ∈ neighbors) : x ∈ W ∧ x ∉ S ∧ insert x S ∈ G ∧ v ∉ S := by
    obtain ⟨hfilter, hxU⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨_, hxS, hxH⟩ := Finset.mem_filter.mp hfilter
    obtain ⟨hxG, hv⟩ := Finset.mem_filter.mp hxH
    have hxv : x ≠ v := by
      rintro rfl
      exact hv (Finset.mem_insert_self _ _)
    have hxW : x ∈ W := by
      by_contra hxnot
      exact hxU (Finset.mem_sdiff.mpr
        ⟨Finset.mem_erase.mpr ⟨hxv, Finset.mem_univ _⟩, hxnot⟩)
    exact ⟨hxW, hxS, hxG, fun hs => hv (Finset.mem_insert_of_mem hs)⟩
  apply Finset.card_le_one.mpr
  intro x hx y hy
  by_contra hne
  obtain ⟨hxW, hxS, hxG, hvS⟩ := hmem hx
  obtain ⟨hyW, hyS, hyG, _⟩ := hmem hy
  exact hvS (halign x hxW y hyW hne S hS hxS hyS hxG hyG)

/-- The exceptional set omits every vertex in `W`, regardless of whether `v` lies in `W`. -/
private theorem exceptional_card_le {V : Type*} [Fintype V] [DecidableEq V]
    (v : V) (W : Finset V) :
    (Finset.univ.erase v \ W).card ≤ Fintype.card V - W.card := by
  rw [← Finset.card_univ, ← Finset.card_sdiff_of_subset (Finset.subset_univ W)]
  exact Finset.card_le_card
    (Finset.sdiff_subset_sdiff_left W (Finset.erase_subset v Finset.univ))


private theorem degree_le_star {n t : ℕ} {F : Finset (Finset (Fin n))}
    (ht : 1 ≤ t) (hF : F.IsUniform t) (v : Fin n) :
    (F.filter (fun e => v ∈ e)).card ≤ (n - 1).choose (t - 1) := by
  calc
    (F.filter (fun e => v ∈ e)).card ≤
        (((Finset.univ : Finset (Fin n)).powersetCard t).filter
          (fun e => {v} ⊆ e)).card := by
      apply Finset.card_le_card
      intro e he
      obtain ⟨he, hv⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hF e he⟩,
          Finset.singleton_subset_iff.mpr hv⟩
    _ = (n - 1).choose (t - 1) := by
      simpa using Finset.card_filter_powersetCard_subset
        ({v} : Finset (Fin n)) Finset.univ t (Finset.subset_univ _) (by simpa using ht)

private theorem missing_card {n t : ℕ} {F : Finset (Finset (Fin n))} (v : Fin n)
    (hF : F.IsUniform t) :
    (((Finset.univ.erase v).powersetCard (t - 1)).filter
      fun E => insert v E ∉ F).card =
      (n - 1).choose (t - 1) - (F.filter fun E => v ∈ E).card := by
  let L := (Finset.univ.erase v).powersetCard (t - 1)
  have hlcard : L.card = (n - 1).choose (t - 1) := by
    simp [L, Finset.card_erase_of_mem (Finset.mem_univ v)]
  have hpresent : (L.filter (fun E => insert v E ∈ F)).card =
      (F.filter (fun E => v ∈ E)).card := by
    apply Finset.card_nbij' (insert v) (fun E => E.erase v)
    · intro E hE
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hE).2, Finset.mem_insert_self _ _⟩
    · intro E hE
      obtain ⟨hEF, hv⟩ := Finset.mem_filter.mp hE
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, by simpa [Finset.insert_erase hv] using hEF⟩
      · intro x hx
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩
      · rw [Finset.card_erase_of_mem hv, hF E hEF]
    · intro E hE
      have hs := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hE).1).1
      apply Finset.erase_insert
      intro hv
      exact (Finset.mem_erase.mp (hs hv)).1 rfl
    · intro E hE
      exact Finset.insert_erase (Finset.mem_filter.mp hE).2
  have hsplit := Finset.card_filter_add_card_filter_not (s := L) (fun E => insert v E ∈ F)
  rw [hpresent, hlcard] at hsplit
  change (L.filter (fun E => insert v E ∉ F)).card = _
  omega

/-- Local starification after deleting a small fraction of the edges. -/
def H1 : Prop :=
  ∀ t : ℕ, 4 ≤ t → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ F : Finset (Finset (Fin n)), F.IsUniform t → ¬ F.HasRepeatedDisjointUnion →
      (n - 1).choose (t - 1) ≤ F.card →
      ∃ G : Finset (Finset (Fin n)), G ⊆ F ∧ G.IsUniform t ∧
        ¬ G.HasRepeatedDisjointUnion ∧
        (1 - ε) * (((n - 1).choose (t - 1) : ℕ) : ℝ) ≤ (G.card : ℝ) ∧
        (∀ x y : Fin n, x ≠ y → ∃ v : Fin n, ∀ S : Finset (Fin n),
          S.card = t - 1 → x ∉ S → y ∉ S → insert x S ∈ G → insert y S ∈ G → v ∈ S)

/-- At high density, most pairs of vertices can share one center. -/
def H2 : Prop :=
  ∀ t : ℕ, 4 ≤ t → ∀ γ : ℝ, 0 < γ → ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
    ∀ G : Finset (Finset (Fin n)), G.IsUniform t → ¬ G.HasRepeatedDisjointUnion →
      (1 - ε) * (((n - 1).choose (t - 1) : ℕ) : ℝ) ≤ (G.card : ℝ) →
      (∀ x y : Fin n, x ≠ y → ∃ v : Fin n, ∀ S : Finset (Fin n),
        S.card = t - 1 → x ∉ S → y ∉ S → insert x S ∈ G → insert y S ∈ G → v ∈ S) →
      ∃ (v : Fin n) (W : Finset (Fin n)), (n : ℝ) - (W.card : ℝ) ≤ γ * (n : ℝ) ∧
        (∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∀ S : Finset (Fin n), S.card = t - 1 →
          x ∉ S → y ∉ S → insert x S ∈ G → insert y S ∈ G → v ∈ S)

/-- The star deficit is logarithmic under the alignment and density bounds. -/
def H3 : Prop :=
  ∃ K : ℕ → ℕ, (∀ t : ℕ, 4 ≤ t → 0 < K t) ∧
    ∀ t : ℕ, 4 ≤ t → ∀ᶠ n : ℕ in atTop,
      ∀ G : Finset (Finset (Fin n)), G.IsUniform t → ¬ G.HasRepeatedDisjointUnion →
        ∀ (v : Fin n) (U : Finset (Fin n)), U ⊆ Finset.univ.erase v →
          let H := G.filter (fun E => v ∉ E)
          let m := (n - 1).choose (t - 1) - (G.filter (fun E => v ∈ E)).card
          (2 * t - 1) * m ≤ 2 * t * H.card →
          (U.card : ℝ) ≤ (n : ℝ) / (50 * (t : ℝ) ^ (4 * t + 3)) →
          ((K t : ℕ) : ℝ) * (U.card : ℝ) ^ (t - 1) ≤ (m : ℝ) →
          (∀ S : Finset (Fin n), S.card = t - 1 →
            ((Finset.univ.filter (fun x => x ∉ S ∧ insert x S ∈ H)) \ U).card ≤ 1) →
          (m : ℝ) ≤ (n : ℝ) * Real.log n

theorem stability_of_star_size : H1 → H2 → H3 →
    ∀ t : ℕ, 4 ≤ t → ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      ∀ F : Finset (Finset (Fin n)), F.IsUniform t → ¬ F.HasRepeatedDisjointUnion →
        (n - 1).choose (t - 1) ≤ F.card → ∃ v : Fin n,
          ((((n - 1).choose (t - 1) - (F.filter fun E => v ∈ E).card : ℕ)) : ℝ) ≤
            δ * ((n - 1).choose (t - 1) : ℝ) := by
  intro hdelete halign hdeficit t ht δ hδ
  obtain ⟨K, hK, hdeficit⟩ := hdeficit
  have hKreal : (0 : ℝ) < K t := by exact_mod_cast hK t ht
  obtain ⟨γ, hγ, hscales⟩ := stability_scales ht hδ hKreal
  obtain ⟨ε, hε, halign⟩ := halign t ht γ hγ
  let η := min γ ε
  have hη : 0 < η := lt_min hγ hε
  have hηγ : η ≤ γ := min_le_left _ _
  have hηε : η ≤ ε := min_le_right _ _
  filter_upwards [hdelete t ht η hη, halign, hdeficit t ht, hscales] with n hDel hAlign hDef hScale
  intro F hF hfree hLarge
  let S := (n - 1).choose (t - 1)
  obtain ⟨G, hGF, hGunif, hGfree, hGsize, hGlocal⟩ := hDel F hF hfree hLarge
  change (1 - η) * (S : ℝ) ≤ (G.card : ℝ) at hGsize
  have hSnonneg : (0 : ℝ) ≤ S := by positivity
  have hGsize' : (1 - ε) * (S : ℝ) ≤ (G.card : ℝ) :=
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hηε 1) hSnonneg).trans hGsize
  obtain ⟨v, W, hWlarge, hWalign⟩ := hAlign G hGunif hGfree hGsize' hGlocal
  let U := Finset.univ.erase v \ W
  let H := G.filter fun E => v ∉ E
  let d := (G.filter fun E => v ∈ E).card
  let m := S - d
  have hdS : d ≤ S := degree_le_star (by omega) hGunif v
  have hdm : (d : ℝ) + (m : ℝ) = (S : ℝ) := by
    exact_mod_cast (show d + m = S by dsimp only [m]; omega)
  have hdH : (d : ℝ) + (H.card : ℝ) = (G.card : ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := G) (fun E => v ∈ E))
  have hUcover : (U.card : ℝ) ≤ (n : ℝ) - (W.card : ℝ) := by
    have hWcard : W.card ≤ n := by simpa using Finset.card_le_univ W
    rw [← Nat.cast_sub hWcard]
    exact_mod_cast (show U.card ≤ n - W.card by simpa [U] using exceptional_card_le v W)
  have hnear : (m : ℝ) ≤ δ * (S : ℝ) := by
    by_contra! hm
    obtain ⟨hu, huPow, hLoss, hStrict⟩ :=
      hScale (ε := γ) le_rfl (by positivity) (hUcover.trans hWlarge) hm
    have htrimLoss : η * (S : ℝ) ≤ (m : ℝ) / (2 * (t : ℝ)) :=
      (mul_le_mul_of_nonneg_right hηγ hSnonneg).trans hLoss
    have htpos : 0 < 2 * (t : ℝ) := by positivity
    have hscaledLoss := (le_div_iff₀ htpos).mp htrimLoss
    have hmass : (m : ℝ) ≤ (H.card : ℝ) + η * (S : ℝ) := by
      nlinarith only [hGsize, hdm, hdH]
    have hscaledMass := mul_le_mul_of_nonneg_left hmass htpos.le
    have hmassReal : (2 * (t : ℝ) - 1) * (m : ℝ) ≤ 2 * (t : ℝ) * (H.card : ℝ) := by
      nlinarith only [hscaledLoss, hscaledMass]
    have hmassNat : (2 * t - 1) * m ≤ 2 * t * H.card := by
      have hcast : (((2 * t - 1) * m : ℕ) : ℝ) ≤ ((2 * t * H.card : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub (show 1 ≤ 2 * t by omega)]
        exact hmassReal
      exact_mod_cast hcast
    have hlog : (m : ℝ) ≤ (n : ℝ) * Real.log n :=
      hDef G hGunif hGfree v U Finset.sdiff_subset hmassNat hu huPow
        (outside_neighbors_card_le_one hWalign)
    exact (not_lt_of_ge hlog) hStrict
  refine ⟨v, ?_⟩
  have hdegree : d ≤ (F.filter fun E => v ∈ E).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ hGF)
  have hdef : S - (F.filter fun E => v ∈ E).card ≤ m := Nat.sub_le_sub_left hdegree S
  exact (show ((S - (F.filter fun E => v ∈ E).card : ℕ) : ℝ) ≤ (m : ℝ) by
    exact_mod_cast hdef).trans hnear

theorem main : H1 → H2 → H3 → OMA_NearStar.H1 := by
  intro hdelete halign hdeficit t ht a ha
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  have hstable := stability_of_star_size hdelete halign hdeficit
    t ht (1 / (a : ℝ)) (one_div_pos.mpr haR)
  filter_upwards [hstable] with n hn
  intro F hF hfree hLarge
  obtain ⟨v,hv⟩ := hn F hF hfree hLarge
  refine ⟨v, ?_⟩
  dsimp only
  rw [missing_card v hF]
  have hm := (le_div_iff₀ haR).mp
    (show (((n - 1).choose (t - 1) - (F.filter fun E => v ∈ E).card : ℕ) : ℝ) ≤
      (((n - 1).choose (t - 1) : ℕ) : ℝ) / (a : ℝ) by
        simpa [div_eq_mul_inv, mul_comm] using hv)
  exact_mod_cast (by simpa only [mul_comm] using hm :
    (a : ℝ) * (((n - 1).choose (t - 1) - (F.filter fun E => v ∈ E).card : ℕ) : ℝ) ≤
      ((n - 1).choose (t - 1) : ℝ))

end OMA_Stab

end StabSec

section LocalStarSec

/-!
# Local starification for RDU-free uniform hypergraphs
-/

namespace OMA_LocalStar

open Finset Filter

section Helpers

variable {n : ℕ}

lemma card_supersets_le (k : ℕ) (T : Finset (Fin n)) :
    ((univ.powersetCard k).filter (fun S : Finset (Fin n) => T ⊆ S)).card ≤ n ^ (k - T.card) := by
  classical
  calc
    ((univ.powersetCard k).filter (fun S : Finset (Fin n) => T ⊆ S)).card
        ≤ (univ.powersetCard (k - T.card) : Finset (Finset (Fin n))).card := by
      apply Finset.card_le_card_of_injOn (fun S => S \ T)
      · intro S hS
        simp only [mem_coe, mem_filter, mem_powersetCard] at hS ⊢
        exact ⟨subset_univ _, by rw [card_sdiff_of_subset hS.2, hS.1.2]⟩
      · intro S₁ hS₁ S₂ hS₂ h
        simp only [mem_coe, mem_filter] at hS₁ hS₂
        dsimp only at h
        rw [← sdiff_union_of_subset hS₁.2, ← sdiff_union_of_subset hS₂.2, h]
    _ = n.choose (k - T.card) := by simp
    _ ≤ n ^ (k - T.card) := Nat.choose_le_pow _ _

lemma card_biUnion_ge_sub_inter {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset β) (f : β → Finset α) :
    ∑ x ∈ s, (f x).card ≤
      (s.biUnion f).card + ∑ x ∈ s, ∑ y ∈ s.erase x, (f x ∩ f y).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.biUnion_insert, Finset.sum_insert ha, Finset.erase_insert ha]
    have hunion := Finset.card_union_add_card_inter (f a) (s.biUnion f)
    have hinter : (f a ∩ s.biUnion f).card ≤ ∑ y ∈ s, (f a ∩ f y).card := by
      have hsub : f a ∩ s.biUnion f ⊆ s.biUnion (fun y => f a ∩ f y) := by
        intro z hz
        rw [mem_inter, mem_biUnion] at hz
        obtain ⟨hza, y, hy, hzy⟩ := hz
        exact mem_biUnion.mpr ⟨y, hy, mem_inter.mpr ⟨hza, hzy⟩⟩
      exact (card_le_card hsub).trans card_biUnion_le
    have hsum_le : ∑ x ∈ s, ∑ y ∈ s.erase x, (f x ∩ f y).card ≤
        ∑ x ∈ s, ∑ y ∈ (insert a s).erase x, (f x ∩ f y).card := by
      apply Finset.sum_le_sum
      intro x hx
      apply Finset.sum_le_sum_of_subset
      intro y hy
      rw [mem_erase] at hy ⊢
      exact ⟨hy.1, mem_insert_of_mem hy.2⟩
    omega

def commonLink (F : Finset (Finset (Fin n))) (t : ℕ) (x y : Fin n) : Finset (Finset (Fin n)) :=
  (univ.powersetCard (t - 1)).filter fun S =>
    x ∉ S ∧ y ∉ S ∧ insert x S ∈ F ∧ insert y S ∈ F

lemma commonLink_subset (F : Finset (Finset (Fin n))) (t : ℕ) (x y : Fin n) :
    commonLink F t x y ⊆ univ.powersetCard (t - 1) :=
  filter_subset _ _

lemma commonLink_intersecting {F : Finset (Finset (Fin n))} {t : ℕ} (ht : 4 ≤ t)
    (hfree : ¬ F.HasRepeatedDisjointUnion) {x y : Fin n} (hxy : x ≠ y) :
    (commonLink F t x y : Set (Finset (Fin n))).Intersecting := by
  intro S₁ hS₁ S₂ hS₂ hdisj
  simp only [mem_coe, commonLink, mem_filter, mem_powersetCard] at hS₁ hS₂
  obtain ⟨⟨_, hS₁c⟩, hx₁, hy₁, hxS₁, hyS₁⟩ := hS₁
  obtain ⟨⟨_, hS₂c⟩, hx₂, hy₂, hxS₂, hyS₂⟩ := hS₂
  have hAB : Disjoint (insert x S₁) (insert y S₂) := by
    rw [disjoint_insert_left, disjoint_insert_right]
    refine ⟨?_, ?_, ?_⟩
    · simp [hxy, hx₂]
    · exact hy₁
    · exact hdisj
  have hCD : Disjoint (insert y S₁) (insert x S₂) := by
    rw [disjoint_insert_left, disjoint_insert_right]
    refine ⟨?_, ?_, ?_⟩
    · simp [hxy.symm, hy₂]
    · exact hx₁
    · exact hdisj
  have hunion : insert x S₁ ∪ insert y S₂ = insert y S₁ ∪ insert x S₂ := by
    ext z
    simp only [mem_union, mem_insert]
    tauto
  obtain ⟨u, hu⟩ : S₁.Nonempty := card_pos.mp (by omega)
  have huS₂ : u ∉ S₂ := disjoint_left.mp hdisj hu
  have hux : u ≠ x := fun h => hx₁ (h ▸ hu)
  have huy : u ≠ y := fun h => hy₁ (h ▸ hu)
  have hneAB : insert x S₁ ≠ insert y S₂ := fun h =>
    (by simp [hxy, hx₂] : x ∉ insert y S₂) (h ▸ mem_insert_self x S₁)
  have hneCD : insert y S₁ ≠ insert x S₂ := fun h =>
    (by simp [hxy.symm, hy₂] : y ∉ insert x S₂) (h ▸ mem_insert_self y S₁)
  have hneAC : insert x S₁ ≠ insert y S₁ := fun h =>
    (by simp [hxy, hx₁] : x ∉ insert y S₁) (h ▸ mem_insert_self x S₁)
  have hneAD : insert x S₁ ≠ insert x S₂ := fun h =>
    (by simp [hux, huS₂] : u ∉ insert x S₂) (h ▸ mem_insert_of_mem hu)
  have hneBC : insert y S₂ ≠ insert y S₁ := fun h =>
    (by simp [huy, huS₂] : u ∉ insert y S₂) (h.symm ▸ mem_insert_of_mem hu)
  have hneBD : insert y S₂ ≠ insert x S₂ := fun h =>
    (by simp [hxy.symm, hy₂] : y ∉ insert x S₂) (h ▸ mem_insert_self y S₂)
  exact hfree ⟨insert x S₁, hxS₁, insert y S₂, hyS₂, insert y S₁, hyS₁, insert x S₂, hxS₂,
    hAB, hCD, hunion, hneAB, hneCD, hneAC, hneAD, hneBC, hneBD⟩

lemma nonstar_card_le {k : ℕ} {L : Finset (Finset (Fin n))}
    (hL : L ⊆ univ.powersetCard k) (hint : (L : Set (Finset (Fin n))).Intersecting)
    (hns : ¬ ∃ v : Fin n, ∀ S ∈ L, v ∈ S) :
    L.card ≤ k ^ 2 * n ^ (k - 2) := by
  classical
  rcases L.eq_empty_or_nonempty with rfl | ⟨S₀, hS₀⟩
  · simp
  have hmiss : ∀ u : Fin n, ∃ S ∈ L, u ∉ S := by
    intro u
    by_contra h
    exact hns ⟨u, fun S hS => by by_contra hu; exact h ⟨S, hS, hu⟩⟩
  choose f hfL hfnot using hmiss
  have hsub : L ⊆ S₀.biUnion fun u => (f u).biUnion fun v =>
      (univ.powersetCard k).filter fun S => ({u, v} : Finset (Fin n)) ⊆ S := by
    intro S hS
    have h1 : ¬ Disjoint S S₀ := hint hS hS₀
    rw [Finset.not_disjoint_iff] at h1
    obtain ⟨u, huS, huS₀⟩ := h1
    have h2 : ¬ Disjoint S (f u) := hint hS (hfL u)
    rw [Finset.not_disjoint_iff] at h2
    obtain ⟨v, hvS, hvfu⟩ := h2
    refine mem_biUnion.mpr ⟨u, huS₀, mem_biUnion.mpr ⟨v, hvfu, mem_filter.mpr ⟨hL hS, ?_⟩⟩⟩
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact huS
    · rw [mem_singleton.mp hz]; exact hvS
  have hS₀c : S₀.card = k := (mem_powersetCard.mp (hL hS₀)).2
  calc
    L.card ≤ (S₀.biUnion fun u => (f u).biUnion fun v =>
        (univ.powersetCard k).filter fun S => ({u, v} : Finset (Fin n)) ⊆ S).card :=
      card_le_card hsub
    _ ≤ ∑ u ∈ S₀, ((f u).biUnion fun v =>
        (univ.powersetCard k).filter fun S => ({u, v} : Finset (Fin n)) ⊆ S).card :=
      card_biUnion_le
    _ ≤ ∑ u ∈ S₀, ∑ v ∈ f u,
        ((univ.powersetCard k).filter fun S => ({u, v} : Finset (Fin n)) ⊆ S).card := by
      apply Finset.sum_le_sum; intro u _; exact card_biUnion_le
    _ ≤ ∑ u ∈ S₀, ∑ _v ∈ f u, n ^ (k - 2) := by
      apply Finset.sum_le_sum
      intro u _
      apply Finset.sum_le_sum
      intro v hv
      have huv : u ≠ v := fun h => hfnot u (h ▸ hv)
      have hc : ({u, v} : Finset (Fin n)).card = 2 := card_pair huv
      simpa [hc] using card_supersets_le k ({u, v} : Finset (Fin n))
    _ = ∑ u ∈ S₀, (f u).card * n ^ (k - 2) := by simp
    _ = ∑ _u ∈ S₀, k * n ^ (k - 2) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [(mem_powersetCard.mp (hL (hfL u))).2]
    _ = k ^ 2 * n ^ (k - 2) := by
      rw [Finset.sum_const, hS₀c, smul_eq_mul, pow_two, mul_assoc]

lemma no_two_cover_card_le {k : ℕ} {L : Finset (Finset (Fin n))}
    (hL : L ⊆ univ.powersetCard k) (hint : (L : Set (Finset (Fin n))).Intersecting)
    (hnc : ¬ ∃ a b : Fin n, ∀ S ∈ L, a ∈ S ∨ b ∈ S) :
    L.card ≤ k ^ 3 * n ^ (k - 3) := by
  classical
  rcases L.eq_empty_or_nonempty with rfl | ⟨S₀, hS₀⟩
  · simp
  have hmiss2 : ∀ a b : Fin n, ∃ S ∈ L, a ∉ S ∧ b ∉ S := by
    intro a b
    by_contra h
    refine hnc ⟨a, b, fun S hS => ?_⟩
    by_contra hab
    exact h ⟨S, hS, fun ha => hab (Or.inl ha), fun hb => hab (Or.inr hb)⟩
  choose g hgL hgA hgB using hmiss2
  have hsub : L ⊆ S₀.biUnion fun u => (g u u).biUnion fun v => (g u v).biUnion fun w =>
      (univ.powersetCard k).filter fun S => ({u, v, w} : Finset (Fin n)) ⊆ S := by
    intro S hS
    obtain ⟨u, huS, huS₀⟩ := Finset.not_disjoint_iff.mp (hint hS hS₀)
    obtain ⟨v, hvS, hvgu⟩ := Finset.not_disjoint_iff.mp (hint hS (hgL u u))
    obtain ⟨w, hwS, hwguv⟩ := Finset.not_disjoint_iff.mp (hint hS (hgL u v))
    refine mem_biUnion.mpr ⟨u, huS₀, mem_biUnion.mpr ⟨v, hvgu, mem_biUnion.mpr ⟨w, hwguv,
      mem_filter.mpr ⟨hL hS, ?_⟩⟩⟩⟩
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact huS
    · rcases mem_insert.mp hz with rfl | hz
      · exact hvS
      · rw [mem_singleton.mp hz]; exact hwS
  have hS₀c : S₀.card = k := (mem_powersetCard.mp (hL hS₀)).2
  calc
    L.card ≤ (S₀.biUnion fun u => (g u u).biUnion fun v => (g u v).biUnion fun w =>
        (univ.powersetCard k).filter fun S => ({u, v, w} : Finset (Fin n)) ⊆ S).card :=
      card_le_card hsub
    _ ≤ ∑ u ∈ S₀, ∑ v ∈ g u u, ∑ w ∈ g u v,
        ((univ.powersetCard k).filter fun S => ({u, v, w} : Finset (Fin n)) ⊆ S).card := by
      refine card_biUnion_le.trans (Finset.sum_le_sum fun u _ => ?_)
      refine card_biUnion_le.trans (Finset.sum_le_sum fun v _ => card_biUnion_le)
    _ ≤ ∑ u ∈ S₀, ∑ v ∈ g u u, ∑ _w ∈ g u v, n ^ (k - 3) := by
      apply Finset.sum_le_sum; intro u _
      apply Finset.sum_le_sum; intro v hv
      apply Finset.sum_le_sum; intro w hw
      have huv : u ≠ v := fun h => hgA u u (h ▸ hv)
      have huw : u ≠ w := fun h => hgA u v (h ▸ hw)
      have hvw : v ≠ w := fun h => hgB u v (h ▸ hw)
      have hc : ({u, v, w} : Finset (Fin n)).card = 3 := by
        rw [card_insert_of_notMem, card_pair hvw]
        simp [huv, huw]
      simpa [hc] using card_supersets_le k ({u, v, w} : Finset (Fin n))
    _ = ∑ _u ∈ S₀, k * (k * n ^ (k - 3)) := by
      apply Finset.sum_congr rfl; intro u _
      calc
        ∑ v ∈ g u u, ∑ _w ∈ g u v, n ^ (k - 3)
            = ∑ v ∈ g u u, (g u v).card * n ^ (k - 3) := by simp
        _ = ∑ _v ∈ g u u, k * n ^ (k - 3) := by
          apply Finset.sum_congr rfl; intro v _
          rw [(mem_powersetCard.mp (hL (hgL u v))).2]
        _ = (g u u).card * (k * n ^ (k - 3)) := by simp
        _ = k * (k * n ^ (k - 3)) := by rw [(mem_powersetCard.mp (hL (hgL u u))).2]
    _ = k ^ 3 * n ^ (k - 3) := by
      rw [Finset.sum_const, hS₀c, smul_eq_mul]; ring

def IsCoveredTriangle (L : Finset (Finset (Fin n))) (k : ℕ) (δ : ℝ) : Prop :=
  ∃ a b w : Fin n, a ≠ b ∧ a ≠ w ∧ b ≠ w ∧
    (∀ S ∈ L, ({a, b} : Finset (Fin n)) ⊆ S ∨ ({a, w} : Finset (Fin n)) ⊆ S ∨
      ({b, w} : Finset (Fin n)) ⊆ S) ∧
    δ * (n : ℝ) ^ (k - 2) < ((L.filter fun S => ({a, b} : Finset (Fin n)) ⊆ S).card : ℝ) ∧
    δ * (n : ℝ) ^ (k - 2) < ((L.filter fun S => ({a, w} : Finset (Fin n)) ⊆ S).card : ℝ) ∧
    δ * (n : ℝ) ^ (k - 2) < ((L.filter fun S => ({b, w} : Finset (Fin n)) ⊆ S).card : ℝ)

lemma intersecting_dichotomy {k : ℕ} {δ : ℝ} (hk : 3 ≤ k) (hδ : 0 < δ)
    (hnδ : (k : ℝ) ^ 3 ≤ δ * (n : ℝ)) {L : Finset (Finset (Fin n))}
    (hL : L ⊆ univ.powersetCard k) (hint : (L : Set (Finset (Fin n))).Intersecting) :
    (∃ v : Fin n, ((L.filter fun S => v ∉ S).card : ℝ) ≤ δ * (n : ℝ) ^ (k - 2)) ∨
      IsCoveredTriangle L k δ := by
  classical
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hnpos : (0 : ℝ) < n := by
    have h1 : (0 : ℝ) < δ * (n : ℝ) := lt_of_lt_of_le (pow_pos hkpos 3) hnδ
    nlinarith
  have hnNat : 0 < n := by exact_mod_cast hnpos
  by_cases hstar : ∃ v : Fin n, ((L.filter fun S => v ∉ S).card : ℝ) ≤ δ * (n : ℝ) ^ (k - 2)
  · exact Or.inl hstar
  right
  have hall : ∀ v : Fin n, δ * (n : ℝ) ^ (k - 2) < ((L.filter fun S => v ∉ S).card : ℝ) := by
    intro v
    by_contra hv
    exact hstar ⟨v, not_lt.mp hv⟩
  have hpow : (n : ℝ) ^ (k - 2) = (n : ℝ) * (n : ℝ) ^ (k - 3) := by
    rw [← pow_succ', show k - 3 + 1 = k - 2 by omega]
  have hk3 : ((k ^ 3 * n ^ (k - 3) : ℕ) : ℝ) ≤ δ * (n : ℝ) ^ (k - 2) := by
    push_cast
    rw [hpow]
    have hnonneg : (0 : ℝ) ≤ (n : ℝ) ^ (k - 3) := by positivity
    nlinarith
  have hLbig : δ * (n : ℝ) ^ (k - 2) < (L.card : ℝ) := by
    have h0 := hall ⟨0, hnNat⟩
    have hle : ((L.filter fun S => (⟨0, hnNat⟩ : Fin n) ∉ S).card : ℝ) ≤ (L.card : ℝ) := by
      exact_mod_cast card_le_card (filter_subset _ _)
    exact h0.trans_le hle
  have hcov : ∃ a b : Fin n, ∀ S ∈ L, a ∈ S ∨ b ∈ S := by
    by_contra hnc
    have hbd : (L.card : ℝ) ≤ ((k ^ 3 * n ^ (k - 3) : ℕ) : ℝ) := by
      exact_mod_cast no_two_cover_card_le hL hint hnc
    linarith
  obtain ⟨a, b, hab_cov⟩ := hcov
  have hab : a ≠ b := by
    rintro rfl
    have hempty : L.filter (fun S => a ∉ S) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro S hS
      obtain ⟨hSL, haS⟩ := mem_filter.mp hS
      rcases hab_cov S hSL with h | h <;> exact haS h
    have h0 := hall a
    rw [hempty, card_empty, Nat.cast_zero] at h0
    have hpos : (0 : ℝ) < δ * (n : ℝ) ^ (k - 2) := mul_pos hδ (pow_pos hnpos _)
    linarith
  let A := L.filter fun S => b ∉ S
  let B := L.filter fun S => a ∉ S
  have hAcard : δ * (n : ℝ) ^ (k - 2) < (A.card : ℝ) := hall b
  have hBcard : δ * (n : ℝ) ^ (k - 2) < (B.card : ℝ) := hall a
  have hBne : B.Nonempty := by
    rw [← card_pos]
    have hpos : (0 : ℝ) < (B.card : ℝ) := (mul_pos hδ (pow_pos hnpos _)).trans hBcard
    exact_mod_cast hpos
  obtain ⟨SB, hSB⟩ := hBne
  have hSBL : SB ∈ L := (mem_filter.mp hSB).1
  have haSB : a ∉ SB := (mem_filter.mp hSB).2
  have hbSB : b ∈ SB := (hab_cov SB hSBL).resolve_left haSB
  have hA_hit : A ⊆ (SB.erase b).biUnion fun w => A.filter fun S => w ∈ S := by
    intro S hS
    obtain ⟨hSL, hbS⟩ := mem_filter.mp hS
    obtain ⟨w, hwS, hwSB⟩ := Finset.not_disjoint_iff.mp (hint hSL hSBL)
    have hwb : w ≠ b := fun h => hbS (h ▸ hwS)
    exact mem_biUnion.mpr ⟨w, mem_erase.mpr ⟨hwb, hwSB⟩, mem_filter.mpr ⟨hS, hwS⟩⟩
  have hAsum : A.card ≤ ∑ w ∈ SB.erase b, (A.filter fun S => w ∈ S).card :=
    (card_le_card hA_hit).trans card_biUnion_le
  have hSBec : (SB.erase b).card = k - 1 := by
    rw [card_erase_of_mem hbSB, (mem_powersetCard.mp (hL hSBL)).2]
  have hSBene : (SB.erase b).Nonempty := card_pos.mp (by omega)
  obtain ⟨w, hwSBe, hwmax⟩ := Finset.exists_max_image (SB.erase b)
    (fun w => (A.filter fun S => w ∈ S).card) hSBene
  have hAw_big : δ * (n : ℝ) ^ (k - 2) < (k : ℝ) * ((A.filter fun S => w ∈ S).card : ℝ) := by
    have hle1 : A.card ≤ (SB.erase b).card * (A.filter fun S => w ∈ S).card := by
      calc
        A.card ≤ ∑ u ∈ SB.erase b, (A.filter fun S => u ∈ S).card := hAsum
        _ ≤ ∑ _u ∈ SB.erase b, (A.filter fun S => w ∈ S).card :=
          Finset.sum_le_sum fun u hu => hwmax u hu
        _ = _ := by simp
    have hle2 : A.card ≤ k * (A.filter fun S => w ∈ S).card :=
      hle1.trans (Nat.mul_le_mul_right _ (by omega))
    have hleR : (A.card : ℝ) ≤ (k : ℝ) * ((A.filter fun S => w ∈ S).card : ℝ) := by
      exact_mod_cast hle2
    linarith
  have hwb : w ≠ b := (mem_erase.mp hwSBe).1
  have hwSB : w ∈ SB := (mem_erase.mp hwSBe).2
  have hwa : w ≠ a := fun h => haSB (h ▸ hwSB)
  have hBw : ∀ S ∈ B, w ∈ S := by
    intro S₁ hS₁
    by_contra hwS₁
    have hS₁L : S₁ ∈ L := (mem_filter.mp hS₁).1
    have haS₁ : a ∉ S₁ := (mem_filter.mp hS₁).2
    have hbS₁ : b ∈ S₁ := (hab_cov S₁ hS₁L).resolve_left haS₁
    have hsub : A.filter (fun S => w ∈ S) ⊆ (S₁.erase b).biUnion fun u =>
        (univ.powersetCard k).filter fun S => ({a, w, u} : Finset (Fin n)) ⊆ S := by
      intro S hS
      obtain ⟨hSA, hwS⟩ := mem_filter.mp hS
      obtain ⟨hSL, hbS⟩ := mem_filter.mp hSA
      have haS : a ∈ S := (hab_cov S hSL).resolve_right hbS
      obtain ⟨u, huS, huS₁⟩ := Finset.not_disjoint_iff.mp (hint hSL hS₁L)
      have hub : u ≠ b := fun h => hbS (h ▸ huS)
      refine mem_biUnion.mpr ⟨u, mem_erase.mpr ⟨hub, huS₁⟩, mem_filter.mpr ⟨hL hSL, ?_⟩⟩
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact haS
      · rcases mem_insert.mp hz with rfl | hz
        · exact hwS
        · rw [mem_singleton.mp hz]; exact huS
    have hAw_le : (A.filter fun S => w ∈ S).card ≤ k * n ^ (k - 3) := by
      calc
        (A.filter fun S => w ∈ S).card
            ≤ ∑ u ∈ S₁.erase b,
                ((univ.powersetCard k).filter fun S => ({a, w, u} : Finset (Fin n)) ⊆ S).card :=
          (card_le_card hsub).trans card_biUnion_le
        _ ≤ ∑ _u ∈ S₁.erase b, n ^ (k - 3) := by
          apply Finset.sum_le_sum
          intro u hu
          have huS₁ : u ∈ S₁ := (mem_erase.mp hu).2
          have hua : a ≠ u := fun h => haS₁ (h ▸ huS₁)
          have huw : w ≠ u := fun h => hwS₁ (h ▸ huS₁)
          have hc : ({a, w, u} : Finset (Fin n)).card = 3 := by
            rw [card_insert_of_notMem, card_pair huw]
            simp [hwa.symm, hua]
          simpa [hc] using card_supersets_le k ({a, w, u} : Finset (Fin n))
        _ = (S₁.erase b).card * n ^ (k - 3) := by simp
        _ ≤ k * n ^ (k - 3) := by
          apply Nat.mul_le_mul_right
          rw [card_erase_of_mem hbS₁, (mem_powersetCard.mp (hL hS₁L)).2]
          omega
    have hAw_leR : (k : ℝ) * ((A.filter fun S => w ∈ S).card : ℝ) ≤
        ((k ^ 3 * n ^ (k - 3) : ℕ) : ℝ) := by
      have hnat : k * (A.filter fun S => w ∈ S).card ≤ k ^ 3 * n ^ (k - 3) := by
        calc
          k * (A.filter fun S => w ∈ S).card ≤ k * (k * n ^ (k - 3)) :=
            Nat.mul_le_mul_left k hAw_le
          _ = k ^ 2 * n ^ (k - 3) := by ring
          _ ≤ k ^ 3 * n ^ (k - 3) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
      exact_mod_cast hnat
    linarith
  have hAw : ∀ S ∈ A, w ∈ S := by
    intro S₂ hS₂
    by_contra hwS₂
    have hS₂L : S₂ ∈ L := (mem_filter.mp hS₂).1
    have hbS₂ : b ∉ S₂ := (mem_filter.mp hS₂).2
    have haS₂ : a ∈ S₂ := (hab_cov S₂ hS₂L).resolve_right hbS₂
    have hsub : B ⊆ (S₂.erase a).biUnion fun u =>
        (univ.powersetCard k).filter fun S => ({b, w, u} : Finset (Fin n)) ⊆ S := by
      intro S hS
      obtain ⟨hSL, haS⟩ := mem_filter.mp hS
      have hbS : b ∈ S := (hab_cov S hSL).resolve_left haS
      have hwS : w ∈ S := hBw S hS
      obtain ⟨u, huS, huS₂⟩ := Finset.not_disjoint_iff.mp (hint hSL hS₂L)
      have hua : u ≠ a := fun h => haS (h ▸ huS)
      refine mem_biUnion.mpr ⟨u, mem_erase.mpr ⟨hua, huS₂⟩, mem_filter.mpr ⟨hL hSL, ?_⟩⟩
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact hbS
      · rcases mem_insert.mp hz with rfl | hz
        · exact hwS
        · rw [mem_singleton.mp hz]; exact huS
    have hB_le : B.card ≤ k ^ 3 * n ^ (k - 3) := by
      calc
        B.card ≤ ∑ u ∈ S₂.erase a,
            ((univ.powersetCard k).filter fun S => ({b, w, u} : Finset (Fin n)) ⊆ S).card :=
          (card_le_card hsub).trans card_biUnion_le
        _ ≤ ∑ _u ∈ S₂.erase a, n ^ (k - 3) := by
          apply Finset.sum_le_sum
          intro u hu
          have huS₂ : u ∈ S₂ := (mem_erase.mp hu).2
          have hub : b ≠ u := fun h => hbS₂ (h ▸ huS₂)
          have huw : w ≠ u := fun h => hwS₂ (h ▸ huS₂)
          have hc : ({b, w, u} : Finset (Fin n)).card = 3 := by
            rw [card_insert_of_notMem, card_pair huw]
            simp [hwb.symm, hub]
          simpa [hc] using card_supersets_le k ({b, w, u} : Finset (Fin n))
        _ = (S₂.erase a).card * n ^ (k - 3) := by simp
        _ ≤ k ^ 3 * n ^ (k - 3) := by
          apply Nat.mul_le_mul_right
          rw [card_erase_of_mem haS₂, (mem_powersetCard.mp (hL hS₂L)).2]
          have h1 : k - 1 ≤ k := by omega
          have h2 : k ≤ k ^ 3 := Nat.le_self_pow (by omega) k
          omega
    have hB_leR : (B.card : ℝ) ≤ ((k ^ 3 * n ^ (k - 3) : ℕ) : ℝ) := by exact_mod_cast hB_le
    linarith
  refine ⟨a, b, w, hab, hwa.symm, hwb.symm, ?_, ?_, ?_, ?_⟩
  · intro S hSL
    by_cases haS : a ∈ S
    · by_cases hbS : b ∈ S
      · left; intro z hz; rcases mem_insert.mp hz with rfl | hz
        · exact haS
        · rw [mem_singleton.mp hz]; exact hbS
      · right; left
        have hwS : w ∈ S := hAw S (mem_filter.mpr ⟨hSL, hbS⟩)
        intro z hz; rcases mem_insert.mp hz with rfl | hz
        · exact haS
        · rw [mem_singleton.mp hz]; exact hwS
    · right; right
      have hbS : b ∈ S := (hab_cov S hSL).resolve_left haS
      have hwS : w ∈ S := hBw S (mem_filter.mpr ⟨hSL, haS⟩)
      intro z hz; rcases mem_insert.mp hz with rfl | hz
      · exact hbS
      · rw [mem_singleton.mp hz]; exact hwS
  · have hsub : L.filter (fun S => w ∉ S) ⊆ L.filter fun S => ({a, b} : Finset (Fin n)) ⊆ S := by
      intro S hS
      obtain ⟨hSL, hwS⟩ := mem_filter.mp hS
      have haS : a ∈ S := by by_contra ha; exact hwS (hBw S (mem_filter.mpr ⟨hSL, ha⟩))
      have hbS : b ∈ S := by by_contra hb; exact hwS (hAw S (mem_filter.mpr ⟨hSL, hb⟩))
      refine mem_filter.mpr ⟨hSL, fun z hz => ?_⟩
      rcases mem_insert.mp hz with rfl | hz
      · exact haS
      · rw [mem_singleton.mp hz]; exact hbS
    exact (hall w).trans_le (by exact_mod_cast card_le_card hsub)
  · have hsub : A ⊆ L.filter fun S => ({a, w} : Finset (Fin n)) ⊆ S := by
      intro S hS
      obtain ⟨hSL, hbS⟩ := mem_filter.mp hS
      have haS : a ∈ S := (hab_cov S hSL).resolve_right hbS
      have hwS : w ∈ S := hAw S hS
      refine mem_filter.mpr ⟨hSL, fun z hz => ?_⟩
      rcases mem_insert.mp hz with rfl | hz
      · exact haS
      · rw [mem_singleton.mp hz]; exact hwS
    exact hAcard.trans_le (by exact_mod_cast card_le_card hsub)
  · have hsub : B ⊆ L.filter fun S => ({b, w} : Finset (Fin n)) ⊆ S := by
      intro S hS
      obtain ⟨hSL, haS⟩ := mem_filter.mp hS
      have hbS : b ∈ S := (hab_cov S hSL).resolve_left haS
      have hwS : w ∈ S := hBw S hS
      refine mem_filter.mpr ⟨hSL, fun z hz => ?_⟩
      rcases mem_insert.mp hz with rfl | hz
      · exact hbS
      · rw [mem_singleton.mp hz]; exact hwS
    exact hBcard.trans_le (by exact_mod_cast card_le_card hsub)

def tripleLink (F : Finset (Finset (Fin n))) (t : ℕ) (Q : Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  (univ.powersetCard (t - 3)).filter fun R => Disjoint Q R ∧ Q ∪ R ∈ F

lemma tripleLink_inter_intersecting {F : Finset (Finset (Fin n))} {t : ℕ} (ht : 4 ≤ t)
    (hfree : ¬ F.HasRepeatedDisjointUnion) {Q₁ Q₂ : Finset (Fin n)}
    (hQ₁ : Q₁.card = 3) (_hQ₂ : Q₂.card = 3) (hQdisj : Disjoint Q₁ Q₂) :
    ((tripleLink F t Q₁ ∩ tripleLink F t Q₂ : Finset (Finset (Fin n))) :
      Set (Finset (Fin n))).Intersecting := by
  intro R₁ hR₁ R₂ hR₂ hRdisj
  simp only [mem_coe, mem_inter, tripleLink, mem_filter, mem_powersetCard] at hR₁ hR₂
  obtain ⟨⟨⟨_, hR₁c⟩, hd₁₁, h₁₁⟩, ⟨_, hd₂₁, h₂₁⟩⟩ := hR₁
  obtain ⟨⟨⟨_, hR₂c⟩, hd₁₂, h₁₂⟩, ⟨_, hd₂₂, h₂₂⟩⟩ := hR₂
  have hAB : Disjoint (Q₁ ∪ R₁) (Q₂ ∪ R₂) := by
    rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    exact ⟨⟨hQdisj, hd₁₂⟩, ⟨hd₂₁.symm, hRdisj⟩⟩
  have hCD : Disjoint (Q₁ ∪ R₂) (Q₂ ∪ R₁) := by
    rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    exact ⟨⟨hQdisj, hd₁₁⟩, ⟨hd₂₂.symm, hRdisj.symm⟩⟩
  have hunion : (Q₁ ∪ R₁) ∪ (Q₂ ∪ R₂) = (Q₁ ∪ R₂) ∪ (Q₂ ∪ R₁) := by
    ext z; simp only [mem_union]; tauto
  obtain ⟨q₁, hq₁⟩ : Q₁.Nonempty := card_pos.mp (by omega)
  obtain ⟨r₁, hr₁⟩ : R₁.Nonempty := card_pos.mp (by omega)
  have hq₁Q₂ : q₁ ∉ Q₂ := disjoint_left.mp hQdisj hq₁
  have hq₁R₁ : q₁ ∉ R₁ := disjoint_left.mp hd₁₁ hq₁
  have hq₁R₂ : q₁ ∉ R₂ := disjoint_left.mp hd₁₂ hq₁
  have hr₁Q₁ : r₁ ∉ Q₁ := disjoint_right.mp hd₁₁ hr₁
  have hr₁Q₂ : r₁ ∉ Q₂ := disjoint_right.mp hd₂₁ hr₁
  have hr₁R₂ : r₁ ∉ R₂ := disjoint_left.mp hRdisj hr₁
  have hneAB : Q₁ ∪ R₁ ≠ Q₂ ∪ R₂ := fun h =>
    (by simp [hq₁Q₂, hq₁R₂] : q₁ ∉ Q₂ ∪ R₂) (h ▸ mem_union_left R₁ hq₁)
  have hneCD : Q₁ ∪ R₂ ≠ Q₂ ∪ R₁ := fun h =>
    (by simp [hq₁Q₂, hq₁R₁] : q₁ ∉ Q₂ ∪ R₁) (h ▸ mem_union_left R₂ hq₁)
  have hneAC : Q₁ ∪ R₁ ≠ Q₁ ∪ R₂ := fun h =>
    (by simp [hr₁Q₁, hr₁R₂] : r₁ ∉ Q₁ ∪ R₂) (h ▸ mem_union_right Q₁ hr₁)
  have hneAD : Q₁ ∪ R₁ ≠ Q₂ ∪ R₁ := fun h =>
    (by simp [hq₁Q₂, hq₁R₁] : q₁ ∉ Q₂ ∪ R₁) (h ▸ mem_union_left R₁ hq₁)
  have hneBC : Q₂ ∪ R₂ ≠ Q₁ ∪ R₂ := fun h =>
    (by simp [hq₁Q₂, hq₁R₂] : q₁ ∉ Q₂ ∪ R₂) (h.symm ▸ mem_union_left R₂ hq₁)
  have hneBD : Q₂ ∪ R₂ ≠ Q₂ ∪ R₁ := fun h =>
    (by simp [hr₁Q₂, hr₁R₂] : r₁ ∉ Q₂ ∪ R₂) (h.symm ▸ mem_union_right Q₂ hr₁)
  exact hfree ⟨Q₁ ∪ R₁, h₁₁, Q₂ ∪ R₂, h₂₂, Q₁ ∪ R₂, h₁₂, Q₂ ∪ R₁, h₂₁,
    hAB, hCD, hunion, hneAB, hneCD, hneAC, hneAD, hneBC, hneBD⟩

lemma tripleLink_inter_card_le {F : Finset (Finset (Fin n))} {t : ℕ} (ht : 4 ≤ t)
    (hn : 2 * t ≤ n) (hfree : ¬ F.HasRepeatedDisjointUnion) {Q₁ Q₂ : Finset (Fin n)}
    (hQ₁ : Q₁.card = 3) (hQ₂ : Q₂.card = 3) (hQdisj : Disjoint Q₁ Q₂) :
    (tripleLink F t Q₁ ∩ tripleLink F t Q₂).card ≤ n ^ (t - 4) := by
  have hint := tripleLink_inter_intersecting ht hfree hQ₁ hQ₂ hQdisj
  have hsized : ((tripleLink F t Q₁ ∩ tripleLink F t Q₂ : Finset (Finset (Fin n))) :
      Set (Finset (Fin n))).Sized (t - 3) := by
    intro R hR
    simp only [mem_coe, mem_inter, tripleLink, mem_filter, mem_powersetCard] at hR
    exact hR.1.1.2
  have hekr := Finset.erdos_ko_rado hint hsized (by omega : t - 3 ≤ n / 2)
  have hsub : t - 3 - 1 = t - 4 := by omega
  rw [hsub] at hekr
  exact hekr.trans ((Nat.choose_le_choose _ (Nat.sub_le n 1)).trans (Nat.choose_le_pow n (t - 4)))

noncomputable def heavyTriples (F : Finset (Finset (Fin n))) (t : ℕ) (δ : ℝ) : Finset (Finset (Fin n)) :=
  (univ.powersetCard 3).filter fun Q =>
    δ * (n : ℝ) ^ (t - 3) < ((tripleLink F t Q).card : ℝ)

lemma exists_heavy_cover {F : Finset (Finset (Fin n))} {t : ℕ} {δ : ℝ} (ht : 4 ≤ t) (hδ : 0 < δ)
    (hn : 2 * t ≤ n) (hns : (⌈2 / δ⌉₊) ^ 2 < n) (hfree : ¬ F.HasRepeatedDisjointUnion) :
    ∃ B : Finset (Fin n), B.card ≤ 3 * ⌈2 / δ⌉₊ ∧
      ∀ Q ∈ heavyTriples F t δ, ¬ Disjoint Q B := by
  classical
  let s := ⌈2 / δ⌉₊
  let H := heavyTriples F t δ
  let C := H.powerset.filter fun M : Finset (Finset (Fin n)) =>
    (M : Set (Finset (Fin n))).PairwiseDisjoint id
  have hCne : C.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp⟩⟩
  obtain ⟨M, hMC, hMmax⟩ := Finset.exists_max_image C Finset.card hCne
  have hMH : M ⊆ H := mem_powerset.mp (mem_filter.mp hMC).1
  have hMdisj : (M : Set (Finset (Fin n))).PairwiseDisjoint id := (mem_filter.mp hMC).2
  have hMlt : M.card < s := by
    by_contra hge
    have hsle : s ≤ M.card := not_lt.mp hge
    obtain ⟨M', hM'sub, hM'c⟩ := Finset.exists_subset_card_eq hsle
    have hM'H : M' ⊆ H := hM'sub.trans hMH
    have hM'disj : (M' : Set (Finset (Fin n))).PairwiseDisjoint id :=
      hMdisj.subset (by exact_mod_cast hM'sub)
    have hsum_gt : (2 : ℝ) * (n : ℝ) ^ (t - 3) <
        ∑ Q ∈ M', ((tripleLink F t Q).card : ℝ) := by
      have hspos : (0 : ℝ) < (s : ℝ) := by
        have h1 : (2 : ℝ) / δ ≤ (s : ℝ) := Nat.le_ceil _
        have h2 : (0 : ℝ) < 2 / δ := div_pos (by norm_num) hδ
        linarith
      have hM'ne : M'.Nonempty := card_pos.mp (by
        have hs0 : 0 < s := by exact_mod_cast hspos
        omega)
      have h1 : ∑ _Q ∈ M', δ * (n : ℝ) ^ (t - 3) < ∑ Q ∈ M', ((tripleLink F t Q).card : ℝ) :=
        Finset.sum_lt_sum_of_nonempty hM'ne fun Q hQ => (mem_filter.mp (hM'H hQ)).2
      rw [Finset.sum_const, hM'c, nsmul_eq_mul] at h1
      have hsδ : (2 : ℝ) ≤ (s : ℝ) * δ := by
        have := (div_le_iff₀ hδ).mp (Nat.le_ceil (2 / δ))
        linarith
      have hnonneg : (0 : ℝ) ≤ (n : ℝ) ^ (t - 3) := by positivity
      have h2 : (2 : ℝ) * (n : ℝ) ^ (t - 3) ≤ (s : ℝ) * (δ * (n : ℝ) ^ (t - 3)) := by
        calc
          (2 : ℝ) * (n : ℝ) ^ (t - 3) ≤ ((s : ℝ) * δ) * (n : ℝ) ^ (t - 3) :=
            mul_le_mul_of_nonneg_right hsδ hnonneg
          _ = (s : ℝ) * (δ * (n : ℝ) ^ (t - 3)) := by ring
      linarith
    have hunion_le : (M'.biUnion (tripleLink F t)).card ≤ n ^ (t - 3) := by
      have hsub : M'.biUnion (tripleLink F t) ⊆ univ.powersetCard (t - 3) := by
        intro R hR
        obtain ⟨Q, _, hRQ⟩ := mem_biUnion.mp hR
        exact (mem_filter.mp hRQ).1
      exact (card_le_card hsub).trans (by simpa using Nat.choose_le_pow n (t - 3))
    have hinter_le : ∑ Q₁ ∈ M', ∑ Q₂ ∈ M'.erase Q₁,
        (tripleLink F t Q₁ ∩ tripleLink F t Q₂).card ≤ s ^ 2 * n ^ (t - 4) := by
      calc
        ∑ Q₁ ∈ M', ∑ Q₂ ∈ M'.erase Q₁, (tripleLink F t Q₁ ∩ tripleLink F t Q₂).card
            ≤ ∑ Q₁ ∈ M', ∑ _Q₂ ∈ M'.erase Q₁, n ^ (t - 4) := by
          apply Finset.sum_le_sum; intro Q₁ hQ₁
          apply Finset.sum_le_sum; intro Q₂ hQ₂
          have hne : Q₂ ≠ Q₁ := (mem_erase.mp hQ₂).1
          have hQ₂M : Q₂ ∈ M' := (mem_erase.mp hQ₂).2
          have hQ₁c : Q₁.card = 3 := (mem_powersetCard.mp (mem_filter.mp (hM'H hQ₁)).1).2
          have hQ₂c : Q₂.card = 3 := (mem_powersetCard.mp (mem_filter.mp (hM'H hQ₂M)).1).2
          have hd : Disjoint Q₁ Q₂ := hM'disj hQ₁ hQ₂M hne.symm
          exact tripleLink_inter_card_le ht hn hfree hQ₁c hQ₂c hd
        _ = ∑ Q₁ ∈ M', (M'.erase Q₁).card * n ^ (t - 4) := by simp
        _ ≤ ∑ _Q₁ ∈ M', s * n ^ (t - 4) := by
          apply Finset.sum_le_sum; intro Q₁ _
          exact Nat.mul_le_mul_right _ ((card_erase_le).trans (by omega))
        _ = s ^ 2 * n ^ (t - 4) := by rw [Finset.sum_const, hM'c, smul_eq_mul, pow_two, mul_assoc]
    have hie := card_biUnion_ge_sub_inter M' (tripleLink F t)
    have htotal : ∑ Q ∈ M', (tripleLink F t Q).card ≤ 2 * n ^ (t - 3) := by
      have hpow : s ^ 2 * n ^ (t - 4) ≤ n ^ (t - 3) := by
        calc
          s ^ 2 * n ^ (t - 4) ≤ n * n ^ (t - 4) := Nat.mul_le_mul_right _ hns.le
          _ = n ^ (t - 3) := by rw [← pow_succ', show t - 4 + 1 = t - 3 by omega]
      omega
    have htotalR : ∑ Q ∈ M', ((tripleLink F t Q).card : ℝ) ≤ (2 : ℝ) * (n : ℝ) ^ (t - 3) := by
      exact_mod_cast htotal
    linarith
  refine ⟨M.biUnion id, ?_, ?_⟩
  · calc
      (M.biUnion id).card ≤ ∑ Q ∈ M, Q.card := card_biUnion_le
      _ = ∑ _Q ∈ M, 3 := by
        apply Finset.sum_congr rfl; intro Q hQ
        exact (mem_powersetCard.mp (mem_filter.mp (hMH hQ)).1).2
      _ = M.card * 3 := by simp
      _ ≤ 3 * s := by omega
  · intro Q hQ hdisj
    have hQnotM : Q ∉ M := by
      intro hQM
      have hQc : Q.card = 3 := (mem_powersetCard.mp (mem_filter.mp hQ).1).2
      obtain ⟨x, hx⟩ : Q.Nonempty := card_pos.mp (by omega)
      exact disjoint_left.mp hdisj hx (mem_biUnion.mpr ⟨Q, hQM, hx⟩)
    have hmemC : insert Q M ∈ C := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hQ hMH), ?_⟩
      intro A hA B hB hAB
      rw [mem_coe, mem_insert] at hA hB
      rcases hA with rfl | hA <;> rcases hB with rfl | hB
      · exact (hAB rfl).elim
      · exact disjoint_of_subset_right (subset_biUnion_of_mem id hB) hdisj
      · exact (disjoint_of_subset_right (subset_biUnion_of_mem id hA) hdisj).symm
      · exact hMdisj hA hB hAB
    have hle := hMmax (insert Q M) hmemC
    rw [card_insert_of_notMem hQnotM] at hle
    omega

end Helpers

lemma power_le_choose_mul {n k : ℕ} (hn : 2 * k ≤ n) (hk : 1 ≤ k) :
    (n : ℝ) ^ k ≤ (2 : ℝ) ^ k * (k.factorial : ℝ) * (((n - 1).choose k : ℕ) : ℝ) := by
  have h1 : n ≤ 2 * (n - k) := by omega
  have h2 : (n - k) ^ k ≤ (n - 1).descFactorial k := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ n by omega)] using
      (n - 1).pow_sub_le_descFactorial k
  have hnat : n ^ k ≤ 2 ^ k * k.factorial * (n - 1).choose k := by
    calc
      n ^ k ≤ (2 * (n - k)) ^ k := Nat.pow_le_pow_left h1 k
      _ = 2 ^ k * (n - k) ^ k := mul_pow _ _ _
      _ ≤ 2 ^ k * (n - 1).descFactorial k := Nat.mul_le_mul_left _ h2
      _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose, mul_assoc]
  exact_mod_cast hnat

theorem local_starification :
    ∀ t : ℕ, 4 ≤ t → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ F : Finset (Finset (Fin n)), F.IsUniform t → ¬ F.HasRepeatedDisjointUnion →
        (n - 1).choose (t - 1) ≤ F.card →
        ∃ G : Finset (Finset (Fin n)), G ⊆ F ∧ G.IsUniform t ∧
          ¬ G.HasRepeatedDisjointUnion ∧
          (1 - ε) * (((n - 1).choose (t - 1) : ℕ) : ℝ) ≤ (G.card : ℝ) ∧
          (∀ x y : Fin n, x ≠ y → ∃ v : Fin n, ∀ S : Finset (Fin n),
            S.card = t - 1 → x ∉ S → y ∉ S → insert x S ∈ G → insert y S ∈ G → v ∈ S) := by
  classical
  intro t ht ε hε
  let k := t - 1
  have hk : 3 ≤ k := by dsimp [k]; omega
  let C : ℝ := (2 : ℝ) ^ k * (k.factorial : ℝ)
  have hCpos : 0 < C := by dsimp [C]; positivity
  let δ : ℝ := ε / (2 * C)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let s : ℕ := ⌈2 / δ⌉₊
  let N₁ : ℕ := ⌈(k : ℝ) ^ 3 / δ⌉₊
  let N₂ : ℕ := ⌈((9 * s ^ 2 + 6 * s * k ^ 2 : ℕ) : ℝ) / δ⌉₊
  filter_upwards [eventually_ge_atTop (max (max (2 * t) (s ^ 2 + 1)) (max N₁ N₂))] with n hn
  have hn2t : 2 * t ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hns : s ^ 2 < n := by
    have : s ^ 2 + 1 ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
    omega
  have hnN₁ : N₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnN₂ : N₂ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hnδ : (k : ℝ) ^ 3 ≤ δ * (n : ℝ) := by
    have h1 : (k : ℝ) ^ 3 / δ ≤ (N₁ : ℝ) := Nat.le_ceil _
    have h2 : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN₁
    have h3 : (k : ℝ) ^ 3 / δ ≤ (n : ℝ) := h1.trans h2
    exact (div_le_iff₀ hδ).mp h3 |>.trans_eq (mul_comm _ _)
  have hnterm : ((9 * s ^ 2 + 6 * s * k ^ 2 : ℕ) : ℝ) ≤ δ * (n : ℝ) := by
    have h1 : ((9 * s ^ 2 + 6 * s * k ^ 2 : ℕ) : ℝ) / δ ≤ (N₂ : ℝ) := Nat.le_ceil _
    have h2 : (N₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN₂
    exact ((div_le_iff₀ hδ).mp (h1.trans h2)).trans_eq (mul_comm _ _)
  intro F hF hfree hLarge
  obtain ⟨B, hBcard, hBhit⟩ := exists_heavy_cover ht hδ hn2t hns hfree
  -- D1: deletions for non-triangular ordered pairs
  let nonTriPairs : Finset (Fin n × Fin n) :=
    (univ : Finset (Fin n × Fin n)).filter fun p =>
      p.1 ≠ p.2 ∧ ¬ IsCoveredTriangle (commonLink F t p.1 p.2) k δ
  have hex_ctr : ∀ p ∈ nonTriPairs, ∃ v : Fin n,
      (((commonLink F t p.1 p.2).filter fun S => v ∉ S).card : ℝ) ≤ δ * (n : ℝ) ^ (k - 2) := by
    intro p hp
    obtain ⟨_, hne, hnt⟩ := mem_filter.mp hp
    have hint := commonLink_intersecting ht hfree hne
    rcases intersecting_dichotomy hk hδ hnδ (commonLink_subset F t p.1 p.2) hint with h | h
    · exact h
    · exact (hnt h).elim
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  choose! vctr hvctr using hex_ctr
  let D₁ : Finset (Finset (Fin n)) :=
    nonTriPairs.biUnion fun p =>
      ((commonLink F t p.1 p.2).filter fun S => vctr p ∉ S).image (insert p.1)
  -- D2: edges of F meeting B in at least 2 vertices
  let D₂ : Finset (Finset (Fin n)) := F.filter fun E => 2 ≤ (E ∩ B).card
  -- D3: deletions for non-star pairs touching B
  let touchBPairs : Finset (Fin n × Fin n) :=
    (univ : Finset (Fin n × Fin n)).filter fun p =>
      p.1 ≠ p.2 ∧ (p.1 ∈ B ∨ p.2 ∈ B) ∧ ¬ ∃ v : Fin n, ∀ S ∈ commonLink F t p.1 p.2, v ∈ S
  let D₃ : Finset (Finset (Fin n)) :=
    touchBPairs.biUnion fun p => (commonLink F t p.1 p.2).image (insert p.1)
  let G : Finset (Finset (Fin n)) := F \ (D₁ ∪ D₂ ∪ D₃)
  have hGF : G ⊆ F := sdiff_subset
  have hGunif : G.IsUniform t := fun E hE => hF E (hGF hE)
  have hGfree : ¬ G.HasRepeatedDisjointUnion := by
    rintro ⟨A, hA, B', hB', C', hC', D', hD', hrest⟩
    exact hfree ⟨A, hGF hA, B', hGF hB', C', hGF hC', D', hGF hD', hrest⟩
  have hD₁ : (D₁.card : ℝ) ≤ δ * (n : ℝ) ^ k := by
    have h1 : (D₁.card : ℝ) ≤ ∑ p ∈ nonTriPairs,
        (((commonLink F t p.1 p.2).filter fun S => vctr p ∉ S).card : ℝ) := by
      have hnat : D₁.card ≤ ∑ p ∈ nonTriPairs,
          ((commonLink F t p.1 p.2).filter fun S => vctr p ∉ S).card :=
        card_biUnion_le.trans (Finset.sum_le_sum fun p _ => card_image_le)
      exact_mod_cast hnat
    have h2 : ∑ p ∈ nonTriPairs,
        (((commonLink F t p.1 p.2).filter fun S => vctr p ∉ S).card : ℝ) ≤
        ∑ _p ∈ nonTriPairs, δ * (n : ℝ) ^ (k - 2) :=
      Finset.sum_le_sum fun p hp => hvctr p hp
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have hntc : (nonTriPairs.card : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hnat : nonTriPairs.card ≤ n ^ 2 := by
        calc
          nonTriPairs.card ≤ (univ : Finset (Fin n × Fin n)).card := card_filter_le _ _
          _ = n * n := by simp
          _ = n ^ 2 := by ring
      exact_mod_cast hnat
    calc
      (D₁.card : ℝ) ≤ (nonTriPairs.card : ℝ) * (δ * (n : ℝ) ^ (k - 2)) := h1.trans h2
      _ ≤ (n : ℝ) ^ 2 * (δ * (n : ℝ) ^ (k - 2)) :=
        mul_le_mul_of_nonneg_right hntc (by positivity)
      _ = δ * ((n : ℝ) ^ 2 * (n : ℝ) ^ (k - 2)) := by ring
      _ = δ * (n : ℝ) ^ k := by rw [← pow_add, show 2 + (k - 2) = k by omega]
  have hD₂ : D₂.card ≤ 9 * s ^ 2 * n ^ (k - 1) := by
    have hsub : D₂ ⊆ B.biUnion fun u => (B.erase u).biUnion fun v =>
        (univ.powersetCard t).filter fun E => ({u, v} : Finset (Fin n)) ⊆ E := by
      intro E hE
      obtain ⟨hEF, hEB⟩ := mem_filter.mp hE
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (E ∩ B).card)
      obtain ⟨huE, huB⟩ := mem_inter.mp hu
      obtain ⟨hvE, hvB⟩ := mem_inter.mp hv
      refine mem_biUnion.mpr ⟨u, huB, mem_biUnion.mpr ⟨v, mem_erase.mpr ⟨huv.symm, hvB⟩,
        mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hF E hEF⟩, ?_⟩⟩⟩
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact huE
      · rw [mem_singleton.mp hz]; exact hvE
    calc
      D₂.card ≤ ∑ u ∈ B, ∑ v ∈ B.erase u,
          ((univ.powersetCard t).filter fun E => ({u, v} : Finset (Fin n)) ⊆ E).card :=
        (card_le_card hsub).trans (card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => card_biUnion_le))
      _ ≤ ∑ u ∈ B, ∑ _v ∈ B.erase u, n ^ (k - 1) := by
        apply Finset.sum_le_sum; intro u _
        apply Finset.sum_le_sum; intro v hv
        have hc : ({u, v} : Finset (Fin n)).card = 2 := card_pair (mem_erase.mp hv).1.symm
        have hsubk : t - 2 = k - 1 := by dsimp [k]; omega
        simpa [hc, hsubk] using card_supersets_le t ({u, v} : Finset (Fin n))
      _ ≤ ∑ _u ∈ B, B.card * n ^ (k - 1) := by
        apply Finset.sum_le_sum; intro u _
        rw [Finset.sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ card_erase_le
      _ = B.card * B.card * n ^ (k - 1) := by rw [Finset.sum_const, smul_eq_mul, mul_assoc]
      _ ≤ (3 * s) * (3 * s) * n ^ (k - 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hBcard hBcard)
      _ = 9 * s ^ 2 * n ^ (k - 1) := by ring
  have hD₃ : D₃.card ≤ 6 * s * k ^ 2 * n ^ (k - 1) := by
    have htp : touchBPairs.card ≤ 2 * B.card * n := by
      have hsub : touchBPairs ⊆ (B ×ˢ (univ : Finset (Fin n))) ∪ ((univ : Finset (Fin n)) ×ˢ B) := by
        intro p hp
        obtain ⟨_, _, hB, _⟩ := mem_filter.mp hp
        rcases hB with h1 | h2
        · exact mem_union_left _ (mem_product.mpr ⟨h1, mem_univ _⟩)
        · exact mem_union_right _ (mem_product.mpr ⟨mem_univ _, h2⟩)
      calc
        touchBPairs.card ≤ (B ×ˢ (univ : Finset (Fin n)) ∪ (univ : Finset (Fin n)) ×ˢ B).card :=
          card_le_card hsub
        _ ≤ (B ×ˢ (univ : Finset (Fin n))).card + ((univ : Finset (Fin n)) ×ˢ B).card :=
          card_union_le _ _
        _ = B.card * n + n * B.card := by simp
        _ = 2 * B.card * n := by ring
    calc
      D₃.card ≤ ∑ p ∈ touchBPairs, (commonLink F t p.1 p.2).card :=
        card_biUnion_le.trans (Finset.sum_le_sum fun p _ => card_image_le)
      _ ≤ ∑ _p ∈ touchBPairs, k ^ 2 * n ^ (k - 2) := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨_, hne, _, hns⟩ := mem_filter.mp hp
        exact nonstar_card_le (commonLink_subset F t p.1 p.2) (commonLink_intersecting ht hfree hne) hns
      _ = touchBPairs.card * (k ^ 2 * n ^ (k - 2)) := by simp
      _ ≤ (2 * (3 * s) * n) * (k ^ 2 * n ^ (k - 2)) := by
        apply Nat.mul_le_mul_right
        exact htp.trans (Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 hBcard))
      _ = 6 * s * k ^ 2 * (n * n ^ (k - 2)) := by ring
      _ = 6 * s * k ^ 2 * n ^ (k - 1) := by rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
  have hdel : ((D₁ ∪ D₂ ∪ D₃).card : ℝ) ≤ ε * (((n - 1).choose k : ℕ) : ℝ) := by
    have hu1 : (D₁ ∪ D₂ ∪ D₃).card ≤ D₁.card + D₂.card + D₃.card :=
      (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    have huR : ((D₁ ∪ D₂ ∪ D₃).card : ℝ) ≤ (D₁.card : ℝ) + (D₂.card : ℝ) + (D₃.card : ℝ) := by
      exact_mod_cast hu1
    have hD23 : (D₂.card : ℝ) + (D₃.card : ℝ) ≤ δ * (n : ℝ) ^ k := by
      have hnat : D₂.card + D₃.card ≤ (9 * s ^ 2 + 6 * s * k ^ 2) * n ^ (k - 1) := by
        linarith only [hD₂, hD₃]
      have hR : (D₂.card : ℝ) + (D₃.card : ℝ) ≤
          ((9 * s ^ 2 + 6 * s * k ^ 2 : ℕ) : ℝ) * (n : ℝ) ^ (k - 1) := by exact_mod_cast hnat
      calc
        (D₂.card : ℝ) + (D₃.card : ℝ)
            ≤ ((9 * s ^ 2 + 6 * s * k ^ 2 : ℕ) : ℝ) * (n : ℝ) ^ (k - 1) := hR
        _ ≤ (δ * (n : ℝ)) * (n : ℝ) ^ (k - 1) :=
          mul_le_mul_of_nonneg_right hnterm (by positivity)
        _ = δ * ((n : ℝ) * (n : ℝ) ^ (k - 1)) := by ring
        _ = δ * (n : ℝ) ^ k := by rw [← pow_succ', show k - 1 + 1 = k by omega]
    have hpow := power_le_choose_mul (show 2 * k ≤ n by dsimp [k]; omega) (by omega : 1 ≤ k)
    change (n : ℝ) ^ k ≤ C * (((n - 1).choose k : ℕ) : ℝ) at hpow
    have h2δ : 2 * δ * (n : ℝ) ^ k ≤ ε * (((n - 1).choose k : ℕ) : ℝ) := by
      calc
        2 * δ * (n : ℝ) ^ k ≤ 2 * δ * (C * (((n - 1).choose k : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = (2 * δ * C) * (((n - 1).choose k : ℕ) : ℝ) := by ring
        _ = ε * (((n - 1).choose k : ℕ) : ℝ) := by
          dsimp [δ]; field_simp
    linarith
  have hGcard : (1 - ε) * (((n - 1).choose (t - 1) : ℕ) : ℝ) ≤ (G.card : ℝ) := by
    have hsub : F.card ≤ G.card + (D₁ ∪ D₂ ∪ D₃).card := by
      have h1 : F ⊆ G ∪ (D₁ ∪ D₂ ∪ D₃) := fun E hE => by
        by_cases h : E ∈ D₁ ∪ D₂ ∪ D₃
        · exact mem_union_right _ h
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hE, h⟩)
      exact (card_le_card h1).trans (card_union_le _ _)
    have hsubR : (F.card : ℝ) ≤ (G.card : ℝ) + ((D₁ ∪ D₂ ∪ D₃).card : ℝ) := by exact_mod_cast hsub
    have hLargeR : (((n - 1).choose k : ℕ) : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hLarge
    change (1 - ε) * (((n - 1).choose k : ℕ) : ℝ) ≤ (G.card : ℝ)
    linarith
  refine ⟨G, hGF, hGunif, hGfree, hGcard, ?_⟩
  intro x y hxy
  by_cases hstarF : ∃ v : Fin n, ∀ S ∈ commonLink F t x y, v ∈ S
  · obtain ⟨v, hv⟩ := hstarF
    refine ⟨v, fun S hSc hxS hyS hxG hyG => hv S ?_⟩
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hSc⟩, hxS, hyS, hGF hxG, hGF hyG⟩
  · by_cases hnt : ¬ IsCoveredTriangle (commonLink F t x y) k δ
    · have hp : (x, y) ∈ nonTriPairs := mem_filter.mpr ⟨mem_univ _, hxy, hnt⟩
      refine ⟨vctr (x, y), fun S hSc hxS hyS hxG hyG => ?_⟩
      by_contra hvnot
      have hScl : S ∈ commonLink F t x y :=
        mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hSc⟩, hxS, hyS, hGF hxG, hGF hyG⟩
      have hinD₁ : insert x S ∈ D₁ :=
        mem_biUnion.mpr ⟨(x, y), hp, mem_image.mpr ⟨S, mem_filter.mpr ⟨hScl, hvnot⟩, rfl⟩⟩
      exact (mem_sdiff.mp hxG).2 (mem_union_left _ (mem_union_left _ hinD₁))
    · by_cases hxyB : x ∈ B ∨ y ∈ B
      · have hp : (x, y) ∈ touchBPairs := mem_filter.mpr ⟨mem_univ _, hxy, hxyB, hstarF⟩
        refine ⟨x, fun S hSc hxS hyS hxG hyG => ?_⟩
        have hScl : S ∈ commonLink F t x y :=
          mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hSc⟩, hxS, hyS, hGF hxG, hGF hyG⟩
        have hinD₃ : insert x S ∈ D₃ :=
          mem_biUnion.mpr ⟨(x, y), hp, mem_image.mpr ⟨S, hScl, rfl⟩⟩
        exact ((mem_sdiff.mp hxG).2 (mem_union_right _ hinD₃)).elim
      · have hxB : x ∉ B := fun h => hxyB (Or.inl h)
        have htri : IsCoveredTriangle (commonLink F t x y) k δ := not_not.mp hnt
        obtain ⟨a, b, w, hab, haw, hbw, hcov, hCab, hCaw, hCbw⟩ := htri
        have hheavy : ∀ u v : Fin n, u ≠ v →
            δ * (n : ℝ) ^ (k - 2) <
              (((commonLink F t x y).filter fun S => ({u, v} : Finset (Fin n)) ⊆ S).card : ℝ) →
            u ∈ B ∨ v ∈ B := by
          intro u v huv hbig
          have hne : ((commonLink F t x y).filter fun S => ({u, v} : Finset (Fin n)) ⊆ S).Nonempty := by
            rw [← card_pos]
            have hpos : (0 : ℝ) < (((commonLink F t x y).filter fun S =>
                ({u, v} : Finset (Fin n)) ⊆ S).card : ℝ) :=
              (mul_pos hδ (pow_pos (by exact_mod_cast (show 0 < n by omega)) _)).trans hbig
            exact_mod_cast hpos
          obtain ⟨S₀, hS₀⟩ := hne
          obtain ⟨hS₀cl, hS₀uv⟩ := mem_filter.mp hS₀
          have hxS₀ : x ∉ S₀ := (mem_filter.mp hS₀cl).2.1
          have hxu : x ≠ u := fun h => hxS₀ (hS₀uv (by simp [h]))
          have hxv : x ≠ v := fun h => hxS₀ (hS₀uv (by simp [h]))
          let Q : Finset (Fin n) := {x, u, v}
          have hQc : Q.card = 3 := by
            dsimp [Q]; rw [card_insert_of_notMem, card_pair huv]; simp [hxu, hxv]
          have hle : ((commonLink F t x y).filter fun S => ({u, v} : Finset (Fin n)) ⊆ S).card ≤
              (tripleLink F t Q).card := by
            apply Finset.card_le_card_of_injOn (fun S => S \ {u, v})
            · intro S hS
              simp only [mem_coe, mem_filter] at hS
              obtain ⟨hScl, hSuv⟩ := hS
              simp only [commonLink, mem_filter, mem_powersetCard] at hScl
              obtain ⟨⟨_, hSc⟩, hxS, _, hxSF, _⟩ := hScl
              simp only [mem_coe, tripleLink, mem_filter, mem_powersetCard]
              refine ⟨⟨subset_univ _, ?_⟩, ?_, ?_⟩
              · rw [card_sdiff_of_subset hSuv, card_pair huv, hSc]; omega
              · rw [Finset.disjoint_left]
                intro z hzQ hzR
                obtain ⟨hzS, hzuv⟩ := mem_sdiff.mp hzR
                simp only [Q, mem_insert, mem_singleton] at hzQ
                rcases hzQ with rfl | rfl | rfl
                · exact hxS hzS
                · exact hzuv (by simp)
                · exact hzuv (by simp)
              · have heq : Q ∪ (S \ {u, v}) = insert x S := by
                  ext z
                  simp only [Q, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
                    Finset.mem_sdiff]
                  constructor
                  · rintro ((rfl | rfl | rfl) | ⟨hzS, _⟩)
                    · exact Or.inl rfl
                    · exact Or.inr (hSuv (by simp))
                    · exact Or.inr (hSuv (by simp))
                    · exact Or.inr hzS
                  · rintro (rfl | hzS)
                    · exact Or.inl (Or.inl rfl)
                    · by_cases hzu : z = u
                      · exact Or.inl (Or.inr (Or.inl hzu))
                      · by_cases hzv : z = v
                        · exact Or.inl (Or.inr (Or.inr hzv))
                        · exact Or.inr ⟨hzS, by simp [hzu, hzv]⟩
                rwa [heq]
            · intro S₁ hS₁ S₂ hS₂ heq
              have h1 := (mem_filter.mp hS₁).2
              have h2 := (mem_filter.mp hS₂).2
              dsimp only at heq
              rw [← sdiff_union_of_subset h1, ← sdiff_union_of_subset h2, heq]
          have hQmem : Q ∈ heavyTriples F t δ := by
            refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hQc⟩, ?_⟩
            have hleR : (((commonLink F t x y).filter fun S =>
                ({u, v} : Finset (Fin n)) ⊆ S).card : ℝ) ≤ ((tripleLink F t Q).card : ℝ) := by
              exact_mod_cast hle
            have hsub : k - 2 = t - 3 := by dsimp [k]; omega
            rw [hsub] at hbig
            linarith
          have hnotd := hBhit Q hQmem
          rw [Finset.not_disjoint_iff] at hnotd
          obtain ⟨z, hzQ, hzB⟩ := hnotd
          simp only [Q, mem_insert, mem_singleton] at hzQ
          rcases hzQ with rfl | rfl | rfl
          · exact (hxB hzB).elim
          · exact Or.inl hzB
          · exact Or.inr hzB
        have h1 := hheavy a b hab hCab
        have h2 := hheavy a w haw hCaw
        have h3 := hheavy b w hbw hCbw
        have hpair_elim : ∀ u v c : Fin n, u ≠ v → u ∈ B → v ∈ B →
            (∀ S ∈ commonLink F t x y, ({u, v} : Finset (Fin n)) ⊆ S → False → True) →
            (∀ S ∈ commonLink F t x y, ({u, v} : Finset (Fin n)) ⊆ S ∨ c ∈ S) →
            ∃ v₀ : Fin n, ∀ S : Finset (Fin n),
              S.card = t - 1 → x ∉ S → y ∉ S → insert x S ∈ G → insert y S ∈ G → v₀ ∈ S := by
          intro u v c huv huB hvB _ hdisj
          refine ⟨c, fun S hSc hxS hyS hxG hyG => ?_⟩
          have hScl : S ∈ commonLink F t x y :=
            mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hSc⟩, hxS, hyS, hGF hxG, hGF hyG⟩
          rcases hdisj S hScl with huvS | hcS
          · exfalso
            have hsubB : ({u, v} : Finset (Fin n)) ⊆ insert x S ∩ B := by
              intro z hz
              rcases mem_insert.mp hz with rfl | hz
              · exact mem_inter.mpr ⟨mem_insert_of_mem (huvS (by simp)), huB⟩
              · rw [mem_singleton.mp hz]
                exact mem_inter.mpr ⟨mem_insert_of_mem (huvS (by simp)), hvB⟩
            have hcard2 : 2 ≤ (insert x S ∩ B).card := by
              rw [← card_pair huv]; exact card_le_card hsubB
            have hinD₂ : insert x S ∈ D₂ := mem_filter.mpr ⟨hGF hxG, hcard2⟩
            exact (mem_sdiff.mp hxG).2 (mem_union_left _ (mem_union_right _ hinD₂))
          · exact hcS
        rcases h1 with haB | hbB
        · rcases h3 with hbB | hwB
          · exact hpair_elim a b w hab haB hbB (fun _ _ _ _ => trivial) fun S hS => by
              rcases hcov S hS with h | h | h
              · exact Or.inl h
              · exact Or.inr (h (by simp))
              · exact Or.inr (h (by simp))
          · exact hpair_elim a w b haw haB hwB (fun _ _ _ _ => trivial) fun S hS => by
              rcases hcov S hS with h | h | h
              · exact Or.inr (h (by simp))
              · exact Or.inl h
              · exact Or.inr (h (by simp))
        · rcases h2 with haB | hwB
          · exact hpair_elim a b w hab haB hbB (fun _ _ _ _ => trivial) fun S hS => by
              rcases hcov S hS with h | h | h
              · exact Or.inl h
              · exact Or.inr (h (by simp))
              · exact Or.inr (h (by simp))
          · exact hpair_elim b w a hbw hbB hwB (fun _ _ _ _ => trivial) fun S hS => by
              rcases hcov S hS with h | h | h
              · exact Or.inr (h (by simp))
              · exact Or.inr (h (by simp))
              · exact Or.inl h

end OMA_LocalStar

end LocalStarSec

section AlignSec

/-!
# A graph-deletion lemma with compatibility (HMY, Lemma 6.1)

Bipartite graph `H ⊆ X × Y`, with a symmetric compatibility relation on `X`.
Given target pairs `PX` (in `X`) and `PY` (in `Y`) such that every diagonal outside the targets
is compatible, delete at most `|PX| + |PY| + |𝒯(H)|` edges so that every incompatible target
pair in `X` has no common neighbour.
-/

namespace OMA_DL

open Finset

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

section Defs

variable (H : Finset (X × Y))

def NY (x : X) : Finset Y := univ.filter (fun y => (x, y) ∈ H)
def NX (y : Y) : Finset X := univ.filter (fun x => (x, y) ∈ H)
def cdX (x x' : X) : ℕ := (NY H x ∩ NY H x').card
def cdY (y y' : Y) : ℕ := (NX H y ∩ NX H y').card

@[simp] lemma mem_NY {x : X} {y : Y} : y ∈ NY H x ↔ (x, y) ∈ H := by simp [NY]
@[simp] lemma mem_NX {x : X} {y : Y} : x ∈ NX H y ↔ (x, y) ∈ H := by simp [NX]

lemma cdX_comm (x x' : X) : cdX H x x' = cdX H x' x := by simp [cdX, inter_comm]
lemma cdY_comm (y y' : Y) : cdY H y y' = cdY H y' y := by simp [cdY, inter_comm]

variable (compat : X → X → Prop)

/-- Every diagonal outside the targets is compatible. -/
def Inv (PX : Finset (Sym2 X)) (PY : Finset (Sym2 Y)) : Prop :=
  (∀ a b : X, a ≠ b → 2 ≤ cdX H a b → s(a, b) ∉ PX → compat a b) ∧
  (∀ c d : Y, c ≠ d → 2 ≤ cdY H c d → s(c, d) ∉ PY →
    ∀ a ∈ NX H c ∩ NX H d, ∀ b ∈ NX H c ∩ NX H d, a ≠ b → compat a b)

open scoped Classical in
/-- Ordered compatible chains `x₁ ↔ x₂ ↔ x₃` of diagonals with a common neighbour. -/
noncomputable def Tset : Finset (X × X × X) :=
  univ.filter (fun p : X × X × X => p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.1 ≠ p.2.2 ∧
    2 ≤ cdX H p.1 p.2.1 ∧ 2 ≤ cdX H p.2.1 p.2.2 ∧ compat p.1 p.2.1 ∧ compat p.2.1 p.2.2 ∧
    (NY H p.1 ∩ NY H p.2.1 ∩ NY H p.2.2).Nonempty)

end Defs

lemma NY_mono {H H' : Finset (X × Y)} (h : H' ⊆ H) (x : X) : NY H' x ⊆ NY H x := by
  intro y; simp only [mem_NY]; exact fun hy => h hy
lemma NX_mono {H H' : Finset (X × Y)} (h : H' ⊆ H) (y : Y) : NX H' y ⊆ NX H y := by
  intro x; simp only [mem_NX]; exact fun hx => h hx
lemma cdX_mono {H H' : Finset (X × Y)} (h : H' ⊆ H) (x x' : X) : cdX H' x x' ≤ cdX H x x' :=
  card_le_card (inter_subset_inter (NY_mono h x) (NY_mono h x'))
lemma cdY_mono {H H' : Finset (X × Y)} (h : H' ⊆ H) (y y' : Y) : cdY H' y y' ≤ cdY H y y' :=
  card_le_card (inter_subset_inter (NX_mono h y) (NX_mono h y'))

open scoped Classical in
lemma Tset_mono {compat : X → X → Prop} {H H' : Finset (X × Y)} (h : H' ⊆ H) :
    Tset H' compat ⊆ Tset H compat := by
  intro p hp
  simp only [Tset, mem_filter, mem_univ, true_and] at hp ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hp
  refine ⟨h1, h2, h3, h4.trans (cdX_mono h _ _), h5.trans (cdX_mono h _ _), h6, h7, ?_⟩
  obtain ⟨w, hw⟩ := h8
  exact ⟨w, inter_subset_inter (inter_subset_inter (NY_mono h _) (NY_mono h _))
    (NY_mono h _) hw⟩

/-- Two distinct elements in a set of size at least two: one avoids a given point. -/
lemma exists_ne_of_two_le {α : Type*} [DecidableEq α] {s : Finset α} (hs : 2 ≤ s.card) (a : α) :
    ∃ b ∈ s, b ≠ a := by
  by_contra h
  push Not at h
  have : s ⊆ {a} := fun b hb => mem_singleton.2 (h b hb)
  have := card_le_card this
  simp at this
  omega

lemma two_le_card_of_ne {α : Type*} [DecidableEq α] {s : Finset α} {a b : α} (ha : a ∈ s)
    (hb : b ∈ s) (hab : a ≠ b) : 2 ≤ s.card := by
  have : ({a, b} : Finset α) ⊆ s := by
    intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
  have h2 := card_le_card this
  rw [card_pair hab] at h2
  exact h2

/-! ## One deletion step -/

section Step

variable {compat : X → X → Prop} (hcs : ∀ a b, compat a b → compat b a)
  {H : Finset (X × Y)} {PX : Finset (Sym2 X)} {PY : Finset (Sym2 Y)}
  (hInv : Inv H compat PX PY)
  {x x' : X} {y : Y} (hxx' : x ≠ x') (hP : s(x, x') ∈ PX) (hxy : (x, y) ∈ H)
  (hx'y : (x', y) ∈ H)

open scoped Classical

/-- The sets of Case 3. -/
noncomputable def sU (PX : Finset (Sym2 X)) (H : Finset (X × Y)) (x : X) (y : Y) : Finset X :=
  univ.filter (fun u => u ≠ x ∧ s(x, u) ∈ PX ∧ (u, y) ∈ H)
noncomputable def sU' (PX : Finset (Sym2 X)) (H : Finset (X × Y)) (x : X) (y : Y) : Finset X :=
  univ.filter (fun u => u ≠ x ∧ s(x, u) ∉ PX ∧ 2 ≤ cdX H x u ∧ (u, y) ∈ H)
noncomputable def sV (PY : Finset (Sym2 Y)) (H : Finset (X × Y)) (x : X) (y : Y) : Finset Y :=
  univ.filter (fun v => v ≠ y ∧ s(y, v) ∈ PY ∧ (x, v) ∈ H)
noncomputable def sV' (PY : Finset (Sym2 Y)) (H : Finset (X × Y)) (x : X) (y : Y) : Finset Y :=
  univ.filter (fun v => v ≠ y ∧ s(y, v) ∉ PY ∧ 2 ≤ cdY H y v ∧ (x, v) ∈ H)
noncomputable def sU'' (compat : X → X → Prop) (PX : Finset (Sym2 X)) (H : Finset (X × Y))
    (x : X) (y : Y) : Finset X :=
  (sU' PX H x y).filter (fun u => ∃ u₂ ∈ sU' PX H x y, u₂ ≠ u ∧ ¬ compat u u₂)
noncomputable def sT (compat : X → X → Prop) (PX : Finset (Sym2 X)) (H : Finset (X × Y))
    (x : X) (y : Y) : Finset (X × X × X) :=
  ((sU' PX H x y ×ˢ sU' PX H x y).filter (fun p => p.1 ≠ p.2 ∧ ¬ compat p.1 p.2)).image
    (fun p => (p.1, x, p.2))
noncomputable def sR (compat : X → X → Prop) (PX : Finset (Sym2 X)) (PY : Finset (Sym2 Y))
    (H : Finset (X × Y)) (x : X) (y : Y) : Finset (X × Y) :=
  (sV PY H x y).image (fun v => (x, v)) ∪
    (sU PX H x y ∪ sU'' compat PX H x y).image (fun u => (u, y))
noncomputable def sPX (PX : Finset (Sym2 X)) (H : Finset (X × Y)) (x : X) (y : Y) :
    Finset (Sym2 X) :=
  PX \ (sU PX H x y).image (fun u => s(x, u))
noncomputable def sPY (PY : Finset (Sym2 Y)) (H : Finset (X × Y)) (x : X) (y : Y) :
    Finset (Sym2 Y) :=
  PY \ (sV PY H x y).image (fun v => s(y, v))

lemma mem_sR {a : X} {b : Y} :
    (a, b) ∈ sR compat PX PY H x y ↔ (a = x ∧ b ∈ sV PY H x y) ∨
      (b = y ∧ (a ∈ sU PX H x y ∨ a ∈ sU'' compat PX H x y)) := by
  simp only [sR, mem_union, mem_image, Prod.mk.injEq]
  constructor
  · rintro (⟨v, hv, rfl, rfl⟩ | ⟨u, hu, rfl, rfl⟩)
    · exact Or.inl ⟨rfl, hv⟩
    · exact Or.inr ⟨rfl, hu⟩
  · rintro (⟨rfl, hb⟩ | ⟨rfl, ha⟩)
    · exact Or.inl ⟨b, hb, rfl, rfl⟩
    · exact Or.inr ⟨a, ha, rfl, rfl⟩

lemma mem_sR_diff {a : X} {b : Y} :
    (a, b) ∈ H \ sR compat PX PY H x y ↔ (a, b) ∈ H ∧ ¬ (a = x ∧ b ∈ sV PY H x y) ∧
      ¬ (b = y ∧ a ∈ sU PX H x y ∪ sU'' compat PX H x y) := by
  rw [mem_sdiff, mem_sR, mem_union]
  tauto

include hInv in
/-- Common neighbours of `x` and a vertex `u` adjacent to `y`: `y` itself, or in `V ∪ V'`. -/
lemma cn_x {u : X} (hux : u ≠ x) (huy : (u, y) ∈ H) (hxy : (x, y) ∈ H) {w : Y}
    (hxw : (x, w) ∈ H) (huw : (u, w) ∈ H) (hwy : w ≠ y) :
    w ∈ sV PY H x y ∨ w ∈ sV' PY H x y := by
  have h2 : 2 ≤ cdY H y w :=
    two_le_card_of_ne (a := x) (b := u) (by simp [hxy, hxw]) (by simp [huy, huw]) hux.symm
  by_cases hp : s(y, w) ∈ PY
  · left; simp [sV, hwy, hp, hxw]
  · right; simp [sV', hwy, hp, h2, hxw]

include hInv in
lemma cn_y {v : Y} (hvy : v ≠ y) (hxv : (x, v) ∈ H) (hxy : (x, y) ∈ H) {z : X}
    (hzy : (z, y) ∈ H) (hzv : (z, v) ∈ H) (hzx : z ≠ x) :
    z ∈ sU PX H x y ∨ z ∈ sU' PX H x y := by
  have h2 : 2 ≤ cdX H x z :=
    two_le_card_of_ne (a := y) (b := v) (by simp [hxy, hzy]) (by simp [hxv, hzv]) hvy.symm
  by_cases hp : s(x, z) ∈ PX
  · left; simp [sU, hzx, hp, hzy]
  · right; simp [sU', hzx, hp, h2, hzy]

include hInv in
/-- The key compatibility fact: common neighbours of `y` and `w ∈ V'` are compatible. -/
lemma kc {w : Y} (hw : w ∈ sV' PY H x y) {a b : X} (hay : (a, y) ∈ H) (haw : (a, w) ∈ H)
    (hby : (b, y) ∈ H) (hbw : (b, w) ∈ H) (hab : a ≠ b) : compat a b := by
  simp only [sV', mem_filter, mem_univ, true_and] at hw
  exact hInv.2 y w hw.1.symm hw.2.2.1 hw.2.1 a (by simp [hay, haw]) b (by simp [hby, hbw]) hab

include hInv in
/-- No common neighbour of `x` and `u ∈ U` survives except through compatibility. -/
lemma step_cd_zero {u : X} (hu : u ∈ sU PX H x y) (hxy : (x, y) ∈ H) (hnc : ¬ compat x u) :
    cdX (H \ sR compat PX PY H x y) x u = 0 := by
  rw [cdX, card_eq_zero, eq_empty_iff_forall_notMem]
  intro w hw
  simp only [mem_inter, mem_NY, mem_sR_diff] at hw
  obtain ⟨⟨hxw, hxV, -⟩, ⟨huw, -, huU⟩⟩ := hw
  have hu' := hu
  simp only [sU, mem_filter, mem_univ, true_and] at hu'
  have hwy : w ≠ y := fun h => huU ⟨h, mem_union_left _ hu⟩
  rcases cn_x hInv hu'.1 hu'.2.2 hxy hxw huw hwy with hV | hV'
  · exact hxV (by simp [hV])
  · exact hnc (kc hInv hV' hxy hxw hu'.2.2 huw hu'.1.symm)

include hInv hcs in
lemma step_inv (hxy : (x, y) ∈ H) :
    Inv (H \ sR compat PX PY H x y) compat (sPX PX H x y) (sPY PY H x y) := by
  constructor
  · intro a b hab h2 hnot
    by_cases hPa : s(a, b) ∈ PX
    · -- `s(a,b) = s(x,u)` with `u ∈ U`
      have : s(a, b) ∈ (sU PX H x y).image (fun u => s(x, u)) := by
        by_contra h; exact hnot (mem_sdiff.2 ⟨hPa, h⟩)
      obtain ⟨u, hu, hue⟩ := mem_image.1 this
      have hu' := hu
      simp only [sU, mem_filter, mem_univ, true_and] at hu'
      have key : compat x u := by
        have h2' : 2 ≤ cdX (H \ sR compat PX PY H x y) x u := by
          rcases Sym2.eq_iff.1 hue with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h2
          · rwa [cdX_comm]
        obtain ⟨w, hw, hwy⟩ := exists_ne_of_two_le h2' y
        simp only [mem_inter, mem_NY, mem_sR_diff] at hw
        obtain ⟨⟨hxw, hxV, -⟩, ⟨huw, -, -⟩⟩ := hw
        rcases cn_x hInv hu'.1 hu'.2.2 hxy hxw huw hwy with hV | hV'
        · exact absurd (by simp [hV]) hxV
        · exact kc hInv hV' hxy hxw hu'.2.2 huw hu'.1.symm
      rcases Sym2.eq_iff.1 hue with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact key
      · exact hcs _ _ key
    · exact hInv.1 a b hab (h2.trans (cdX_mono sdiff_subset _ _)) hPa
  · intro c d hcd h2 hnot a ha b hb hab
    by_cases hPc : s(c, d) ∈ PY
    · have : s(c, d) ∈ (sV PY H x y).image (fun v => s(y, v)) := by
        by_contra h; exact hnot (mem_sdiff.2 ⟨hPc, h⟩)
      obtain ⟨v, hv, hve⟩ := mem_image.1 this
      have hv' := hv
      simp only [sV, mem_filter, mem_univ, true_and] at hv'
      -- both `a` and `b` lie in `U' \ U''`
      have hin : ∀ z ∈ NX (H \ sR compat PX PY H x y) c ∩ NX (H \ sR compat PX PY H x y) d,
          z ∈ sU' PX H x y ∧ z ∉ sU'' compat PX H x y := by
        intro z hz
        have hz' : (z, y) ∈ H \ sR compat PX PY H x y ∧ (z, v) ∈ H \ sR compat PX PY H x y := by
          simp only [mem_inter, mem_NX] at hz
          rcases Sym2.eq_iff.1 hve with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hz
          · exact ⟨hz.2, hz.1⟩
        rw [mem_sR_diff, mem_sR_diff] at hz'
        obtain ⟨⟨hzy, -, hzU⟩, ⟨hzv, hzV, -⟩⟩ := hz'
        have hzx : z ≠ x := fun h => hzV ⟨h, hv⟩
        have hzU' : z ∉ sU PX H x y ∪ sU'' compat PX H x y := fun h => hzU ⟨rfl, h⟩
        rcases cn_y hInv hv'.1 hv'.2.2 hxy hzy hzv hzx with h | h
        · exact absurd (mem_union_left _ h) hzU'
        · exact ⟨h, fun h' => hzU' (mem_union_right _ h')⟩
      obtain ⟨haU', haU''⟩ := hin a ha
      obtain ⟨hbU', -⟩ := hin b hb
      by_contra hnc
      exact haU'' (mem_filter.2 ⟨haU', b, hbU', hab.symm, hnc⟩)
    · have hsub : NX (H \ sR compat PX PY H x y) c ∩ NX (H \ sR compat PX PY H x y) d ⊆
          NX H c ∩ NX H d := inter_subset_inter (NX_mono sdiff_subset _) (NX_mono sdiff_subset _)
      exact hInv.2 c d hcd (h2.trans (cdY_mono sdiff_subset _ _)) hPc a (hsub ha) b (hsub hb) hab

include hInv hcs in
lemma step_T (hxy : (x, y) ∈ H) :
    (sT compat PX H x y).card + (Tset (H \ sR compat PX PY H x y) compat).card ≤
      (Tset H compat).card := by
  rw [← card_union_of_disjoint]
  · apply card_le_card
    apply union_subset _ (Tset_mono sdiff_subset)
    intro p hp
    obtain ⟨⟨u₁, u₂⟩, hq, rfl⟩ := mem_image.1 hp
    simp only [mem_filter, mem_product] at hq
    obtain ⟨⟨h1, h2⟩, hne, hnc⟩ := hq
    simp only [sU', mem_filter, mem_univ, true_and] at h1 h2
    simp only [Tset, mem_filter, mem_univ, true_and]
    refine ⟨h1.1, h2.1.symm, hne, by rw [cdX_comm]; exact h1.2.2.1, h2.2.2.1,
      hcs _ _ (hInv.1 x u₁ h1.1.symm h1.2.2.1 h1.2.1), hInv.1 x u₂ h2.1.symm h2.2.2.1 h2.2.1,
      ⟨y, by simp [h1.2.2.2, hxy, h2.2.2.2]⟩⟩
  · rw [disjoint_left]
    intro p hp hpT
    obtain ⟨⟨u₁, u₂⟩, hq, rfl⟩ := mem_image.1 hp
    simp only [mem_filter, mem_product] at hq
    obtain ⟨⟨h1, h2⟩, hne, hnc⟩ := hq
    have hu₁'' : u₁ ∈ sU'' compat PX H x y := mem_filter.2 ⟨h1, u₂, h2, hne.symm, hnc⟩
    simp only [sU', mem_filter, mem_univ, true_and] at h1 h2
    simp only [Tset, mem_filter, mem_univ, true_and] at hpT
    obtain ⟨w, hw⟩ := hpT.2.2.2.2.2.2.2
    simp only [mem_inter, mem_NY, mem_sR_diff] at hw
    obtain ⟨⟨⟨hu₁w, -, hu₁U⟩, ⟨hxw, hxV, -⟩⟩, ⟨hu₂w, -, -⟩⟩ := hw
    have hwy : w ≠ y := fun h => hu₁U ⟨h, mem_union_right _ hu₁''⟩
    rcases cn_x hInv h1.1 h1.2.2.2 hxy hxw hu₁w hwy with hV | hV'
    · exact hxV (by simp [hV])
    · exact hnc (kc hInv hV' h1.2.2.2 hu₁w h2.2.2.2 hu₂w hne)

lemma step_cost :
    (sR compat PX PY H x y).card + (sPX PX H x y).card + (sPY PY H x y).card ≤
      PX.card + PY.card + (sT compat PX H x y).card := by
  have hR : (sR compat PX PY H x y).card ≤ (sV PY H x y).card + (sU PX H x y).card +
      (sU'' compat PX H x y).card := by
    calc _ ≤ ((sV PY H x y).image (fun v => (x, v))).card +
          ((sU PX H x y ∪ sU'' compat PX H x y).image (fun u => (u, y))).card :=
          card_union_le _ _
      _ ≤ (sV PY H x y).card + (sU PX H x y ∪ sU'' compat PX H x y).card :=
          (add_le_add card_image_le card_image_le)
      _ ≤ _ := by
          have := card_union_le (sU PX H x y) (sU'' compat PX H x y); omega
  have hU'' : (sU'' compat PX H x y).card ≤ (sT compat PX H x y).card := by
    calc _ ≤ ((sT compat PX H x y).image (fun p => p.1)).card := by
          apply card_le_card
          intro u hu
          obtain ⟨hu', u₂, hu₂, hne, hnc⟩ := mem_filter.1 hu
          exact mem_image.2 ⟨(u, x, u₂), mem_image.2 ⟨(u, u₂), by
            simp only [mem_filter, mem_product]; exact ⟨⟨hu', hu₂⟩, hne.symm, hnc⟩, rfl⟩, rfl⟩
      _ ≤ _ := card_image_le
  have hPX : (sPX PX H x y).card + (sU PX H x y).card = PX.card := by
    have hsub : (sU PX H x y).image (fun u => s(x, u)) ⊆ PX := by
      intro p hp
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hp
      exact (mem_filter.1 hu).2.2.1
    have hinj : ((sU PX H x y).image (fun u => s(x, u))).card = (sU PX H x y).card :=
      card_image_of_injective _ (fun u u' h => by
        simpa using (Sym2.congr_right.1 h))
    rw [sPX, card_sdiff_of_subset hsub, hinj]
    have := card_le_card hsub
    omega
  have hPY : (sPY PY H x y).card + (sV PY H x y).card = PY.card := by
    have hsub : (sV PY H x y).image (fun v => s(y, v)) ⊆ PY := by
      intro p hp
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hp
      exact (mem_filter.1 hv).2.2.1
    have hinj : ((sV PY H x y).image (fun v => s(y, v))).card = (sV PY H x y).card :=
      card_image_of_injective _ (fun v v' h => by
        simpa using (Sym2.congr_right.1 h))
    rw [sPY, card_sdiff_of_subset hsub, hinj]
    have := card_le_card hsub
    omega
  omega

lemma step_sR_sub (hxy : (x, y) ∈ H) : sR compat PX PY H x y ⊆ H := by
  intro e he
  simp only [sR, mem_union, mem_image] at he
  rcases he with ⟨v, hv, rfl⟩ | ⟨u, hu, rfl⟩
  · exact (mem_filter.1 hv).2.2.2
  · rcases hu with hu | hu
    · exact (mem_filter.1 hu).2.2.2
    · exact (mem_filter.1 (mem_filter.1 hu).1).2.2.2.2

lemma step_lt (hxx' : x ≠ x') (hP : s(x, x') ∈ PX) (hx'y : (x', y) ∈ H) :
    (sPX PX H x y).card < PX.card := by
  apply card_lt_card
  refine ⟨sdiff_subset, fun h => ?_⟩
  have hx' : x' ∈ sU PX H x y := by simp [sU, hxx'.symm, hP, hx'y]
  have := h hP
  simp only [sPX, mem_sdiff, mem_image] at this
  exact this.2 ⟨x', hx', rfl⟩

lemma step_removed {a b : X} (ha : s(a, b) ∈ PX) (hb : s(a, b) ∉ sPX PX H x y) :
    ∃ u ∈ sU PX H x y, s(a, b) = s(x, u) := by
  simp only [sPX, mem_sdiff, mem_image, not_and, not_not] at hb
  obtain ⟨u, hu, he⟩ := hb ha
  exact ⟨u, hu, he.symm⟩

end Step

/-! ## The lemma -/

open scoped Classical in
theorem graph_deletion {compat : X → X → Prop} (hcs : ∀ a b, compat a b → compat b a) :
    ∀ (k : ℕ) (H : Finset (X × Y)) (PX : Finset (Sym2 X)) (PY : Finset (Sym2 Y)),
      PX.card ≤ k → Inv H compat PX PY →
      ∃ R ⊆ H, R.card ≤ PX.card + PY.card + (Tset H compat).card ∧
        ∀ a b : X, s(a, b) ∈ PX → a ≠ b → ¬ compat a b → cdX (H \ R) a b = 0 := by
  intro k
  induction k with
  | zero =>
    intro H PX PY hk _
    refine ⟨∅, empty_subset _, by simp, ?_⟩
    intro a b hab
    rw [card_eq_zero.1 (Nat.le_zero.1 hk)] at hab
    simp at hab
  | succ k ih =>
    intro H PX PY hk hInv
    by_cases hex : ∃ x x' : X, s(x, x') ∈ PX ∧ x ≠ x' ∧ ¬ compat x x'
    swap
    · push Not at hex
      refine ⟨∅, empty_subset _, by simp, ?_⟩
      intro a b hab hne hnc
      exact absurd (hex a b hab hne) hnc
    obtain ⟨x, x', hP, hxx', hnc⟩ := hex
    by_cases hcd : cdX H x x' = 0
    · -- Case 1: drop the pair
      set PX' := PX.erase s(x, x')
      have hlt : PX'.card < PX.card := card_erase_lt_of_mem hP
      have hInv' : Inv H compat PX' PY := by
        refine ⟨fun a b hab h2 hnot => ?_, hInv.2⟩
        by_cases he : s(a, b) = s(x, x')
        · exfalso
          rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · omega
          · rw [cdX_comm] at h2; omega
        · exact hInv.1 a b hab h2 (fun h => hnot (mem_erase.2 ⟨he, h⟩))
      obtain ⟨R, hRH, hRc, hR⟩ := ih H PX' PY (by omega) hInv'
      refine ⟨R, hRH, by omega, ?_⟩
      intro a b hab hne hnc'
      by_cases he : s(a, b) = s(x, x')
      · have h0 : cdX H a b = 0 := by
          rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hcd
          · rw [cdX_comm]; exact hcd
        exact Nat.eq_zero_of_le_zero (h0 ▸ cdX_mono sdiff_subset a b)
      · exact hR a b (mem_erase.2 ⟨he, hab⟩) hne hnc'
    · -- Case 3 (including Case 2)
      obtain ⟨y, hy⟩ := card_pos.1 (Nat.pos_of_ne_zero hcd)
      simp only [mem_inter, mem_NY] at hy
      obtain ⟨hxy, hx'y⟩ := hy
      set Hs := H \ sR compat PX PY H x y
      have hlt := step_lt (H := H) (y := y) hxx' hP hx'y
      obtain ⟨R, hRH, hRc, hR⟩ := ih Hs (sPX PX H x y) (sPY PY H x y) (by omega)
        (step_inv hcs hInv hxy)
      refine ⟨sR compat PX PY H x y ∪ R, union_subset (step_sR_sub hxy)
        (hRH.trans sdiff_subset), ?_, ?_⟩
      · have h1 : (sR compat PX PY H x y).card + (sPX PX H x y).card + (sPY PY H x y).card ≤
            PX.card + PY.card + (sT compat PX H x y).card := step_cost
        have h2 : (sT compat PX H x y).card + (Tset Hs compat).card ≤ (Tset H compat).card :=
          step_T hcs hInv hxy
        have h3 := card_union_le (sR compat PX PY H x y) R
        omega
      · intro a b hab hne hnc'
        have hsub : H \ (sR compat PX PY H x y ∪ R) = Hs \ R := by
          rw [sdiff_union_distrib]; ext e; simp [Hs]; tauto
        rw [hsub]
        by_cases hin : s(a, b) ∈ sPX PX H x y
        · exact hR a b hin hne hnc'
        · obtain ⟨u, hu, he⟩ := step_removed hab hin
          have hnc'' : ¬ compat x u := by
            rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hnc'
            · exact fun h => hnc' (hcs _ _ h)
          have h0 := step_cd_zero hInv hu hxy hnc''
          have h0' : cdX Hs a b = 0 := by
            rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact h0
            · rw [cdX_comm]; exact h0
          exact Nat.eq_zero_of_le_zero (h0' ▸ cdX_mono sdiff_subset a b)

end OMA_DL

/-!
# The deletion lemma for bipartite 3-graphs: definitions and the Y-link pass (HMY §6.3)

`F ⊆ X × Sym2 (Fin m)`: an edge `(x, s(y, y'))` is the triple `x y y'`.
-/

namespace OMA_DL

open Finset

variable {X : Type*} [Fintype X] [DecidableEq X] {m : ℕ}

section Defs

variable (F : Finset (X × Sym2 (Fin m)))

/-- Neighbourhood of a `Y`-pair. -/
def Nb (e : Sym2 (Fin m)) : Finset X := univ.filter (fun x => (x, e) ∈ F)
/-- Common neighbourhood of two `X`-vertices: a graph on `Y`. -/
def CNX (x x' : X) : Finset (Sym2 (Fin m)) := univ.filter (fun e => (x, e) ∈ F ∧ (x', e) ∈ F)
/-- The link of `y ∈ Y`: a bipartite graph between `X` and `Y`. -/
def Lk (y : Fin m) : Finset (X × Fin m) := univ.filter (fun p => (p.1, s(y, p.2)) ∈ F)

@[simp] lemma mem_Nb {e : Sym2 (Fin m)} {x : X} : x ∈ Nb F e ↔ (x, e) ∈ F := by simp [Nb]
@[simp] lemma mem_CNX {x x' : X} {e : Sym2 (Fin m)} :
    e ∈ CNX F x x' ↔ (x, e) ∈ F ∧ (x', e) ∈ F := by simp [CNX]
@[simp] lemma mem_Lk {y : Fin m} {p : X × Fin m} : p ∈ Lk F y ↔ (p.1, s(y, p.2)) ∈ F := by
  simp [Lk]

lemma CNX_comm (x x' : X) : CNX F x x' = CNX F x' x := by ext e; simp [and_comm]

/-- A star of `Y`-pairs: some vertex lies in every edge. -/
def IsStarE (S : Finset (Sym2 (Fin m))) : Prop := ∃ c, ∀ e ∈ S, c ∈ e

/-- The triangle `abc` as a set of three `Y`-pairs. -/
def tri (a b c : Fin m) : Finset (Sym2 (Fin m)) := {s(a, b), s(b, c), s(a, c)}

def IsTri (S : Finset (Sym2 (Fin m))) : Prop := ∃ a b c : Fin m, a < b ∧ b < c ∧ S = tri a b c

end Defs

lemma CNX_mono {F F' : Finset (X × Sym2 (Fin m))} (h : F' ⊆ F) (x x' : X) :
    CNX F' x x' ⊆ CNX F x x' := by
  intro e; simp only [mem_CNX]; exact fun ⟨h1, h2⟩ => ⟨h h1, h h2⟩
lemma Nb_mono {F F' : Finset (X × Sym2 (Fin m))} (h : F' ⊆ F) (e : Sym2 (Fin m)) :
    Nb F' e ⊆ Nb F e := by
  intro x; simp only [mem_Nb]; exact fun h1 => h h1
lemma Lk_mono {F F' : Finset (X × Sym2 (Fin m))} (h : F' ⊆ F) (y : Fin m) :
    Lk F' y ⊆ Lk F y := by
  intro p; simp only [mem_Lk]; exact fun h1 => h h1

/-! ## Triangles -/

lemma mem_tri {a b c : Fin m} {e : Sym2 (Fin m)} :
    e ∈ tri a b c ↔ e = s(a, b) ∨ e = s(b, c) ∨ e = s(a, c) := by simp [tri]

lemma verts_of_tri {a b c a' b' c' : Fin m} (h1 : a < b) (h2 : b < c) (h1' : a' < b')
    (h2' : b' < c') (h : tri a b c = tri a' b' c') : a = a' ∧ b = b' ∧ c = c' := by
  have hab : s(a, b) ∈ tri a' b' c' := h ▸ (by simp [tri])
  have hbc : s(b, c) ∈ tri a' b' c' := h ▸ (by simp [tri])
  have hac : s(a, c) ∈ tri a' b' c' := h ▸ (by simp [tri])
  simp only [mem_tri, Sym2.eq_iff] at hab hbc hac
  omega

lemma not_star_tri {a b c : Fin m} (h1 : a < b) (h2 : b < c) : ¬ IsStarE (tri a b c) := by
  rintro ⟨z, hz⟩
  have hab := hz _ (show s(a, b) ∈ tri a b c by simp [tri])
  have hbc := hz _ (show s(b, c) ∈ tri a b c by simp [tri])
  have hac := hz _ (show s(a, c) ∈ tri a b c by simp [tri])
  simp only [Sym2.mem_iff] at hab hbc hac
  omega

/-- Two distinct pairs through `y` determine the centre of a star. -/
lemma star_center_eq {S : Finset (Sym2 (Fin m))} {y y₁ y₂ c : Fin m} (h1 : s(y, y₁) ∈ S)
    (h2 : s(y, y₂) ∈ S) (hne : y₁ ≠ y₂) (hc : ∀ e ∈ S, c ∈ e) : c = y := by
  have := hc _ h1
  have := hc _ h2
  simp only [Sym2.mem_iff] at *
  omega

/-! ## The assignment of `X`-pairs to links -/

open scoped Classical in
/-- The link assigned to a common neighbourhood: the least vertex of a triangle, or a centre. -/
noncomputable def gS (S : Finset (Sym2 (Fin m))) (h0 : Fin m) : Fin m :=
  if h : IsTri S then h.choose else if h' : IsStarE S then h'.choose else h0

lemma gS_tri {S : Finset (Sym2 (Fin m))} {a b c : Fin m} (h1 : a < b) (h2 : b < c)
    (hS : S = tri a b c) (h0 : Fin m) : gS S h0 = a := by
  classical
  have ht : IsTri S := ⟨a, b, c, h1, h2, hS⟩
  rw [gS, dif_pos ht]
  obtain ⟨b', c', h1', h2', hS'⟩ := ht.choose_spec
  exact (verts_of_tri h1' h2' h1 h2 (hS'.symm.trans hS)).1

lemma gS_star {S : Finset (Sym2 (Fin m))} (hs : IsStarE S) (ht : ¬ IsTri S) (h0 : Fin m) :
    ∀ e ∈ S, gS S h0 ∈ e := by
  classical
  rw [gS, dif_neg ht, dif_pos hs]
  exact hs.choose_spec

/-! ## The Y-link pass -/

section Pass

variable (compat : X → X → Prop)

/-- `Y`-diagonals: two common neighbours in some link. -/
def YDiag (F : Finset (X × Sym2 (Fin m))) (u v : Fin m) : Prop :=
  ∃ y, 2 ≤ (Nb F s(u, y) ∩ Nb F s(v, y)).card

def CompatSet (A : Finset X) : Prop := ∀ a ∈ A, ∀ b ∈ A, a ≠ b → compat a b

/-- Goodness (3) for a `Y`-pair `q` with witness `w`. -/
def G3 (F : Finset (X × Sym2 (Fin m))) (q : Sym2 (Fin m)) (w : Fin m) : Prop :=
  ∀ u v y : Fin m, q = s(u, v) → y ≠ u → y ≠ v → y ≠ w →
    CompatSet compat (Nb F s(u, y) ∩ Nb F s(v, y))

open scoped Classical in
noncomputable def wY (F : Finset (X × Sym2 (Fin m))) (q : Sym2 (Fin m)) (h0 : Fin m) : Fin m :=
  if h : ∃ w, G3 compat F q w then h.choose else h0

open scoped Classical in
/-- `X`-targets of the link `k`. -/
noncomputable def TX (F : Finset (X × Sym2 (Fin m))) (E0 : Finset (Sym2 X)) (h0 k : Fin m) :
    Finset (Sym2 X) :=
  ((univ : Finset X).offDiag.filter (fun p => ¬ compat p.1 p.2 ∧ (CNX F p.1 p.2).Nonempty ∧
    s(p.1, p.2) ∉ E0 ∧ gS (CNX F p.1 p.2) h0 = k)).image (fun p => s(p.1, p.2))

open scoped Classical in
/-- `Y`-targets of the link `k`. -/
noncomputable def TY (F : Finset (X × Sym2 (Fin m))) (h0 k : Fin m) : Finset (Sym2 (Fin m)) :=
  ((univ : Finset (Fin m)).offDiag.filter (fun p => YDiag F p.1 p.2 ∧
    wY compat F s(p.1, p.2) h0 = k)).image (fun p => s(p.1, p.2))

variable {compat}

lemma mem_TX (hcs : ∀ a b, compat a b → compat b a) {F : Finset (X × Sym2 (Fin m))}
    {E0 : Finset (Sym2 X)} {h0 k : Fin m} {a b : X} :
    s(a, b) ∈ TX compat F E0 h0 k ↔ a ≠ b ∧ ¬ compat a b ∧ (CNX F a b).Nonempty ∧
      s(a, b) ∉ E0 ∧ gS (CNX F a b) h0 = k := by
  classical
  constructor
  · intro h
    obtain ⟨⟨p1, p2⟩, hp, he⟩ := mem_image.1 h
    simp only [mem_filter, mem_offDiag, mem_univ, true_and] at hp
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩
    · refine ⟨hp.1.symm, fun h => hp.2.1 (hcs _ _ h), ?_, ?_, ?_⟩
      · rw [CNX_comm]; exact hp.2.2.1
      · rw [Sym2.eq_swap]; exact hp.2.2.2.1
      · rw [CNX_comm]; exact hp.2.2.2.2
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact mem_image.2 ⟨(a, b), by simp [h1, h2, h3, h4, h5], rfl⟩

lemma mem_TY {F : Finset (X × Sym2 (Fin m))} {h0 k : Fin m} {c d : Fin m} :
    s(c, d) ∈ TY compat F h0 k ↔ c ≠ d ∧ (YDiag F c d ∨ YDiag F d c) ∧
      wY compat F s(c, d) h0 = k := by
  classical
  constructor
  · intro h
    obtain ⟨⟨p1, p2⟩, hp, he⟩ := mem_image.1 h
    simp only [mem_filter, mem_offDiag, mem_univ, true_and] at hp
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hp.1, Or.inl hp.2.1, hp.2.2⟩
    · exact ⟨hp.1.symm, Or.inr hp.2.1, by rw [Sym2.eq_swap]; exact hp.2.2⟩
  · rintro ⟨h1, h2 | h2, h3⟩
    · exact mem_image.2 ⟨(c, d), by simp [h1, h2, h3], rfl⟩
    · exact mem_image.2 ⟨(d, c), by simp [h1.symm, h2, Sym2.eq_swap, h3], Sym2.eq_swap⟩

lemma two_le_cdX_Lk {F : Finset (X × Sym2 (Fin m))} {y : Fin m} {a b : X}
    (h : 2 ≤ cdX (Lk F y) a b) : ∃ y₁ y₂, y₁ ≠ y₂ ∧ s(y, y₁) ∈ CNX F a b ∧ s(y, y₂) ∈ CNX F a b := by
  rw [cdX] at h
  obtain ⟨y₁, h1, y₂, h2, hne⟩ :=
    one_lt_card.1 (show 1 < (NY (Lk F y) a ∩ NY (Lk F y) b).card by omega)
  simp only [mem_inter, mem_NY, mem_Lk] at h1 h2
  exact ⟨y₁, y₂, hne, by simp [h1.1, h1.2], by simp [h2.1, h2.2]⟩

lemma Lk_sdiff_image {F : Finset (X × Sym2 (Fin m))} {y : Fin m} {R : Finset (X × Fin m)} :
    Lk (F \ R.image (fun p => (p.1, s(y, p.2)))) y = Lk F y \ R := by
  ext ⟨x, y'⟩
  simp only [mem_Lk, mem_sdiff, mem_image, Prod.mk.injEq, not_exists, not_and]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun h => h2 (x, y') h rfl rfl⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun q hq hx hy => ?_⟩
    have : q.2 = y' := Sym2.congr_right.1 hy
    exact h2 (by rw [← hx, ← this]; exact hq)

/-- The pass over the first `k` links. -/
theorem pass (hcs : ∀ a b, compat a b → compat b a) (F0 : Finset (X × Sym2 (Fin m)))
    (E0 : Finset (Sym2 X)) (h0 : Fin m) (hnd : ∀ p ∈ F0, ¬ p.2.IsDiag)
    (hg1 : ∀ x x', x ≠ x' → ¬ compat x x' → IsStarE (CNX F0 x x') ∨ IsTri (CNX F0 x x'))
    (hg3 : ∀ u v, u ≠ v → YDiag F0 u v → ∃ w, G3 compat F0 s(u, v) w)
    (hE0 : ∀ x x', s(x, x') ∈ E0 → (CNX F0 x x').card ≤ 1) :
    ∀ k ≤ m, ∃ Fk ⊆ F0, F0.card ≤ Fk.card + ∑ j ∈ (univ : Finset (Fin m)).filter (·.val < k),
        ((TX compat F0 E0 h0 j).card + (TY compat F0 h0 j).card + (Tset (Lk F0 j) compat).card) ∧
      ∀ x x', x ≠ x' → ¬ compat x x' → (CNX F0 x x').Nonempty → s(x, x') ∉ E0 →
        (gS (CNX F0 x x') h0).val < k → ∀ e ∈ CNX Fk x x', gS (CNX F0 x x') h0 ∉ e := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨F0, subset_refl _, by simp, fun x x' _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro hk
    obtain ⟨Fk, hFk, hcost, hI2⟩ := ih (by omega)
    set yk : Fin m := ⟨k, by omega⟩ with hyk
    set L := Lk Fk yk with hL
    have hLsub : L ⊆ Lk F0 yk := Lk_mono hFk yk
    -- the hypothesis of the one-link lemma
    have hInv : Inv L compat (TX compat F0 E0 h0 yk) (TY compat F0 h0 yk) := by
      constructor
      · intro a b hab h2 hnot
        by_contra hnc
        obtain ⟨y₁, y₂, hne, h1, h2'⟩ := two_le_cdX_Lk h2
        have h1' := CNX_mono hFk a b h1
        have h2'' := CNX_mono hFk a b h2'
        have hne' : (CNX F0 a b).Nonempty := ⟨_, h1'⟩
        have hE : s(a, b) ∉ E0 := by
          intro hE
          have := hE0 a b hE
          have h12 : s(yk, y₁) ≠ s(yk, y₂) := fun h => hne (Sym2.congr_right.1 h)
          have : 2 ≤ (CNX F0 a b).card := two_le_card_of_ne h1' h2'' h12
          omega
        have hg : gS (CNX F0 a b) h0 ≠ yk := fun hg =>
          hnot ((mem_TX hcs).2 ⟨hab, hnc, hne', hE, hg⟩)
        by_cases htri : IsTri (CNX F0 a b)
        · obtain ⟨a', b', c', ha', hb', hS⟩ := htri
          have hga := gS_tri ha' hb' hS h0
          rw [hga] at hg
          have hlt : a' < yk := by
            have m1 := hS ▸ h1'
            simp only [mem_tri, Sym2.eq_iff] at m1
            rcases lt_or_gt_of_ne hg with h | h
            · exact h
            · exfalso; omega
          have hI := hI2 a b hab hnc hne' hE (by rw [hga]; exact hlt)
          rw [hga] at hI
          have n1 := hI _ h1
          have n2 := hI _ h2'
          have m1 := hS ▸ h1'
          have m2 := hS ▸ h2''
          simp only [mem_tri, Sym2.eq_iff, Sym2.mem_iff] at m1 m2 n1 n2
          omega
        · rcases hg1 a b hab hnc with hs | ht
          · have := star_center_eq h1' h2'' hne (gS_star hs htri h0)
            exact hg this
          · exact htri ht
      · intro c d hcd h2 hnot a ha b hb hab
        have hsub : NX L c ∩ NX L d ⊆ Nb F0 s(c, yk) ∩ Nb F0 s(d, yk) := by
          intro z hz
          simp only [mem_inter, mem_NX, hL, mem_Lk, mem_Nb] at hz ⊢
          exact ⟨Sym2.eq_swap ▸ hFk hz.1, Sym2.eq_swap ▸ hFk hz.2⟩
        have hdiag : YDiag F0 c d := ⟨yk, h2.trans (card_le_card hsub)⟩
        obtain ⟨w, hw⟩ := hg3 c d hcd hdiag
        have hex : ∃ w, G3 compat F0 s(c, d) w := ⟨w, hw⟩
        have hwk : wY compat F0 s(c, d) h0 ≠ yk := fun h =>
          hnot (mem_TY.2 ⟨hcd, Or.inl hdiag, h⟩)
        have haL := ha
        simp only [mem_inter, mem_NX, hL, mem_Lk] at haL
        have hkc : yk ≠ c := fun h => hnd _ (hFk haL.1) (by simp [h])
        have hkd : yk ≠ d := fun h => hnd _ (hFk haL.2) (by simp [h])
        have hspec : G3 compat F0 s(c, d) (wY compat F0 s(c, d) h0) := by
          rw [wY, dif_pos hex]; exact hex.choose_spec
        exact hspec c d yk rfl hkc hkd (Ne.symm hwk) a (hsub ha) b (hsub hb) hab
    obtain ⟨R, hRL, hRc, hR⟩ := graph_deletion hcs (TX compat F0 E0 h0 yk).card L _ _ le_rfl hInv
    set Fk1 := Fk \ R.image (fun p => (p.1, s(yk, p.2))) with hFk1
    refine ⟨Fk1, sdiff_subset.trans hFk, ?_, ?_⟩
    · have hfil : (univ : Finset (Fin m)).filter (·.val < k + 1) =
          insert yk ((univ : Finset (Fin m)).filter (·.val < k)) := by
        ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, hyk, Fin.ext_iff]; omega
      have hnot : yk ∉ (univ : Finset (Fin m)).filter (·.val < k) := by simp [hyk]
      rw [hfil, sum_insert hnot]
      have h1 : Fk.card ≤ Fk1.card + R.card := by
        have := card_sdiff_add_card_inter Fk (R.image (fun p => (p.1, s(yk, p.2))))
        have h2 := card_le_card (inter_subset_right (s₁ := Fk)
          (s₂ := R.image (fun p => (p.1, s(yk, p.2)))))
        have h3 := card_image_le (s := R) (f := fun p => (p.1, s(yk, p.2)))
        rw [hFk1]; omega
      have h2 : (Tset L compat).card ≤ (Tset (Lk F0 yk) compat).card :=
        card_le_card (Tset_mono hLsub)
      omega
    · intro x x' hxx' hnc hne hE hlt e he
      have he' : e ∈ CNX Fk x x' := CNX_mono sdiff_subset x x' he
      by_cases hj : (gS (CNX F0 x x') h0).val < k
      · exact hI2 x x' hxx' hnc hne hE hj e he'
      · have hgk : gS (CNX F0 x x') h0 = yk := by
          rw [Fin.ext_iff, hyk]; simp only; omega
        rw [hgk]
        intro hke
        have hT : s(x, x') ∈ TX compat F0 E0 h0 yk := (mem_TX hcs).2 ⟨hxx', hnc, hne, hE, hgk⟩
        have h0' := hR x x' hT hxx' hnc
        obtain ⟨y', rfl⟩ : ∃ y', e = s(yk, y') := by
          obtain ⟨y', hy'⟩ := Sym2.mem_iff_exists.1 hke
          exact ⟨y', hy'⟩
        have hLk : Lk Fk1 yk = L \ R := Lk_sdiff_image
        have hmem : y' ∈ NY (L \ R) x ∩ NY (L \ R) x' := by
          rw [← hLk]
          simp only [mem_CNX] at he
          simp [he.1, he.2]
        rw [cdX, card_eq_zero] at h0'
        rw [h0'] at hmem
        exact absurd hmem (notMem_empty _)

end Pass

/-! ## Counting the cost of the pass -/

section Count

variable {compat : X → X → Prop}

open scoped Classical in
/-- Ordered compatible pairs whose common neighbourhood is not a star. -/
noncomputable def alphaO (compat : X → X → Prop) (F : Finset (X × Sym2 (Fin m))) : Finset (X × X) :=
  (univ : Finset X).offDiag.filter (fun p => compat p.1 p.2 ∧ ¬ IsStarE (CNX F p.1 p.2))

open scoped Classical in
noncomputable def cnb (compat : X → X → Prop) (x : X) : Finset X :=
  univ.filter (fun x' => x' ≠ x ∧ compat x x')

open scoped Classical in
lemma T_sum {D : ℕ} (hD : ∀ x, (cnb compat x).card ≤ D) (F : Finset (X × Sym2 (Fin m))) :
    ∑ j : Fin m, (Tset (Lk F j) compat).card ≤
      Fintype.card X * D * D + m * (D * (alphaO compat F).card) := by
  set C : Finset (X × X × X) := univ.filter (fun p => p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧
    compat p.1 p.2.1 ∧ compat p.2.1 p.2.2) with hC
  have hTC : ∀ j, Tset (Lk F j) compat ⊆ C := by
    intro j p hp
    simp only [Tset, mem_filter, mem_univ, true_and] at hp
    simp only [hC, mem_filter, mem_univ, true_and]
    exact ⟨hp.1, hp.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1⟩
  set N : X × X × X → ℕ := fun p => (univ.filter (fun j : Fin m => p ∈ Tset (Lk F j) compat)).card
  have hswap : ∑ j : Fin m, (Tset (Lk F j) compat).card = ∑ p ∈ C, N p := by
    have h1 : ∀ j : Fin m, (Tset (Lk F j) compat).card =
        ∑ p ∈ C, if p ∈ Tset (Lk F j) compat then 1 else 0 := by
      intro j
      rw [← card_filter]
      congr 1
      ext p
      simp only [mem_filter]
      exact ⟨fun h => ⟨hTC j h, h⟩, fun h => h.2⟩
    rw [sum_congr rfl (fun j _ => h1 j), sum_comm]
    apply sum_congr rfl
    intro p _
    simp only [N, card_filter]
  have hN : ∀ p ∈ C, N p ≤ 1 + if (p.1, p.2.1) ∈ alphaO compat F then m else 0 := by
    intro p hp
    split_ifs with ha
    · calc N p ≤ (univ : Finset (Fin m)).card := card_le_card (filter_subset _ _)
        _ = m := by simp
        _ ≤ 1 + m := by omega
    · by_contra hlt
      push Not at hlt
      obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := one_lt_card.1 (show 1 < N p by omega)
      simp only [mem_filter, mem_univ, true_and, Tset] at hj₁ hj₂
      obtain ⟨y₁, y₂, hy, e1, e2⟩ := two_le_cdX_Lk hj₁.2.2.2.1
      obtain ⟨z₁, z₂, hz, f1, f2⟩ := two_le_cdX_Lk hj₂.2.2.2.1
      apply ha
      simp only [alphaO, mem_filter, mem_offDiag, mem_univ, true_and]
      refine ⟨hj₁.1, hj₁.2.2.2.2.2.1, ?_⟩
      rintro ⟨c, hc⟩
      exact hne ((star_center_eq e1 e2 hy hc).symm.trans (star_center_eq f1 f2 hz hc))
  have hCc : C.card ≤ Fintype.card X * D * D := by
    calc C.card ≤ ((univ : Finset X).biUnion (fun x₁ => (cnb compat x₁).biUnion
          (fun x₂ => (cnb compat x₂).image (fun x₃ => (x₁, x₂, x₃))))).card := by
          apply card_le_card
          intro p hp
          simp only [hC, mem_filter, mem_univ, true_and] at hp
          simp only [mem_biUnion, mem_univ, true_and, mem_image, cnb, mem_filter]
          exact ⟨p.1, p.2.1, ⟨hp.1.symm, hp.2.2.1⟩, p.2.2, ⟨hp.2.1.symm, hp.2.2.2⟩, rfl⟩
      _ ≤ ∑ x₁ : X, ((cnb compat x₁).biUnion
          (fun x₂ => (cnb compat x₂).image (fun x₃ => (x₁, x₂, x₃)))).card := card_biUnion_le
      _ ≤ ∑ _x₁ : X, D * D := by
          apply sum_le_sum
          intro x₁ _
          calc _ ≤ ∑ x₂ ∈ cnb compat x₁, ((cnb compat x₂).image (fun x₃ => (x₁, x₂, x₃))).card :=
                card_biUnion_le
            _ ≤ ∑ _x₂ ∈ cnb compat x₁, D :=
                sum_le_sum (fun x₂ _ => card_image_le.trans (hD x₂))
            _ ≤ D * D := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ (hD x₁)
      _ = Fintype.card X * D * D := by rw [sum_const, card_univ, smul_eq_mul, mul_assoc]
  have hCa : (C.filter (fun p => (p.1, p.2.1) ∈ alphaO compat F)).card ≤
      D * (alphaO compat F).card := by
    calc _ ≤ ((alphaO compat F).biUnion (fun q => (cnb compat q.2).image
          (fun x₃ => (q.1, q.2, x₃)))).card := by
          apply card_le_card
          intro p hp
          simp only [hC, mem_filter, mem_univ, true_and] at hp
          simp only [mem_biUnion, mem_image, cnb, mem_filter, mem_univ, true_and]
          exact ⟨(p.1, p.2.1), hp.2, p.2.2, ⟨hp.1.2.1.symm, hp.1.2.2.2⟩, rfl⟩
      _ ≤ ∑ q ∈ alphaO compat F, ((cnb compat q.2).image (fun x₃ => (q.1, q.2, x₃))).card :=
          card_biUnion_le
      _ ≤ ∑ _q ∈ alphaO compat F, D := sum_le_sum (fun q _ => card_image_le.trans (hD q.2))
      _ = D * (alphaO compat F).card := by rw [sum_const, smul_eq_mul, mul_comm]
  rw [hswap]
  calc ∑ p ∈ C, N p ≤ ∑ p ∈ C, (1 + if (p.1, p.2.1) ∈ alphaO compat F then m else 0) :=
        sum_le_sum hN
    _ = C.card + m * (C.filter (fun p => (p.1, p.2.1) ∈ alphaO compat F)).card := by
        rw [sum_add_distrib, sum_ite, sum_const_zero, add_zero]; simp [mul_comm]
    _ ≤ _ := add_le_add hCc (Nat.mul_le_mul_left _ hCa)

open scoped Classical in
/-- Incompatible `X`-pairs with a nonempty common neighbourhood. -/
noncomputable def CXI (compat : X → X → Prop) (F : Finset (X × Sym2 (Fin m))) : Finset (Sym2 X) :=
  ((univ : Finset X).offDiag.filter (fun p => ¬ compat p.1 p.2 ∧
    (CNX F p.1 p.2).Nonempty)).image (fun p => s(p.1, p.2))

open scoped Classical in
/-- `Y`-diagonals. -/
noncomputable def DYs (F : Finset (X × Sym2 (Fin m))) : Finset (Sym2 (Fin m)) :=
  ((univ : Finset (Fin m)).offDiag.filter (fun p => YDiag F p.1 p.2)).image (fun p => s(p.1, p.2))

lemma sum_TX (hcs : ∀ a b, compat a b → compat b a) (F : Finset (X × Sym2 (Fin m)))
    (E0 : Finset (Sym2 X)) (h0 : Fin m) :
    ∑ j : Fin m, (TX compat F E0 h0 j).card ≤ (CXI compat F \ E0).card := by
  classical
  rw [← card_biUnion]
  · apply card_le_card
    intro q hq
    obtain ⟨j, -, hj⟩ := mem_biUnion.1 hq
    obtain ⟨⟨a, b⟩, -, rfl⟩ := mem_image.1 hj
    obtain ⟨h1, h2, h3, h4, -⟩ := (mem_TX hcs).1 hj
    exact mem_sdiff.2 ⟨mem_image.2 ⟨(a, b), by simp [h1, h2, h3], rfl⟩, h4⟩
  · intro j _ j' _ hne
    rw [Function.onFun, disjoint_left]
    intro q hq hq'
    obtain ⟨⟨a, b⟩, -, rfl⟩ := mem_image.1 hq
    exact hne (((mem_TX hcs).1 hq).2.2.2.2.symm.trans ((mem_TX hcs).1 hq').2.2.2.2)

lemma sum_TY (F : Finset (X × Sym2 (Fin m))) (h0 : Fin m) :
    ∑ j : Fin m, (TY compat F h0 j).card ≤ (DYs F).card := by
  classical
  rw [← card_biUnion]
  · apply card_le_card
    intro q hq
    obtain ⟨j, -, hj⟩ := mem_biUnion.1 hq
    obtain ⟨⟨c, d⟩, -, rfl⟩ := mem_image.1 hj
    obtain ⟨h1, h2, -⟩ := mem_TY.1 hj
    rcases h2 with h2 | h2
    · exact mem_image.2 ⟨(c, d), by simp [h1, h2], rfl⟩
    · exact mem_image.2 ⟨(d, c), by simp [h1.symm, h2], Sym2.eq_swap⟩
  · intro j _ j' _ hne
    rw [Function.onFun, disjoint_left]
    intro q hq hq'
    obtain ⟨⟨c, d⟩, -, rfl⟩ := mem_image.1 hq
    exact hne ((mem_TY.1 hq).2.2.symm.trans (mem_TY.1 hq').2.2)

end Count

/-! ## β-triangles and kernels -/

section Beta

variable {compat : X → X → Prop}

/-- The kernel of a set of `Y`-pairs: the `X`-vertices adjacent to all of them. -/
def Ker (F : Finset (X × Sym2 (Fin m))) (τ : Finset (Sym2 (Fin m))) : Finset X :=
  univ.filter (fun x => ∀ e ∈ τ, (x, e) ∈ F)

@[simp] lemma mem_Ker {F : Finset (X × Sym2 (Fin m))} {τ : Finset (Sym2 (Fin m))} {x : X} :
    x ∈ Ker F τ ↔ ∀ e ∈ τ, (x, e) ∈ F := by simp [Ker]

lemma Ker_mono {F F' : Finset (X × Sym2 (Fin m))} (h : F' ⊆ F) (τ : Finset (Sym2 (Fin m))) :
    Ker F' τ ⊆ Ker F τ := by
  intro x; simp only [mem_Ker]; exact fun hx e he => h (hx e he)

lemma card_tri {a b c : Fin m} (h1 : a < b) (h2 : b < c) : (tri a b c).card = 3 := by
  rw [tri, card_insert_of_notMem, card_pair]
  · intro h; rw [Sym2.eq_iff] at h; omega
  · simp only [mem_insert, mem_singleton, Sym2.eq_iff]; omega

lemma IsTri.card_eq {S : Finset (Sym2 (Fin m))} (h : IsTri S) : S.card = 3 := by
  obtain ⟨a, b, c, h1, h2, rfl⟩ := h
  exact card_tri h1 h2

lemma IsTri.not_star {S : Finset (Sym2 (Fin m))} (h : IsTri S) : ¬ IsStarE S := by
  obtain ⟨a, b, c, h1, h2, rfl⟩ := h
  exact not_star_tri h1 h2

lemma star_mono' {S T : Finset (Sym2 (Fin m))} (h : T ⊆ S) (hs : IsStarE S) : IsStarE T := by
  obtain ⟨c, hc⟩ := hs
  exact ⟨c, fun e he => hc e (h he)⟩

/-- Goodness (1). -/
def Good1 (compat : X → X → Prop) (F : Finset (X × Sym2 (Fin m))) : Prop :=
  ∀ x x', x ≠ x' → ¬ compat x x' → IsStarE (CNX F x x') ∨ IsTri (CNX F x x')

lemma Good1.mono {F F' : Finset (X × Sym2 (Fin m))} (h : F' ⊆ F) (hg : Good1 compat F) :
    Good1 compat F' := by
  intro x x' hxx' hnc
  rcases hg x x' hxx' hnc with hs | ht
  · exact Or.inl (star_mono' (CNX_mono h x x') hs)
  · by_cases hs : IsStarE (CNX F' x x')
    · exact Or.inl hs
    · rcases (show IsStarE (CNX F' x x') ∨ IsTri (CNX F' x x') from by
        obtain ⟨a, b, c, h1, h2, hS⟩ := ht
        by_cases heq : CNX F' x x' = CNX F x x'
        · exact Or.inr ⟨a, b, c, h1, h2, heq.trans hS⟩
        · -- a proper subset of a triangle is a star
          left
          have hsub := CNX_mono h x x'
          rw [hS] at hsub heq
          obtain ⟨e, he, hne⟩ : ∃ e ∈ tri a b c, e ∉ CNX F' x x' := by
            by_contra hall
            push Not at hall
            exact heq (eq_of_subset_of_card_le hsub (card_le_card hall))
          simp only [mem_tri] at he
          rcases he with rfl | rfl | rfl
          · refine ⟨c, fun f hf => ?_⟩
            have := hsub hf
            simp only [mem_tri] at this
            rcases this with rfl | rfl | rfl
            · exact absurd hf hne
            · simp
            · simp
          · refine ⟨a, fun f hf => ?_⟩
            have := hsub hf
            simp only [mem_tri] at this
            rcases this with rfl | rfl | rfl
            · simp
            · exact absurd hf hne
            · simp
          · refine ⟨b, fun f hf => ?_⟩
            have := hsub hf
            simp only [mem_tri] at this
            rcases this with rfl | rfl | rfl
            · simp
            · simp
            · exact absurd hf hne) with h' | h'
      · exact Or.inl h'
      · exact Or.inr h'

/-- Two incompatible kernel vertices have exactly the triangle as common neighbourhood. -/
lemma CNX_eq_of_ker {F : Finset (X × Sym2 (Fin m))} (hg : Good1 compat F)
    {τ : Finset (Sym2 (Fin m))} (hτ : IsTri τ) {x x' : X} (hx : x ∈ Ker F τ) (hx' : x' ∈ Ker F τ)
    (hxx' : x ≠ x') (hnc : ¬ compat x x') : CNX F x x' = τ := by
  have hsub : τ ⊆ CNX F x x' := by
    intro e he
    rw [mem_CNX]
    exact ⟨mem_Ker.1 hx e he, mem_Ker.1 hx' e he⟩
  rcases hg x x' hxx' hnc with hs | ht
  · exact absurd (star_mono' hsub hs) hτ.not_star
  · symm
    exact eq_of_subset_of_card_le hsub (by rw [ht.card_eq, hτ.card_eq])

/-- A `β`-pair: incompatible with a triangle as common neighbourhood. -/
def BetaPair (compat : X → X → Prop) (F : Finset (X × Sym2 (Fin m))) (x x' : X) : Prop :=
  x ≠ x' ∧ ¬ compat x x' ∧ IsTri (CNX F x x')

/-- `β`-pairs of a subgraph are `β`-pairs of the graph, with the same triangle. -/
lemma BetaPair.of_sub {F F' : Finset (X × Sym2 (Fin m))} (h : F' ⊆ F) (hg : Good1 compat F)
    {x x' : X} (hb : BetaPair compat F' x x') : CNX F x x' = CNX F' x x' := by
  obtain ⟨hxx', hnc, ht⟩ := hb
  refine (CNX_eq_of_ker hg ht ?_ ?_ hxx' hnc)
  · rw [mem_Ker]; intro e he; exact h ((mem_CNX F').1 he).1
  · rw [mem_Ker]; intro e he; exact h ((mem_CNX F').1 he).2

/-- Goodness (2): `β`-triangles are edge-disjoint. -/
def Good2 (compat : X → X → Prop) (F : Finset (X × Sym2 (Fin m))) : Prop :=
  ∀ x₁ x₁' x₂ x₂', BetaPair compat F x₁ x₁' → BetaPair compat F x₂ x₂' →
    (CNX F x₁ x₁' ∩ CNX F x₂ x₂').Nonempty → CNX F x₁ x₁' = CNX F x₂ x₂'

lemma BetaPair.mono_of_sub {F F' : Finset (X × Sym2 (Fin m))} (h : F' ⊆ F)
    (hg : Good1 compat F) {x x' : X} (hb : BetaPair compat F' x x') : BetaPair compat F x x' :=
  ⟨hb.1, hb.2.1, (hb.of_sub h hg) ▸ hb.2.2⟩

lemma Good2.mono {F F' : Finset (X × Sym2 (Fin m))} (h : F' ⊆ F) (hg1 : Good1 compat F)
    (hg : Good2 compat F) : Good2 compat F' := by
  intro x₁ x₁' x₂ x₂' h1 h2 hne
  rw [← h1.of_sub h hg1, ← h2.of_sub h hg1] at hne ⊢
  exact hg _ _ _ _ (h1.mono_of_sub h hg1) (h2.mono_of_sub h hg1) hne

open scoped Classical in
/-- The `β`-triangles of a graph. -/
noncomputable def BT (compat : X → X → Prop) (F : Finset (X × Sym2 (Fin m))) :
    Finset (Finset (Sym2 (Fin m))) :=
  univ.filter (fun τ => ∃ p q, BetaPair compat F p q ∧ CNX F p q = τ)

lemma mem_BT {F : Finset (X × Sym2 (Fin m))} {τ : Finset (Sym2 (Fin m))} :
    τ ∈ BT compat F ↔ ∃ p q, BetaPair compat F p q ∧ CNX F p q = τ := by
  classical
  simp [BT]

/-- Every vertex of a `β`-pair lies in the kernel of its triangle. -/
lemma BetaPair.mem_ker {F : Finset (X × Sym2 (Fin m))} {x x' : X}
    (hb : BetaPair compat F x x') : x ∈ Ker F (CNX F x x') ∧ x' ∈ Ker F (CNX F x x') := by
  constructor <;> (rw [mem_Ker]; intro e he; rw [mem_CNX] at he)
  · exact he.1
  · exact he.2

end Beta

/-! ## Preparing the β-triangles, stage 1: mixed kernels -/

section Stage1

variable {compat : X → X → Prop}

open scoped Classical in
noncomputable def Mix (compat : X → X → Prop) (F : Finset (X × Sym2 (Fin m))) : Finset (X × X × X) :=
  univ.filter (fun t => t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 ∧ ¬ compat t.1 t.2.1 ∧
    compat t.2.1 t.2.2 ∧ IsTri (CNX F t.1 t.2.1) ∧ t.2.2 ∈ Ker F (CNX F t.1 t.2.1))

open scoped Classical in
noncomputable def stage1 (compat : X → X → Prop) (F : Finset (X × Sym2 (Fin m))) :
    Finset (X × Sym2 (Fin m)) :=
  F \ (Mix compat F).biUnion (fun t => ({t.1, t.2.1, t.2.2} : Finset X) ×ˢ CNX F t.1 t.2.1)

lemma stage1_sub (F : Finset (X × Sym2 (Fin m))) : stage1 compat F ⊆ F := sdiff_subset

lemma stage1_cost (F : Finset (X × Sym2 (Fin m))) :
    F.card ≤ (stage1 compat F).card + 9 * (Fintype.card X * (alphaO compat F).card) := by
  set D := (Mix compat F).biUnion (fun t => ({t.1, t.2.1, t.2.2} : Finset X) ×ˢ CNX F t.1 t.2.1)
  have h1 : F.card ≤ (stage1 compat F).card + D.card := by
    have := card_sdiff_add_card_inter F D
    have h2 : (F ∩ D).card ≤ D.card := card_le_card inter_subset_right
    have h3 : (stage1 compat F).card = (F \ D).card := by unfold stage1; convert rfl
    omega
  have h2 : D.card ≤ 9 * (Mix compat F).card := by
    calc D.card ≤ ∑ t ∈ Mix compat F, (({t.1, t.2.1, t.2.2} : Finset X) ×ˢ CNX F t.1 t.2.1).card :=
          card_biUnion_le
      _ ≤ ∑ _t ∈ Mix compat F, 9 := by
          apply sum_le_sum
          intro t ht
          simp only [Mix, mem_filter, mem_univ, true_and] at ht
          rw [card_product, ht.2.2.2.2.2.1.card_eq]
          have : ({t.1, t.2.1, t.2.2} : Finset X).card ≤ 3 := card_le_three
          omega
      _ = 9 * (Mix compat F).card := by rw [sum_const, smul_eq_mul, mul_comm]
  have h3 : (Mix compat F).card ≤ Fintype.card X * (alphaO compat F).card := by
    calc (Mix compat F).card ≤ ((univ : Finset X) ×ˢ alphaO compat F).card := by
          apply card_le_card_of_injOn (fun t => (t.1, (t.2.1, t.2.2)))
          · intro t ht
            simp only [Mix, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at ht
            simp only [coe_product, coe_univ, Set.mem_prod, Set.mem_univ, true_and, mem_coe,
              alphaO, mem_filter, mem_offDiag]
            refine ⟨⟨mem_univ _, mem_univ _, ht.2.1⟩, ht.2.2.2.2.1, fun hs => ?_⟩
            apply ht.2.2.2.2.2.1.not_star
            refine star_mono' (fun e he => ?_) hs
            rw [mem_CNX]
            exact ⟨((mem_CNX F).1 he).2, mem_Ker.1 ht.2.2.2.2.2.2 e he⟩
          · intro t _ t' _ h
            simp only [Prod.mk.injEq] at h
            exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
      _ = _ := by rw [card_product, card_univ]
  omega

/-- After stage 1, every `β`-triangle has a pairwise incompatible kernel. -/
lemma stage1_ker (hcs : ∀ a b, compat a b → compat b a) {F : Finset (X × Sym2 (Fin m))}
    (hg : Good1 compat F) {p q : X} (hb : BetaPair compat (stage1 compat F) p q)
    {a b : X} (ha : a ∈ Ker (stage1 compat F) (CNX (stage1 compat F) p q))
    (hb' : b ∈ Ker (stage1 compat F) (CNX (stage1 compat F) p q)) (hab : a ≠ b) :
    ¬ compat a b := by
  classical
  set F1 := stage1 compat F
  set τ := CNX F1 p q with hτ
  have hτt : IsTri τ := hb.2.2
  have hτF : CNX F p q = τ := hb.of_sub (stage1_sub F) hg
  obtain ⟨hp, hq⟩ := hb.mem_ker
  have hKF : ∀ z, z ∈ Ker F1 τ → z ∈ Ker F τ := fun z hz => Ker_mono (stage1_sub F) τ hz
  -- a configuration with triangle `τ` removes its three vertices from the kernel
  have kill : ∀ t ∈ Mix compat F, CNX F t.1 t.2.1 = τ →
      ∀ z ∈ ({t.1, t.2.1, t.2.2} : Finset X), z ∉ Ker F1 τ := by
    intro t ht hct z hz hzK
    obtain ⟨e, he⟩ : τ.Nonempty := by rw [← card_pos, hτt.card_eq]; norm_num
    have h1 := mem_Ker.1 hzK e he
    simp only [F1, stage1, mem_sdiff, mem_biUnion, mem_product, not_exists, not_and] at h1
    exact h1.2 t ht hz (by rw [hct]; exact he)
  have mk : ∀ x x' x'', x ∈ Ker F1 τ → x' ∈ Ker F1 τ → x'' ∈ Ker F1 τ → x ≠ x' → x' ≠ x'' →
      x ≠ x'' → ¬ compat x x' → compat x' x'' → False := by
    intro x x' x'' hx hx' hx'' h1 h2 h3 hnc hc
    have hct : CNX F x x' = τ := CNX_eq_of_ker hg hτt (hKF x hx) (hKF x' hx') h1 hnc
    have ht : (x, x', x'') ∈ Mix compat F := by
      simp only [Mix, mem_filter, mem_univ, true_and]
      exact ⟨h1, h2, h3, hnc, hc, hct ▸ hτt, hct ▸ hKF x'' hx''⟩
    exact kill _ ht hct x (by simp) hx
  intro hc
  have hpq : p ≠ q := hb.1
  have hnpq : ¬ compat p q := hb.2.1
  by_cases hpa : p = a
  · subst hpa
    have hqb : q ≠ b := fun h => hnpq (h ▸ hc)
    exact mk q p b hq hp hb' hpq.symm hab hqb (fun h => hnpq (hcs _ _ h)) hc
  · by_cases hcpa : compat p a
    · have hqa : q ≠ a := fun h => hnpq (h ▸ hcpa)
      exact mk q p a hq hp ha hpq.symm hpa hqa (fun h => hnpq (hcs _ _ h)) hcpa
    · have hpb : p ≠ b := fun h => hcpa (h ▸ hcs _ _ hc)
      exact mk p a b hp ha hb' hpa hab hpb hcpa hc

end Stage1

/-! ## Stage 2: truncating large kernels -/

section Stage2

variable {compat : X → X → Prop}

open scoped Classical in
noncomputable def keep3 (K : Finset X) : Finset X :=
  if h : 3 ≤ K.card then (exists_subset_card_eq h).choose else K

lemma keep3_sub (K : Finset X) : keep3 K ⊆ K := by
  classical
  unfold keep3; split_ifs with h
  · exact (exists_subset_card_eq h).choose_spec.1
  · exact subset_refl _

lemma keep3_card_le (K : Finset X) : (keep3 K).card ≤ 3 := by
  classical
  unfold keep3; split_ifs with h
  · exact (exists_subset_card_eq h).choose_spec.2.le
  · omega

lemma keep3_card (K : Finset X) (h : 3 ≤ K.card) : (keep3 K).card = 3 := by
  classical
  unfold keep3; rw [dif_pos h]; exact (exists_subset_card_eq h).choose_spec.2

lemma sdiff_keep3_empty (K : Finset X) (h : K.card < 3) : K \ keep3 K = ∅ := by
  classical
  unfold keep3; rw [dif_neg (by omega)]; simp

open scoped Classical in
noncomputable def stage2 (compat : X → X → Prop) (F : Finset (X × Sym2 (Fin m))) :
    Finset (X × Sym2 (Fin m)) :=
  F \ (BT compat F).biUnion (fun τ => (Ker F τ \ keep3 (Ker F τ)) ×ˢ τ)

lemma stage2_sub (F : Finset (X × Sym2 (Fin m))) : stage2 compat F ⊆ F := sdiff_subset

lemma mem_CXI (hcs : ∀ a b, compat a b → compat b a) {F : Finset (X × Sym2 (Fin m))} {a b : X} :
    s(a, b) ∈ CXI compat F ↔ a ≠ b ∧ ¬ compat a b ∧ (CNX F a b).Nonempty := by
  classical
  constructor
  · intro h
    obtain ⟨⟨p1, p2⟩, hp, he⟩ := mem_image.1 h
    simp only [mem_filter, mem_offDiag, mem_univ, true_and] at hp
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hp
    · exact ⟨hp.1.symm, fun h => hp.2.1 (hcs _ _ h), by rw [CNX_comm]; exact hp.2.2⟩
  · rintro ⟨h1, h2, h3⟩
    exact mem_image.2 ⟨(a, b), by simp [h1, h2, h3], rfl⟩

lemma CXI_mono (hcs : ∀ a b, compat a b → compat b a) {F F' : Finset (X × Sym2 (Fin m))}
    (h : F' ⊆ F) : CXI compat F' ⊆ CXI compat F := by
  intro q hq
  obtain ⟨⟨a, b⟩, -, rfl⟩ := mem_image.1 hq
  obtain ⟨h1, h2, ⟨e, he⟩⟩ := (mem_CXI hcs).1 hq
  exact (mem_CXI hcs).2 ⟨h1, h2, ⟨e, CNX_mono h a b he⟩⟩

lemma stage2_cost (hcs : ∀ a b, compat a b → compat b a) {F : Finset (X × Sym2 (Fin m))}
    (hg : Good1 compat F) :
    (stage1 compat F).card + (CXI compat (stage2 compat (stage1 compat F))).card ≤
      (stage2 compat (stage1 compat F)).card + (CXI compat (stage1 compat F)).card := by
  classical
  set F1 := stage1 compat F
  set F2 := stage2 compat F1
  have hg1 : Good1 compat F1 := hg.mono (stage1_sub F)
  set D := (BT compat F1).biUnion (fun τ => (Ker F1 τ \ keep3 (Ker F1 τ)) ×ˢ τ)
  have hF2 : F2.card = (F1 \ D).card := by unfold F2 stage2; convert rfl
  have h1 : F1.card ≤ F2.card + D.card := by
    have := card_sdiff_add_card_inter F1 D
    have h2 : (F1 ∩ D).card ≤ D.card := card_le_card inter_subset_right
    omega
  set P := (BT compat F1).biUnion (fun τ =>
    ((Ker F1 τ \ keep3 (Ker F1 τ)) ×ˢ keep3 (Ker F1 τ)).image (fun p => s(p.1, p.2)))
  -- facts about a β-triangle of `F1`
  have hfacts : ∀ τ ∈ BT compat F1, IsTri τ ∧ ∀ z ∈ Ker F1 τ, ∀ w ∈ Ker F1 τ, z ≠ w →
      ¬ compat z w ∧ CNX F1 z w = τ := by
    intro τ hτ
    obtain ⟨p, q, hpq, rfl⟩ := mem_BT.1 hτ
    refine ⟨hpq.2.2, fun z hz w hw hzw => ?_⟩
    have hnc := stage1_ker hcs hg hpq hz hw hzw
    exact ⟨hnc, CNX_eq_of_ker hg1 hpq.2.2 hz hw hzw hnc⟩
  have hD : D.card ≤ P.card := by
    calc D.card ≤ ∑ τ ∈ BT compat F1, ((Ker F1 τ \ keep3 (Ker F1 τ)) ×ˢ τ).card := card_biUnion_le
      _ ≤ ∑ τ ∈ BT compat F1, (((Ker F1 τ \ keep3 (Ker F1 τ)) ×ˢ keep3 (Ker F1 τ)).image
            (fun p => s(p.1, p.2))).card := by
          apply sum_le_sum
          intro τ hτ
          rw [card_image_of_injOn]
          · rw [card_product, card_product]
            by_cases h3 : 3 ≤ (Ker F1 τ).card
            · rw [keep3_card _ h3, (hfacts τ hτ).1.card_eq]
            · rw [sdiff_keep3_empty _ (by omega)]; simp
          · intro p hp p' hp' h
            simp only [coe_product, Set.mem_prod, mem_coe, mem_sdiff] at hp hp'
            rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Prod.ext h1 h2
            · exact absurd (h1 ▸ hp'.2) hp.1.2
      _ = P.card := by
          rw [card_biUnion]
          intro τ hτ τ' hτ' hne
          rw [Function.onFun, disjoint_left]
          intro q hq hq'
          obtain ⟨⟨z, w⟩, hzw, rfl⟩ := mem_image.1 hq
          obtain ⟨⟨z', w'⟩, hzw', he⟩ := mem_image.1 hq'
          simp only [mem_product, mem_sdiff] at hzw hzw'
          have hzw_ne : z ≠ w := fun h => hzw.1.2 (h ▸ hzw.2)
          have hzw_ne' : z' ≠ w' := fun h => hzw'.1.2 (h ▸ hzw'.2)
          have e1 := ((hfacts τ hτ).2 z hzw.1.1 w (keep3_sub _ hzw.2) hzw_ne).2
          have e2 := ((hfacts τ' hτ').2 z' hzw'.1.1 w' (keep3_sub _ hzw'.2) hzw_ne').2
          apply hne
          rw [← e1, ← e2]
          rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact CNX_comm _ _ _
  have hPsub : P ⊆ CXI compat F1 \ CXI compat F2 := by
    intro q hq
    obtain ⟨τ, hτ, hq⟩ := mem_biUnion.1 hq
    obtain ⟨⟨z, w⟩, hzw, rfl⟩ := mem_image.1 hq
    simp only [mem_product, mem_sdiff] at hzw
    have hzw_ne : z ≠ w := fun h => hzw.1.2 (h ▸ hzw.2)
    obtain ⟨hnc, hct⟩ := (hfacts τ hτ).2 z hzw.1.1 w (keep3_sub _ hzw.2) hzw_ne
    have hτne : τ.Nonempty := by rw [← card_pos, (hfacts τ hτ).1.card_eq]; norm_num
    refine mem_sdiff.2 ⟨(mem_CXI hcs).2 ⟨hzw_ne, hnc, hct ▸ hτne⟩, fun h => ?_⟩
    obtain ⟨-, -, ⟨e, he⟩⟩ := (mem_CXI hcs).1 h
    have he1 : e ∈ τ := hct ▸ CNX_mono (stage2_sub F1) z w he
    have hzF2 : (z, e) ∈ F2 := ((mem_CNX F2).1 he).1
    have : (z, e) ∈ D := mem_biUnion.2 ⟨τ, hτ, mem_product.2 ⟨mem_sdiff.2 hzw.1, he1⟩⟩
    have hz' : (z, e) ∈ F1 \ D := by
      unfold F2 stage2 at hzF2; convert hzF2 using 2
    exact (mem_sdiff.1 hz').2 this
  have hP := card_le_card hPsub
  have hmono : CXI compat F2 ⊆ CXI compat F1 := CXI_mono hcs (stage2_sub F1)
  rw [card_sdiff_of_subset hmono] at hP
  have := card_le_card hmono
  omega

/-- After stages 1 and 2: kernels of `β`-triangles are pairwise incompatible of size at most 3. -/
lemma stage2_ker (hcs : ∀ a b, compat a b → compat b a) {F : Finset (X × Sym2 (Fin m))}
    (hg : Good1 compat F) {p q : X}
    (hb : BetaPair compat (stage2 compat (stage1 compat F)) p q) :
    (∀ a ∈ Ker (stage2 compat (stage1 compat F)) (CNX (stage2 compat (stage1 compat F)) p q),
      ∀ b ∈ Ker (stage2 compat (stage1 compat F)) (CNX (stage2 compat (stage1 compat F)) p q),
        a ≠ b → ¬ compat a b) ∧
    (Ker (stage2 compat (stage1 compat F)) (CNX (stage2 compat (stage1 compat F)) p q)).card ≤ 3 := by
  classical
  set F1 := stage1 compat F
  set F2 := stage2 compat F1
  have hg1 : Good1 compat F1 := hg.mono (stage1_sub F)
  have hb1 : BetaPair compat F1 p q := hb.mono_of_sub (stage2_sub F1) hg1
  have hτ : CNX F1 p q = CNX F2 p q := hb.of_sub (stage2_sub F1) hg1
  have hKsub : Ker F2 (CNX F2 p q) ⊆ Ker F1 (CNX F1 p q) := by
    rw [hτ]; exact Ker_mono (stage2_sub F1) _
  refine ⟨fun a ha b hb' hab => stage1_ker hcs hg hb1 (hKsub ha) (hKsub hb') hab, ?_⟩
  have hBT : CNX F1 p q ∈ BT compat F1 := mem_BT.2 ⟨p, q, hb1, rfl⟩
  have hsub : Ker F2 (CNX F2 p q) ⊆ keep3 (Ker F1 (CNX F1 p q)) := by
    intro z hz
    by_contra hzk
    obtain ⟨e, he⟩ : (CNX F1 p q).Nonempty := by rw [← card_pos, hb1.2.2.card_eq]; norm_num
    have h1 : (z, e) ∈ F2 := mem_Ker.1 hz e (hτ ▸ he)
    have h2 : (z, e) ∈ (BT compat F1).biUnion (fun τ => (Ker F1 τ \ keep3 (Ker F1 τ)) ×ˢ τ) :=
      mem_biUnion.2 ⟨_, hBT, mem_product.2 ⟨mem_sdiff.2 ⟨hKsub hz, hzk⟩, he⟩⟩
    have h3 : (z, e) ∈ F1 \ (BT compat F1).biUnion (fun τ => (Ker F1 τ \ keep3 (Ker F1 τ)) ×ˢ τ) := by
      unfold F2 stage2 at h1; convert h1 using 2
    exact (mem_sdiff.1 h3).2 h2
  exact (card_le_card hsub).trans (keep3_card_le _)

end Stage2

/-! ## Stage 3: compatible bridges -/

section Stage3

variable {compat : X → X → Prop}

/-- A compatible chain between two kernel vertices. -/
def Chainy (compat : X → X → Prop) (F : Finset (X × Sym2 (Fin m))) (τ : Finset (Sym2 (Fin m))) :
    Prop :=
  ∃ x ∈ Ker F τ, ∃ x'' ∈ Ker F τ, ∃ x', x ≠ x'' ∧ x ≠ x' ∧ x' ≠ x'' ∧ compat x x' ∧ compat x' x''

open scoped Classical in
noncomputable def stage3 (compat : X → X → Prop) (F : Finset (X × Sym2 (Fin m))) :
    Finset (X × Sym2 (Fin m)) :=
  F \ ((BT compat F).filter (Chainy compat F)).biUnion (fun τ => Ker F τ ×ˢ τ)

lemma stage3_sub (F : Finset (X × Sym2 (Fin m))) : stage3 compat F ⊆ F := sdiff_subset

open scoped Classical in
lemma chains_card {D : ℕ} (hD : ∀ x, (cnb compat x).card ≤ D) :
    ((univ : Finset (X × X × X)).filter (fun p => p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧
      compat p.1 p.2.1 ∧ compat p.2.1 p.2.2)).card ≤ Fintype.card X * D * D := by
  calc _ ≤ ((univ : Finset X).biUnion (fun x₁ => (cnb compat x₁).biUnion
        (fun x₂ => (cnb compat x₂).image (fun x₃ => (x₁, x₂, x₃))))).card := by
        apply card_le_card
        intro p hp
        simp only [mem_filter, mem_univ, true_and] at hp
        simp only [mem_biUnion, mem_univ, true_and, mem_image, cnb, mem_filter]
        exact ⟨p.1, p.2.1, ⟨hp.1.symm, hp.2.2.1⟩, p.2.2, ⟨hp.2.1.symm, hp.2.2.2⟩, rfl⟩
    _ ≤ ∑ x₁ : X, ((cnb compat x₁).biUnion
        (fun x₂ => (cnb compat x₂).image (fun x₃ => (x₁, x₂, x₃)))).card := card_biUnion_le
    _ ≤ ∑ _x₁ : X, D * D := by
        apply sum_le_sum
        intro x₁ _
        calc _ ≤ ∑ x₂ ∈ cnb compat x₁, ((cnb compat x₂).image (fun x₃ => (x₁, x₂, x₃))).card :=
              card_biUnion_le
          _ ≤ ∑ _x₂ ∈ cnb compat x₁, D :=
              sum_le_sum (fun x₂ _ => card_image_le.trans (hD x₂))
          _ ≤ D * D := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ (hD x₁)
    _ = Fintype.card X * D * D := by rw [sum_const, card_univ, smul_eq_mul, mul_assoc]

lemma stage3_cost (hcs : ∀ a b, compat a b → compat b a) {D : ℕ}
    (hD : ∀ x, (cnb compat x).card ≤ D) {F : Finset (X × Sym2 (Fin m))} (hg : Good1 compat F) :
    (stage2 compat (stage1 compat F)).card ≤
      (stage3 compat (stage2 compat (stage1 compat F))).card + 9 * (Fintype.card X * D * D) := by
  classical
  set F2 := stage2 compat (stage1 compat F)
  have hg2 : Good1 compat F2 := (hg.mono (stage1_sub F)).mono (stage2_sub _)
  set Bad := (BT compat F2).filter (Chainy compat F2)
  set Dl := Bad.biUnion (fun τ => Ker F2 τ ×ˢ τ)
  have hF3 : (stage3 compat F2).card = (F2 \ Dl).card := by unfold stage3; convert rfl
  have h1 : F2.card ≤ (stage3 compat F2).card + Dl.card := by
    have := card_sdiff_add_card_inter F2 Dl
    have h2 : (F2 ∩ Dl).card ≤ Dl.card := card_le_card inter_subset_right
    omega
  have hker : ∀ τ ∈ BT compat F2, IsTri τ ∧ (Ker F2 τ).card ≤ 3 ∧
      ∀ z ∈ Ker F2 τ, ∀ w ∈ Ker F2 τ, z ≠ w → CNX F2 z w = τ := by
    intro τ hτ
    obtain ⟨p, q, hpq, rfl⟩ := mem_BT.1 hτ
    obtain ⟨hinc, hc3⟩ := stage2_ker hcs hg hpq
    exact ⟨hpq.2.2, hc3, fun z hz w hw hzw =>
      CNX_eq_of_ker hg2 hpq.2.2 hz hw hzw (hinc z hz w hw hzw)⟩
  have h2 : Dl.card ≤ 9 * Bad.card := by
    calc Dl.card ≤ ∑ τ ∈ Bad, (Ker F2 τ ×ˢ τ).card := card_biUnion_le
      _ ≤ ∑ _τ ∈ Bad, 9 := by
          apply sum_le_sum
          intro τ hτ
          have := hker τ (mem_filter.1 hτ).1
          rw [card_product, this.1.card_eq]
          omega
      _ = 9 * Bad.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have h3 : Bad.card ≤ Fintype.card X * D * D := by
    have hch : ∀ τ ∈ Bad, ∃ t : X × X × X, t.1 ∈ Ker F2 τ ∧ t.2.2 ∈ Ker F2 τ ∧ t.1 ≠ t.2.2 ∧
        t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ compat t.1 t.2.1 ∧ compat t.2.1 t.2.2 := by
      intro τ hτ
      obtain ⟨x, hx, x'', hx'', x', h1, h2, h3, h4, h5⟩ := (mem_filter.1 hτ).2
      exact ⟨(x, x', x''), hx, hx'', h1, h2, h3, h4, h5⟩
    rcases Bad.eq_empty_or_nonempty with hBad | ⟨τ0, hτ0⟩
    · rw [hBad]; simp
    obtain ⟨t0, -⟩ := hch τ0 hτ0
    haveI : Nonempty (X × X × X) := ⟨t0⟩
    choose! f hf using hch
    refine le_trans ?_ (chains_card hD)
    apply card_le_card_of_injOn f
    · intro τ hτ
      obtain ⟨-, -, -, h1, h2, h3, h4⟩ := hf τ hτ
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
      exact ⟨h1, h2, h3, h4⟩
    · intro τ hτ τ' hτ' h
      obtain ⟨a1, a2, a3, -⟩ := hf τ hτ
      obtain ⟨b1, b2, -⟩ := hf τ' hτ'
      have e1 := (hker τ (mem_filter.1 hτ).1).2.2 _ a1 _ a2 a3
      have e2 := (hker τ' (mem_filter.1 hτ').1).2.2 _ b1 _ b2 (h ▸ a3)
      rw [← e1, ← e2, h]
  omega

/-- After the three stages: kernels of `β`-triangles have size 2 or 3, are pairwise
incompatible, and have no compatible bridge. -/
lemma stage3_ker (hcs : ∀ a b, compat a b → compat b a) {F : Finset (X × Sym2 (Fin m))}
    (hg : Good1 compat F) {p q : X}
    (hb : BetaPair compat (stage3 compat (stage2 compat (stage1 compat F))) p q) :
    let F3 := stage3 compat (stage2 compat (stage1 compat F))
    (∀ a ∈ Ker F3 (CNX F3 p q), ∀ b ∈ Ker F3 (CNX F3 p q), a ≠ b → ¬ compat a b) ∧
    (Ker F3 (CNX F3 p q)).card ≤ 3 ∧ ¬ Chainy compat F3 (CNX F3 p q) := by
  classical
  intro F3
  set F2 := stage2 compat (stage1 compat F)
  have hg2 : Good1 compat F2 := (hg.mono (stage1_sub F)).mono (stage2_sub _)
  have hb2 : BetaPair compat F2 p q := hb.mono_of_sub (stage3_sub F2) hg2
  have hτ : CNX F2 p q = CNX F3 p q := hb.of_sub (stage3_sub F2) hg2
  have hKsub : Ker F3 (CNX F3 p q) ⊆ Ker F2 (CNX F2 p q) := by
    rw [hτ]; exact Ker_mono (stage3_sub F2) _
  obtain ⟨hinc, hc3⟩ := stage2_ker hcs hg hb2
  refine ⟨fun a ha b hb' hab => hinc a (hKsub ha) b (hKsub hb') hab,
    (card_le_card hKsub).trans hc3, ?_⟩
  rintro ⟨x, hx, x'', hx'', x', h1, h2, h3, h4, h5⟩
  have hbad : CNX F2 p q ∈ (BT compat F2).filter (Chainy compat F2) :=
    mem_filter.2 ⟨mem_BT.2 ⟨p, q, hb2, rfl⟩, x, hKsub hx, x'', hKsub hx'', x', h1, h2, h3, h4, h5⟩
  obtain ⟨e, he⟩ : (CNX F2 p q).Nonempty := by rw [← card_pos, hb2.2.2.card_eq]; norm_num
  have hp3 : (p, e) ∈ F3 := ((mem_CNX F3).1 (hτ ▸ he)).1
  have hp3' : (p, e) ∈ F2 \ ((BT compat F2).filter (Chainy compat F2)).biUnion
      (fun τ => Ker F2 τ ×ˢ τ) := by
    unfold F3 stage3 at hp3; convert hp3 using 2
  apply (mem_sdiff.1 hp3').2
  exact mem_biUnion.2 ⟨_, hbad, mem_product.2 ⟨hb2.mem_ker.1, he⟩⟩

end Stage3

/-! ## DL3: normalising the three-vertex kernels -/

section DL3

variable {compat : X → X → Prop}

lemma BT_disj {G : Finset (X × Sym2 (Fin m))} (hg2 : Good2 compat G)
    {τ τ' : Finset (Sym2 (Fin m))} (hτ : τ ∈ BT compat G) (hτ' : τ' ∈ BT compat G)
    (hne : (τ ∩ τ').Nonempty) : τ = τ' := by
  obtain ⟨p, q, hpq, rfl⟩ := mem_BT.1 hτ
  obtain ⟨p', q', hpq', rfl⟩ := mem_BT.1 hτ'
  exact hg2 _ _ _ _ hpq hpq' hne

lemma BT_tri {G : Finset (X × Sym2 (Fin m))} {τ : Finset (Sym2 (Fin m))}
    (hτ : τ ∈ BT compat G) : IsTri τ := by
  obtain ⟨p, q, hpq, rfl⟩ := mem_BT.1 hτ
  exact hpq.2.2

open scoped Classical in
/-- Ordered vertices of a triangle. -/
noncomputable def triV (h0 : Fin m) (τ : Finset (Sym2 (Fin m))) : Fin m × Fin m × Fin m :=
  if h : IsTri τ then (h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose)
  else (h0, h0, h0)

lemma triV_spec (h0 : Fin m) {τ : Finset (Sym2 (Fin m))} (h : IsTri τ) :
    (triV h0 τ).1 < (triV h0 τ).2.1 ∧ (triV h0 τ).2.1 < (triV h0 τ).2.2 ∧
      τ = tri (triV h0 τ).1 (triV h0 τ).2.1 (triV h0 τ).2.2 := by
  classical
  rw [triV, dif_pos h]
  exact h.choose_spec.choose_spec.choose_spec

/-- A compatible pair inside a set. -/
def HasCompatPair (compat : X → X → Prop) (A : Finset X) : Prop :=
  ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ compat u v

open scoped Classical in
noncomputable def keepE (compat : X → X → Prop) (G : Finset (X × Sym2 (Fin m))) (h0 : Fin m)
    (τ : Finset (Sym2 (Fin m))) : Sym2 (Fin m) :=
  if HasCompatPair compat (Nb G s((triV h0 τ).1, (triV h0 τ).2.1)) then
    s((triV h0 τ).1, (triV h0 τ).2.1) else s((triV h0 τ).1, (triV h0 τ).2.2)

open scoped Classical in
noncomputable def xpp (G : Finset (X × Sym2 (Fin m))) (x0 : X) (τ : Finset (Sym2 (Fin m))) : X :=
  if h : (Ker G τ).Nonempty then h.choose else x0

lemma xpp_mem {G : Finset (X × Sym2 (Fin m))} (x0 : X) {τ : Finset (Sym2 (Fin m))}
    (h : (Ker G τ).Nonempty) : xpp G x0 τ ∈ Ker G τ := by
  classical
  rw [xpp, dif_pos h]; exact h.choose_spec

open scoped Classical in
noncomputable def BT3 (compat : X → X → Prop) (G : Finset (X × Sym2 (Fin m))) :
    Finset (Finset (Sym2 (Fin m))) :=
  (BT compat G).filter (fun τ => (Ker G τ).card = 3)

open scoped Classical in
noncomputable def Del3 (compat : X → X → Prop) (G : Finset (X × Sym2 (Fin m))) (h0 : Fin m)
    (x0 : X) : Finset (X × Sym2 (Fin m)) :=
  (BT3 compat G).biUnion (fun τ => {xpp G x0 τ} ×ˢ (τ.erase (keepE compat G h0 τ)))

open scoped Classical in
noncomputable def E0s (compat : X → X → Prop) (G : Finset (X × Sym2 (Fin m))) (x0 : X) :
    Finset (Sym2 X) :=
  (BT3 compat G).biUnion (fun τ => ((Ker G τ).erase (xpp G x0 τ)).image
    (fun w => s(w, xpp G x0 τ)))

lemma keepE_mem (h0 : Fin m) {G : Finset (X × Sym2 (Fin m))} {τ : Finset (Sym2 (Fin m))}
    (h : IsTri τ) : keepE compat G h0 τ ∈ τ := by
  classical
  obtain ⟨h1, h2, h3⟩ := triV_spec h0 h
  unfold keepE
  rcases hT : triV h0 τ with ⟨a, b, c⟩
  rw [hT] at h1 h2 h3
  simp only at h1 h2 h3 ⊢
  split_ifs
  · rw [h3]; simp [tri]
  · rw [h3]; simp [tri]

lemma keepE_ne_bc (h0 : Fin m) {G : Finset (X × Sym2 (Fin m))} {τ : Finset (Sym2 (Fin m))}
    (h : IsTri τ) : keepE compat G h0 τ ≠ s((triV h0 τ).2.1, (triV h0 τ).2.2) := by
  classical
  obtain ⟨h1, h2, -⟩ := triV_spec h0 h
  unfold keepE
  rcases hT : triV h0 τ with ⟨a, b, c⟩
  rw [hT] at h1 h2
  simp only at h1 h2 ⊢
  split_ifs
  · intro he; rw [Sym2.eq_iff] at he; omega
  · intro he; rw [Sym2.eq_iff] at he; omega

/-- Membership in `G \ Del3` for an edge of a `β`-triangle. -/
lemma mem_F0_tri {G : Finset (X × Sym2 (Fin m))} (hg2 : Good2 compat G) (h0 : Fin m) (x0 : X)
    {τ : Finset (Sym2 (Fin m))} (hτ : τ ∈ BT compat G) {z : X} {e : Sym2 (Fin m)}
    (he : e ∈ τ) :
    (z, e) ∈ G \ Del3 compat G h0 x0 ↔ (z, e) ∈ G ∧
      ¬ (τ ∈ BT3 compat G ∧ z = xpp G x0 τ ∧ e ≠ keepE compat G h0 τ) := by
  classical
  rw [mem_sdiff]
  apply and_congr_right
  intro _
  constructor
  · intro hnot ⟨h3, hz, hke⟩
    apply hnot
    exact mem_biUnion.2 ⟨τ, h3, mem_product.2 ⟨by simp [hz], mem_erase.2 ⟨hke, he⟩⟩⟩
  · intro hnot hD
    obtain ⟨τ', hτ', hm⟩ := mem_biUnion.1 hD
    rw [mem_product, mem_singleton, mem_erase] at hm
    have hτ'BT : τ' ∈ BT compat G := (mem_filter.1 hτ').1
    have heq : τ' = τ := BT_disj hg2 hτ'BT hτ ⟨e, mem_inter.2 ⟨hm.2.2, he⟩⟩
    subst heq
    exact hnot ⟨hτ', hm.1, hm.2.1⟩

lemma mem_F0_off {G : Finset (X × Sym2 (Fin m))} (h0 : Fin m) (x0 : X) {z : X}
    {e : Sym2 (Fin m)} (he : ∀ τ ∈ BT compat G, e ∉ τ) :
    (z, e) ∈ G \ Del3 compat G h0 x0 ↔ (z, e) ∈ G := by
  classical
  rw [mem_sdiff]
  refine ⟨fun h => h.1, fun h => ⟨h, fun hD => ?_⟩⟩
  obtain ⟨τ', hτ', hm⟩ := mem_biUnion.1 hD
  rw [mem_product, mem_singleton, mem_erase] at hm
  exact he τ' (mem_filter.1 hτ').1 hm.2.2

/-- Kernel property after the three stages. -/
def KerProp (compat : X → X → Prop) (G : Finset (X × Sym2 (Fin m))) : Prop :=
  ∀ σ ∈ BT compat G, (∀ a ∈ Ker G σ, ∀ b ∈ Ker G σ, a ≠ b → ¬ compat a b) ∧
    (Ker G σ).card ≤ 3 ∧ ¬ Chainy compat G σ

lemma dl3_cost {G : Finset (X × Sym2 (Fin m))} (hg1 : Good1 compat G) (hg2 : Good2 compat G)
    (hKP : KerProp compat G) (h0 : Fin m) (x0 : X) :
    G.card ≤ (G \ Del3 compat G h0 x0).card + (E0s compat G x0).card := by
  classical
  have h1 : G.card ≤ (G \ Del3 compat G h0 x0).card + (Del3 compat G h0 x0).card := by
    have := card_sdiff_add_card_inter G (Del3 compat G h0 x0)
    have h2 := card_le_card (inter_subset_right (s₁ := G) (s₂ := Del3 compat G h0 x0))
    omega
  have h2 : (Del3 compat G h0 x0).card ≤ ∑ _τ ∈ BT3 compat G, 2 := by
    calc _ ≤ ∑ τ ∈ BT3 compat G, ({xpp G x0 τ} ×ˢ (τ.erase (keepE compat G h0 τ))).card :=
          card_biUnion_le
      _ ≤ _ := by
          apply sum_le_sum
          intro τ hτ
          have ht := BT_tri (mem_filter.1 hτ).1
          rw [card_product, card_singleton, card_erase_of_mem (keepE_mem h0 ht), ht.card_eq]
  have h3 : (E0s compat G x0).card = ∑ _τ ∈ BT3 compat G, 2 := by
    rw [E0s, card_biUnion]
    · apply sum_congr rfl
      intro τ hτ
      have hK := (mem_filter.1 hτ).2
      have hne : (Ker G τ).Nonempty := by rw [← card_pos, hK]; norm_num
      rw [card_image_of_injOn, card_erase_of_mem (xpp_mem x0 hne), hK]
      intro w _ w' _ h
      simpa using Sym2.congr_right.1 (by simpa [Sym2.eq_swap] using h)
    · intro τ hτ τ' hτ' hne
      rw [Function.onFun, disjoint_left]
      intro q hq hq'
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hq
      obtain ⟨w', hw', he⟩ := mem_image.1 hq'
      have hb : ∀ σ ∈ BT3 compat G, ∀ v ∈ (Ker G σ).erase (xpp G x0 σ),
          CNX G v (xpp G x0 σ) = σ := by
        intro σ hσ v hv
        have hσBT := (mem_filter.1 hσ).1
        have hne : (Ker G σ).Nonempty := by
          rw [← card_pos, (mem_filter.1 hσ).2]; norm_num
        exact CNX_eq_of_ker hg1 (BT_tri hσBT) (mem_of_mem_erase hv) (xpp_mem x0 hne)
          (ne_of_mem_erase hv) ((hKP σ hσBT).1 _ (mem_of_mem_erase hv) _ (xpp_mem x0 hne)
            (ne_of_mem_erase hv))
      apply hne
      rw [← hb τ hτ w hw, ← hb τ' hτ' w' hw']
      rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, CNX_comm]
  omega

/-- Facts about `E0s`: each member comes from a three-kernel triangle and its extra vertex. -/
lemma mem_E0s {G : Finset (X × Sym2 (Fin m))} (x0 : X) {q : Sym2 X} :
    q ∈ E0s compat G x0 ↔ ∃ τ ∈ BT3 compat G, ∃ w ∈ (Ker G τ).erase (xpp G x0 τ),
      q = s(w, xpp G x0 τ) := by
  classical
  simp only [E0s, mem_biUnion, mem_image]
  constructor
  · rintro ⟨τ, hτ, w, hw, rfl⟩; exact ⟨τ, hτ, w, hw, rfl⟩
  · rintro ⟨τ, hτ, w, hw, rfl⟩; exact ⟨τ, hτ, w, hw, rfl⟩

lemma ker_nonempty_of_BT3 {G : Finset (X × Sym2 (Fin m))} {τ : Finset (Sym2 (Fin m))}
    (hτ : τ ∈ BT3 compat G) : (Ker G τ).Nonempty := by
  rw [← card_pos, (mem_filter.1 hτ).2]; norm_num

/-- The common neighbourhood of an `E0` pair in `F0` lies in the kept edge. -/
lemma E0_CNX {G : Finset (X × Sym2 (Fin m))} (hg1 : Good1 compat G) (hg2 : Good2 compat G)
    (hKP : KerProp compat G) (h0 : Fin m) (x0 : X) {τ : Finset (Sym2 (Fin m))}
    (hτ : τ ∈ BT3 compat G) {w : X} (hw : w ∈ (Ker G τ).erase (xpp G x0 τ)) :
    CNX G w (xpp G x0 τ) = τ ∧
    CNX (G \ Del3 compat G h0 x0) w (xpp G x0 τ) ⊆ {keepE compat G h0 τ} ∧
    keepE compat G h0 τ ∈ CNX (G \ Del3 compat G h0 x0) w (xpp G x0 τ) := by
  classical
  have hτBT := (mem_filter.1 hτ).1
  have ht := BT_tri hτBT
  have hne := ker_nonempty_of_BT3 hτ
  have hxk := xpp_mem x0 hne
  have hwk := mem_of_mem_erase hw
  have hwx := ne_of_mem_erase hw
  have hct : CNX G w (xpp G x0 τ) = τ := CNX_eq_of_ker hg1 ht hwk hxk hwx
    ((hKP τ hτBT).1 _ hwk _ hxk hwx)
  refine ⟨hct, ?_, ?_⟩
  · intro e he
    rw [mem_singleton]
    have he' : e ∈ τ := hct ▸ CNX_mono sdiff_subset _ _ he
    rw [mem_CNX] at he
    by_contra hk
    have := (mem_F0_tri hg2 h0 x0 hτBT he').1 he.2
    exact this.2 ⟨hτ, rfl, hk⟩
  · have hk := keepE_mem (compat := compat) (G := G) h0 ht
    rw [mem_CNX, mem_F0_tri hg2 h0 x0 hτBT hk, mem_F0_tri hg2 h0 x0 hτBT hk]
    refine ⟨⟨mem_Ker.1 hwk _ hk, fun h => hwx h.2.1⟩, ⟨mem_Ker.1 hxk _ hk, fun h => h.2.2 rfl⟩⟩

/-- `β`-pairs not in `E0s` keep their triangle. -/
lemma beta_F0 {G : Finset (X × Sym2 (Fin m))} (hg1 : Good1 compat G) (hg2 : Good2 compat G)
    (hKP : KerProp compat G) (hcs : ∀ a b, compat a b → compat b a) (h0 : Fin m) (x0 : X)
    {x x' : X} (hb : BetaPair compat G x x') (hE : s(x, x') ∉ E0s compat G x0) :
    CNX (G \ Del3 compat G h0 x0) x x' = CNX G x x' := by
  classical
  have hτBT : CNX G x x' ∈ BT compat G := mem_BT.2 ⟨x, x', hb, rfl⟩
  obtain ⟨hxk, hx'k⟩ := hb.mem_ker
  apply Subset.antisymm (CNX_mono sdiff_subset x x')
  intro e he
  rw [mem_CNX, mem_F0_tri hg2 h0 x0 hτBT he, mem_F0_tri hg2 h0 x0 hτBT he]
  rw [mem_CNX] at he
  refine ⟨⟨he.1, fun ⟨h3, hx, _⟩ => ?_⟩, ⟨he.2, fun ⟨h3, hx, _⟩ => ?_⟩⟩
  · apply hE; rw [mem_E0s]
    refine ⟨_, h3, x', mem_erase.2 ⟨fun h => hb.1 (hx.trans h.symm), hx'k⟩, ?_⟩
    rw [Sym2.eq_swap, ← hx]
  · apply hE; rw [mem_E0s]
    exact ⟨_, h3, x, mem_erase.2 ⟨fun h => hb.1 (h.trans hx.symm), hxk⟩, by rw [← hx]⟩

end DL3

/-! ## DL5: the structure after the pass -/

section DL5

variable {compat : X → X → Prop} (hcs : ∀ a b, compat a b → compat b a)
  {G : Finset (X × Sym2 (Fin m))} (hg1 : Good1 compat G) (hg2 : Good2 compat G)
  (hKP : KerProp compat G) (h0 : Fin m) (x0 : X) {Fn : Finset (X × Sym2 (Fin m))}
  (hFn0 : Fn ⊆ G \ Del3 compat G h0 x0)
  (hFn : ∀ x x', x ≠ x' → ¬ compat x x' → (CNX (G \ Del3 compat G h0 x0) x x').Nonempty →
    s(x, x') ∉ E0s compat G x0 → ∀ e ∈ CNX Fn x x', gS (CNX (G \ Del3 compat G h0 x0) x x') h0 ∉ e)

include hcs hg1 hg2 hKP hFn0 hFn in
/-- Every surviving incompatible pair is a `β`-pair of `G`, surviving on `bc` or the kept edge. -/
lemma cn_Fn {x x' : X} (hxx' : x ≠ x') (hnc : ¬ compat x x') {e : Sym2 (Fin m)}
    (he : e ∈ CNX Fn x x') :
    BetaPair compat G x x' ∧ e ∈ CNX G x x' ∧
      (s(x, x') ∈ E0s compat G x0 → e = keepE compat G h0 (CNX G x x')) ∧
      (s(x, x') ∉ E0s compat G x0 →
        e = s((triV h0 (CNX G x x')).2.1, (triV h0 (CNX G x x')).2.2)) := by
  classical
  set F0 := G \ Del3 compat G h0 x0
  have heF0 : e ∈ CNX F0 x x' := CNX_mono hFn0 x x' he
  have heG : e ∈ CNX G x x' := CNX_mono sdiff_subset x x' heF0
  by_cases hE : s(x, x') ∈ E0s compat G x0
  · obtain ⟨τ, hτ, w, hw, hq⟩ := (mem_E0s x0).1 hE
    obtain ⟨hct, hsub, -⟩ := E0_CNX hg1 hg2 hKP h0 x0 hτ hw
    have hor : CNX G x x' = CNX G w (xpp G x0 τ) ∧
        CNX F0 x x' = CNX F0 w (xpp G x0 τ) := by
      rcases Sym2.eq_iff.1 hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨CNX_comm _ _ _, CNX_comm _ _ _⟩
    have hτt := BT_tri (mem_filter.1 hτ).1
    have hτx : IsTri (CNX G x x') := by rw [hor.1, hct]; exact hτt
    refine ⟨⟨hxx', hnc, hτx⟩, heG, fun _ => ?_, fun h => absurd hE h⟩
    have := hsub (hor.2 ▸ heF0)
    rw [mem_singleton] at this
    rw [hor.1, hct]; exact this
  · have hne : (CNX F0 x x').Nonempty := ⟨e, heF0⟩
    have hav := hFn x x' hxx' hnc hne hE e he
    by_cases ht : IsTri (CNX F0 x x')
    · obtain ⟨a, b, c, h1, h2, hS⟩ := ht
      have hb0 : BetaPair compat F0 x x' := ⟨hxx', hnc, ⟨a, b, c, h1, h2, hS⟩⟩
      have hGeq : CNX G x x' = CNX F0 x x' := hb0.of_sub sdiff_subset hg1
      have hga := gS_tri h1 h2 hS h0
      rw [hga] at hav
      have hspec := triV_spec h0 (show IsTri (CNX G x x') from hGeq ▸ ⟨a, b, c, h1, h2, hS⟩)
      obtain ⟨g1, g2, g3⟩ := hspec
      have hv := verts_of_tri g1 g2 h1 h2 (g3.symm.trans (hGeq.trans hS))
      refine ⟨hb0.mono_of_sub sdiff_subset hg1, heG, fun h => absurd h hE, fun _ => ?_⟩
      rw [hv.2.1, hv.2.2]
      have hm := hS ▸ heF0
      simp only [mem_tri] at hm
      rcases hm with rfl | rfl | rfl
      · exact absurd (Sym2.mem_mk_left a b) hav
      · rfl
      · exact absurd (Sym2.mem_mk_left a c) hav
    · exfalso
      have hg0 : Good1 compat F0 := hg1.mono sdiff_subset
      rcases hg0 x x' hxx' hnc with hs | ht'
      · exact hav (gS_star hs ht h0 e heF0)
      · exact ht ht'

include hcs hg1 hg2 hKP hFn0 hFn in
/-- A non-compatible neighbourhood lies in the kernel of the `β`-triangle through `e`. -/
lemma yn_structure {e : Sym2 (Fin m)} (hnc : ¬ CompatSet compat (Nb Fn e)) :
    ∃ x x', x ∈ Nb Fn e ∧ x' ∈ Nb Fn e ∧ x ≠ x' ∧ ¬ compat x x' ∧
      BetaPair compat G x x' ∧ e ∈ CNX G x x' ∧ Nb Fn e ⊆ Ker G (CNX G x x') := by
  classical
  simp only [CompatSet, not_forall] at hnc
  obtain ⟨x, hx, x', hx', hxx', hnc'⟩ := hnc
  have he : e ∈ CNX Fn x x' := by rw [mem_CNX]; exact ⟨(mem_Nb Fn).1 hx, (mem_Nb Fn).1 hx'⟩
  obtain ⟨hb, heG, -, -⟩ := cn_Fn hcs hg1 hg2 hKP h0 x0 hFn0 hFn hxx' hnc' he
  have hτBT : CNX G x x' ∈ BT compat G := mem_BT.2 ⟨x, x', hb, rfl⟩
  obtain ⟨hxk, hx'k⟩ := hb.mem_ker
  refine ⟨x, x', hx, hx', hxx', hnc', hb, heG, fun v hv => ?_⟩
  by_cases hvx : v = x
  · rw [hvx]; exact hxk
  by_cases hvx' : v = x'
  · rw [hvx']; exact hx'k
  have hsame : ∀ w, w ∈ Nb Fn e → v ≠ w → ¬ compat v w → v ∈ Ker G (CNX G x x') := by
    intro w hw hvw hncw
    have he' : e ∈ CNX Fn v w := by rw [mem_CNX]; exact ⟨(mem_Nb Fn).1 hv, (mem_Nb Fn).1 hw⟩
    obtain ⟨hb', heG', -, -⟩ := cn_Fn hcs hg1 hg2 hKP h0 x0 hFn0 hFn hvw hncw he'
    have hτ' : CNX G v w ∈ BT compat G := mem_BT.2 ⟨v, w, hb', rfl⟩
    have heq := BT_disj hg2 hτ' hτBT ⟨e, mem_inter.2 ⟨heG', heG⟩⟩
    rw [← heq]; exact hb'.mem_ker.1
  by_cases hc1 : compat v x
  · by_cases hc2 : compat v x'
    · exfalso
      exact (hKP _ hτBT).2.2 ⟨x, hxk, x', hx'k, v, hxx', Ne.symm hvx, hvx', hcs _ _ hc1, hc2⟩
    · exact hsame x' hx' hvx' hc2
  · exact hsame x hx hvx hc1

include hcs hg1 hg2 hKP hFn0 hFn in
/-- A non-compatible neighbourhood is exactly a `β`-pair. -/
lemma yn_pair {e : Sym2 (Fin m)} (hnc : ¬ CompatSet compat (Nb Fn e)) :
    ∃ x x', Nb Fn e = {x, x'} ∧ BetaPair compat G x x' ∧ e ∈ CNX G x x' := by
  classical
  obtain ⟨x, x', hx, hx', hxx', hnc', hb, heG, hsub⟩ :=
    yn_structure hcs hg1 hg2 hKP h0 x0 hFn0 hFn hnc
  refine ⟨x, x', ?_, hb, heG⟩
  set τ := CNX G x x' with hτdef
  have hτBT : τ ∈ BT compat G := mem_BT.2 ⟨x, x', hb, rfl⟩
  have hK3 := (hKP τ hτBT).2.1
  have hpair : ({x, x'} : Finset X) ⊆ Nb Fn e := by
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  by_contra hneq
  have hlt : ({x, x'} : Finset X).card < (Nb Fn e).card :=
    card_lt_card (ssubset_of_subset_of_ne hpair (Ne.symm hneq))
  rw [card_pair hxx'] at hlt
  have hN3 : (Nb Fn e).card = 3 := by have := card_le_card hsub; omega
  have hNK : Nb Fn e = Ker G τ := eq_of_subset_of_card_le hsub (by omega)
  have hτ3 : τ ∈ BT3 compat G := mem_filter.2 ⟨hτBT, by rw [← hNK, hN3]⟩
  have hKne := ker_nonempty_of_BT3 hτ3
  set z := xpp G x0 τ
  have hz : z ∈ Ker G τ := xpp_mem x0 hKne
  -- the two other kernel vertices
  have h1lt : 1 < ((Ker G τ).erase z).card := by
    rw [card_erase_of_mem hz, ← hNK, hN3]; norm_num
  obtain ⟨y₁, hy₁, y₂, hy₂, hy⟩ := one_lt_card.1 h1lt
  have hy₁k := mem_of_mem_erase hy₁
  have hy₂k := mem_of_mem_erase hy₂
  have hinc := (hKP τ hτBT).1 _ hy₁k _ hy₂k hy
  have hct : CNX G y₁ y₂ = τ := CNX_eq_of_ker hg1 (BT_tri hτBT) hy₁k hy₂k hy hinc
  have hE : s(y₁, y₂) ∉ E0s compat G x0 := by
    intro hE
    obtain ⟨σ, hσ, w, hw, hq⟩ := (mem_E0s x0).1 hE
    obtain ⟨hcσ, -, -⟩ := E0_CNX hg1 hg2 hKP h0 x0 hσ hw
    have hστ : σ = τ := by
      rw [← hcσ, ← hct]
      rcases Sym2.eq_iff.1 hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, CNX_comm]
    rcases Sym2.eq_iff.1 hq with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact ne_of_mem_erase hy₂ (by rw [h2, hστ])
    · exact ne_of_mem_erase hy₁ (by rw [h1, hστ])
  have hey : e ∈ CNX Fn y₁ y₂ := by
    rw [mem_CNX]
    exact ⟨(mem_Nb Fn).1 (hNK ▸ hy₁k), (mem_Nb Fn).1 (hNK ▸ hy₂k)⟩
  obtain ⟨-, -, -, hbc⟩ := cn_Fn hcs hg1 hg2 hKP h0 x0 hFn0 hFn hy hinc hey
  have hbc' := hbc hE
  rw [hct] at hbc'
  have hzF : (z, e) ∈ G \ Del3 compat G h0 x0 := hFn0 ((mem_Nb Fn).1 (hNK ▸ hz))
  have heτ : e ∈ τ := hτdef ▸ heG
  have := ((mem_F0_tri hg2 h0 x0 hτBT heτ).1 hzF).2
  apply this
  refine ⟨hτ3, rfl, ?_⟩
  rw [hbc']
  exact (keepE_ne_bc h0 (BT_tri hτBT)).symm

include hcs hg1 hg2 hKP hFn0 hFn in
/-- Which edges of a `β`-triangle can carry a non-compatible neighbourhood. -/
lemma tri_status {τ : Finset (Sym2 (Fin m))} (hτ : τ ∈ BT compat G) {e : Sym2 (Fin m)}
    (he : e ∈ τ) (hnc : ¬ CompatSet compat (Nb Fn e)) :
    e = s((triV h0 τ).2.1, (triV h0 τ).2.2) ∨
      (τ ∈ BT3 compat G ∧ e = keepE compat G h0 τ) := by
  classical
  obtain ⟨x, x', hx, hx', hxx', hnc', hb, heG, -⟩ :=
    yn_structure hcs hg1 hg2 hKP h0 x0 hFn0 hFn hnc
  have hτ' : CNX G x x' ∈ BT compat G := mem_BT.2 ⟨x, x', hb, rfl⟩
  have heq : CNX G x x' = τ := BT_disj hg2 hτ' hτ ⟨e, mem_inter.2 ⟨heG, he⟩⟩
  have he' : e ∈ CNX Fn x x' := by rw [mem_CNX]; exact ⟨(mem_Nb Fn).1 hx, (mem_Nb Fn).1 hx'⟩
  obtain ⟨-, -, hk, hbc⟩ := cn_Fn hcs hg1 hg2 hKP h0 x0 hFn0 hFn hxx' hnc' he'
  rw [heq] at hk hbc
  by_cases hE : s(x, x') ∈ E0s compat G x0
  · right
    refine ⟨?_, hk hE⟩
    obtain ⟨σ, hσ, w, hw, hq⟩ := (mem_E0s x0).1 hE
    obtain ⟨hcσ, -, -⟩ := E0_CNX hg1 hg2 hKP h0 x0 hσ hw
    have : σ = τ := by
      rw [← hcσ, ← heq]
      rcases Sym2.eq_iff.1 hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, CNX_comm]
    rw [← this]; exact hσ
  · exact Or.inl (hbc hE)

/-- The moreover replacement for a triangle. -/
def Moreover (compat : X → X → Prop) (N : Sym2 (Fin m) → Finset X) (a b c : Fin m) : Prop :=
  (N s(a, b)).card ≤ 1 ∨ (N s(b, c)).card ≤ 1 ∨ (N s(a, c)).card ≤ 1 ∨
    (CompatSet compat (N s(a, b)) ∧ CompatSet compat (N s(b, c))) ∨
    (CompatSet compat (N s(a, b)) ∧ CompatSet compat (N s(a, c))) ∨
    (CompatSet compat (N s(b, c)) ∧ CompatSet compat (N s(a, c)))

lemma card_le_one_of_compat {A B : Finset X} (hA : CompatSet compat A)
    (hB : ¬ HasCompatPair compat B) (h : A ⊆ B) : A.card ≤ 1 := by
  rw [card_le_one]
  intro u hu v hv
  by_contra huv
  exact hB ⟨u, h hu, v, h hv, huv, hA u hu v hv huv⟩

open scoped Classical in
lemma keepE_eq (h0 : Fin m) (G : Finset (X × Sym2 (Fin m))) (τ : Finset (Sym2 (Fin m))) :
    keepE compat G h0 τ = if HasCompatPair compat (Nb G s((triV h0 τ).1, (triV h0 τ).2.1)) then
      s((triV h0 τ).1, (triV h0 τ).2.1) else s((triV h0 τ).1, (triV h0 τ).2.2) := by
  classical
  unfold keepE; congr 1

include hcs hg1 hg2 hKP hFn0 hFn in
lemma moreover_Fn {τ : Finset (Sym2 (Fin m))} (hτ : τ ∈ BT compat G)
    (hU : ¬ (τ ∈ BT3 compat G ∧
      HasCompatPair compat (Nb G s((triV h0 τ).1, (triV h0 τ).2.1)) ∧
      ¬ CompatSet compat (Nb Fn s((triV h0 τ).1, (triV h0 τ).2.1)))) :
    Moreover compat (Nb Fn) (triV h0 τ).1 (triV h0 τ).2.1 (triV h0 τ).2.2 := by
  classical
  obtain ⟨h1, h2, h3⟩ := triV_spec h0 (BT_tri hτ)
  set a := (triV h0 τ).1
  set b := (triV h0 τ).2.1
  set c := (triV h0 τ).2.2
  have hab : s(a, b) ∈ τ := by rw [h3]; simp [tri]
  have hac : s(a, c) ∈ τ := by rw [h3]; simp [tri]
  have n1 : s(a, b) ≠ s(b, c) := by intro h; rw [Sym2.eq_iff] at h; omega
  have n2 : s(a, c) ≠ s(b, c) := by intro h; rw [Sym2.eq_iff] at h; omega
  have n3 : s(a, b) ≠ s(a, c) := by intro h; rw [Sym2.eq_iff] at h; omega
  have hk := keepE_eq (compat := compat) h0 G τ
  have st := fun {e} (he : e ∈ τ) (hnc : ¬ CompatSet compat (Nb Fn e)) =>
    tri_status hcs hg1 hg2 hKP h0 x0 hFn0 hFn hτ he hnc
  unfold Moreover
  by_cases h3k : τ ∈ BT3 compat G
  · by_cases hcp : HasCompatPair compat (Nb G s(a, b))
    · rw [if_pos hcp] at hk
      have cac : CompatSet compat (Nb Fn s(a, c)) := by
        by_contra hn
        rcases st hac hn with h | ⟨-, h⟩
        · exact n2 h
        · exact n3 (hk ▸ h).symm
      have cab : CompatSet compat (Nb Fn s(a, b)) := by
        by_contra hn
        exact hU ⟨h3k, hcp, hn⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cab, cac⟩))))
    · rw [if_neg hcp] at hk
      have cab : CompatSet compat (Nb Fn s(a, b)) := by
        by_contra hn
        rcases st hab hn with h | ⟨-, h⟩
        · exact n1 h
        · exact n3 (hk ▸ h)
      left
      exact card_le_one_of_compat cab hcp (Nb_mono (hFn0.trans sdiff_subset) _)
  · have cab : CompatSet compat (Nb Fn s(a, b)) := by
      by_contra hn
      rcases st hab hn with h | ⟨h, -⟩
      · exact n1 h
      · exact h3k h
    have cac : CompatSet compat (Nb Fn s(a, c)) := by
      by_contra hn
      rcases st hac hn with h | ⟨h, -⟩
      · exact n2 h
      · exact h3k h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cab, cac⟩))))

omit [Fintype X] [DecidableEq X] in
lemma triV_edges (h0 : Fin m) {τ : Finset (Sym2 (Fin m))} (h : IsTri τ) :
    s((triV h0 τ).1, (triV h0 τ).2.1) ∈ τ ∧ s((triV h0 τ).2.1, (triV h0 τ).2.2) ∈ τ ∧
      s((triV h0 τ).1, (triV h0 τ).2.2) ∈ τ := by
  obtain ⟨h1, h2, h3⟩ := triV_spec h0 h
  rcases hT : triV h0 τ with ⟨a, b, c⟩
  rw [hT] at h1 h2 h3
  simp only at h1 h2 h3 ⊢
  rw [h3]; simp [tri]

include hcs hg1 hg2 hKP hFn0 hFn in
/-- The final edge exchange. -/
theorem exchange : ∃ Fs ⊆ G, Fn.card ≤ Fs.card ∧
    (∀ e, CompatSet compat (Nb Fs e) ∨
      ∃ x x', Nb Fs e = {x, x'} ∧ BetaPair compat G x x' ∧ e ∈ CNX G x x') ∧
    (∀ τ ∈ BT compat G, Moreover compat (Nb Fs) (triV h0 τ).1 (triV h0 τ).2.1 (triV h0 τ).2.2) ∧
    (∀ e, (∀ τ ∈ BT compat G, e ∉ τ) → Nb Fs e = Nb Fn e) := by
  classical
  haveI : Nonempty X := ⟨x0⟩
  set abE : Finset (Sym2 (Fin m)) → Sym2 (Fin m) := fun τ => s((triV h0 τ).1, (triV h0 τ).2.1)
    with habE
  set Unres := (BT3 compat G).filter (fun τ => HasCompatPair compat (Nb G (abE τ)) ∧
    ¬ CompatSet compat (Nb Fn (abE τ))) with hUnres
  have hUBT : ∀ τ ∈ Unres, τ ∈ BT compat G := fun τ h => (mem_filter.1 (mem_filter.1 h).1).1
  have hab_mem : ∀ τ ∈ BT compat G, abE τ ∈ τ := by
    intro τ hτ
    exact (triV_edges h0 (BT_tri hτ)).1
  have hab_inj : ∀ τ ∈ Unres, ∀ τ' ∈ BT compat G, abE τ ∈ τ' → τ = τ' := fun τ h τ' h' hm =>
    BT_disj hg2 (hUBT τ h) h' ⟨abE τ, mem_inter.2 ⟨hab_mem τ (hUBT τ h), hm⟩⟩
  have hpair : ∀ τ ∈ Unres, ∃ uv : X × X, uv.1 ∈ Nb G (abE τ) ∧ uv.2 ∈ Nb G (abE τ) ∧
      uv.1 ≠ uv.2 ∧ compat uv.1 uv.2 := by
    intro τ h
    obtain ⟨u, hu, v, hv, huv, hc⟩ := (mem_filter.1 h).2.1
    exact ⟨(u, v), hu, hv, huv, hc⟩
  choose! UV hUV using hpair
  set U : Finset (Sym2 (Fin m)) → Finset X := fun τ => {(UV τ).1, (UV τ).2} with hUdef
  set Rem := Unres.biUnion (fun τ => Nb Fn (abE τ) ×ˢ {abE τ}) with hRem
  set Add := Unres.biUnion (fun τ => U τ ×ˢ {abE τ}) with hAdd
  set Fs := (Fn \ Rem) ∪ Add with hFs
  have hFnG : Fn ⊆ G := hFn0.trans sdiff_subset
  -- neighbourhoods in `Fs`
  have hNU : ∀ τ ∈ Unres, Nb Fs (abE τ) = U τ := by
    intro τ hτ
    ext z
    simp only [mem_Nb, hFs, mem_union, mem_sdiff, hRem, hAdd, mem_biUnion, mem_product,
      mem_singleton]
    constructor
    · rintro (⟨hz, hnot⟩ | ⟨τ', hτ', hz, he⟩)
      · exact absurd ⟨τ, hτ, hz, rfl⟩ hnot
      · have := hab_inj τ' hτ' τ (hUBT τ hτ) (he ▸ hab_mem τ (hUBT τ hτ))
        rw [this] at hz; exact hz
    · intro hz; exact Or.inr ⟨τ, hτ, hz, rfl⟩
  have hNoff : ∀ e, (∀ τ ∈ Unres, e ≠ abE τ) → Nb Fs e = Nb Fn e := by
    intro e he
    ext z
    simp only [mem_Nb, hFs, mem_union, mem_sdiff, hRem, hAdd, mem_biUnion, mem_product,
      mem_singleton]
    constructor
    · rintro (⟨hz, -⟩ | ⟨τ', hτ', -, he'⟩)
      · exact hz
      · exact absurd he' (he τ' hτ')
    · intro hz; exact Or.inl ⟨hz, fun ⟨τ', hτ', _, he'⟩ => he τ' hτ' he'⟩
  have hUc : ∀ τ ∈ Unres, CompatSet compat (U τ) := by
    intro τ hτ a ha b hb hab
    obtain ⟨-, -, hne, hc⟩ := hUV τ hτ
    simp only [hUdef, mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact hc
    · exact hcs _ _ hc
    · exact absurd rfl hab
  refine ⟨Fs, ?_, ?_, ?_, ?_, ?_⟩
  · apply union_subset (sdiff_subset.trans hFnG)
    rintro ⟨z, e⟩ hp
    obtain ⟨τ, hτ, hp⟩ := mem_biUnion.1 hp
    rw [mem_product, mem_singleton] at hp
    obtain ⟨hz, he⟩ := hp
    simp only at hz he
    subst he
    obtain ⟨h1, h2, -, -⟩ := hUV τ hτ
    simp only [hUdef, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact (mem_Nb G).1 h1
    · exact (mem_Nb G).1 h2
  · -- the size does not drop
    have hdisj : Disjoint (Fn \ Rem) Add := by
      rw [disjoint_left]
      intro p hp hpA
      obtain ⟨τ, hτ, hpA⟩ := mem_biUnion.1 hpA
      rw [mem_product, mem_singleton] at hpA
      apply (mem_sdiff.1 hp).2
      refine mem_biUnion.2 ⟨τ, hτ, mem_product.2 ⟨?_, mem_singleton.2 hpA.2⟩⟩
      rw [mem_Nb, ← hpA.2]
      exact (mem_sdiff.1 hp).1
    have hcard : Fs.card = (Fn \ Rem).card + Add.card := card_union_of_disjoint hdisj
    have h1 : Fn.card ≤ (Fn \ Rem).card + Rem.card := by
      have := card_sdiff_add_card_inter Fn Rem
      have h2 := card_le_card (inter_subset_right (s₁ := Fn) (s₂ := Rem))
      omega
    have h2 : Rem.card ≤ ∑ _τ ∈ Unres, 2 := by
      calc Rem.card ≤ ∑ τ ∈ Unres, (Nb Fn (abE τ) ×ˢ {abE τ}).card := card_biUnion_le
        _ ≤ _ := by
            apply sum_le_sum
            intro τ hτ
            rw [card_product, card_singleton, mul_one]
            obtain ⟨x, x', hxx, hb, -⟩ :=
              yn_pair hcs hg1 hg2 hKP h0 x0 hFn0 hFn (mem_filter.1 hτ).2.2
            rw [hxx]; exact card_le_two
    have h3 : Add.card = ∑ _τ ∈ Unres, 2 := by
      rw [hAdd, card_biUnion]
      · apply sum_congr rfl
        intro τ hτ
        rw [card_product, card_singleton, mul_one, hUdef]
        exact card_pair (hUV τ hτ).2.2.1
      · intro τ hτ τ' hτ' hne
        rw [Function.onFun, disjoint_left]
        intro p hp hp'
        rw [mem_product, mem_singleton] at hp hp'
        apply hne
        exact hab_inj τ hτ τ' (hUBT τ' hτ') (hp.2 ▸ hp'.2 ▸ hab_mem τ' (hUBT τ' hτ'))
    omega
  · intro e
    by_cases he : ∃ τ ∈ Unres, e = abE τ
    · obtain ⟨τ, hτ, rfl⟩ := he
      left; rw [hNU τ hτ]; exact hUc τ hτ
    · push Not at he
      rw [hNoff e he]
      by_cases hc : CompatSet compat (Nb Fn e)
      · exact Or.inl hc
      · exact Or.inr (yn_pair hcs hg1 hg2 hKP h0 x0 hFn0 hFn hc)
  · intro τ hτ
    obtain ⟨t1, t2, t3⟩ := triV_spec h0 (BT_tri hτ)
    have hedge : ∀ e ∈ τ, (∀ τ' ∈ Unres, e ≠ abE τ') ∨ τ ∈ Unres ∧ e = abE τ := by
      intro e he
      by_cases hex : ∃ τ' ∈ Unres, e = abE τ'
      · obtain ⟨τ', hτ', rfl⟩ := hex
        have := hab_inj τ' hτ' τ hτ he
        subst this
        exact Or.inr ⟨hτ', rfl⟩
      · push Not at hex; exact Or.inl hex
    by_cases hU : τ ∈ Unres
    · -- after the exchange: `ab` and `ac` are compatible
      set a := (triV h0 τ).1
      set b := (triV h0 τ).2.1
      set c := (triV h0 τ).2.2
      have hac : s(a, c) ∈ τ := by rw [t3]; simp [tri]
      have n3 : s(a, b) ≠ s(a, c) := by intro h; rw [Sym2.eq_iff] at h; omega
      have n2 : s(a, c) ≠ s(b, c) := by intro h; rw [Sym2.eq_iff] at h; omega
      have hacoff : ∀ τ' ∈ Unres, s(a, c) ≠ abE τ' := by
        rcases hedge _ hac with h | ⟨-, h⟩
        · exact h
        · exact absurd h n3.symm
      have cab : CompatSet compat (Nb Fs s(a, b)) := by
        have := hNU τ hU; simp only [habE] at this; rw [this]; exact hUc τ hU
      have cac : CompatSet compat (Nb Fs s(a, c)) := by
        rw [hNoff _ hacoff]
        by_contra hn
        rcases tri_status hcs hg1 hg2 hKP h0 x0 hFn0 hFn hτ hac hn with h | ⟨-, h⟩
        · exact n2 h
        · have hk := keepE_eq (compat := compat) h0 G τ
          rw [if_pos (mem_filter.1 hU).2.1] at hk
          exact n3 (hk ▸ h).symm
      unfold Moreover
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cab, cac⟩))))
    · have hall : ∀ e ∈ τ, Nb Fs e = Nb Fn e := by
        intro e he
        rcases hedge e he with h | ⟨h, -⟩
        · exact hNoff e h
        · exact absurd h hU
      have hmo := moreover_Fn hcs hg1 hg2 hKP h0 x0 hFn0 hFn hτ (by
        intro ⟨h1, h2, h3⟩
        exact hU (mem_filter.2 ⟨h1, h2, h3⟩))
      obtain ⟨e1, e2, e3⟩ := triV_edges h0 (BT_tri hτ)
      unfold Moreover at hmo ⊢
      rw [hall _ e1, hall _ e2, hall _ e3]
      exact hmo
  · intro e he
    exact hNoff e (fun τ' hτ' h => he τ' (hUBT τ' hτ') (h ▸ hab_mem τ' (hUBT τ' hτ')))

end DL5

/-! ## The deletion lemma -/

section Main

variable {compat : X → X → Prop}

lemma G3_mono {F F' : Finset (X × Sym2 (Fin m))} (h : F' ⊆ F) {q : Sym2 (Fin m)} {w : Fin m}
    (hw : G3 compat F q w) : G3 compat F' q w := by
  intro u v y hq h1 h2 h3 a ha b hb hab
  exact hw u v y hq h1 h2 h3 a (inter_subset_inter (Nb_mono h _) (Nb_mono h _) ha) b
    (inter_subset_inter (Nb_mono h _) (Nb_mono h _) hb) hab

lemma YDiag_mono {F F' : Finset (X × Sym2 (Fin m))} (h : F' ⊆ F) {u v : Fin m}
    (hd : YDiag F' u v) : YDiag F u v := by
  obtain ⟨y, hy⟩ := hd
  exact ⟨y, hy.trans (card_le_card (inter_subset_inter (Nb_mono h _) (Nb_mono h _)))⟩

lemma alphaO_mono {F F' : Finset (X × Sym2 (Fin m))} (h : F' ⊆ F) :
    alphaO compat F' ⊆ alphaO compat F := by
  classical
  intro p hp
  simp only [alphaO, mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.1, fun hs => hp.2.2 (star_mono' (CNX_mono h _ _) hs)⟩

lemma card_sym2_image_le {α : Type*} [Fintype α] [DecidableEq α] (P : α × α → Prop)
    [DecidablePred P] :
    (((univ : Finset α).offDiag.filter P).image (fun p => s(p.1, p.2))).card ≤
      (Fintype.card α).choose 2 := by
  calc _ ≤ ((univ : Finset α).offDiag.image (fun p => s(p.1, p.2))).card :=
        card_le_card (image_subset_image (filter_subset _ _))
    _ = (Fintype.card α).choose 2 := by
        rw [← card_univ]
        convert Sym2.card_image_offDiag (univ : Finset α) using 3
        rfl

/-- **The deletion lemma** (HMY Lemma 3.1 / `lem:3-graph-deletion`), with explicit constants. -/
theorem deletion_lemma (hcs : ∀ a b, compat a b → compat b a) {D : ℕ}
    (hD : ∀ x, (cnb compat x).card ≤ D) (F : Finset (X × Sym2 (Fin m)))
    (hnd : ∀ p ∈ F, ¬ p.2.IsDiag) (hg1 : Good1 compat F) (hg2 : Good2 compat F)
    (hg3 : ∀ u v, u ≠ v → YDiag F u v → ∃ w, G3 compat F s(u, v) w) (h0 : Fin m) (x0 : X) :
    ∃ Fs ⊆ F, F.card ≤ Fs.card + (Fintype.card X).choose 2 + m.choose 2 +
        9 * (Fintype.card X * (alphaO compat F).card) + 10 * (Fintype.card X * D * D) +
        m * (D * (alphaO compat F).card) ∧
      (∀ e, CompatSet compat (Nb Fs e) ∨
        ∃ x x', Nb Fs e = {x, x'} ∧ BetaPair compat F x x' ∧ e ∈ CNX F x x') ∧
      (∀ x x' a b c, BetaPair compat F x x' → a < b → b < c → CNX F x x' = tri a b c →
        Moreover compat (Nb Fs) a b c) := by
  classical
  set F1 := stage1 compat F
  set F2 := stage2 compat F1
  set G := stage3 compat F2 with hGdef
  have hGF : G ⊆ F := (stage3_sub _).trans ((stage2_sub _).trans (stage1_sub _))
  have hg1G : Good1 compat G := hg1.mono hGF
  have hg2G : Good2 compat G := hg2.mono hGF hg1
  have hKP : KerProp compat G := by
    intro σ hσ
    obtain ⟨p, q, hpq, rfl⟩ := mem_BT.1 hσ
    exact stage3_ker hcs hg1 hpq
  set F0 := G \ Del3 compat G h0 x0 with hF0
  set E0 := E0s compat G x0 with hE0def
  have hF0G : F0 ⊆ G := sdiff_subset
  have hnd0 : ∀ p ∈ F0, ¬ p.2.IsDiag := fun p hp => hnd p (hGF (hF0G hp))
  have hg10 : Good1 compat F0 := hg1G.mono hF0G
  have hg30 : ∀ u v, u ≠ v → YDiag F0 u v → ∃ w, G3 compat F0 s(u, v) w := by
    intro u v huv hd
    obtain ⟨w, hw⟩ := hg3 u v huv (YDiag_mono (hF0G.trans hGF) hd)
    exact ⟨w, G3_mono (hF0G.trans hGF) hw⟩
  have hE0 : ∀ x x', s(x, x') ∈ E0 → (CNX F0 x x').card ≤ 1 := by
    intro x x' hq
    obtain ⟨τ, hτ, w, hw, he⟩ := (mem_E0s x0).1 hq
    obtain ⟨-, hsub, -⟩ := E0_CNX hg1G hg2G hKP h0 x0 hτ hw
    have : CNX F0 x x' = CNX F0 w (xpp G x0 τ) := by
      rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact CNX_comm _ _ _
    rw [this]
    exact (card_le_card hsub).trans (by simp)
  have hE0sub : E0 ⊆ CXI compat F0 := by
    intro q hq
    obtain ⟨τ, hτ, w, hw, rfl⟩ := (mem_E0s x0).1 hq
    obtain ⟨-, -, hk⟩ := E0_CNX hg1G hg2G hKP h0 x0 hτ hw
    have hτBT := (mem_filter.1 hτ).1
    have hne := ker_nonempty_of_BT3 hτ
    exact (mem_CXI hcs).2 ⟨ne_of_mem_erase hw, (hKP _ hτBT).1 _ (mem_of_mem_erase hw) _
      (xpp_mem x0 hne) (ne_of_mem_erase hw), ⟨_, hk⟩⟩
  obtain ⟨Fn, hFnF0, hcost, hFnP⟩ := pass hcs F0 E0 h0 hnd0
    (fun x x' h1 h2 => hg10 x x' h1 h2) hg30 hE0 m le_rfl
  have hFn : ∀ x x', x ≠ x' → ¬ compat x x' → (CNX F0 x x').Nonempty →
      s(x, x') ∉ E0 → ∀ e ∈ CNX Fn x x', gS (CNX F0 x x') h0 ∉ e :=
    fun x x' h1 h2 h3 h4 => hFnP x x' h1 h2 h3 h4 (gS _ h0).isLt
  obtain ⟨Fs, hFsG, hFsc, hS, hM, hoff⟩ := exchange hcs hg1G hg2G hKP h0 x0 hFnF0 hFn
  refine ⟨Fs, hFsG.trans hGF, ?_, ?_, ?_⟩
  · -- the cost
    have c1 := stage1_cost (compat := compat) F
    have c2 := stage2_cost hcs hg1
    have c3 := stage3_cost hcs hD hg1
    have c4 := dl3_cost hg1G hg2G hKP h0 x0
    have hfil : (univ : Finset (Fin m)).filter (·.val < m) = univ := by
      ext j; simp [j.isLt]
    rw [hfil, sum_add_distrib, sum_add_distrib] at hcost
    have c6 := sum_TX hcs F0 E0 h0
    have c7 := sum_TY (compat := compat) F0 h0
    have c8 := T_sum hD F0
    have c9 : (CXI compat F0 \ E0).card + E0.card = (CXI compat F0).card := by
      rw [card_sdiff_of_subset hE0sub]; have := card_le_card hE0sub; omega
    have c10 : (CXI compat F0).card ≤ (CXI compat F2).card :=
      card_le_card ((CXI_mono hcs hF0G).trans (CXI_mono hcs (stage3_sub _)))
    have c11 : (CXI compat F1).card ≤ (Fintype.card X).choose 2 :=
      (card_le_card (CXI_mono hcs (stage1_sub F))).trans (card_sym2_image_le _)
    have c12 : (DYs F0).card ≤ m.choose 2 := by
      have := card_sym2_image_le (α := Fin m) (fun p => YDiag F0 p.1 p.2)
      simpa [DYs, Fintype.card_fin] using this
    have c13 : (alphaO compat F0).card ≤ (alphaO compat F).card :=
      card_le_card (alphaO_mono (hF0G.trans hGF))
    have c14 : m * (D * (alphaO compat F0).card) ≤ m * (D * (alphaO compat F).card) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ c13)
    have s1 : F.card + (CXI compat F2).card ≤ G.card + (CXI compat F1).card +
        9 * (Fintype.card X * (alphaO compat F).card) + 9 * (Fintype.card X * D * D) := by
      have a1 : F.card ≤ F1.card + 9 * (Fintype.card X * (alphaO compat F).card) := c1
      have a2 : F1.card + (CXI compat F2).card ≤ F2.card + (CXI compat F1).card := c2
      have a3 : F2.card ≤ G.card + 9 * (Fintype.card X * D * D) := c3
      omega
    have hc' : F0.card ≤ Fn.card + (∑ j : Fin m, (TX compat F0 E0 h0 j).card +
        ∑ j : Fin m, (TY compat F0 h0 j).card + ∑ j : Fin m, (Tset (Lk F0 j) compat).card) := hcost
    have s2 : F0.card ≤ Fn.card + (CXI compat F0 \ E0).card + (DYs F0).card +
        (Fintype.card X * D * D + m * (D * (alphaO compat F0).card)) := by
      calc F0.card ≤ _ := hc'
        _ ≤ Fn.card + ((CXI compat F0 \ E0).card + (DYs F0).card +
            (Fintype.card X * D * D + m * (D * (alphaO compat F0).card))) := by
          gcongr
        _ = _ := by ring
    have b4 : G.card ≤ F0.card + E0.card := c4
    have b9 : (CXI compat F0 \ E0).card + E0.card = (CXI compat F0).card := c9
    have b10 : (CXI compat F0).card ≤ (CXI compat F2).card := c10
    have b11 : (CXI compat F1).card ≤ (Fintype.card X).choose 2 := c11
    have b12 : (DYs F0).card ≤ m.choose 2 := c12
    have b14 : m * (D * (alphaO compat F0).card) ≤ m * (D * (alphaO compat F).card) := c14
    have b15 : Fn.card ≤ Fs.card := hFsc
    omega
  · intro e
    rcases hS e with h | ⟨x, x', hxx, hb, he⟩
    · exact Or.inl h
    · refine Or.inr ⟨x, x', hxx, hb.mono_of_sub hGF hg1, ?_⟩
      exact CNX_mono hGF x x' he
  · intro x x' a b c hb h1 h2 hτ
    by_cases hBT : tri a b c ∈ BT compat G
    · have hM' := hM _ hBT
      obtain ⟨t1, t2, t3⟩ := triV_spec h0 (BT_tri hBT)
      have hv := verts_of_tri t1 t2 h1 h2 t3.symm
      rw [hv.1, hv.2.1, hv.2.2] at hM'
      exact hM'
    · -- the three neighbourhoods are unchanged and compatible
      have hnot : ∀ e ∈ tri a b c, ∀ τ' ∈ BT compat G, e ∉ τ' := by
        intro e he τ' hτ' he'
        obtain ⟨p, q, hpq, rfl⟩ := mem_BT.1 hτ'
        have hF : CNX F p q = CNX G p q := hpq.of_sub hGF hg1
        have := hg2 x x' p q hb (hpq.mono_of_sub hGF hg1)
          ⟨e, mem_inter.2 ⟨hτ ▸ he, hF ▸ he'⟩⟩
        apply hBT
        rw [← hτ, this, hF]
        exact mem_BT.2 ⟨p, q, hpq, rfl⟩
      have hcomp : ∀ e ∈ tri a b c, CompatSet compat (Nb Fs e) := by
        intro e he
        rw [hoff e (hnot e he)]
        by_contra hn
        obtain ⟨y, y', -, -, -, -, hb', he', -⟩ :=
          yn_structure hcs hg1G hg2G hKP h0 x0 hFnF0 hFn hn
        exact hnot e he _ (mem_BT.2 ⟨y, y', hb', rfl⟩) he'
      unfold Moreover
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hcomp _ (by simp [tri]), hcomp _ (by simp [tri])⟩)))

end Main

end OMA_DL

/-!
# Erdős 643, CN-stability: the projection to a bipartite 3-graph (HMY §5.2)
-/

namespace OMA_H2

open Finset OMA_DL

variable {n : ℕ}

/-! ## Intersecting graphs are stars or triangles -/

lemma tri_perm_ab (a b c : Fin n) : tri a b c = tri b a c := by
  ext e; simp only [tri, mem_insert, mem_singleton]
  constructor <;> rintro (h | h | h) <;> simp_all [Sym2.eq_swap]

lemma tri_perm_bc (a b c : Fin n) : tri a b c = tri a c b := by
  ext e; simp only [tri, mem_insert, mem_singleton]
  constructor <;> rintro (h | h | h) <;> simp_all [Sym2.eq_swap]

lemma isTri_of_distinct {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    IsTri (tri a b c) := by
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hbc with h2 | h2 <;>
    rcases lt_or_gt_of_ne hac with h3 | h3
  · exact ⟨a, b, c, h1, h2, rfl⟩
  · exact absurd (h1.trans h2) (not_lt.2 h3.le)
  · exact ⟨a, c, b, h3, h2, tri_perm_bc a b c⟩
  · exact ⟨c, a, b, h3, h1, by rw [tri_perm_bc, tri_perm_ab, tri_perm_bc]⟩
  · exact ⟨b, a, c, h1, h3, tri_perm_ab a b c⟩
  · exact ⟨b, c, a, h2, h3, by rw [tri_perm_ab, tri_perm_bc]⟩
  · exact absurd (h2.trans h1) (not_lt.2 h3.le)
  · exact ⟨c, b, a, h2, h1, by rw [tri_perm_ab, tri_perm_bc, tri_perm_ab]⟩

lemma exists_other {e : Sym2 (Fin n)} {a : Fin n} (h : a ∈ e) : ∃ b, e = s(a, b) := by
  obtain ⟨b, hb⟩ := Sym2.mem_iff_exists.1 h
  exact ⟨b, hb⟩

/-- An intersecting family of edges is a star or a triangle. -/
lemma star_or_tri (h0 : Fin n) (S : Finset (Sym2 (Fin n))) (hnd : ∀ e ∈ S, ¬ e.IsDiag)
    (hint : ∀ e ∈ S, ∀ e' ∈ S, ∃ z, z ∈ e ∧ z ∈ e') : IsStarE S ∨ IsTri S := by
  classical
  rcases S.eq_empty_or_nonempty with hS | ⟨e0, he0⟩
  · left; exact ⟨h0, by simp [hS]⟩
  obtain ⟨⟨a, b⟩, rfl⟩ := Quot.exists_rep e0
  change s(a, b) ∈ S at he0
  have hab : a ≠ b := fun h => hnd _ he0 (by simp [h])
  by_cases ha : ∀ e ∈ S, a ∈ e
  · exact Or.inl ⟨a, ha⟩
  by_cases hb : ∀ e ∈ S, b ∈ e
  · exact Or.inl ⟨b, hb⟩
  push Not at ha hb
  obtain ⟨e1, he1, hae1⟩ := ha
  obtain ⟨e2, he2, hbe2⟩ := hb
  obtain ⟨z1, hz1, hz1'⟩ := hint e1 he1 _ he0
  have hz1b : z1 = b := by
    rw [Sym2.mem_iff] at hz1'
    rcases hz1' with rfl | rfl
    · exact absurd hz1 hae1
    · rfl
  subst hz1b
  obtain ⟨c, rfl⟩ := exists_other hz1
  obtain ⟨z2, hz2, hz2'⟩ := hint e2 he2 _ he0
  have hz2a : z2 = a := by
    rw [Sym2.mem_iff] at hz2'
    rcases hz2' with rfl | rfl
    · rfl
    · exact absurd hz2 hbe2
  subst hz2a
  obtain ⟨d, rfl⟩ := exists_other hz2
  have hca : c ≠ z2 := fun h => hae1 (by simp [h])
  have hcb : c ≠ z1 := fun h => hnd _ he1 (by simp [h])
  have hdb : d ≠ z1 := fun h => hbe2 (by simp [h])
  obtain ⟨z3, hz3, hz3'⟩ := hint _ he1 _ he2
  simp only [Sym2.mem_iff] at hz3 hz3' hae1 hbe2
  have hcd : c = d := by
    rcases hz3 with rfl | rfl <;> rcases hz3' with h | h
    · exact absurd h hab.symm
    · exact absurd h hdb.symm
    · exact absurd h hca
    · exact h
  subst hcd
  set a := z2
  set b := z1
  have hsub : S ⊆ tri a b c := by
    intro f hf
    obtain ⟨⟨p, q⟩, rfl⟩ := Quot.exists_rep f
    change s(p, q) ∈ S at hf
    obtain ⟨y0, hy0, hy0'⟩ := hint _ hf _ he0
    obtain ⟨y1, hy1, hy1'⟩ := hint _ hf _ he1
    obtain ⟨y2, hy2, hy2'⟩ := hint _ hf _ he2
    have hpq : p ≠ q := fun h => hnd _ hf (by simp [h])
    simp only [Sym2.mem_iff] at hy0 hy0' hy1 hy1' hy2 hy2'
    simp only [tri, mem_insert, mem_singleton, Sym2.eq_iff]
    rcases hy0' with rfl | rfl <;> rcases hy1' with rfl | rfl <;> rcases hy2' with rfl | rfl <;>
      rcases hy0 with h0 | h0 <;> rcases hy1 with h1 | h1 <;> rcases hy2 with h2 | h2 <;>
      subst_vars <;> first | omega | tauto
  have hsup : tri a b c ⊆ S := by
    intro f hf
    simp only [tri, mem_insert, mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact he0
    · exact he1
    · exact he2
  right
  rw [Subset.antisymm hsub hsup]
  exact isTri_of_distinct hab hcb.symm hca.symm

/-! ## The projection -/

/-- The local-star hypothesis, in the form of the target statement. -/
def LocStar (t : ℕ) (G : Finset (Finset (Fin n))) : Prop :=
  ∀ x y : Fin n, x ≠ y → ∃ v : Fin n, ∀ S : Finset (Fin n), S.card = t - 1 → x ∉ S → y ∉ S →
    insert x S ∈ G → insert y S ∈ G → v ∈ S

/-- `A ∪ {u, v} ∈ G` with `u, v ∉ A`. -/
def PEdge (G : Finset (Finset (Fin n))) (A : Finset (Fin n)) (e : Sym2 (Fin n)) : Prop :=
  ∃ u v, e = s(u, v) ∧ u ≠ v ∧ u ∉ A ∧ v ∉ A ∧ insert u (insert v A) ∈ G

lemma PEdge_mk {G : Finset (Finset (Fin n))} {A : Finset (Fin n)} {u v : Fin n} :
    PEdge G A s(u, v) ↔ u ≠ v ∧ u ∉ A ∧ v ∉ A ∧ insert u (insert v A) ∈ G := by
  constructor
  · rintro ⟨u', v', he, h1, h2, h3, h4⟩
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h1, h2, h3, h4⟩
    · exact ⟨h1.symm, h3, h2, by rw [insert_comm]; exact h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨u, v, rfl, h1, h2, h3, h4⟩

open scoped Classical in
/-- The bipartite 3-graph of a block: triples `A u v` with `A ∪ {u, v} ∈ G`. -/
noncomputable def proj (G : Finset (Finset (Fin n))) (B : Finset (Finset (Fin n))) :
    Finset (↥B × Sym2 (Fin n)) :=
  univ.filter (fun p => PEdge G p.1.1 p.2)

lemma mem_proj {G : Finset (Finset (Fin n))} {B : Finset (Finset (Fin n))} {A : ↥B}
    {e : Sym2 (Fin n)} : (A, e) ∈ proj G B ↔ PEdge G A.1 e := by
  classical
  simp [proj]

/-- Compatibility of block members: they intersect. -/
def cmp (B : Finset (Finset (Fin n))) (A A' : ↥B) : Prop := (A.1 ∩ A'.1).Nonempty

lemma cmp_symm (B : Finset (Finset (Fin n))) : ∀ A A' : ↥B, cmp B A A' → cmp B A' A := by
  intro A A' h; rw [cmp, inter_comm]; exact h

lemma ne_of_mem_not_mem {α : Type*} {X Y : Finset α} {a : α} (h1 : a ∈ X) (h2 : a ∉ Y) :
    X ≠ Y := fun h => h2 (h ▸ h1)

section Good

variable {t : ℕ} {G : Finset (Finset (Fin n))} {B : Finset (Finset (Fin n))}
  (ht : 4 ≤ t) (hB : ∀ A ∈ B, A.card = t - 2)
  (hR : ¬ G.HasRepeatedDisjointUnion) (hL : LocStar t G)

lemma proj_nd : ∀ p ∈ proj G B, ¬ p.2.IsDiag := by
  rintro ⟨A, e⟩ hp
  rw [mem_proj] at hp
  obtain ⟨u, v, rfl, huv, -⟩ := hp
  simpa using huv

include ht hB hR in
lemma proj_good1 (h0 : Fin n) : Good1 (cmp B) (proj G B) := by
  classical
  intro x x' hxx' hnc
  have hdisj : x.1 ∩ x'.1 = ∅ := by
    rw [← not_nonempty_iff_eq_empty]; exact hnc
  have hxne : x.1.Nonempty := by rw [← card_pos, hB _ x.2]; omega
  have hx'ne : x'.1.Nonempty := by rw [← card_pos, hB _ x'.2]; omega
  apply star_or_tri h0
  · intro e he
    rw [mem_CNX, mem_proj] at he
    obtain ⟨u, v, rfl, huv, -⟩ := he.1
    simpa using huv
  · intro e he e' he'
    rw [mem_CNX, mem_proj, mem_proj] at he he'
    obtain ⟨u, v, rfl, huv, hu, hv, hP⟩ := he.1
    obtain ⟨-, hu', hv', hQ'⟩ := PEdge_mk.1 he.2
    obtain ⟨w, z, rfl, hwz, hw, hz, hC⟩ := he'.1
    obtain ⟨-, hw', hz', hQ⟩ := PEdge_mk.1 he'.2
    by_contra hno
    push Not at hno
    simp only [Sym2.mem_iff] at hno
    have nuw : u ≠ w := fun h => hno u (Or.inl rfl) (Or.inl h)
    have nuz : u ≠ z := fun h => hno u (Or.inl rfl) (Or.inr h)
    have nvw : v ≠ w := fun h => hno v (Or.inr rfl) (Or.inl h)
    have nvz : v ≠ z := fun h => hno v (Or.inr rfl) (Or.inr h)
    have hxx : x.1 ≠ x'.1 := by
      intro h; obtain ⟨a, ha⟩ := hxne
      have : a ∈ x.1 ∩ x'.1 := mem_inter.2 ⟨ha, h ▸ ha⟩
      rw [hdisj] at this; exact absurd this (notMem_empty _)
    have hdis : ∀ a, a ∈ x.1 → a ∉ x'.1 := by
      intro a ha ha'
      have : a ∈ x.1 ∩ x'.1 := mem_inter.2 ⟨ha, ha'⟩
      rw [hdisj] at this; exact absurd this (notMem_empty _)
    apply hR
    refine ⟨insert u (insert v x.1), hP, insert w (insert z x'.1), hQ,
      insert w (insert z x.1), hC, insert u (insert v x'.1), hQ', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [disjoint_left]; intro a ha hb
      simp only [mem_insert] at ha hb
      rcases ha with rfl | rfl | ha <;> rcases hb with h | h | hb <;> simp_all
    · rw [disjoint_left]; intro a ha hb
      simp only [mem_insert] at ha hb
      rcases ha with rfl | rfl | ha <;> rcases hb with h | h | hb <;> simp_all
    · ext a; simp only [mem_union, mem_insert]; tauto
    · exact ne_of_mem_not_mem (mem_insert_self u _) (by simp [nuw, nuz, hu'])
    · exact ne_of_mem_not_mem (mem_insert_self w _) (by simp [nuw.symm, nvw.symm, hw'])
    · exact ne_of_mem_not_mem (mem_insert_self u _) (by simp [nuw, nuz, hu])
    · obtain ⟨a, ha⟩ := hxne
      refine ne_of_mem_not_mem (a := a) (by simp [ha]) ?_
      simp only [mem_insert, not_or]
      exact ⟨fun h => hu (h ▸ ha), fun h => hv (h ▸ ha), hdis a ha⟩
    · obtain ⟨a, ha⟩ := hx'ne
      refine ne_of_mem_not_mem (a := a) (by simp [ha]) ?_
      simp only [mem_insert, not_or]
      exact ⟨fun h => hw' (h ▸ ha), fun h => hz' (h ▸ ha), fun h => hdis a h ha⟩
    · exact ne_of_mem_not_mem (mem_insert_self w _) (by simp [nuw.symm, nvw.symm, hw'])

lemma tri_edge {T : Finset (Sym2 (Fin n))} (hT : IsTri T) {e : Sym2 (Fin n)} (he : e ∈ T) :
    ∃ p q r, p ≠ q ∧ q ≠ r ∧ p ≠ r ∧ e = s(p, q) ∧ T = tri p q r := by
  obtain ⟨a, b, c, h1, h2, rfl⟩ := hT
  simp only [mem_tri] at he
  rcases he with rfl | rfl | rfl
  · exact ⟨a, b, c, h1.ne, h2.ne, (h1.trans h2).ne, rfl, rfl⟩
  · refine ⟨b, c, a, h2.ne, (h1.trans h2).ne', h1.ne', rfl, ?_⟩
    rw [tri_perm_bc, tri_perm_ab, tri_perm_bc, tri_perm_ab]
  · exact ⟨a, c, b, (h1.trans h2).ne, h2.ne', h1.ne, rfl, tri_perm_bc a b c⟩

include ht hB in
/-- The third vertex of a `β`-triangle through `pq` is every centre of `CN(p, q)`. -/
lemma center_eq_third {x x' : ↥B} (hnc : ¬ cmp B x x') {p q r : Fin n} (hpq : p ≠ q)
    (hqr : q ≠ r) (hpr : p ≠ r) (hT : CNX (proj G B) x x' = tri p q r) {v : Fin n}
    (hv : ∀ S : Finset (Fin n), S.card = t - 1 → p ∉ S → q ∉ S → insert p S ∈ G →
      insert q S ∈ G → v ∈ S) : v = r := by
  classical
  have hm : ∀ e ∈ tri p q r, (x, e) ∈ proj G B ∧ (x', e) ∈ proj G B := by
    intro e he; rw [← hT, mem_CNX] at he; exact he
  have key : ∀ y : ↥B, (y, s(p, r)) ∈ proj G B → (y, s(q, r)) ∈ proj G B → v ∈ insert r y.1 := by
    intro y h1 h2
    rw [mem_proj, PEdge_mk] at h1 h2
    obtain ⟨-, hp, hr, h1⟩ := h1
    obtain ⟨-, hq, -, h2⟩ := h2
    apply hv
    · rw [card_insert_of_notMem hr, hB _ y.2]; omega
    · simp [hpr, hp]
    · simp [hqr, hq]
    · exact h1
    · exact h2
  have e1 : s(p, r) ∈ tri p q r := by simp [tri]
  have e2 : s(q, r) ∈ tri p q r := by simp [tri]
  have k1 := key x (hm _ e1).1 (hm _ e2).1
  have k2 := key x' (hm _ e1).2 (hm _ e2).2
  rw [mem_insert] at k1 k2
  rcases k1 with h | h
  · exact h
  rcases k2 with h' | h'
  · exact h'
  exact absurd ⟨v, mem_inter.2 ⟨h, h'⟩⟩ hnc

include ht hB hL in
lemma proj_good2 : Good2 (cmp B) (proj G B) := by
  intro x₁ x₁' x₂ x₂' h1 h2 hne
  obtain ⟨e, he⟩ := hne
  rw [mem_inter] at he
  obtain ⟨p, q, r, hpq, hqr, hpr, rfl, hT1⟩ := tri_edge h1.2.2 he.1
  obtain ⟨p', q', r', hpq', hqr', hpr', he', hT2⟩ := tri_edge h2.2.2 he.2
  obtain ⟨v, hv⟩ := hL p q hpq
  have hr := center_eq_third ht hB h1.2.1 hpq hqr hpr hT1 hv
  rcases Sym2.eq_iff.1 he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hr' := center_eq_third ht hB h2.2.1 hpq hqr' hpr' hT2 hv
    rw [hT1, hT2, ← hr, ← hr']
  · have hv' : ∀ S : Finset (Fin n), S.card = t - 1 → q ∉ S → p ∉ S → insert q S ∈ G →
        insert p S ∈ G → v ∈ S := fun S h1 h2 h3 h4 h5 => hv S h1 h3 h2 h5 h4
    have hr' := center_eq_third ht hB h2.2.1 hpq' hqr' hpr' hT2 hv'
    rw [hT1, hT2, ← hr, ← hr', tri_perm_ab]

include ht hB hL in
lemma proj_G3 {u v : Fin n} (huv : u ≠ v) : ∃ w, G3 (cmp B) (proj G B) s(u, v) w := by
  obtain ⟨w, hw⟩ := hL u v huv
  refine ⟨w, ?_⟩
  intro u' v' y he hyu hyv hyw A hA A' hA' hAA'
  rw [mem_inter, mem_Nb, mem_Nb, mem_proj, mem_proj, PEdge_mk, PEdge_mk] at hA hA'
  obtain ⟨⟨-, hu1, hy1, hA1⟩, ⟨-, hv1, -, hA2⟩⟩ := hA
  obtain ⟨⟨-, hu2, hy2, hA3⟩, ⟨-, hv2, -, hA4⟩⟩ := hA'
  have mem : ∀ X : ↥B, u' ∉ X.1 → v' ∉ X.1 → y ∉ X.1 → insert u' (insert y X.1) ∈ G →
      insert v' (insert y X.1) ∈ G → w ∈ X.1 := by
    intro X h1 h2 h3 h4 h5
    have hcard : (insert y X.1).card = t - 1 := by
      rw [card_insert_of_notMem h3, hB _ X.2]; omega
    have hu' : u' ∉ insert y X.1 := by simp [Ne.symm hyu, h1]
    have hv' : v' ∉ insert y X.1 := by simp [Ne.symm hyv, h2]
    have : w ∈ insert y X.1 := by
      rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hw _ hcard hu' hv' h4 h5
      · exact hw _ hcard hv' hu' h5 h4
    rw [mem_insert] at this
    rcases this with h | h
    · exact absurd h.symm hyw
    · exact h
  exact ⟨w, mem_inter.2 ⟨mem A hu1 hv1 hy1 hA1 hA2, mem A' hu2 hv2 hy2 hA3 hA4⟩⟩

end Good

/-! ## The cluster lemma: block basics and forbidden rainbow configurations -/

/-- `c` is a centre of the common link of `v` and `v'`. -/
def Ctr (t : ℕ) (G : Finset (Finset (Fin n))) (v v' c : Fin n) : Prop :=
  ∀ S : Finset (Fin n), S.card = t - 1 → v ∉ S → v' ∉ S → insert v S ∈ G → insert v' S ∈ G → c ∈ S

section Cluster

variable {t : ℕ} {G : Finset (Finset (Fin n))} {B : Finset (Finset (Fin n))}
  (ht : 4 ≤ t) (hB : ∀ A ∈ B, A.card = t - 2)
  (col : ↥B → Fin (t - 2)) (hcol : ∀ A A' : ↥B, col A = col A' → A = A' ∨ Disjoint A.1 A'.1)
  {Fs : Finset (↥B × Sym2 (Fin n))} (hFs : ∀ p ∈ Fs, PEdge G p.1.1 p.2)

include hcol in
/-- A compatible family in a block has at most `t - 2` members. -/
lemma compat_card_le {S : Finset ↥B} (hS : CompatSet (cmp B) S) : S.card ≤ t - 2 := by
  classical
  calc S.card ≤ (univ : Finset (Fin (t - 2))).card := by
        apply card_le_card_of_injOn col (fun _ _ => mem_coe.2 (mem_univ _))
        intro A hA A' hA' h
        rcases hcol A A' h with h' | h'
        · exact h'
        · by_contra hne
          have := hS A hA A' hA' hne
          exact absurd (disjoint_iff_inter_eq_empty.1 h') (nonempty_iff_ne_empty.1 this)
    _ = t - 2 := by simp

include hcol in
/-- Members of a block through a common vertex: at most `t - 2`. -/
lemma vertex_deg_le {S : Finset ↥B} {z : Fin n} (hz : ∀ T ∈ S, z ∈ T.1) : S.card ≤ t - 2 :=
  compat_card_le col hcol (fun A hA A' hA' _ => ⟨z, mem_inter.2 ⟨hz A hA, hz A' hA'⟩⟩)

include hcol in
/-- Two distinct `(t-2)`-families cannot share a common vertex in all their members. -/
lemma two_families {S₁ S₂ : Finset ↥B} (h1 : S₁.card = t - 2) (h2 : S₂.card = t - 2)
    (hne : S₁ ≠ S₂) {c : Fin n} (hc1 : ∀ T ∈ S₁, c ∈ T.1) (hc2 : ∀ T ∈ S₂, c ∈ T.1) : False := by
  classical
  have hle := vertex_deg_le col hcol (S := S₁ ∪ S₂) (z := c) (by
    intro T hT; rcases mem_union.1 hT with h | h
    · exact hc1 T h
    · exact hc2 T h)
  have hsub : S₁ ⊆ S₁ ∪ S₂ := subset_union_left
  have heq : S₁ = S₁ ∪ S₂ := eq_of_subset_of_card_le hsub (by omega)
  have h21 : S₂ ⊆ S₁ := heq ▸ subset_union_right
  exact hne (eq_of_subset_of_card_le h21 (by omega)).symm

include ht hB hFs in
/-- The common link of `v`, `v'` contains `T ∪ {w}`. -/
lemma ctr_mem {v v' w c : Fin n} (hc : Ctr t G v v' c) (hvv' : v ≠ v') {T : ↥B}
    (h1 : (T, s(v, w)) ∈ Fs) (h2 : (T, s(v', w)) ∈ Fs) : c ∈ insert w T.1 := by
  obtain ⟨hvw, hv, hw, hG1⟩ := PEdge_mk.1 (hFs _ h1)
  obtain ⟨hv'w, hv', -, hG2⟩ := PEdge_mk.1 (hFs _ h2)
  apply hc
  · rw [card_insert_of_notMem hw, hB _ T.2]; omega
  · simp [hvw, hv]
  · simp [hv'w, hv']
  · exact hG1
  · exact hG2

include ht hB hFs in
lemma ctr_family {v v' w c : Fin n} (hc : Ctr t G v v' c) (hvv' : v ≠ v') {S : Finset ↥B}
    (hS : ∀ T ∈ S, (T, s(v, w)) ∈ Fs ∧ (T, s(v', w)) ∈ Fs) : c = w ∨ ∀ T ∈ S, c ∈ T.1 := by
  by_cases hcw : c = w
  · exact Or.inl hcw
  · right
    intro T hT
    have := ctr_mem ht hB hFs hc hvv' (hS T hT).1 (hS T hT).2
    rw [mem_insert] at this
    exact this.resolve_left hcw

include ht hB hcol hFs in
/-- No rainbow `K_{2,3}`. -/
lemma rainbow3 {v₁ v₂ c : Fin n} (hc : Ctr t G v₁ v₂ c) (hv : v₁ ≠ v₂) {w₁ w₂ w₃ : Fin n}
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃) {S₁ S₂ S₃ : Finset ↥B}
    (c1 : S₁.card = t - 2) (c2 : S₂.card = t - 2) (c3 : S₃.card = t - 2)
    (n12 : S₁ ≠ S₂) (n13 : S₁ ≠ S₃) (n23 : S₂ ≠ S₃)
    (e1 : ∀ T ∈ S₁, (T, s(v₁, w₁)) ∈ Fs ∧ (T, s(v₂, w₁)) ∈ Fs)
    (e2 : ∀ T ∈ S₂, (T, s(v₁, w₂)) ∈ Fs ∧ (T, s(v₂, w₂)) ∈ Fs)
    (e3 : ∀ T ∈ S₃, (T, s(v₁, w₃)) ∈ Fs ∧ (T, s(v₂, w₃)) ∈ Fs) : False := by
  rcases ctr_family ht hB hFs hc hv e1 with h1 | h1 <;>
  rcases ctr_family ht hB hFs hc hv e2 with h2 | h2 <;>
  rcases ctr_family ht hB hFs hc hv e3 with h3 | h3
  · exact h12 (h1.symm.trans h2)
  · exact h12 (h1.symm.trans h2)
  · exact h13 (h1.symm.trans h3)
  · exact two_families col hcol c2 c3 n23 h2 h3
  · exact h23 (h2.symm.trans h3)
  · exact two_families col hcol c1 c3 n13 h1 h3
  · exact two_families col hcol c1 c2 n12 h1 h2
  · exact two_families col hcol c1 c2 n12 h1 h2

include ht hB hcol hFs in
/-- No rainbow `C_4` whose right vertices avoid the other family's intersection. -/
lemma rainbow2 {v₁ v₂ c : Fin n} (hc : Ctr t G v₁ v₂ c) (hv : v₁ ≠ v₂) {w₁ w₂ : Fin n}
    (h12 : w₁ ≠ w₂) {S₁ S₂ : Finset ↥B} (c1 : S₁.card = t - 2) (c2 : S₂.card = t - 2)
    (n12 : S₁ ≠ S₂) (o1 : ¬ ∀ T ∈ S₂, w₁ ∈ T.1) (o2 : ¬ ∀ T ∈ S₁, w₂ ∈ T.1)
    (e1 : ∀ T ∈ S₁, (T, s(v₁, w₁)) ∈ Fs ∧ (T, s(v₂, w₁)) ∈ Fs)
    (e2 : ∀ T ∈ S₂, (T, s(v₁, w₂)) ∈ Fs ∧ (T, s(v₂, w₂)) ∈ Fs) : False := by
  rcases ctr_family ht hB hFs hc hv e1 with h1 | h1 <;>
  rcases ctr_family ht hB hFs hc hv e2 with h2 | h2
  · exact h12 (h1.symm.trans h2)
  · exact o1 (h1 ▸ h2)
  · exact o2 (h2 ▸ h1)
  · exact two_families col hcol c1 c2 n12 h1 h2

include ht hB hcol hFs in
/-- **Monochromatic `K_{2,t}`.** All but `|Fam|²` common neighbours see one colour. -/
lemma mono_K2t (hL : LocStar t G) {v v' : Fin n} (hvv' : v ≠ v') (W0 : Finset (Fin n))
    (hvW : v ∉ W0) (hv'W : v' ∉ W0) (Fam : Finset (Finset ↥B))
    (hFam : ∀ S ∈ Fam, S.card = t - 2)
    (hcolr : ∀ w ∈ W0, Nb Fs s(v, w) ∈ Fam ∧ Nb Fs s(v', w) ∈ Fam)
    (hout : ∀ S ∈ Fam, ∀ z, (z = v ∨ z = v' ∨ z ∈ W0) → ¬ ∀ T ∈ S, z ∈ T.1) :
    ∃ S, W0.card ≤ (W0.filter (fun w => Nb Fs s(v, w) = S ∧ Nb Fs s(v', w) = S)).card +
      Fam.card * Fam.card := by
  classical
  set Woff := W0.filter (fun w => Nb Fs s(v, w) ≠ Nb Fs s(v', w))
  set Wd := W0.filter (fun w => Nb Fs s(v, w) = Nb Fs s(v', w))
  have hsplit : W0.card = Woff.card + Wd.card := by
    rw [add_comm]; exact (card_filter_add_card_filter_not _).symm
  -- edges of a colour class
  have hedge : ∀ w ∈ W0, ∀ T ∈ Nb Fs s(v, w), (T, s(w, v)) ∈ Fs := by
    intro w _ T hT; rw [Sym2.eq_swap]; exact (mem_Nb Fs).1 hT
  have hedge' : ∀ w ∈ W0, ∀ T ∈ Nb Fs s(v', w), (T, s(w, v')) ∈ Fs := by
    intro w _ T hT; rw [Sym2.eq_swap]; exact (mem_Nb Fs).1 hT
  have hoff : Woff.card ≤ Fam.card * Fam.card := by
    rw [← card_product]
    apply card_le_card_of_injOn (fun w => (Nb Fs s(v, w), Nb Fs s(v', w)))
    · intro w hw
      have hw' := (mem_filter.1 hw).1
      exact mem_coe.2 (mem_product.2 (hcolr w hw'))
    · intro a ha b hb hab
      by_contra hne
      simp only [Prod.mk.injEq] at hab
      have ha' := mem_filter.1 ha
      have hb' := mem_filter.1 hb
      obtain ⟨c, hc⟩ := hL a b hne
      exact rainbow2 ht hB col hcol hFs hc hne hvv' (hFam _ (hcolr a ha'.1).1)
        (hFam _ (hcolr a ha'.1).2) ha'.2
        (hout _ (hcolr a ha'.1).2 v (Or.inl rfl)) (hout _ (hcolr a ha'.1).1 v' (Or.inr (Or.inl rfl)))
        (fun T hT => ⟨hedge a ha'.1 T hT, hedge b hb'.1 T (by rw [← hab.1]; exact hT)⟩)
        (fun T hT => ⟨hedge' a ha'.1 T hT, hedge' b hb'.1 T (by rw [← hab.2]; exact hT)⟩)
  rcases Wd.eq_empty_or_nonempty with he | ⟨w0, hw0⟩
  · refine ⟨∅, ?_⟩
    rw [hsplit, he, card_empty]; omega
  · refine ⟨Nb Fs s(v, w0), ?_⟩
    have hw0' := mem_filter.1 hw0
    have hsub : Wd ⊆ W0.filter (fun w => Nb Fs s(v, w) = Nb Fs s(v, w0) ∧
        Nb Fs s(v', w) = Nb Fs s(v, w0)) := by
      intro w hw
      have hw' := mem_filter.1 hw
      by_cases heq : Nb Fs s(v, w) = Nb Fs s(v, w0)
      · exact mem_filter.2 ⟨hw'.1, heq, hw'.2 ▸ heq⟩
      · exfalso
        have hww0 : w ≠ w0 := fun h => heq (by rw [h])
        obtain ⟨c, hc⟩ := hL v v' hvv'
        exact rainbow2 ht hB col hcol hFs hc hvv' hww0 (hFam _ (hcolr w hw'.1).1)
          (hFam _ (hcolr w0 hw0'.1).1) heq
          (hout _ (hcolr w0 hw0'.1).1 w (Or.inr (Or.inr hw'.1)))
          (hout _ (hcolr w hw'.1).1 w0 (Or.inr (Or.inr hw0'.1)))
          (fun T hT => ⟨(mem_Nb Fs).1 hT, (mem_Nb Fs).1 (hw'.2 ▸ hT)⟩)
          (fun T hT => ⟨(mem_Nb Fs).1 hT, (mem_Nb Fs).1 (hw0'.2 ▸ hT)⟩)
    have := card_le_card hsub
    omega

include ht hB hFs in
/-- The translation back to `G`: every centre of `CN(w, w')` lies in every member of `S`. -/
lemma ctr_in_family {v v' w w' c : Fin n} (hc : Ctr t G w w' c) (hww' : w ≠ w') (hvv' : v ≠ v')
    {S : Finset ↥B}
    (hS : ∀ T ∈ S, (T, s(v, w)) ∈ Fs ∧ (T, s(v', w)) ∈ Fs ∧ (T, s(v, w')) ∈ Fs ∧
      (T, s(v', w')) ∈ Fs) : ∀ T ∈ S, c ∈ T.1 := by
  intro T hT
  obtain ⟨h1, h2, h3, h4⟩ := hS T hT
  have m1 := ctr_mem ht hB hFs hc hww' (by rw [Sym2.eq_swap]; exact h1)
    (by rw [Sym2.eq_swap]; exact h3)
  have m2 := ctr_mem ht hB hFs hc hww' (by rw [Sym2.eq_swap]; exact h2)
    (by rw [Sym2.eq_swap]; exact h4)
  rw [mem_insert] at m1 m2
  rcases m1 with rfl | m1
  · rcases m2 with h | m2
    · exact absurd h hvv'
    · exact m2
  · exact m1

include hcol in
/-- Compatibility degree in a block is at most `(t-2)²`. -/
lemma cnb_card_le (A : ↥B) (hA : A.1.card = t - 2) :
    (cnb (cmp B) A).card ≤ (t - 2) * (t - 2) := by
  classical
  calc (cnb (cmp B) A).card ≤ (A.1.attach.biUnion (fun z =>
        (univ : Finset ↥B).filter (fun A' => z.1 ∈ A'.1))).card := by
        apply card_le_card
        intro A' hA'
        simp only [cnb, mem_filter, mem_univ, true_and] at hA'
        obtain ⟨z, hz⟩ := hA'.2
        rw [mem_inter] at hz
        exact mem_biUnion.2 ⟨⟨z, hz.1⟩, mem_attach _ _, mem_filter.2 ⟨mem_univ _, hz.2⟩⟩
    _ ≤ ∑ z ∈ A.1.attach, ((univ : Finset ↥B).filter (fun A' => z.1 ∈ A'.1)).card :=
        card_biUnion_le
    _ ≤ ∑ _z ∈ A.1.attach, (t - 2) := by
        apply sum_le_sum
        intro z _
        exact vertex_deg_le col hcol (fun T hT => (mem_filter.1 hT).2)
    _ = (t - 2) * (t - 2) := by rw [sum_const, card_attach, hA, smul_eq_mul]

include ht hcol in
/-- Every `Y`-pair neighbourhood has at most `t - 2` members. -/
lemma Nb_card_le (hS : ∀ e, CompatSet (cmp B) (Nb Fs e) ∨ (Nb Fs e).card ≤ 2) (e : Sym2 (Fin n)) :
    (Nb Fs e).card ≤ t - 2 := by
  rcases hS e with h | h
  · exact compat_card_le col hcol h
  · omega

lemma card_nondiag : ((univ : Finset (Sym2 (Fin n))).filter (fun e => ¬ e.IsDiag)).card =
    n.choose 2 := by
  classical
  rw [← Fintype.card_subtype, Sym2.card_subtype_not_diag, Fintype.card_fin]

/-- `|Fs| + #(non-maximum pairs) ≤ (t-2) C(n,2)`. -/
lemma notmax_card (hnd : ∀ p ∈ Fs, ¬ p.2.IsDiag) (hle : ∀ e, (Nb Fs e).card ≤ t - 2) :
    Fs.card + ((univ : Finset (Sym2 (Fin n))).filter (fun e => ¬ e.IsDiag ∧
      (Nb Fs e).card < t - 2)).card ≤ (t - 2) * n.choose 2 := by
  classical
  have hsum : Fs.card = ∑ e : Sym2 (Fin n), (Nb Fs e).card := by
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ) (fun _ _ => mem_univ _)]
    apply sum_congr rfl
    intro e _
    rw [Nb]
    apply card_bij (fun p _ => p.1)
    · intro p hp; simp only [mem_filter] at hp ⊢; rw [← hp.2]; exact ⟨mem_univ _, hp.1⟩
    · intro p hp p' hp' h
      simp only [mem_filter] at hp hp'
      exact Prod.ext h (hp.2.trans hp'.2.symm)
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      exact ⟨(x, e), mem_filter.2 ⟨hx, rfl⟩, rfl⟩
  have hdiag : ∀ e : Sym2 (Fin n), e.IsDiag → (Nb Fs e).card = 0 := by
    intro e he
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro x hx
    exact hnd _ ((mem_Nb Fs).1 hx) he
  rw [hsum, card_filter]
  have hpt : ∀ e : Sym2 (Fin n), (Nb Fs e).card +
      (if ¬ e.IsDiag ∧ (Nb Fs e).card < t - 2 then 1 else 0) ≤
      (t - 2) * (if ¬ e.IsDiag then 1 else 0) := by
    intro e
    by_cases hd : e.IsDiag
    · simp [hd, hdiag e hd]
    · have := hle e
      split_ifs with h <;> simp_all <;> omega
  calc ∑ e : Sym2 (Fin n), (Nb Fs e).card +
        ∑ e : Sym2 (Fin n), (if ¬ e.IsDiag ∧ (Nb Fs e).card < t - 2 then 1 else 0)
      = ∑ e : Sym2 (Fin n), ((Nb Fs e).card +
          (if ¬ e.IsDiag ∧ (Nb Fs e).card < t - 2 then 1 else 0)) := by rw [sum_add_distrib]
    _ ≤ ∑ e : Sym2 (Fin n), (t - 2) * (if ¬ e.IsDiag then 1 else 0) := sum_le_sum (fun e _ => hpt e)
    _ = (t - 2) * n.choose 2 := by
        rw [← mul_sum, ← card_filter, card_nondiag]

include hB hcol in
/-- A block has at most `n` members. -/
lemma block_card_le : (univ : Finset ↥B).card * (t - 2) ≤ n * (t - 2) := by
  classical
  have h1 : ∑ A : ↥B, A.1.card = (univ : Finset ↥B).card * (t - 2) := by
    rw [sum_congr rfl (fun A _ => hB A.1 A.2), sum_const, smul_eq_mul]
  have h2 : ∑ A : ↥B, A.1.card = ∑ z : Fin n, ((univ : Finset ↥B).filter (fun A => z ∈ A.1)).card := by
    simp_rw [card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro A _
    rw [← card_filter]
    simp
  rw [← h1, h2]
  calc _ ≤ ∑ _z : Fin n, (t - 2) := sum_le_sum (fun z _ =>
        vertex_deg_le col hcol (fun T hT => (mem_filter.1 hT).2))
    _ = n * (t - 2) := by simp

open scoped Classical in
/-- Compatible `(t-2)`-families of a block. -/
noncomputable def FamC (B : Finset (Finset (Fin n))) (t : ℕ) : Finset (Finset ↥B) :=
  univ.filter (fun S => S.card = t - 2 ∧ CompatSet (cmp B) S)

include ht hB hcol in
lemma famC_sub_powerset {S : Finset ↥B} (hS : S ∈ FamC B t) {A : ↥B} (hA : A ∈ S) :
    S ⊆ insert A (cnb (cmp B) A) := by
  classical
  intro A' hA'
  by_cases h : A' = A
  · rw [h]; exact mem_insert_self _ _
  · simp only [FamC, mem_filter, mem_univ, true_and] at hS
    exact mem_insert_of_mem (by simp [cnb, h, hS.2 A hA A' hA' (Ne.symm h)])

open scoped Classical in
/-- The colour class of a family: the pairs whose neighbourhood is exactly that family. -/
noncomputable def cls (Fs : Finset (↥B × Sym2 (Fin n))) (S : Finset ↥B) : Finset (Sym2 (Fin n)) :=
  univ.filter (fun e => Nb Fs e = S)

open scoped Classical in
noncomputable def J1 (Fs : Finset (↥B × Sym2 (Fin n))) (t : ℕ) : Finset (Finset ↥B) :=
  (FamC B t).filter (fun S => IsStarE (cls Fs S))

open scoped Classical in
noncomputable def ctrS (Fs : Finset (↥B × Sym2 (Fin n))) (h0 : Fin n) (S : Finset ↥B) : Fin n :=
  if h : IsStarE (cls Fs S) then h.choose else h0

open scoped Classical in
/-- Leaves of a star colour class. -/
noncomputable def leaves (Fs : Finset (↥B × Sym2 (Fin n))) (h0 : Fin n) (S : Finset ↥B) :
    Finset (Fin n) :=
  univ.filter (fun v => s(ctrS Fs h0 S, v) ∈ cls Fs S)

lemma mem_cls {S : Finset ↥B} {e : Sym2 (Fin n)} : e ∈ cls Fs S ↔ Nb Fs e = S := by
  classical
  simp [cls]

lemma cls_card_le_leaves (h0 : Fin n) {S : Finset ↥B} (hS : IsStarE (cls Fs S)) :
    (cls Fs S).card ≤ (leaves Fs h0 S).card := by
  classical
  have hc : ∀ e ∈ cls Fs S, ctrS Fs h0 S ∈ e := by
    rw [ctrS, dif_pos hS]; exact hS.choose_spec
  calc (cls Fs S).card ≤ ((leaves Fs h0 S).image (fun v => s(ctrS Fs h0 S, v))).card := by
        apply card_le_card
        intro e he
        obtain ⟨v, rfl⟩ := exists_other (hc e he)
        exact mem_image.2 ⟨v, by simp [leaves, he], rfl⟩
    _ ≤ _ := card_image_le

include ht hB hcol hFs in
/-- Two vertices are common leaves of at most two star colours. -/
lemma common_leaves_le (hL : LocStar t G) (h0 : Fin n) {v₁ v₂ : Fin n} (hv : v₁ ≠ v₂) :
    ((J1 Fs t).filter (fun S => v₁ ∈ leaves Fs h0 S ∧ v₂ ∈ leaves Fs h0 S)).card ≤ 2 := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨S₁, h1, S₂, h2, S₃, h3, n12, n13, n23⟩ := two_lt_card.1 hlt
  have info : ∀ S ∈ (J1 Fs t).filter (fun S => v₁ ∈ leaves Fs h0 S ∧ v₂ ∈ leaves Fs h0 S),
      S.card = t - 2 ∧ (∀ T ∈ S, (T, s(v₁, ctrS Fs h0 S)) ∈ Fs ∧ (T, s(v₂, ctrS Fs h0 S)) ∈ Fs) ∧
      s(ctrS Fs h0 S, v₁) ∈ cls Fs S := by
    intro S hS
    simp only [J1, FamC, leaves, mem_filter, mem_univ, true_and] at hS
    refine ⟨hS.1.1.1, fun T hT => ⟨?_, ?_⟩, hS.2.1⟩
    · rw [Sym2.eq_swap]; exact (mem_Nb Fs).1 ((mem_cls.1 hS.2.1).symm ▸ hT)
    · rw [Sym2.eq_swap]; exact (mem_Nb Fs).1 ((mem_cls.1 hS.2.2).symm ▸ hT)
  obtain ⟨c1, e1, m1⟩ := info S₁ h1
  obtain ⟨c2, e2, m2⟩ := info S₂ h2
  obtain ⟨c3, e3, m3⟩ := info S₃ h3
  have hz : ∀ {S S'}, s(ctrS Fs h0 S, v₁) ∈ cls Fs S → s(ctrS Fs h0 S', v₁) ∈ cls Fs S' → S ≠ S' →
      ctrS Fs h0 S ≠ ctrS Fs h0 S' := by
    intro S S' hS hS' hne heq
    rw [heq] at hS
    exact hne ((mem_cls.1 hS).symm.trans (mem_cls.1 hS'))
  obtain ⟨c, hc⟩ := hL v₁ v₂ hv
  exact rainbow3 ht hB col hcol hFs hc hv (hz m1 m2 n12) (hz m1 m3 n13) (hz m2 m3 n23)
    c1 c2 c3 n12 n13 n23 e1 e2 e3

include hcol in
/-- Number of compatible `(t-2)`-families: at most `|B| · 2^(D+1)`. -/
lemma famC_card_le (ht : 4 ≤ t) (hB : ∀ A ∈ B, A.card = t - 2) :
    (FamC B t).card ≤ (univ : Finset ↥B).card * 2 ^ ((t - 2) * (t - 2) + 1) := by
  classical
  calc (FamC B t).card ≤ ((univ : Finset ↥B).biUnion
        (fun A => (insert A (cnb (cmp B) A)).powerset)).card := by
        apply card_le_card
        intro S hS
        have hne : S.Nonempty := by
          rw [← card_pos, (mem_filter.1 hS).2.1]; omega
        obtain ⟨A, hA⟩ := hne
        exact mem_biUnion.2 ⟨A, mem_univ _, mem_powerset.2 (famC_sub_powerset ht hB col hcol hS hA)⟩
    _ ≤ ∑ A : ↥B, (insert A (cnb (cmp B) A)).powerset.card := card_biUnion_le
    _ ≤ ∑ _A : ↥B, 2 ^ ((t - 2) * (t - 2) + 1) := by
        apply sum_le_sum
        intro A _
        rw [card_powerset]
        apply Nat.pow_le_pow_right (by norm_num)
        exact (card_insert_le _ _).trans (by
          have := cnb_card_le col hcol A (hB A.1 A.2); omega)
    _ = _ := by rw [sum_const, smul_eq_mul]

include ht hB hcol hFs in
/-- **Star colours are sparse**: `(∑ |L_S|)² ≤ |J1| (2 n² + |J1| n)`. -/
lemma leaves_sq (hL : LocStar t G) (h0 : Fin n) :
    (∑ S ∈ J1 Fs t, (leaves Fs h0 S).card) ^ 2 ≤
      (J1 Fs t).card * (2 * (n * n) + (J1 Fs t).card * n) := by
  classical
  set J := J1 Fs t
  have hCS := sq_sum_le_card_mul_sum_sq (s := J) (f := fun S => (leaves Fs h0 S).card)
  have hsq : ∀ S, (leaves Fs h0 S).card ^ 2 = ((leaves Fs h0 S).offDiag).card +
      (leaves Fs h0 S).card := by
    intro S; rw [offDiag_card, sq]; have := Nat.le_mul_self (leaves Fs h0 S).card; omega
  have hoff : ∑ S ∈ J, ((leaves Fs h0 S).offDiag).card ≤ 2 * (n * n) := by
    have h1 : ∑ S ∈ J, ((leaves Fs h0 S).offDiag).card =
        ∑ p ∈ (univ : Finset (Fin n)).offDiag,
          (J.filter (fun S => p.1 ∈ leaves Fs h0 S ∧ p.2 ∈ leaves Fs h0 S)).card := by
      have : ∀ S ∈ J, ((leaves Fs h0 S).offDiag).card = ∑ p ∈ (univ : Finset (Fin n)).offDiag,
          if p.1 ∈ leaves Fs h0 S ∧ p.2 ∈ leaves Fs h0 S then 1 else 0 := by
        intro S _
        rw [← card_filter]
        congr 1
        ext p
        simp only [mem_offDiag, mem_filter, mem_univ, true_and]
        tauto
      rw [sum_congr rfl this, sum_comm]
      apply sum_congr rfl
      intro p _
      rw [card_filter]
    rw [h1]
    calc _ ≤ ∑ _p ∈ (univ : Finset (Fin n)).offDiag, 2 := by
          apply sum_le_sum
          intro p hp
          exact common_leaves_le ht hB col hcol hFs hL h0 (mem_offDiag.1 hp).2.2
      _ ≤ 2 * (n * n) := by
          rw [sum_const, smul_eq_mul, offDiag_card, card_univ, Fintype.card_fin, mul_comm]
          exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hsum : ∑ S ∈ J, (leaves Fs h0 S).card ≤ J.card * n := by
    calc _ ≤ ∑ _S ∈ J, n := sum_le_sum (fun S _ =>
          (card_le_card (subset_univ _)).trans (by simp))
      _ = J.card * n := by rw [sum_const, smul_eq_mul]
  calc _ ≤ J.card * ∑ S ∈ J, (leaves Fs h0 S).card ^ 2 := hCS
    _ = J.card * (∑ S ∈ J, ((leaves Fs h0 S).offDiag).card + ∑ S ∈ J, (leaves Fs h0 S).card) := by
        rw [sum_congr rfl (fun S _ => hsq S), sum_add_distrib]
    _ ≤ _ := Nat.mul_le_mul_left _ (add_le_add hoff hsum)

open scoped Classical in
noncomputable def J2 (Fs : Finset (↥B × Sym2 (Fin n))) (t : ℕ) : Finset (Finset ↥B) :=
  (FamC B t).filter (fun S => ¬ IsStarE (cls Fs S))

open scoped Classical in
/-- The bad vertices: common vertices of the non-star colours. -/
noncomputable def Bst (Fs : Finset (↥B × Sym2 (Fin n))) (t : ℕ) : Finset (Fin n) :=
  univ.filter (fun z => ∃ S ∈ J2 Fs t, ∀ T ∈ S, z ∈ T.1)

include ht hB hcol in
/-- Non-star colours are few. -/
lemma J2_card_le {H : Finset (↥B × Sym2 (Fin n))} (hFsH : Fs ⊆ H) :
    (J2 Fs t).card ≤ (alphaO (cmp B) H).card * 2 ^ ((t - 2) * (t - 2) + 1) := by
  classical
  have key : ∀ S ∈ J2 Fs t, ∃ p ∈ alphaO (cmp B) H, S ∈ (insert p.1 (cnb (cmp B) p.1)).powerset := by
    intro S hS
    simp only [J2, mem_filter] at hS
    have h2 : 1 < S.card := by rw [(mem_filter.1 hS.1).2.1]; omega
    obtain ⟨A, hA, A', hA', hne⟩ := one_lt_card.1 h2
    refine ⟨(A, A'), ?_, mem_powerset.2 (famC_sub_powerset ht hB col hcol hS.1 hA)⟩
    simp only [alphaO, mem_filter, mem_offDiag, mem_univ, true_and]
    refine ⟨hne, (mem_filter.1 hS.1).2.2 A hA A' hA' hne, fun hst => hS.2 ?_⟩
    refine star_mono' (fun e he => ?_) hst
    rw [mem_cls] at he
    rw [mem_CNX]
    exact ⟨hFsH ((mem_Nb Fs).1 (he ▸ hA)), hFsH ((mem_Nb Fs).1 (he ▸ hA'))⟩
  calc (J2 Fs t).card ≤ ((alphaO (cmp B) H).biUnion
        (fun p => (insert p.1 (cnb (cmp B) p.1)).powerset)).card := by
        apply card_le_card
        intro S hS
        obtain ⟨p, hp, hS'⟩ := key S hS
        exact mem_biUnion.2 ⟨p, hp, hS'⟩
    _ ≤ ∑ p ∈ alphaO (cmp B) H, (insert p.1 (cnb (cmp B) p.1)).powerset.card := card_biUnion_le
    _ ≤ ∑ _p ∈ alphaO (cmp B) H, 2 ^ ((t - 2) * (t - 2) + 1) := by
        apply sum_le_sum
        intro p _
        rw [card_powerset]
        apply Nat.pow_le_pow_right (by norm_num)
        exact (card_insert_le _ _).trans (by
          have := cnb_card_le col hcol p.1 (hB p.1.1 p.1.2); omega)
    _ = _ := by rw [sum_const, smul_eq_mul]

include ht hB in
lemma Bst_card_le : (Bst Fs t).card ≤ (J2 Fs t).card * (t - 2) := by
  classical
  calc (Bst Fs t).card ≤ ((J2 Fs t).biUnion (fun S =>
        if h : S.Nonempty then h.choose.1 else ∅)).card := by
        apply card_le_card
        intro z hz
        simp only [Bst, mem_filter, mem_univ, true_and] at hz
        obtain ⟨S, hS, hz⟩ := hz
        have hne : S.Nonempty := by
          rw [← card_pos]
          have := (mem_filter.1 (mem_filter.1 hS).1).2.1
          omega
        exact mem_biUnion.2 ⟨S, hS, by rw [dif_pos hne]; exact hz _ hne.choose_spec⟩
    _ ≤ ∑ S ∈ J2 Fs t, (if h : S.Nonempty then h.choose.1 else ∅).card := card_biUnion_le
    _ ≤ ∑ _S ∈ J2 Fs t, (t - 2) := by
        apply sum_le_sum
        intro S _
        split_ifs with h
        · exact (hB _ h.choose.2).le
        · simp
    _ = _ := by rw [sum_const, smul_eq_mul]

/-! ### The pairs with an incompatible neighbourhood (only for `t = 4`) -/

open scoped Classical in
noncomputable def Gmax (Fs : Finset (↥B × Sym2 (Fin n))) (t : ℕ) : Finset (Sym2 (Fin n)) :=
  univ.filter (fun e => (Nb Fs e).card = t - 2)

open scoped Classical in
noncomputable def G0 (Fs : Finset (↥B × Sym2 (Fin n))) (t : ℕ) : Finset (Sym2 (Fin n)) :=
  (Gmax Fs t).filter (fun e => ¬ CompatSet (cmp B) (Nb Fs e))

open scoped Classical in
/-- Incompatible pairs that are the only incompatible edge of their `β`-triangle. -/
noncomputable def G0b (Fs : Finset (↥B × Sym2 (Fin n))) (H : Finset (↥B × Sym2 (Fin n))) (t : ℕ) :
    Finset (Sym2 (Fin n)) :=
  (G0 Fs t).filter (fun e => ∀ x x', BetaPair (cmp B) H x x' → e ∈ CNX H x x' →
    ∀ f ∈ CNX H x x', f ≠ e → CompatSet (cmp B) (Nb Fs f))

open scoped Classical in
noncomputable def Low (Fs : Finset (↥B × Sym2 (Fin n))) : Finset (Sym2 (Fin n)) :=
  univ.filter (fun e => ¬ e.IsDiag ∧ (Nb Fs e).card ≤ 1)

open scoped Classical in
noncomputable def TriEdges (H : Finset (↥B × Sym2 (Fin n))) (f : Sym2 (Fin n)) :
    Finset (Sym2 (Fin n)) :=
  univ.filter (fun e => ∃ x x', BetaPair (cmp B) H x x' ∧ f ∈ CNX H x x' ∧ e ∈ CNX H x x')

lemma TriEdges_card {H : Finset (↥B × Sym2 (Fin n))} (hg2 : Good2 (cmp B) H) (f : Sym2 (Fin n)) :
    (TriEdges H f).card ≤ 3 := by
  classical
  rcases (TriEdges H f).eq_empty_or_nonempty with he | ⟨e0, he0⟩
  · rw [he]; simp
  simp only [TriEdges, mem_filter, mem_univ, true_and] at he0
  obtain ⟨x0, x0', hb0, hf0, -⟩ := he0
  calc (TriEdges H f).card ≤ (CNX H x0 x0').card := by
        apply card_le_card
        intro e he
        simp only [TriEdges, mem_filter, mem_univ, true_and] at he
        obtain ⟨x, x', hb, hf, he⟩ := he
        rw [hg2 _ _ _ _ hb hb0 ⟨f, mem_inter.2 ⟨hf, hf0⟩⟩] at he
        exact he
    _ = 3 := hb0.2.2.card_eq

/-- The structural input from the deletion lemma. -/
def DLStruct (Fs H : Finset (↥B × Sym2 (Fin n))) : Prop :=
  ∀ e, CompatSet (cmp B) (Nb Fs e) ∨
    ∃ x x', Nb Fs e = {x, x'} ∧ BetaPair (cmp B) H x x' ∧ e ∈ CNX H x x'

def DLMore (Fs H : Finset (↥B × Sym2 (Fin n))) : Prop :=
  ∀ x x' a b c, BetaPair (cmp B) H x x' → a < b → b < c → CNX H x x' = tri a b c →
    Moreover (cmp B) (Nb Fs) a b c

lemma G0_beta {H : Finset (↥B × Sym2 (Fin n))} (hS : DLStruct Fs H) {e : Sym2 (Fin n)}
    (he : e ∈ G0 Fs t) : ∃ x x', BetaPair (cmp B) H x x' ∧ e ∈ CNX H x x' := by
  classical
  have hnc := (mem_filter.1 he).2
  rcases hS e with h | ⟨x, x', -, hb, hex⟩
  · exact absurd h hnc
  · exact ⟨x, x', hb, hex⟩

/-- Few incompatible pairs share their triangle with a low pair. -/
lemma G0a_card {H : Finset (↥B × Sym2 (Fin n))} (hg2 : Good2 (cmp B) H) (hS : DLStruct Fs H)
    (hM : DLMore Fs H) : (G0 Fs t \ G0b Fs H t).card ≤ 3 * (Low Fs).card := by
  classical
  have hsub : G0 Fs t \ G0b Fs H t ⊆ (Low Fs).biUnion (TriEdges H) := by
    intro e he
    rw [mem_sdiff] at he
    obtain ⟨he0, he1⟩ := he
    simp only [G0b, mem_filter, not_and, not_forall, exists_prop] at he1
    obtain ⟨x, x', hb, hex, f, hf, hfe, hfnc⟩ := he1 he0
    have hence := (mem_filter.1 he0).2
    obtain ⟨a, b, c, h1, h2, hτ⟩ := hb.2.2
    have hmo := hM x x' a b c hb h1 h2 hτ
    rw [hτ] at hex hf
    simp only [mem_tri] at hex hf
    have hlow : ∃ g ∈ tri a b c, (Nb Fs g).card ≤ 1 := by
      unfold Moreover at hmo
      rcases hmo with h | h | h | ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩
      · exact ⟨_, by simp [tri], h⟩
      · exact ⟨_, by simp [tri], h⟩
      · exact ⟨_, by simp [tri], h⟩
      all_goals exfalso
      all_goals rcases hex with rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl <;>
        first | exact hfe rfl | exact hence c1 | exact hence c2 | exact hfnc c1 | exact hfnc c2
    obtain ⟨g, hg, hgl⟩ := hlow
    have hgnd : ¬ g.IsDiag := by
      simp only [mem_tri] at hg
      rcases hg with rfl | rfl | rfl <;> simp <;> omega
    refine mem_biUnion.2 ⟨g, by simp [Low, hgnd, hgl], ?_⟩
    simp only [TriEdges, mem_filter, mem_univ, true_and]
    refine ⟨x, x', hb, hτ ▸ hg, ?_⟩
    rw [hτ]; simp only [mem_tri]; exact hex
  calc _ ≤ ((Low Fs).biUnion (TriEdges H)).card := card_le_card hsub
    _ ≤ ∑ f ∈ Low Fs, (TriEdges H f).card := card_biUnion_le
    _ ≤ ∑ _f ∈ Low Fs, 3 := sum_le_sum (fun f _ => TriEdges_card hg2 f)
    _ = 3 * (Low Fs).card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- The third vertex of the `β`-triangle through an edge. -/
lemma third_vertex {H : Finset (↥B × Sym2 (Fin n))} {x x' : ↥B} (hb : BetaPair (cmp B) H x x')
    {v u : Fin n} (he : s(v, u) ∈ CNX H x x') :
    ∃ w, w ≠ v ∧ w ≠ u ∧ CNX H x x' = tri v u w := by
  obtain ⟨p, q, r, hpq, hqr, hpr, hpe, hT⟩ := tri_edge hb.2.2 he
  rcases Sym2.eq_iff.1 hpe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨r, hpr.symm, hqr.symm, hT⟩
  · exact ⟨r, hqr.symm, hpr.symm, by rw [hT, tri_perm_ab]⟩

lemma tri_mem_edges {v u w : Fin n} : s(v, u) ∈ tri v u w ∧ s(v, w) ∈ tri v u w ∧
    s(u, w) ∈ tri v u w := by
  simp [tri]

include ht hFs in
/-- Every vertex meets at most `n / 2` pairs of `G0b`. -/
lemma G0b_half {H : Finset (↥B × Sym2 (Fin n))} (hg2 : Good2 (cmp B) H) (hS : DLStruct Fs H)
    (v : Fin n) : 2 * ((univ : Finset (Fin n)).filter (fun u => s(v, u) ∈ G0b Fs H t)).card ≤ n := by
  classical
  set E := (univ : Finset (Fin n)).filter (fun u => s(v, u) ∈ G0b Fs H t)
  have hw : ∀ u ∈ E, ∃ w, w ∉ E ∧ w ≠ v ∧ ∃ x x', BetaPair (cmp B) H x x' ∧
      CNX H x x' = tri v u w := by
    intro u hu
    have hu' := (mem_filter.1 hu).2
    have hG0 := (mem_filter.1 hu').1
    obtain ⟨x, x', hb, hex⟩ := G0_beta hS hG0
    obtain ⟨w, hwv, hwu, hT⟩ := third_vertex hb hex
    refine ⟨w, fun hwE => ?_, hwv, x, x', hb, hT⟩
    have hcomp := (mem_filter.1 hu').2 x x' hb hex (s(v, w)) (hT ▸ tri_mem_edges.2.1)
      (fun h => hwu (Sym2.congr_right.1 h))
    have := (mem_filter.1 (mem_filter.1 (mem_filter.1 hwE).2).1).2
    exact this hcomp
  rcases E.eq_empty_or_nonempty with hE | ⟨u0, hu0⟩
  · rw [hE]; simp
  haveI : Nonempty (Fin n) := ⟨v⟩
  choose! f hf using hw
  have hinj : Set.InjOn f E := by
    intro u1 h1 u2 h2 heq
    obtain ⟨-, -, x1, x1', hb1, hT1⟩ := hf u1 h1
    obtain ⟨-, -, x2, x2', hb2, hT2⟩ := hf u2 h2
    have hsame : CNX H x1 x1' = CNX H x2 x2' := hg2 _ _ _ _ hb1 hb2
      ⟨s(v, f u1), mem_inter.2 ⟨hT1 ▸ tri_mem_edges.2.1, heq ▸ hT2 ▸ tri_mem_edges.2.1⟩⟩
    have hu1 := (mem_filter.1 h1).2
    by_contra hne
    have h2' : s(v, u2) ∈ CNX H x1 x1' := hsame ▸ hT2 ▸ tri_mem_edges.1
    have := (mem_filter.1 hu1).2 x1 x1' hb1 (hT1 ▸ tri_mem_edges.1) _ h2'
      (fun h => hne (Sym2.congr_right.1 h).symm)
    exact (mem_filter.1 (mem_filter.1 (mem_filter.1 h2).2).1).2 this
  have hdisj : Disjoint E (E.image f) := by
    rw [disjoint_left]
    intro u hu hu'
    obtain ⟨u', hu'E, rfl⟩ := mem_image.1 hu'
    exact (hf u' hu'E).1 hu
  have hv1 : v ∉ E ∪ E.image f := by
    rw [mem_union, not_or]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hc : (Nb Fs s(v, v)).card = t - 2 :=
        (mem_filter.1 (mem_filter.1 (mem_filter.1 (mem_filter.1 h).2).1).1).2
      have hnd : (Nb Fs s(v, v)).card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro x hx
        exact (PEdge_mk.1 (hFs _ ((mem_Nb Fs).1 hx))).1 rfl
      omega
    · obtain ⟨u', hu'E, hfu⟩ := mem_image.1 h
      exact (hf u' hu'E).2.1 hfu
  have hcard : (E ∪ E.image f).card + 1 ≤ n := by
    have := card_le_card (subset_univ (insert v (E ∪ E.image f)))
    rw [card_insert_of_notMem hv1, card_univ, Fintype.card_fin] at this
    exact this
  rw [card_union_of_disjoint hdisj, card_image_of_injOn hinj] at hcard
  omega

lemma incl_excl3 (A B' C : Finset (Fin n)) :
    A.card + B'.card + C.card ≤ (A ∩ B').card + (A ∩ C).card + (B' ∩ C).card + n := by
  classical
  have h1 := card_union_add_card_inter A B'
  have h2 := card_union_add_card_inter (A ∪ B') C
  have h3 : ((A ∪ B') ∩ C).card ≤ (A ∩ C).card + (B' ∩ C).card := by
    rw [union_inter_distrib_right]; exact card_union_le _ _
  have h4 : ((A ∪ B') ∪ C).card ≤ n := (card_le_card (subset_univ _)).trans (by simp)
  omega

include ht hB hcol hFs in
/-- A `β`-triangle has no pair with many common good neighbours of a single colour family. -/
lemma beta_pair_contra (hL : LocStar t G) (h0 : Fin n) (hR : ¬ G.HasRepeatedDisjointUnion)
    {H : Finset (↥B × Sym2 (Fin n))} (hHp : H ⊆ proj G B) {x x' : ↥B}
    (hb : BetaPair (cmp B) H x x') {p q r : Fin n} (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r)
    (hT : CNX H x x' = tri p q r) (hp : p ∉ Bst Fs t) (hq : q ∉ Bst Fs t) (hr : r ∉ Bst Fs t)
    (N2 : Fin n → Finset (Fin n))
    (hN2 : ∀ v w, w ∈ N2 v → Nb Fs s(v, w) ∈ J2 Fs t ∧ w ∉ Bst Fs t ∧ w ≠ v)
    (hbig : (J2 Fs t).card * (J2 Fs t).card + 2 ≤ (N2 p ∩ N2 q).card) : False := by
  classical
  have hJ2 : ∀ S ∈ J2 Fs t, S.card = t - 2 := fun S hS => (mem_filter.1 (mem_filter.1 hS).1).2.1
  have hBst : ∀ z, z ∉ Bst Fs t → ∀ S ∈ J2 Fs t, ¬ ∀ T ∈ S, z ∈ T.1 := by
    intro z hz S hS hall
    exact hz (mem_filter.2 ⟨mem_univ _, S, hS, hall⟩)
  have hpW : p ∉ N2 p ∩ N2 q := fun h => (hN2 p p (mem_inter.1 h).1).2.2 rfl
  have hqW : q ∉ N2 p ∩ N2 q := fun h => (hN2 q q (mem_inter.1 h).2).2.2 rfl
  obtain ⟨S, hSc⟩ := mono_K2t ht hB col hcol hFs hL hpq (N2 p ∩ N2 q) hpW hqW (J2 Fs t) hJ2
    (fun w hw => ⟨(hN2 p w (mem_inter.1 hw).1).1, (hN2 q w (mem_inter.1 hw).2).1⟩)
    (fun S hS z hz => by
      rcases hz with rfl | rfl | hz
      · exact hBst _ hp S hS
      · exact hBst _ hq S hS
      · exact hBst _ (hN2 p z (mem_inter.1 hz).1).2.1 S hS)
  set Wm := (N2 p ∩ N2 q).filter (fun w => Nb Fs s(p, w) = S ∧ Nb Fs s(q, w) = S)
  obtain ⟨w1, hw1, w2, hw2, hw12⟩ := one_lt_card.1 (show 1 < Wm.card by omega)
  have hm1 := (mem_filter.1 hw1).2
  have hm2 := (mem_filter.1 hw2).2
  have hS2 : S ∈ J2 Fs t := hm1.1 ▸ (hN2 p w1 (mem_inter.1 (mem_filter.1 hw1).1).1).1
  have hedges : ∀ w, Nb Fs s(p, w) = S → Nb Fs s(q, w) = S →
      ∀ T ∈ S, (T, s(p, w)) ∈ Fs ∧ (T, s(q, w)) ∈ Fs := by
    intro w h1 h2 T hT
    exact ⟨(mem_Nb Fs).1 (h1 ▸ hT), (mem_Nb Fs).1 (h2 ▸ hT)⟩
  obtain ⟨c0, hc0⟩ := hL p q hpq
  have hin : ∀ T ∈ S, c0 ∈ T.1 := by
    rcases ctr_family ht hB hFs hc0 hpq (hedges w1 hm1.1 hm1.2) with h | h
    · rcases ctr_family ht hB hFs hc0 hpq (hedges w2 hm2.1 hm2.2) with h' | h'
      · exact absurd (h.symm.trans h') hw12
      · exact h'
    · exact h
  have hc0B : c0 ∈ Bst Fs t := mem_filter.2 ⟨mem_univ _, S, hS2, hin⟩
  have hTp : CNX (proj G B) x x' = tri p q r := by
    rw [hb.of_sub hHp (proj_good1 ht hB hR h0)]; exact hT
  have := center_eq_third ht hB hb.2.1 hpq hqr hpr hTp hc0
  exact hr (this ▸ hc0B)

include ht hB hcol hFs in
/-- No `β`-triangle has all three vertices of large good degree. -/
lemma no_beta_in_V (hL : LocStar t G) (h0 : Fin n) (hR : ¬ G.HasRepeatedDisjointUnion)
    {H : Finset (↥B × Sym2 (Fin n))} (hHp : H ⊆ proj G B) {x x' : ↥B}
    (hb : BetaPair (cmp B) H x x') {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hT : CNX H x x' = tri a b c) (ha : a ∉ Bst Fs t) (hb' : b ∉ Bst Fs t) (hc : c ∉ Bst Fs t)
    (N2 : Fin n → Finset (Fin n))
    (hN2 : ∀ v w, w ∈ N2 v → Nb Fs s(v, w) ∈ J2 Fs t ∧ w ∉ Bst Fs t ∧ w ≠ v)
    (hdeg : 9 * n ≤ 8 * ((N2 a).card + (N2 b).card + (N2 c).card))
    (hn : 24 * ((J2 Fs t).card * (J2 Fs t).card + 2) ≤ n) : False := by
  have hie := incl_excl3 (N2 a) (N2 b) (N2 c)
  have key : 24 * ((J2 Fs t).card * (J2 Fs t).card + 2) ≤
      24 * max (N2 a ∩ N2 b).card (max (N2 a ∩ N2 c).card (N2 b ∩ N2 c).card) := by
    have := le_max_left (N2 a ∩ N2 b).card (max (N2 a ∩ N2 c).card (N2 b ∩ N2 c).card)
    have := le_max_left (N2 a ∩ N2 c).card (N2 b ∩ N2 c).card
    have := le_max_right (N2 a ∩ N2 c).card (N2 b ∩ N2 c).card
    have := le_max_right (N2 a ∩ N2 b).card (max (N2 a ∩ N2 c).card (N2 b ∩ N2 c).card)
    omega
  rcases le_total (max (N2 a ∩ N2 c).card (N2 b ∩ N2 c).card) (N2 a ∩ N2 b).card with h | h
  · rw [max_eq_left h] at key
    exact beta_pair_contra ht hB col hcol hFs hL h0 hR hHp hb hab hbc hac hT ha hb' hc N2 hN2
      (by omega)
  · rw [max_eq_right h] at key
    rcases le_total (N2 b ∩ N2 c).card (N2 a ∩ N2 c).card with h' | h'
    · rw [max_eq_left h'] at key
      exact beta_pair_contra ht hB col hcol hFs hL h0 hR hHp hb hac hbc.symm hab hT' ha hc hb'
        N2 hN2 (by omega)
    · rw [max_eq_right h'] at key
      exact beta_pair_contra ht hB col hcol hFs hL h0 hR hHp hb hbc hac.symm hab.symm hT'' hb' hc ha
        N2 hN2 (by omega)
  where
    hT' : CNX H x x' = tri a c b := by rw [hT, tri_perm_bc]
    hT'' : CNX H x x' = tri b c a := by rw [hT, tri_perm_ab, tri_perm_bc]

/-- Inside a set `V` containing no `β`-triangle, `G0b`-degrees are bounded by `|Vᶜ|`. -/
lemma G0b_deg_V {H : Finset (↥B × Sym2 (Fin n))} (hg2 : Good2 (cmp B) H) (hS : DLStruct Fs H)
    (V : Finset (Fin n))
    (hV : ∀ x x' a b c, BetaPair (cmp B) H x x' → CNX H x x' = tri a b c → a ∈ V → b ∈ V →
      c ∈ V → False)
    {v : Fin n} (hv : v ∈ V) :
    ((univ : Finset (Fin n)).filter (fun u => s(v, u) ∈ G0b Fs H t)).card ≤ (univ \ V).card := by
  classical
  set E := (univ : Finset (Fin n)).filter (fun u => s(v, u) ∈ G0b Fs H t)
  have hw : ∀ u ∈ E, ∃ z, z ∉ V ∧ ∃ x x' w, BetaPair (cmp B) H x x' ∧
      CNX H x x' = tri v u w ∧ (z = u ∨ z = w) := by
    intro u hu
    have hu' := (mem_filter.1 hu).2
    obtain ⟨x, x', hb, hex⟩ := G0_beta hS (mem_filter.1 hu').1
    obtain ⟨w, -, -, hT⟩ := third_vertex hb hex
    by_cases huV : u ∈ V
    · by_cases hwV : w ∈ V
      · exact absurd (hV x x' v u w hb hT hv huV hwV) id
      · exact ⟨w, hwV, x, x', w, hb, hT, Or.inr rfl⟩
    · exact ⟨u, huV, x, x', w, hb, hT, Or.inl rfl⟩
  rcases E.eq_empty_or_nonempty with hE | ⟨u0, -⟩
  · rw [hE]; simp
  haveI : Nonempty (Fin n) := ⟨v⟩
  choose! f hf using hw
  calc E.card ≤ (univ \ V).card := by
        apply card_le_card_of_injOn f
        · intro u hu
          exact mem_coe.2 (mem_sdiff.2 ⟨mem_univ _, (hf u hu).1⟩)
        · intro u1 h1 u2 h2 heq
          obtain ⟨hz1, x1, x1', w1, hb1, hT1, hzu1⟩ := hf u1 h1
          obtain ⟨-, x2, x2', w2, hb2, hT2, hzu2⟩ := hf u2 h2
          have hzv : f u1 ≠ v := fun h => hz1 (h ▸ hv)
          have m1 : s(v, f u1) ∈ CNX H x1 x1' := by
            rw [hT1]; rcases hzu1 with h | h <;> rw [h] <;> simp [tri]
          have m2 : s(v, f u1) ∈ CNX H x2 x2' := by
            rw [hT2, heq]; rcases hzu2 with h | h <;> rw [h] <;> simp [tri]
          have hsame := hg2 _ _ _ _ hb1 hb2 ⟨_, mem_inter.2 ⟨m1, m2⟩⟩
          by_contra hne
          have hu1 := (mem_filter.1 h1).2
          have e2 : s(v, u2) ∈ CNX H x1 x1' := by rw [hsame, hT2]; simp [tri]
          have := (mem_filter.1 hu1).2 x1 x1' hb1 (by rw [hT1]; simp [tri]) _ e2
            (fun h => hne (Sym2.congr_right.1 h).symm)
          exact (mem_filter.1 (mem_filter.1 (mem_filter.1 h2).2).1).2 this
    _ = _ := rfl

/-- Handshake lemma for a set of non-diagonal pairs. -/
lemma handshake (Q : Finset (Sym2 (Fin n))) (hQ : ∀ e ∈ Q, ¬ e.IsDiag) :
    ∑ v : Fin n, ((univ : Finset (Fin n)).filter (fun u => s(v, u) ∈ Q)).card = 2 * Q.card := by
  classical
  have h1 : ∑ v : Fin n, ((univ : Finset (Fin n)).filter (fun u => s(v, u) ∈ Q)).card =
      ((univ : Finset (Fin n × Fin n)).filter (fun p => s(p.1, p.2) ∈ Q)).card := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
    apply sum_congr rfl
    intro v _
    apply card_bij (fun u _ => (v, u))
    · intro u hu; simp only [mem_filter, mem_univ, true_and] at hu ⊢; simp_all
    · intro u _ u' _ h; simpa using h
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp
      exact ⟨p.2, by simp only [mem_filter, mem_univ, true_and]; rw [← hp.2]; exact hp.1,
        by rw [← hp.2]⟩
  rw [h1, card_eq_sum_card_fiberwise
    (s := (univ : Finset (Fin n × Fin n)).filter (fun p => s(p.1, p.2) ∈ Q))
    (f := fun p : Fin n × Fin n => s(p.1, p.2)) (t := Q) (fun p hp => (mem_filter.1 hp).2)]
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro e he
  obtain ⟨⟨a, b⟩, rfl⟩ := Quot.exists_rep e
  have hab : a ≠ b := fun h => hQ _ he (by simp [h])
  have : ((univ : Finset (Fin n × Fin n)).filter (fun p => s(p.1, p.2) ∈ Q)).filter
      (fun p => s(p.1, p.2) = Quot.mk _ (a, b)) = {(a, b), (b, a)} := by
    ext ⟨p, q⟩
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨-, h⟩
      have h' : s(p, q) = s(a, b) := h
      rcases Sym2.eq_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨he, rfl⟩
      · exact ⟨by rw [Sym2.eq_swap]; exact he, Sym2.eq_swap⟩
  rw [this, card_pair (by simp [hab])]

include ht hB hcol hFs in
/-- **The cluster lemma** for a single block, with explicit error terms. -/
theorem cluster (hL : LocStar t G) (h0 : Fin n) (hR : ¬ G.HasRepeatedDisjointUnion)
    {H : Finset (↥B × Sym2 (Fin n))} (hFsH : Fs ⊆ H) (hHp : H ⊆ proj G B)
    (hg2 : Good2 (cmp B) H) (hS : DLStruct Fs H) (hM : DLMore Fs H) (δN : ℕ)
    (hdens : (t - 2) * n.choose 2 ≤ Fs.card + δN)
    (hn24 : 24 * ((J2 Fs t).card * (J2 Fs t).card + 2) ≤ n)
    (hV3 : 16 * (4 * δN + (∑ S ∈ J1 Fs t, (leaves Fs h0 S).card) + (Bst Fs t).card * n) +
      (n - 8) * (Bst Fs t).card + 3 * (n - 8) ≤ (n - 8) * n) :
    ∃ S : Finset ↥B, ∃ v v' : Fin n, ∃ W : Finset (Fin n), ∃ x m : ℕ,
      v ≠ v' ∧ v ∉ W ∧ v' ∉ W ∧ (∀ w ∈ W, Nb Fs s(v, w) = S ∧ Nb Fs s(v', w) = S) ∧
      (W.Nonempty → S ∈ FamC B t) ∧
      n ≤ W.card + (J2 Fs t).card * (J2 Fs t).card + 2 + 2 * m + 2 * x ∧
      (n - x - 1) * m ≤
        2 * (4 * δN + (∑ S ∈ J1 Fs t, (leaves Fs h0 S).card) + (Bst Fs t).card * n) ∧
      (n - 8) * x ≤
        16 * (4 * δN + (∑ S ∈ J1 Fs t, (leaves Fs h0 S).card) + (Bst Fs t).card * n) +
          (n - 8) * (Bst Fs t).card := by
  classical
  set Λ := ∑ S ∈ J1 Fs t, (leaves Fs h0 S).card with hΛ
  set b := (Bst Fs t).card with hb
  set j2 := (J2 Fs t).card with hj2
  set Mis := 4 * δN + Λ + b * n with hMis
  -- basic facts
  have hnd : ∀ p ∈ Fs, ¬ p.2.IsDiag := by
    rintro ⟨A, e⟩ hp
    obtain ⟨u, v, rfl, huv, -⟩ := hFs _ hp
    simpa using huv
  have hS' : ∀ e, CompatSet (cmp B) (Nb Fs e) ∨ (Nb Fs e).card ≤ 2 := by
    intro e
    rcases hS e with h | ⟨x, x', hxx, -, -⟩
    · exact Or.inl h
    · right; rw [hxx]; exact card_le_two
  have hle := Nb_card_le ht col hcol hS'
  have hNM := notmax_card hnd hle
  set NotMax := (univ : Finset (Sym2 (Fin n))).filter
    (fun e => ¬ e.IsDiag ∧ (Nb Fs e).card < t - 2) with hNotMax
  have hNMc : NotMax.card ≤ δN := by omega
  have hLow : Low Fs ⊆ NotMax := by
    intro e he
    simp only [Low, mem_filter, mem_univ, true_and] at he
    simp only [hNotMax, mem_filter, mem_univ, true_and]
    exact ⟨he.1, by omega⟩
  have hG0a := G0a_card hg2 hS hM (t := t)
  have hLowc := card_le_card hLow
  have hGMnd : ∀ e ∈ Gmax Fs t, ¬ e.IsDiag := by
    intro e he hd
    have hc := (mem_filter.1 he).2
    have h0' : (Nb Fs e).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro x hx; exact hnd _ ((mem_Nb Fs).1 hx) hd
    omega
  -- the good graph `Q`
  set G2s := (Gmax Fs t).filter (fun e => Nb Fs e ∈ J2 Fs t ∧ ∀ z ∈ e, z ∉ Bst Fs t) with hG2s
  set G0s := (G0b Fs H t).filter (fun e => ∀ z ∈ e, z ∉ Bst Fs t) with hG0s
  set Q := G2s ∪ G0s with hQ
  have hQnd : ∀ e ∈ Q, ¬ e.IsDiag := by
    intro e he
    rcases mem_union.1 he with h | h
    · exact hGMnd e (mem_filter.1 h).1
    · exact hGMnd e (mem_filter.1 (mem_filter.1 (mem_filter.1 h).1).1).1
  -- covering all pairs
  set ND := (univ : Finset (Sym2 (Fin n))).filter (fun e => ¬ e.IsDiag) with hND
  set G1 := (Gmax Fs t).filter (fun e => Nb Fs e ∈ J1 Fs t) with hG1
  set Touch := (Bst Fs t).biUnion (fun z => (univ : Finset (Fin n)).image (fun u => s(z, u)))
    with hTouch
  have hcover : ND ⊆ NotMax ∪ G1 ∪ (G0 Fs t \ G0b Fs H t) ∪ Touch ∪ Q := by
    intro e he
    have hend := (mem_filter.1 he).2
    by_cases hlt : (Nb Fs e).card < t - 2
    · simp [hNotMax, hend, hlt]
    have hGM : e ∈ Gmax Fs t := mem_filter.2 ⟨mem_univ _, by have := hle e; omega⟩
    by_cases htc : ∃ z ∈ e, z ∈ Bst Fs t
    · obtain ⟨z, hz, hzB⟩ := htc
      obtain ⟨u, rfl⟩ := exists_other hz
      simp only [mem_union]
      exact Or.inl (Or.inr (mem_biUnion.2 ⟨z, hzB, mem_image.2 ⟨u, mem_univ _, rfl⟩⟩))
    push Not at htc
    by_cases hc : CompatSet (cmp B) (Nb Fs e)
    · have hF : Nb Fs e ∈ FamC B t := by
        simp only [FamC, mem_filter, mem_univ, true_and]
        exact ⟨(mem_filter.1 hGM).2, hc⟩
      by_cases hst : IsStarE (cls Fs (Nb Fs e))
      · have : e ∈ G1 := mem_filter.2 ⟨hGM, mem_filter.2 ⟨hF, hst⟩⟩
        simp [this]
      · have : e ∈ Q := mem_union_left _ (mem_filter.2 ⟨hGM, mem_filter.2 ⟨hF, hst⟩, htc⟩)
        simp [this]
    · have hG0 : e ∈ G0 Fs t := mem_filter.2 ⟨hGM, hc⟩
      by_cases hb0 : e ∈ G0b Fs H t
      · have : e ∈ Q := mem_union_right _ (mem_filter.2 ⟨hb0, htc⟩)
        simp [this]
      · have : e ∈ G0 Fs t \ G0b Fs H t := mem_sdiff.2 ⟨hG0, hb0⟩
        simp [this]
  have hG1c : G1.card ≤ Λ := by
    calc G1.card ≤ ((J1 Fs t).biUnion (cls Fs)).card := by
          apply card_le_card
          intro e he
          exact mem_biUnion.2 ⟨_, (mem_filter.1 he).2, mem_cls.2 rfl⟩
      _ ≤ ∑ S ∈ J1 Fs t, (cls Fs S).card := card_biUnion_le
      _ ≤ Λ := sum_le_sum (fun S hS => cls_card_le_leaves h0 (mem_filter.1 hS).2)
  have hTc : Touch.card ≤ b * n := by
    calc Touch.card ≤ ∑ z ∈ Bst Fs t, ((univ : Finset (Fin n)).image (fun u => s(z, u))).card :=
          card_biUnion_le
      _ ≤ ∑ _z ∈ Bst Fs t, n := sum_le_sum (fun z _ => card_image_le.trans (by simp))
      _ = b * n := by rw [sum_const, smul_eq_mul]
  have hNDc : ND.card = n.choose 2 := card_nondiag
  have hQbig : n.choose 2 ≤ Mis + Q.card := by
    have := card_le_card hcover
    have h1 := card_union_le (NotMax ∪ G1 ∪ (G0 Fs t \ G0b Fs H t) ∪ Touch) Q
    have h2 := card_union_le (NotMax ∪ G1 ∪ (G0 Fs t \ G0b Fs H t)) Touch
    have h3 := card_union_le (NotMax ∪ G1) (G0 Fs t \ G0b Fs H t)
    have h4 := card_union_le NotMax G1
    omega
  -- degrees
  set dQ : Fin n → ℕ := fun v => ((univ : Finset (Fin n)).filter (fun u => s(v, u) ∈ Q)).card
    with hdQ
  have hhs := handshake Q hQnd
  have hhsND := handshake ND (fun e he => (mem_filter.1 he).2)
  have hNDdeg : ∀ v : Fin n, ((univ : Finset (Fin n)).filter (fun u => s(v, u) ∈ ND)).card =
      n - 1 := by
    intro v
    have : (univ : Finset (Fin n)).filter (fun u => s(v, u) ∈ ND) = univ.erase v := by
      ext u; simp [hND, eq_comm]
    rw [this, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  rw [sum_congr rfl (fun v _ => hNDdeg v), sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, hNDc] at hhsND
  have hdQle : ∀ v, dQ v ≤ n - 1 := by
    intro v
    rw [← hNDdeg v]
    apply card_le_card
    intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu ⊢
    exact mem_filter.2 ⟨mem_univ _, hQnd _ hu⟩
  set mm : Fin n → ℕ := fun v => n - 1 - dQ v with hmm
  have hsum_m : ∑ v : Fin n, mm v ≤ 2 * Mis := by
    have h1 : ∑ v : Fin n, mm v + ∑ v : Fin n, dQ v = ∑ _v : Fin n, (n - 1) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro v _
      simp only [hmm]; have := hdQle v; omega
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
    have h2 : ∑ v : Fin n, dQ v = 2 * Q.card := hhs
    omega
  -- `G2` neighbourhoods
  set N2 : Fin n → Finset (Fin n) := fun v => (univ : Finset (Fin n)).filter (fun u => s(v, u) ∈ G2s)
    with hN2def
  have hN2 : ∀ v w, w ∈ N2 v → Nb Fs s(v, w) ∈ J2 Fs t ∧ w ∉ Bst Fs t ∧ w ≠ v := by
    intro v w hw
    simp only [hN2def, mem_filter, mem_univ, true_and, hG2s] at hw
    refine ⟨hw.2.1, hw.2.2 w (by simp), fun h => hGMnd _ hw.1 (by simp [h])⟩
  set E0 : Fin n → Finset (Fin n) := fun v =>
    (univ : Finset (Fin n)).filter (fun u => s(v, u) ∈ G0b Fs H t) with hE0def
  have hdQ_split : ∀ v, dQ v ≤ (N2 v).card + (E0 v).card := by
    intro v
    calc dQ v ≤ (N2 v ∪ E0 v).card := by
          apply card_le_card
          intro u hu
          simp only [hdQ, mem_filter, mem_univ, true_and, hQ, mem_union, hG0s] at hu
          rcases hu with h | h
          · exact mem_union_left _ (by simp [hN2def, h])
          · exact mem_union_right _ (by simp [hE0def, h.1])
      _ ≤ _ := card_union_le _ _
  have hE0half : ∀ v, 2 * (E0 v).card ≤ n := fun v => G0b_half ht hFs hg2 hS v
  -- the set `V`
  set V := (univ : Finset (Fin n)).filter (fun v => v ∉ Bst Fs t ∧ 7 * n ≤ 8 * dQ v) with hVdef
  have hV2 : ∀ v ∈ V, 3 * n ≤ 8 * (N2 v).card := by
    intro v hv
    have h1 := (mem_filter.1 hv).2.2
    have h2 := hdQ_split v
    have h3 := hE0half v
    omega
  have hnoV : ∀ x x' a b' c, BetaPair (cmp B) H x x' → CNX H x x' = tri a b' c → a ∈ V →
      b' ∈ V → c ∈ V → False := by
    intro x x' a b' c hbt hT ha hb' hc
    have hd : ∀ {p q : Fin n}, s(p, q) ∈ CNX H x x' → p ≠ q := by
      intro p q h hpq
      rw [mem_CNX] at h
      exact (PEdge_mk.1 ((mem_proj).1 (hHp h.1))).1 hpq
    have hab : a ≠ b' := hd (hT ▸ (by simp [tri]))
    have hbc : b' ≠ c := hd (hT ▸ (by simp [tri]))
    have hac : a ≠ c := hd (hT ▸ (by simp [tri]))
    exact no_beta_in_V ht hB col hcol hFs hL h0 hR hHp hbt hab hbc hac hT
      (mem_filter.1 ha).2.1 (mem_filter.1 hb').2.1 (mem_filter.1 hc).2.1 N2 hN2
      (by have := hV2 a ha; have := hV2 b' hb'; have := hV2 c hc; omega) hn24
  have hE0V : ∀ v ∈ V, (E0 v).card ≤ (univ \ V).card := fun v hv => G0b_deg_V hg2 hS V hnoV hv
  set x := (univ \ V).card with hx
  -- vertices outside `V`
  have hxb : (n - 8) * x ≤ 16 * Mis + (n - 8) * b := by
    set Lo := (univ : Finset (Fin n)).filter (fun v => 8 * dQ v < 7 * n)
    have hsub : univ \ V ⊆ Bst Fs t ∪ Lo := by
      intro v hv
      simp only [mem_sdiff, mem_univ, true_and, hVdef, mem_filter, not_and_or, not_not,
        not_le] at hv
      rcases hv with h | h
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩)
    have hLo : (n - 8) * Lo.card ≤ 16 * Mis := by
      calc (n - 8) * Lo.card = ∑ _v ∈ Lo, (n - 8) := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ Lo, 8 * mm v := by
            apply sum_le_sum
            intro v hv
            have := (mem_filter.1 hv).2
            have := hdQle v
            simp only [hmm]; omega
        _ ≤ ∑ v : Fin n, 8 * mm v := sum_le_sum_of_subset (subset_univ _)
        _ = 8 * ∑ v : Fin n, mm v := by rw [mul_sum]
        _ ≤ 16 * Mis := by omega
    have := card_le_card hsub
    have := card_union_le (Bst Fs t) Lo
    have : (n - 8) * x ≤ (n - 8) * (b + Lo.card) := Nat.mul_le_mul_left _ (by omega)
    rw [mul_add] at this
    omega
  have hVc : V.card + x = n := by
    rw [hx, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have := card_le_card (subset_univ V); simp at this; omega
  have hV3' : 3 ≤ V.card := by
    have h1 : (n - 8) * (x + 3) ≤ (n - 8) * n := by rw [mul_add]; omega
    rcases Nat.eq_zero_or_pos (n - 8) with h | h
    · omega
    · have := Nat.le_of_mul_le_mul_left h1 h; omega
  -- two vertices of `V` with the smallest missing degree
  obtain ⟨v, hv, hvmin⟩ := exists_min_image V mm (card_pos.1 (by omega))
  obtain ⟨v', hv', hv'min⟩ := exists_min_image (V.erase v) mm
    (card_pos.1 (by rw [card_erase_of_mem hv]; omega))
  have hvv' : v ≠ v' := fun h => (mem_erase.1 hv').1 h.symm
  have hv'V := (mem_erase.1 hv').2
  have hmv : mm v ≤ mm v' := hvmin v' hv'V
  have ho2 : (n - x - 1) * mm v' ≤ 2 * Mis := by
    calc (n - x - 1) * mm v' = ∑ _u ∈ V.erase v, mm v' := by
          rw [sum_const, smul_eq_mul, card_erase_of_mem hv]; congr 1; omega
      _ ≤ ∑ u ∈ V.erase v, mm u := sum_le_sum (fun u hu => hv'min u hu)
      _ ≤ ∑ u : Fin n, mm u := sum_le_sum_of_subset (subset_univ _)
      _ ≤ 2 * Mis := hsum_m
  -- the common neighbourhood and the monochromatic part
  have hN2v : ∀ u ∈ V, n - 1 - mm u ≤ (N2 u).card + x := by
    intro u hu
    have h1 := hdQ_split u
    have h2 := hE0V u hu
    have h3 := hdQle u
    simp only [hmm]; omega
  have hW0c : (N2 v).card + (N2 v').card ≤ (N2 v ∩ N2 v').card + n := by
    have e1 := card_union_add_card_inter (N2 v) (N2 v')
    have e2 : (N2 v ∪ N2 v').card ≤ n := (card_le_card (subset_univ _)).trans (by simp)
    omega
  set W0 := N2 v ∩ N2 v' with hW0
  have hvW0 : v ∉ W0 := fun h => (hN2 v v (mem_inter.1 h).1).2.2 rfl
  have hv'W0 : v' ∉ W0 := fun h => (hN2 v' v' (mem_inter.1 h).2).2.2 rfl
  have hBst_out : ∀ z, z ∉ Bst Fs t → ∀ S ∈ J2 Fs t, ¬ ∀ T ∈ S, z ∈ T.1 := by
    intro z hz S hS hall
    exact hz (mem_filter.2 ⟨mem_univ _, S, hS, hall⟩)
  obtain ⟨S, hSc⟩ := mono_K2t ht hB col hcol hFs hL hvv' W0 hvW0 hv'W0 (J2 Fs t)
    (fun S hS => (mem_filter.1 (mem_filter.1 hS).1).2.1)
    (fun w hw => ⟨(hN2 v w (mem_inter.1 hw).1).1, (hN2 v' w (mem_inter.1 hw).2).1⟩)
    (fun S hS z hz => by
      rcases hz with rfl | rfl | hz
      · exact hBst_out _ (mem_filter.1 hv).2.1 S hS
      · exact hBst_out _ (mem_filter.1 hv'V).2.1 S hS
      · exact hBst_out _ (hN2 v z (mem_inter.1 hz).1).2.1 S hS)
  set W := W0.filter (fun w => Nb Fs s(v, w) = S ∧ Nb Fs s(v', w) = S) with hW
  refine ⟨S, v, v', W, x, mm v', hvv', fun h => hvW0 (mem_filter.1 h).1,
    fun h => hv'W0 (mem_filter.1 h).1, fun w hw => (mem_filter.1 hw).2, ?_, ?_, ho2, hxb⟩
  · rintro ⟨w, hw⟩
    have hw' := mem_filter.1 hw
    rw [← hw'.2.1]
    exact (mem_filter.1 (hN2 v w (mem_inter.1 hw'.1).1).1).1
  · have h1 := hN2v v hv
    have h2 := hN2v v' hv'V
    have h3 := hdQle v
    have h4 := hdQle v'
    have k1 : (N2 v).card + (N2 v').card ≤ W.card + j2 * j2 + n := by
      have e1 := hSc; rw [← hj2] at e1; have := hW0c; omega
    have k2 : dQ v ≤ (N2 v).card + x := by simp only [hmm] at h1; omega
    have k3 : dQ v' ≤ (N2 v').card + x := by simp only [hmm] at h2; omega
    have k4 : dQ v' ≤ dQ v := by simp only [hmm] at hmv; omega
    show n ≤ W.card + j2 * j2 + 2 + 2 * (n - 1 - dQ v') + 2 * x
    omega

end Cluster

end OMA_H2

/-!
# Erdős 643, CN-stability: averaging over permutations (replacing the random permutation)
-/

namespace OMA_H2

open Finset OMA_DL

variable {n : ℕ}

/-- Two colourings with the same fibre sizes differ by a permutation. -/
lemma exists_perm_of_fibres {C : Type*} [Fintype C] [DecidableEq C] (p ψ : Fin n → C)
    (h : ∀ c, (univ.filter (fun v => p v = c)).card = (univ.filter (fun v => ψ v = c)).card) :
    ∃ τ : Equiv.Perm (Fin n), ∀ v, ψ (τ v) = p v := by
  classical
  have e : ∀ c, {v // p v = c} ≃ {v // ψ v = c} := fun c =>
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, h c])
  let τ : Equiv.Perm (Fin n) := (Equiv.sigmaFiberEquiv p).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv ψ))
  exact ⟨τ, fun v => (e (p v) ⟨v, rfl⟩).2⟩

/-- The image of a set under a permutation. -/
def img (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)) : Finset (Fin n) := A.map σ.toEmbedding

@[simp] lemma mem_img {σ : Equiv.Perm (Fin n)} {A : Finset (Fin n)} {v : Fin n} :
    v ∈ img σ A ↔ σ.symm v ∈ A := by
  simp only [img, mem_map_equiv]

lemma img_mul (σ τ : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    img (τ * σ) A = img τ (img σ A) := by
  ext v; simp [Equiv.Perm.mul_def, Equiv.symm_trans_apply]

lemma img_one (A : Finset (Fin n)) : img (1 : Equiv.Perm (Fin n)) A = A := by
  ext v; rw [mem_img]; exact Iff.rfl

lemma card_img (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)) : (img σ A).card = A.card := by
  simp [img]

lemma img_inter (σ : Equiv.Perm (Fin n)) (A A' : Finset (Fin n)) :
    img σ (A ∩ A') = img σ A ∩ img σ A' := by
  ext v; simp

/-- The colouring recording a pair of sets. -/
def pcol (A A' : Finset (Fin n)) (v : Fin n) : Fin 4 :=
  if v ∈ A then (if v ∈ A' then 2 else 0) else (if v ∈ A' then 1 else 3)

lemma pcol_card (A A' : Finset (Fin n)) (c : Fin 4) :
    ((univ : Finset (Fin n)).filter (fun v => pcol A A' v = c)).card =
      if c = 0 then (A \ A').card else if c = 1 then (A' \ A).card else
      if c = 2 then (A ∩ A').card else (univ \ (A ∪ A')).card := by
  classical
  fin_cases c <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ↓reduceIte,
    Fin.reduceEq] <;> congr 1 <;> ext v <;> rw [mem_filter] <;> by_cases h1 : v ∈ A <;>
    by_cases h2 : v ∈ A' <;> simp [pcol, h1, h2]

/-- The ordered pairs of sets with the same sizes and intersection size as `(A, A')`. -/
noncomputable def Pj (A A' : Finset (Fin n)) : Finset (Finset (Fin n) × Finset (Fin n)) := by
  classical
  exact univ.filter (fun P => P.1.card = A.card ∧ P.2.card = A'.card ∧
    (P.1 ∩ P.2).card = (A ∩ A').card)

lemma mem_Pj {A A' : Finset (Fin n)} {P : Finset (Fin n) × Finset (Fin n)} :
    P ∈ Pj A A' ↔ P.1.card = A.card ∧ P.2.card = A'.card ∧ (P.1 ∩ P.2).card = (A ∩ A').card := by
  classical
  simp [Pj]

lemma img_mem_Pj (σ : Equiv.Perm (Fin n)) (A A' : Finset (Fin n)) :
    (img σ A, img σ A') ∈ Pj A A' := by
  rw [mem_Pj]
  refine ⟨card_img _ _, card_img _ _, ?_⟩
  simp only; rw [← img_inter, card_img]

/-- For a pair in `Pj A A'` there is a permutation carrying `(A, A')` to it. -/
lemma exists_perm_pair {A A' : Finset (Fin n)} {P : Finset (Fin n) × Finset (Fin n)}
    (hP : P ∈ Pj A A') : ∃ τ : Equiv.Perm (Fin n), img τ A = P.1 ∧ img τ A' = P.2 := by
  classical
  rw [mem_Pj] at hP
  obtain ⟨h1, h2, h3⟩ := hP
  have hc : ∀ c, ((univ : Finset (Fin n)).filter (fun v => pcol A A' v = c)).card =
      ((univ : Finset (Fin n)).filter (fun v => pcol P.1 P.2 v = c)).card := by
    intro c
    rw [pcol_card, pcol_card]
    have e1 : (A \ A').card = A.card - (A ∩ A').card := by
      rw [card_sdiff]; congr 1; rw [inter_comm]
    have e2 : (A' \ A).card = A'.card - (A ∩ A').card := by
      rw [card_sdiff]
    have f1 : (P.1 \ P.2).card = P.1.card - (P.1 ∩ P.2).card := by
      rw [card_sdiff]; congr 1; rw [inter_comm]
    have f2 : (P.2 \ P.1).card = P.2.card - (P.1 ∩ P.2).card := by
      rw [card_sdiff]
    have g1 : (univ \ (A ∪ A')).card = n - (A.card + A'.card - (A ∩ A').card) := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      have := card_union_add_card_inter A A'; congr 1; omega
    have g2 : (univ \ (P.1 ∪ P.2)).card = n - (P.1.card + P.2.card - (P.1 ∩ P.2).card) := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      have := card_union_add_card_inter P.1 P.2; congr 1; omega
    split_ifs
    · rw [e1, f1, h1, h3]
    · rw [e2, f2, h2, h3]
    · exact h3.symm
    · rw [g1, g2, h1, h2, h3]
  obtain ⟨τ, hτ⟩ := exists_perm_of_fibres (pcol A A') (pcol P.1 P.2) hc
  refine ⟨τ, ?_, ?_⟩
  · ext v
    rw [mem_img]
    have := hτ (τ.symm v)
    simp only [Equiv.apply_symm_apply, pcol] at this
    by_contra hne
    split_ifs at this <;> simp_all
  · ext v
    rw [mem_img]
    have := hτ (τ.symm v)
    simp only [Equiv.apply_symm_apply, pcol] at this
    by_contra hne
    split_ifs at this <;> simp_all

lemma img_symm_of {τ : Equiv.Perm (Fin n)} {A B : Finset (Fin n)} (h : img τ A = B) :
    img τ⁻¹ B = A := by
  rw [← h, ← img_mul]; simp [img_one]

/-- **Averaging over permutations.** -/
theorem perm_avg (A A' : Finset (Fin n)) (g : Finset (Fin n) × Finset (Fin n) → ℕ) :
    (∑ σ : Equiv.Perm (Fin n), g (img σ A, img σ A')) * (Pj A A').card =
      Fintype.card (Equiv.Perm (Fin n)) * ∑ P ∈ Pj A A', g P := by
  classical
  set fib : Finset (Fin n) × Finset (Fin n) → Finset (Equiv.Perm (Fin n)) :=
    fun P => univ.filter (fun σ => (img σ A, img σ A') = P) with hfib
  set K := (fib (A, A')).card with hK
  have hconst : ∀ P ∈ Pj A A', (fib P).card = K := by
    intro P hP
    obtain ⟨τ, h1, h2⟩ := exists_perm_pair hP
    symm
    apply card_bij (fun σ _ => τ * σ)
    · intro σ hσ
      simp only [hfib, mem_filter, mem_univ, true_and, Prod.mk.injEq] at hσ ⊢
      rw [img_mul, img_mul, hσ.1, hσ.2]
      exact Prod.ext h1 h2
    · intro σ _ σ' _ h; exact mul_left_cancel h
    · intro σ' hσ'
      refine ⟨τ⁻¹ * σ', ?_, by simp⟩
      simp only [hfib, mem_filter, mem_univ, true_and, Prod.mk.injEq] at hσ' ⊢
      rw [img_mul, img_mul]
      have e1 : img σ' A = P.1 := by rw [← hσ']
      have e2 : img σ' A' = P.2 := by rw [← hσ']
      rw [e1, e2]
      exact ⟨img_symm_of h1, img_symm_of h2⟩
  have hmaps : ∀ σ ∈ (univ : Finset (Equiv.Perm (Fin n))), (img σ A, img σ A') ∈ Pj A A' :=
    fun σ _ => img_mem_Pj σ A A'
  have hsum : ∑ σ : Equiv.Perm (Fin n), g (img σ A, img σ A') = K * ∑ P ∈ Pj A A', g P := by
    rw [← sum_fiberwise_of_maps_to hmaps, mul_sum]
    apply sum_congr rfl
    intro P hP
    rw [← hconst P hP, card_eq_sum_ones, sum_mul, one_mul]
    apply sum_congr rfl
    intro σ hσ
    rw [(mem_filter.1 hσ).2]
  have hcard : Fintype.card (Equiv.Perm (Fin n)) = K * (Pj A A').card := by
    have := hsum.symm.trans rfl
    have h1 := sum_fiberwise_of_maps_to hmaps (fun _ => (1 : ℕ))
    rw [← card_univ, card_eq_sum_ones, ← h1]
    rw [mul_comm, card_eq_sum_ones, sum_mul, one_mul]
    apply sum_congr rfl
    intro P hP
    rw [← card_eq_sum_ones]
    exact hconst P hP
  rw [hsum, hcard]; ring

/-! ## Common links of disjoint sets and the cleaning function -/

open scoped Classical in
/-- `CN_G(S, S')`: sets `T` disjoint from `S ∪ S'` with `S ∪ T, S' ∪ T ∈ G`. -/
noncomputable def CNG (G : Finset (Finset (Fin n))) (S S' : Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  univ.filter (fun T => Disjoint T S ∧ Disjoint T S' ∧ S ∪ T ∈ G ∧ S' ∪ T ∈ G)

lemma mem_CNG {G : Finset (Finset (Fin n))} {S S' T : Finset (Fin n)} :
    T ∈ CNG G S S' ↔ Disjoint T S ∧ Disjoint T S' ∧ S ∪ T ∈ G ∧ S' ∪ T ∈ G := by
  classical
  simp [CNG]

/-- A family of sets with a common vertex. -/
def StarF (F : Finset (Finset (Fin n))) : Prop := ∃ c, ∀ T ∈ F, c ∈ T

open scoped Classical in
/-- The chosen centre of `CN_G(S, S')` (arbitrary if it is not a star). -/
noncomputable def frc (G : Finset (Finset (Fin n))) (h0 : Fin n) (S S' : Finset (Fin n)) : Fin n :=
  if h : StarF (CNG G S S') then h.choose else h0

lemma frc_spec {G : Finset (Finset (Fin n))} (h0 : Fin n) {S S' : Finset (Fin n)}
    (h : StarF (CNG G S S')) : ∀ T ∈ CNG G S S', frc G h0 S S' ∈ T := by
  classical
  rw [frc, dif_pos h]; exact h.choose_spec

/-- Common links of disjoint nonempty sets are intersecting. -/
lemma CNG_intersecting {G : Finset (Finset (Fin n))} (hR : ¬ G.HasRepeatedDisjointUnion)
    {S S' : Finset (Fin n)} (hSS' : Disjoint S S') (hS : S.Nonempty) (hS' : S'.Nonempty)
    {T T' : Finset (Fin n)} (hT : T ∈ CNG G S S') (hT' : T' ∈ CNG G S S') (hTne : T.Nonempty) :
    (T ∩ T').Nonempty := by
  classical
  rw [mem_CNG] at hT hT'
  obtain ⟨d1, d2, g1, g2⟩ := hT
  obtain ⟨d1', d2', g1', g2'⟩ := hT'
  by_contra hdis
  rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hdis
  obtain ⟨a, ha⟩ := hS
  obtain ⟨b, hb⟩ := hS'
  obtain ⟨c, hc⟩ := hTne
  have hab : a ∉ S' := disjoint_left.1 hSS' ha
  have hba : b ∉ S := disjoint_right.1 hSS' hb
  have hcS : c ∉ S := disjoint_left.1 d1 hc
  have hcS' : c ∉ S' := disjoint_left.1 d2 hc
  have hcT' : c ∉ T' := disjoint_left.1 hdis hc
  have haT : a ∉ T := disjoint_right.1 d1 ha
  have haT' : a ∉ T' := disjoint_right.1 d1' ha
  have hbT' : b ∉ T' := disjoint_right.1 d2' hb
  apply hR
  refine ⟨S ∪ T, g1, S' ∪ T', g2', S ∪ T', g1', S' ∪ T, g2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    exact ⟨⟨hSS', d1'.symm⟩, ⟨d2, hdis⟩⟩
  · rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    exact ⟨⟨hSS', d1.symm⟩, ⟨d2', hdis.symm⟩⟩
  · ext v; simp only [mem_union]; tauto
  · exact ne_of_mem_not_mem (mem_union_left _ ha) (by simp [hab, haT'])
  · exact ne_of_mem_not_mem (mem_union_left _ ha) (by simp [hab, haT])
  · exact ne_of_mem_not_mem (mem_union_right _ hc) (by simp [hcS, hcT'])
  · exact ne_of_mem_not_mem (mem_union_left _ ha) (by simp [hab, haT])
  · exact ne_of_mem_not_mem (mem_union_left _ hb) (by simp [hba, hbT'])
  · exact (ne_of_mem_not_mem (mem_union_right _ hc) (by simp [hcS', hcT'])).symm

/-! ## Crude counting -/

lemma card_supersets_le' (k : ℕ) (T : Finset (Fin n)) :
    ((univ.powersetCard k).filter (fun S : Finset (Fin n) => T ⊆ S)).card ≤
      n ^ (k - T.card) := by
  classical
  calc ((univ.powersetCard k).filter (fun S : Finset (Fin n) => T ⊆ S)).card
      ≤ (univ.powersetCard (k - T.card) : Finset (Finset (Fin n))).card := by
        apply card_le_card_of_injOn (fun S => S \ T)
        · intro S hS
          rw [mem_coe, mem_filter, mem_powersetCard] at hS
          rw [mem_coe, mem_powersetCard]
          refine ⟨subset_univ _, ?_⟩
          rw [card_sdiff_of_subset hS.2, hS.1.2]
        · intro S hS S' hS' h
          rw [mem_coe, mem_filter, mem_powersetCard] at hS hS'
          have h' : S \ T = S' \ T := h
          rw [← sdiff_union_of_subset hS.2, ← sdiff_union_of_subset hS'.2, h']
    _ = n.choose (k - T.card) := by simp
    _ ≤ n ^ (k - T.card) := Nat.choose_le_pow _ _

/-- A nonstar intersecting family of `q`-sets has at most `q² n^(q-2)` members. -/
lemma nonstar_card {q : ℕ} (F : Finset (Finset (Fin n))) (hcard : ∀ T ∈ F, T.card = q)
    (hint : ∀ T ∈ F, ∀ T' ∈ F, (T ∩ T').Nonempty) (hns : ¬ StarF F) :
    F.card ≤ q * q * n ^ (q - 2) := by
  classical
  rcases F.eq_empty_or_nonempty with he | ⟨T1, hT1⟩
  · rw [he]; simp
  simp only [StarF, not_exists, not_forall, exists_prop] at hns
  choose! T2 hT2 hT2' using hns
  have hsub : F ⊆ T1.biUnion (fun a => (T2 a).biUnion (fun b =>
      (univ.powersetCard q).filter (fun T : Finset (Fin n) => ({a, b} : Finset (Fin n)) ⊆ T))) := by
    intro T hT
    obtain ⟨a, ha⟩ := hint T hT T1 hT1
    obtain ⟨b, hb⟩ := hint T hT (T2 a) (hT2 a)
    rw [mem_inter] at ha hb
    refine mem_biUnion.2 ⟨a, ha.2, mem_biUnion.2 ⟨b, hb.2, mem_filter.2 ⟨?_, ?_⟩⟩⟩
    · exact mem_powersetCard.2 ⟨subset_univ _, hcard T hT⟩
    · intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      exacts [ha.1, hb.1]
  calc F.card ≤ _ := card_le_card hsub
    _ ≤ ∑ a ∈ T1, ((T2 a).biUnion (fun b => (univ.powersetCard q).filter
          (fun T : Finset (Fin n) => ({a, b} : Finset (Fin n)) ⊆ T))).card := card_biUnion_le
    _ ≤ ∑ _a ∈ T1, q * n ^ (q - 2) := by
        apply sum_le_sum
        intro a _
        calc _ ≤ ∑ b ∈ T2 a, ((univ.powersetCard q).filter
              (fun T : Finset (Fin n) => ({a, b} : Finset (Fin n)) ⊆ T)).card := card_biUnion_le
          _ ≤ ∑ _b ∈ T2 a, n ^ (q - 2) := by
              apply sum_le_sum
              intro b hb
              have hab : a ≠ b := fun h => hT2' a (h ▸ hb)
              have := card_supersets_le' q ({a, b} : Finset (Fin n))
              rwa [card_pair hab] at this
          _ = q * n ^ (q - 2) := by rw [sum_const, smul_eq_mul, hcard _ (hT2 a)]
    _ = q * q * n ^ (q - 2) := by rw [sum_const, smul_eq_mul, hcard _ hT1, mul_assoc]

/-! ## The cleaning cost of a pair -/

open scoped Classical in
/-- Vertex set of a `Y`-pair. -/
noncomputable def vset (e : Sym2 (Fin n)) : Finset (Fin n) := univ.filter (· ∈ e)

lemma vset_mk (u v : Fin n) : vset s(u, v) = {u, v} := by
  classical
  ext z; simp [vset]

open scoped Classical in
/-- The edges deleted for the pair `(B₁, B₂)`. -/
noncomputable def gam (G : Finset (Finset (Fin n))) (h0 : Fin n) (B₁ B₂ : Finset (Fin n)) : ℕ :=
  (univ.filter (fun e : Sym2 (Fin n) => PEdge G B₁ e ∧ PEdge G B₂ e ∧
    frc G h0 (B₁ \ B₂) (B₂ \ B₁) ∉ e ∧ frc G h0 (B₁ \ B₂) (B₂ \ B₁) ∉ B₁ ∩ B₂)).card

open scoped Classical in
/-- The cleaning cost of a pair is at most the number of non-star common links through `B₁ ∩ B₂`. -/
lemma gam_le (G : Finset (Finset (Fin n))) (h0 : Fin n) (B₁ B₂ : Finset (Fin n)) :
    gam G h0 B₁ B₂ ≤ ((if StarF (CNG G (B₁ \ B₂) (B₂ \ B₁)) then ∅ else
      CNG G (B₁ \ B₂) (B₂ \ B₁)).filter (fun R => B₁ ∩ B₂ ⊆ R)).card := by
  set f := frc G h0 (B₁ \ B₂) (B₂ \ B₁)
  apply card_le_card_of_injOn (fun e => (B₁ ∩ B₂) ∪ vset e)
  · intro e he
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at he
    obtain ⟨h1, h2, hf1, hf2⟩ := he
    obtain ⟨u, v, rfl, huv, hu1, hv1, hG1⟩ := h1
    obtain ⟨-, hu2, hv2, hG2⟩ := PEdge_mk.1 h2
    show B₁ ∩ B₂ ∪ vset s(u, v) ∈ _
    rw [vset_mk]
    have hmem : (B₁ ∩ B₂) ∪ {u, v} ∈ CNG G (B₁ \ B₂) (B₂ \ B₁) := by
      rw [mem_CNG]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [disjoint_left]; intro z hz hz'
        simp only [mem_union, mem_inter, mem_insert, mem_singleton, mem_sdiff] at hz hz'
        rcases hz with h | rfl | rfl <;> simp_all
      · rw [disjoint_left]; intro z hz hz'
        simp only [mem_union, mem_inter, mem_insert, mem_singleton, mem_sdiff] at hz hz'
        rcases hz with h | rfl | rfl <;> simp_all
      · convert hG1 using 1; ext z; simp only [mem_union, mem_sdiff, mem_inter, mem_insert,
          mem_singleton]; tauto
      · convert hG2 using 1; ext z; simp only [mem_union, mem_sdiff, mem_inter, mem_insert,
          mem_singleton]; tauto
    rw [mem_coe, mem_filter]
    refine ⟨?_, subset_union_left⟩
    split_ifs with hst
    · exfalso
      have := frc_spec h0 hst _ hmem
      simp only [mem_union, mem_insert, mem_singleton] at this
      rcases this with h | h | h
      · exact hf2 h
      · exact hf1 (h ▸ Sym2.mem_mk_left _ _)
      · exact hf1 (h ▸ Sym2.mem_mk_right _ _)
    · exact hmem
  · intro e he e' he' h
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at he he'
    obtain ⟨u, v, rfl, -, hu1, hv1, -⟩ := he.1
    obtain ⟨u', v', rfl, -, hu1', hv1', -⟩ := he'.1
    simp only [vset_mk] at h
    have key : ∀ z, z ∈ ({u, v} : Finset (Fin n)) ↔ z ∈ ({u', v'} : Finset (Fin n)) := by
      intro z
      have hz := congrArg (z ∈ ·) h
      simp only [mem_union, mem_inter, eq_iff_iff] at hz
      constructor
      · intro hm
        have : z ∉ B₁ := by simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl
                                <;> assumption
        rcases hz.1 (Or.inr hm) with h | h
        · exact absurd h.1 this
        · exact h
      · intro hm
        have : z ∉ B₁ := by simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl
                                <;> assumption
        rcases hz.2 (Or.inr hm) with h | h
        · exact absurd h.1 this
        · exact h
    have hu := (key u).1 (by simp)
    have hv := (key v).1 (by simp)
    have hu' := (key u').2 (by simp)
    simp only [mem_insert, mem_singleton] at hu hv hu'
    rw [Sym2.eq_iff]
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp_all

/-! ## Reindexing pairs by `(S, S', J)` -/

open scoped Classical in
/-- Ordered pairs of disjoint `k'`-sets. -/
noncomputable def Dk (k' : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  univ.filter (fun SS => SS.1.card = k' ∧ SS.2.card = k' ∧ Disjoint SS.1 SS.2)

lemma un_sdiff {S S' J : Finset (Fin n)} (hd : Disjoint S S') (hJ1 : Disjoint J S)
    (hJ2 : Disjoint J S') : (S ∪ J) \ (S' ∪ J) = S := by
  ext z; simp only [mem_sdiff, mem_union, not_or]
  constructor
  · rintro ⟨h | h, -, hn⟩
    · exact h
    · exact absurd h hn
  · intro h
    exact ⟨Or.inl h, fun h' => disjoint_left.1 hd h h', fun h' => disjoint_left.1 hJ1 h' h⟩

lemma un_inter {S S' J : Finset (Fin n)} (hd : Disjoint S S') :
    (S ∪ J) ∩ (S' ∪ J) = J := by
  ext z; simp only [mem_inter, mem_union]
  constructor
  · rintro ⟨h | h, h' | h'⟩
    · exact absurd h' (disjoint_left.1 hd h)
    · exact h'
    · exact h
    · exact h
  · intro h; exact ⟨Or.inr h, Or.inr h⟩

lemma disj_of_sub_compl {S S' J : Finset (Fin n)} (h : J ⊆ univ \ (S ∪ S')) :
    Disjoint J S ∧ Disjoint J S' := by
  have key : ∀ z ∈ J, z ∉ S ∧ z ∉ S' := by
    intro z hz
    have := h hz
    simp only [mem_sdiff, mem_univ, true_and, mem_union, not_or] at this
    exact this
  exact ⟨disjoint_left.2 (fun z hz => (key z hz).1), disjoint_left.2 (fun z hz => (key z hz).2)⟩

lemma sum_Pj_eq {A A' : Finset (Fin n)} (hAA' : A.card = A'.card)
    (f : Finset (Fin n) × Finset (Fin n) → ℕ) :
    ∑ P ∈ Pj A A', f P = ∑ SS ∈ Dk (A \ A').card, ∑ J ∈ (univ \ (SS.1 ∪ SS.2)).powersetCard
      (A ∩ A').card, f (SS.1 ∪ J, SS.2 ∪ J) := by
  classical
  have hk1 : (A \ A').card + (A ∩ A').card = A.card := card_sdiff_add_card_inter A A'
  have hk2 : (A' \ A).card + (A ∩ A').card = A'.card := by
    rw [inter_comm]; exact card_sdiff_add_card_inter A' A
  rw [sum_sigma']
  symm
  refine sum_bij' (fun x _ => (x.1.1 ∪ x.2, x.1.2 ∪ x.2))
    (fun P _ => ⟨(P.1 \ P.2, P.2 \ P.1), P.1 ∩ P.2⟩) (fun x hx => ?_) (fun P hP => ?_)
    (fun x hx => ?_) (fun P hP => ?_) (fun x _ => rfl)
  · rw [mem_sigma] at hx
    obtain ⟨hSS, hJ⟩ := hx
    rw [Dk, mem_filter] at hSS
    obtain ⟨-, h1, h2, hd⟩ := hSS
    rw [mem_powersetCard] at hJ
    obtain ⟨hJs, hJc⟩ := hJ
    obtain ⟨hJ1, hJ2⟩ := disj_of_sub_compl hJs
    rw [mem_Pj]
    refine ⟨?_, ?_, ?_⟩
    · show (x.1.1 ∪ x.2).card = A.card
      rw [card_union_of_disjoint hJ1.symm, h1, hJc]; omega
    · show (x.1.2 ∪ x.2).card = A'.card
      rw [card_union_of_disjoint hJ2.symm, h2, hJc]; omega
    · show ((x.1.1 ∪ x.2) ∩ (x.1.2 ∪ x.2)).card = _
      rw [un_inter hd, hJc]
  · rw [mem_Pj] at hP
    obtain ⟨h1, h2, h3⟩ := hP
    have c1 : (P.1 \ P.2).card = P.1.card - (P.1 ∩ P.2).card := by
      rw [card_sdiff]; congr 1; rw [inter_comm]
    have c2 : (P.2 \ P.1).card = P.2.card - (P.1 ∩ P.2).card := by rw [card_sdiff]
    rw [mem_sigma]
    refine ⟨?_, ?_⟩
    · rw [Dk, mem_filter]
      refine ⟨mem_univ _, ?_, ?_, ?_⟩
      · show (P.1 \ P.2).card = _; rw [c1, h1, h3]; omega
      · show (P.2 \ P.1).card = _; rw [c2, h2, h3]; omega
      · show Disjoint (P.1 \ P.2) (P.2 \ P.1)
        rw [disjoint_left]; intro z hz hz'; rw [mem_sdiff] at hz hz'; exact hz.2 hz'.1
    · rw [mem_powersetCard]
      refine ⟨?_, h3⟩
      intro z hz
      rw [mem_inter] at hz
      simp only [mem_sdiff, mem_univ, true_and, mem_union, not_or]
      exact ⟨fun h => h.2 hz.2, fun h => h.2 hz.1⟩
  · rw [mem_sigma] at hx
    obtain ⟨hSS, hJ⟩ := hx
    rw [Dk, mem_filter] at hSS
    obtain ⟨-, -, -, hd⟩ := hSS
    obtain ⟨hJ1, hJ2⟩ := disj_of_sub_compl (mem_powersetCard.1 hJ).1
    have e1 := un_sdiff hd hJ1 hJ2
    have e2 := un_sdiff hd.symm hJ2 hJ1
    have e3 := un_inter (J := x.2) hd
    simp only [e1, e2, e3]
  · ext1
    · show P.1 \ P.2 ∪ P.1 ∩ P.2 = P.1
      exact sdiff_union_inter P.1 P.2
    · show P.2 \ P.1 ∪ P.1 ∩ P.2 = P.2
      rw [inter_comm]; exact sdiff_union_inter P.2 P.1

/-! ## Expected cleaning cost -/

lemma power_le_binomial' {n k : ℕ} (hn : 0 < n) (hlarge : 2 * k ≤ n) :
    n ^ k ≤ 2 ^ k * k.factorial * (n - 1).choose k := by
  have hbase : n ≤ 2 * (n - k) := by omega
  have hpow : (n - k) ^ k ≤ (n - 1).descFactorial k := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ n by omega)] using
      (n - 1).pow_sub_le_descFactorial k
  calc
    n ^ k ≤ (2 * (n - k)) ^ k := Nat.pow_le_pow_left hbase k
    _ = 2 ^ k * (n - k) ^ k := mul_pow _ _ _
    _ ≤ 2 ^ k * (n - 1).descFactorial k := Nat.mul_le_mul_left _ hpow
    _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose, mul_assoc]

/-- `n^j ≤ 4^j j! C(m, j)` when `m` is at least half of `n` and `2j ≤ m`. -/
lemma pow_le_choose_of_half {n m j : ℕ} (hm : n ≤ 2 * m) (hj : 2 * j ≤ m) (hm0 : 0 < m) :
    n ^ j ≤ 4 ^ j * j.factorial * m.choose j := by
  have h1 := power_le_binomial' hm0 hj
  have h2 : (m - 1).choose j ≤ m.choose j := Nat.choose_le_choose j (Nat.sub_le m 1)
  calc n ^ j ≤ (2 * m) ^ j := Nat.pow_le_pow_left hm j
    _ = 2 ^ j * m ^ j := mul_pow _ _ _
    _ ≤ 2 ^ j * (2 ^ j * j.factorial * m.choose j) := by
        apply Nat.mul_le_mul_left
        calc m ^ j ≤ 2 ^ j * j.factorial * (m - 1).choose j := h1
          _ ≤ _ := Nat.mul_le_mul_left _ h2
    _ = 4 ^ j * j.factorial * m.choose j := by
        rw [show (4 : ℕ) ^ j = 2 ^ j * 2 ^ j by rw [← mul_pow]; norm_num]; ring

open scoped Classical in
lemma card_CNG_mem {G : Finset (Finset (Fin n))} {t : ℕ} (hGt : ∀ E ∈ G, E.card = t)
    {S S' T : Finset (Fin n)} (hT : T ∈ CNG G S S') : T.card = t - S.card := by
  rw [mem_CNG] at hT
  have := hGt _ hT.2.2.1
  rw [card_union_of_disjoint hT.1.symm] at this
  omega

/-- The constant in the expected cleaning cost. -/
def cG (t : ℕ) : ℕ := t * t * 2 ^ t * (4 ^ t * t.factorial)

open scoped Classical in
lemma Gamma_card {G : Finset (Finset (Fin n))} {t : ℕ} (hGt : ∀ E ∈ G, E.card = t)
    (hR : ¬ G.HasRepeatedDisjointUnion) {S S' : Finset (Fin n)} (hd : Disjoint S S')
    (hS : S.Nonempty) (hS' : S'.Nonempty) (hq : S.card < t) :
    (if StarF (CNG G S S') then ∅ else CNG G S S').card ≤
      (t - S.card) * (t - S.card) * n ^ (t - S.card - 2) := by
  split_ifs with hst
  · simp
  · apply nonstar_card _ (fun T hT => card_CNG_mem hGt hT) _ hst
    intro T hT T' hT'
    have hTc := card_CNG_mem hGt hT
    exact CNG_intersecting hR hd hS hS' hT hT' (by rw [← card_pos, hTc]; omega)

open scoped Classical in
/-- **Expected cleaning cost** of a compatible pair: `O(1)` on average over its pattern class. -/
theorem gam_sum {G : Finset (Finset (Fin n))} {t : ℕ} (ht : 4 ≤ t)
    (hGt : ∀ E ∈ G, E.card = t) (hR : ¬ G.HasRepeatedDisjointUnion) (h0 : Fin n)
    {A A' : Finset (Fin n)} (hA : A.card = t - 2) (hA' : A'.card = t - 2) (hne : A ≠ A')
    (hint : (A ∩ A').Nonempty) (hn : 4 * t ≤ n) :
    ∑ P ∈ Pj A A', gam G h0 P.1 P.2 ≤ cG t * (Pj A A').card := by
  have hAA : A.card = A'.card := by rw [hA, hA']
  have hk1 : (A \ A').card + (A ∩ A').card = A.card := card_sdiff_add_card_inter A A'
  have hk'pos : 0 < (A \ A').card := by
    rw [card_pos]
    by_contra h
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at h
    exact hne (eq_of_subset_of_card_le h (by omega))
  have hjpos : 0 < (A ∩ A').card := card_pos.2 hint
  set k' := (A \ A').card with hk'
  set j := (A ∩ A').card with hj
  rw [sum_Pj_eq hAA, show (Pj A A').card = ∑ P ∈ Pj A A', 1 from card_eq_sum_ones _,
    sum_Pj_eq hAA (fun _ => 1), mul_sum]
  apply sum_le_sum
  intro SS hSS
  rw [Dk, mem_filter] at hSS
  obtain ⟨-, h1, h2, hd⟩ := hSS
  have hS : SS.1.Nonempty := by rw [← card_pos, h1]; exact hk'pos
  have hS' : SS.2.Nonempty := by rw [← card_pos, h2]; exact hk'pos
  set PC := (univ \ (SS.1 ∪ SS.2)).powersetCard j with hPC
  set Γs := if StarF (CNG G SS.1 SS.2) then ∅ else CNG G SS.1 SS.2 with hΓs
  have step1 : ∀ J ∈ PC, gam G h0 (SS.1 ∪ J) (SS.2 ∪ J) ≤ (Γs.filter (fun R => J ⊆ R)).card := by
    intro J hJ
    obtain ⟨hJ1, hJ2⟩ := disj_of_sub_compl (mem_powersetCard.1 hJ).1
    have := gam_le G h0 (SS.1 ∪ J) (SS.2 ∪ J)
    rwa [un_sdiff hd hJ1 hJ2, un_sdiff hd.symm hJ2 hJ1, un_inter hd] at this
  have step2 : ∑ J ∈ PC, (Γs.filter (fun R => J ⊆ R)).card =
      ∑ R ∈ Γs, (PC.filter (fun J => J ⊆ R)).card := by
    simp_rw [card_filter]
    exact sum_comm
  have step3 : ∀ R ∈ Γs, (PC.filter (fun J => J ⊆ R)).card ≤ 2 ^ t := by
    intro R hR'
    have hRc : R.card = t - k' := by
      have hRm : R ∈ CNG G SS.1 SS.2 := by
        rw [hΓs] at hR'; split_ifs at hR' with h
        · simp at hR'
        · exact hR'
      rw [card_CNG_mem hGt hRm, h1]
    calc (PC.filter (fun J => J ⊆ R)).card ≤ (R.powersetCard j).card := by
          apply card_le_card
          intro J hJ
          rw [mem_filter, mem_powersetCard] at hJ
          exact mem_powersetCard.2 ⟨hJ.2, hJ.1.2⟩
      _ = R.card.choose j := card_powersetCard _ _
      _ ≤ 2 ^ R.card := Nat.choose_le_two_pow _ _
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hΓc : Γs.card ≤ t * t * n ^ j := by
    have := Gamma_card hGt hR hd hS hS' (by rw [h1]; omega)
    rw [h1] at this
    have e1 : t - k' - 2 = j := by omega
    rw [e1] at this
    calc Γs.card ≤ (t - k') * (t - k') * n ^ j := this
      _ ≤ t * t * n ^ j := by gcongr <;> omega
  have hPCc : PC.card = (n - 2 * k').choose j := by
    rw [hPC, card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_union_of_disjoint hd, h1, h2]
    congr 1; omega
  have hbin : n ^ j ≤ 4 ^ t * t.factorial * PC.card := by
    rw [hPCc]
    have := pow_le_choose_of_half (n := n) (m := n - 2 * k') (j := j) (by omega) (by omega)
      (by omega)
    calc n ^ j ≤ 4 ^ j * j.factorial * (n - 2 * k').choose j := this
      _ ≤ 4 ^ t * t.factorial * (n - 2 * k').choose j := by
          apply Nat.mul_le_mul_right
          apply Nat.mul_le_mul
          · exact Nat.pow_le_pow_right (by norm_num) (by omega)
          · exact Nat.factorial_le (by omega)
  calc ∑ J ∈ PC, gam G h0 (SS.1 ∪ J) (SS.2 ∪ J) ≤ ∑ J ∈ PC, (Γs.filter (fun R => J ⊆ R)).card :=
        sum_le_sum step1
    _ = ∑ R ∈ Γs, (PC.filter (fun J => J ⊆ R)).card := step2
    _ ≤ ∑ _R ∈ Γs, 2 ^ t := sum_le_sum step3
    _ = Γs.card * 2 ^ t := by rw [sum_const, smul_eq_mul]
    _ ≤ t * t * n ^ j * 2 ^ t := Nat.mul_le_mul_right _ hΓc
    _ ≤ t * t * (4 ^ t * t.factorial * PC.card) * 2 ^ t := by gcongr
    _ = cG t * ∑ _J ∈ PC, 1 := by rw [cG, ← card_eq_sum_ones]; ring

/-! ## Expected exceptional pairs -/

lemma card_powersetCard_mem {U : Finset (Fin n)} {f : Fin n} (hf : f ∈ U) {j : ℕ} (hj : 1 ≤ j) :
    ((U.powersetCard j).filter (fun J => f ∈ J)).card * U.card = j * (U.powersetCard j).card := by
  classical
  have hc : ((U.powersetCard j).filter (fun J => f ∈ J)).card =
      ((U.erase f).powersetCard (j - 1)).card := by
    symm
    apply card_bij (fun J _ => insert f J)
    · intro J hJ
      rw [mem_powersetCard] at hJ
      rw [mem_filter, mem_powersetCard]
      have hfJ : f ∉ J := fun h => by have := hJ.1 h; simp at this
      refine ⟨⟨insert_subset hf (hJ.1.trans (erase_subset _ _)), ?_⟩, mem_insert_self _ _⟩
      rw [card_insert_of_notMem hfJ, hJ.2]; omega
    · intro J hJ J' hJ' h
      have hfJ : f ∉ J := fun h' => by have := (mem_powersetCard.1 hJ).1 h'; simp at this
      have hfJ' : f ∉ J' := fun h' => by have := (mem_powersetCard.1 hJ').1 h'; simp at this
      rw [← erase_insert hfJ, ← erase_insert hfJ', h]
    · intro J hJ
      rw [mem_filter, mem_powersetCard] at hJ
      refine ⟨J.erase f, ?_, insert_erase hJ.2⟩
      rw [mem_powersetCard]
      exact ⟨erase_subset_erase _ hJ.1.1, by rw [card_erase_of_mem hJ.2, hJ.1.2]⟩
  rw [hc, card_powersetCard, card_powersetCard, card_erase_of_mem hf]
  obtain ⟨m, hm⟩ : ∃ m, U.card = m + 1 := ⟨U.card - 1, by
    have := card_pos.2 ⟨f, hf⟩; omega⟩
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [hm]
  simp only [Nat.add_sub_cancel]
  have := Nat.add_one_mul_choose_eq m j'; linarith

open scoped Classical in
/-- **Expected exceptional pairs**: the centre lands in the intersection with probability
`≤ j/(n - 2k')`. -/
theorem alph_sum {G : Finset (Finset (Fin n))} (h0 : Fin n) {A A' : Finset (Fin n)}
    (hAA : A.card = A'.card) (hint : (A ∩ A').Nonempty) :
    (∑ P ∈ Pj A A', if frc G h0 (P.1 \ P.2) (P.2 \ P.1) ∈ P.1 ∩ P.2 then 1 else 0) *
      (n - 2 * (A \ A').card) ≤ (A ∩ A').card * (Pj A A').card := by
  have hjpos : 1 ≤ (A ∩ A').card := card_pos.2 hint
  rw [sum_Pj_eq hAA, show (Pj A A').card = ∑ P ∈ Pj A A', 1 from card_eq_sum_ones _,
    sum_Pj_eq hAA (fun _ => 1), mul_sum, sum_mul]
  apply sum_le_sum
  intro SS hSS
  rw [Dk, mem_filter] at hSS
  obtain ⟨-, h1, h2, hd⟩ := hSS
  set U := univ \ (SS.1 ∪ SS.2)
  have hU : U.card = n - 2 * (A \ A').card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_union_of_disjoint hd, h1, h2]; ring_nf
  set f := frc G h0 SS.1 SS.2
  have hrw : ∀ J ∈ U.powersetCard (A ∩ A').card,
      (if frc G h0 ((SS.1 ∪ J, SS.2 ∪ J).1 \ (SS.1 ∪ J, SS.2 ∪ J).2)
        ((SS.1 ∪ J, SS.2 ∪ J).2 \ (SS.1 ∪ J, SS.2 ∪ J).1) ∈
        (SS.1 ∪ J, SS.2 ∪ J).1 ∩ (SS.1 ∪ J, SS.2 ∪ J).2 then 1 else 0) =
      if f ∈ J then 1 else 0 := by
    intro J hJ
    obtain ⟨hJ1, hJ2⟩ := disj_of_sub_compl (mem_powersetCard.1 hJ).1
    simp only [un_sdiff hd hJ1 hJ2, un_sdiff hd.symm hJ2 hJ1, un_inter hd, f]
  rw [sum_congr rfl hrw, ← card_filter, ← hU, ← card_eq_sum_ones]
  by_cases hf : f ∈ U
  · rw [card_powersetCard_mem hf hjpos]
  · have : (U.powersetCard (A ∩ A').card).filter (fun J => f ∈ J) = ∅ := by
      rw [filter_eq_empty_iff]
      intro J hJ hfJ
      exact hf ((mem_powersetCard.1 hJ).1 hfJ)
    rw [this]; simp

/-! ## Expected degrees -/

open scoped Classical in
noncomputable def pdeg (G : Finset (Finset (Fin n))) (B : Finset (Fin n)) : ℕ :=
  (univ.filter (fun e => PEdge G B e)).card

open scoped Classical in
lemma sum_pdeg {G : Finset (Finset (Fin n))} {t : ℕ} (ht : 2 ≤ t) (hGt : ∀ E ∈ G, E.card = t) :
    G.card * t.choose 2 ≤ ∑ B ∈ (univ : Finset (Fin n)).powersetCard (t - 2), pdeg G B := by
  have hdom : (G.sigma (fun E => E.offDiag.image (fun p => s(p.1, p.2)))).card =
      G.card * t.choose 2 := by
    rw [card_sigma, sum_congr rfl (fun E hE => by
      rw [show (E.offDiag.image (fun p => s(p.1, p.2))) = E.offDiag.image Sym2.mk.uncurry from rfl,
        Sym2.card_image_offDiag, hGt E hE]), sum_const, smul_eq_mul]
  rw [← hdom]
  simp only [pdeg]
  rw [← card_sigma]
  apply card_le_card_of_injOn (fun x => ⟨x.1 \ vset x.2, x.2⟩)
  · intro x hx
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_image, mem_offDiag] at hx
    obtain ⟨hE, ⟨u, v⟩, ⟨hu, hv, huv⟩, he⟩ := hx
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_powersetCard, subset_univ, true_and,
      mem_filter, mem_univ]
    rw [← he, vset_mk]
    have hsub : ({u, v} : Finset (Fin n)) ⊆ x.1 := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
    refine ⟨?_, ?_⟩
    · rw [card_sdiff_of_subset hsub, card_pair huv, hGt _ hE]
    · rw [PEdge_mk]
      refine ⟨huv, by simp, by simp, ?_⟩
      convert hE using 1
      ext z; simp only [mem_insert, mem_sdiff, mem_singleton]
      constructor
      · rintro (rfl | rfl | ⟨h, -⟩) <;> assumption
      · intro h; by_cases h1 : z = u
        · exact Or.inl h1
        · by_cases h2 : z = v
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr ⟨h, by tauto⟩)
  · intro x hx y hy h
    simp only [Sigma.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have h2' : x.2 = y.2 := eq_of_heq h2
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_image, mem_offDiag] at hx hy
    obtain ⟨-, ⟨u, v⟩, ⟨hu, hv, -⟩, he⟩ := hx
    obtain ⟨-, ⟨u', v'⟩, ⟨hu', hv', -⟩, he'⟩ := hy
    have hsub : vset x.2 ⊆ x.1 := by
      rw [← he, vset_mk]; intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hsub' : vset y.2 ⊆ y.1 := by
      rw [← he', vset_mk]; intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have : x.1 = y.1 := by
      rw [← sdiff_union_of_subset hsub, ← sdiff_union_of_subset hsub', h1, h2']
    exact Sigma.ext this (heq_of_eq h2')

/-! ## Transversal blocks (replacing Baranyai's theorem) -/

section Blocks

variable {k q : ℕ}

/-- The point in row `i` and column `a`. -/
def pt (hkq : k * q ≤ n) (i : Fin k) (a : Fin q) : Fin n :=
  ⟨i.val * q + a.val, by
    have h1 : i.val * q + a.val < (i.val + 1) * q := by rw [add_mul, one_mul]; omega
    have h2 : (i.val + 1) * q ≤ k * q := Nat.mul_le_mul_right _ (by omega)
    omega⟩

lemma pt_inj (hkq : k * q ≤ n) {i i' : Fin k} {a a' : Fin q} (h : pt hkq i a = pt hkq i' a') : i = i' ∧ a = a' := by
  simp only [pt, Fin.mk.injEq] at h
  have ha : a.val < q := a.isLt
  have ha' : a'.val < q := a'.isLt
  have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le _) ha
  have h1 : (i.val * q + a.val) / q = i.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt ha, zero_add]
  have h2 : (i'.val * q + a'.val) / q = i'.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt ha', zero_add]
  have hi : i.val = i'.val := by rw [← h1, ← h2, h]
  refine ⟨Fin.ext hi, Fin.ext ?_⟩
  rw [hi] at h; omega

/-- The transversal of `x : Fin k → Fin q`. -/
def trv (hkq : k * q ≤ n) (x : Fin k → Fin q) : Finset (Fin n) := univ.image (fun i => pt hkq i (x i))

lemma mem_trv (hkq : k * q ≤ n) {x : Fin k → Fin q} {v : Fin n} : v ∈ trv hkq x ↔ ∃ i, pt hkq i (x i) = v := by
  simp [trv]

lemma trv_card (hkq : k * q ≤ n) (x : Fin k → Fin q) : (trv hkq x).card = k := by
  rw [trv, card_image_of_injective, card_univ, Fintype.card_fin]
  intro i i' h
  exact (pt_inj hkq h).1

lemma trv_meet (hkq : k * q ≤ n) {x y : Fin k → Fin q} (h : (trv hkq x ∩ trv hkq y).Nonempty) : ∃ i, x i = y i := by
  obtain ⟨v, hv⟩ := h
  rw [mem_inter, mem_trv, mem_trv] at hv
  obtain ⟨⟨i, hi⟩, ⟨i', hi'⟩⟩ := hv
  obtain ⟨h1, h2⟩ := pt_inj hkq (hi.trans hi'.symm)
  subst h1
  exact ⟨i, h2⟩

lemma trv_eq (hkq : k * q ≤ n) {x y : Fin k → Fin q} (h : trv hkq x = trv hkq y) : x = y := by
  funext i
  have : pt hkq i (x i) ∈ trv hkq y := h ▸ (mem_trv hkq).2 ⟨i, rfl⟩
  obtain ⟨i', hi'⟩ := (mem_trv hkq).1 this
  obtain ⟨h1, h2⟩ := pt_inj hkq hi'
  subst h1
  exact h2.symm

/-- The cyclic shift of a transversal pattern. -/
def shift (c : Fin k → Fin q) (s : Fin q) : Fin k → Fin q := fun i => c i + s

/-- Shifts of one pattern are pairwise disjoint transversals (a perfect matching). -/
lemma shift_disjoint (hkq : k * q ≤ n) {c : Fin k → Fin q} {s s' : Fin q} (hne : s ≠ s') :
    Disjoint (trv hkq (shift c s)) (trv hkq (shift c s')) := by
  rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
  intro h
  obtain ⟨i, hi⟩ := trv_meet hkq h
  simp only [shift] at hi
  exact hne (add_left_cancel hi)

/-- The matching generated by a pattern. -/
def mat (hkq : k * q ≤ n) (c : Fin k → Fin q) : Finset (Finset (Fin n)) :=
  univ.image (fun s => trv hkq (shift c s))

lemma mat_card (hkq : k * q ≤ n) (c : Fin k → Fin q) (hk : 0 < k) : (mat hkq c).card = q := by
  rw [mat, card_image_of_injective, card_univ, Fintype.card_fin]
  intro s s' h
  have := congrFun (trv_eq hkq h) ⟨0, hk⟩
  simpa [shift] using this

/-- Patterns normalised to vanish in row `0`. -/
def Reps (hk : 0 < k) (hq : 0 < q) : Finset (Fin k → Fin q) :=
  univ.filter (fun c => c ⟨0, hk⟩ = ⟨0, hq⟩)

/-- Each member of a block determines its pattern. -/
lemma rep_unique (hkq : k * q ≤ n) (hk : 0 < k) (hq : 0 < q) {c c' : Fin k → Fin q}
    (hc : c ∈ Reps hk hq) (hc' : c' ∈ Reps hk hq) {A : Finset (Fin n)} (h1 : A ∈ mat hkq c)
    (h2 : A ∈ mat hkq c') : c = c' := by
  simp only [mat, mem_image, mem_univ, true_and] at h1 h2
  obtain ⟨s, rfl⟩ := h1
  obtain ⟨s', hs'⟩ := h2
  have h := trv_eq hkq hs'
  have h0 := congrFun h ⟨0, hk⟩
  simp only [Reps, mem_filter, mem_univ, true_and] at hc hc'
  simp only [shift, hc, hc'] at h0
  have hss : s' = s := add_left_cancel h0
  subst hss
  funext i
  have := congrFun h i
  simp only [shift] at this
  exact (add_right_cancel this).symm

lemma mat_compat (hkq : k * q ≤ n) {c : Fin k → Fin q} {A A' : Finset (Fin n)}
    (hA : A ∈ mat hkq c) (hA' : A' ∈ mat hkq c) : A = A' ∨ Disjoint A A' := by
  simp only [mat, mem_image, mem_univ, true_and] at hA hA'
  obtain ⟨s, rfl⟩ := hA
  obtain ⟨s', rfl⟩ := hA'
  by_cases h : s = s'
  · left; rw [h]
  · right; exact shift_disjoint hkq h

lemma reps_card_ge (hk : 0 < k) (hq : 0 < q) : q ^ (k - 1) ≤ (Reps hk hq).card := by
  classical
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  calc q ^ (k' + 1 - 1) = (univ : Finset (Fin k' → Fin q)).card := by simp
    _ ≤ (Reps hk hq).card := by
        apply card_le_card_of_injOn
          (fun y : Fin k' → Fin q => (Fin.cons ⟨0, hq⟩ y : Fin (k' + 1) → Fin q))
        · intro y _
          simp only [Reps, coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
          rfl
        · intro y _ y' _ h
          exact Fin.cons_right_injective _ h

/-- The `β`-th block: the matchings of `k` consecutive patterns. -/
noncomputable def blk (hkq : k * q ≤ n) (hk : 0 < k) (hq : 0 < q)
    (β : Fin ((Reps hk hq).card / k)) : Finset (Finset (Fin n)) :=
  (univ : Finset (Fin k)).biUnion (fun l => mat hkq ((Reps hk hq).equivFin.symm
    ⟨β.val * k + l.val, by
      have h1 : β.val * k + l.val < (β.val + 1) * k := by rw [add_mul, one_mul]; omega
      have h2 : (β.val + 1) * k ≤ (Reps hk hq).card / k * k := Nat.mul_le_mul_right _ (by omega)
      have h3 := Nat.div_mul_le_self (Reps hk hq).card k
      omega⟩).1)

lemma idx_inj {k N : ℕ} {β β' : Fin (N / k)} {l l' : Fin k} (h : β.val * k + l.val = β'.val * k + l'.val) :
    β = β' ∧ l = l' := by
  have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) l.isLt
  have h1 : (β.val * k + l.val) / k = β.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt l.isLt, zero_add]
  have h2 : (β'.val * k + l'.val) / k = β'.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt l'.isLt, zero_add]
  have hb : β.val = β'.val := by rw [← h1, ← h2, h]
  refine ⟨Fin.ext hb, Fin.ext ?_⟩
  rw [hb] at h; omega

lemma mem_blk {hkq : k * q ≤ n} {hk : 0 < k} {hq : 0 < q} {β : Fin ((Reps hk hq).card / k)}
    {A : Finset (Fin n)} : A ∈ blk hkq hk hq β ↔ ∃ l : Fin k, A ∈ mat hkq ((Reps hk hq).equivFin.symm
      ⟨β.val * k + l.val, by
        have h1 : β.val * k + l.val < (β.val + 1) * k := by rw [add_mul, one_mul]; omega
        have h2 : (β.val + 1) * k ≤ (Reps hk hq).card / k * k := Nat.mul_le_mul_right _ (by omega)
        have h3 := Nat.div_mul_le_self (Reps hk hq).card k
        omega⟩).1 := by
  simp [blk]

lemma blk_mem_card {hkq : k * q ≤ n} {hk : 0 < k} {hq : 0 < q} {β : Fin ((Reps hk hq).card / k)}
    {A : Finset (Fin n)} (hA : A ∈ blk hkq hk hq β) : A.card = k := by
  obtain ⟨l, hl⟩ := mem_blk.1 hA
  simp only [mat, mem_image, mem_univ, true_and] at hl
  obtain ⟨s, rfl⟩ := hl
  exact trv_card hkq _

lemma blk_rep_eq {hkq : k * q ≤ n} {hk : 0 < k} {hq : 0 < q} {β β' : Fin ((Reps hk hq).card / k)}
    {l l' : Fin k} {A : Finset (Fin n)}
    (h1 : A ∈ mat hkq ((Reps hk hq).equivFin.symm ⟨β.val * k + l.val, by
        have h1 : β.val * k + l.val < (β.val + 1) * k := by rw [add_mul, one_mul]; omega
        have h2 : (β.val + 1) * k ≤ (Reps hk hq).card / k * k := Nat.mul_le_mul_right _ (by omega)
        have h3 := Nat.div_mul_le_self (Reps hk hq).card k
        omega⟩).1)
    (h2 : A ∈ mat hkq ((Reps hk hq).equivFin.symm ⟨β'.val * k + l'.val, by
        have h1 : β'.val * k + l'.val < (β'.val + 1) * k := by rw [add_mul, one_mul]; omega
        have h2 : (β'.val + 1) * k ≤ (Reps hk hq).card / k * k := Nat.mul_le_mul_right _ (by omega)
        have h3 := Nat.div_mul_le_self (Reps hk hq).card k
        omega⟩).1) : β = β' ∧ l = l' := by
  have := rep_unique hkq hk hq (Subtype.mem _) (Subtype.mem _) h1 h2
  have h' := (Reps hk hq).equivFin.symm.injective (Subtype.ext this)
  simp only [Fin.mk.injEq] at h'
  exact idx_inj h'

lemma blk_disjoint {hkq : k * q ≤ n} {hk : 0 < k} {hq : 0 < q} {β β' : Fin ((Reps hk hq).card / k)}
    (hne : β ≠ β') : Disjoint (blk hkq hk hq β) (blk hkq hk hq β') := by
  rw [disjoint_left]
  intro A hA hA'
  obtain ⟨l, hl⟩ := mem_blk.1 hA
  obtain ⟨l', hl'⟩ := mem_blk.1 hA'
  exact hne (blk_rep_eq hl hl').1

lemma blk_card {hkq : k * q ≤ n} {hk : 0 < k} {hq : 0 < q} (β : Fin ((Reps hk hq).card / k)) :
    (blk hkq hk hq β).card = k * q := by
  rw [blk, card_biUnion]
  · rw [sum_congr rfl (fun l _ => mat_card hkq _ hk), sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul]
  · intro l _ l' _ hne
    rw [Function.onFun, disjoint_left]
    intro A h1 h2
    exact hne (blk_rep_eq h1 h2).2

/-- The matching colouring of a block. -/
lemma blk_col {hkq : k * q ≤ n} {hk : 0 < k} {hq : 0 < q} (β : Fin ((Reps hk hq).card / k)) :
    ∃ col : ↥(blk hkq hk hq β) → Fin k,
      ∀ A A' : ↥(blk hkq hk hq β), col A = col A' → A = A' ∨ Disjoint A.1 A'.1 := by
  choose col hcol using fun A : ↥(blk hkq hk hq β) => mem_blk.1 A.2
  refine ⟨col, fun A A' h => ?_⟩
  have h1 := hcol A
  have h2 := hcol A'
  rw [h] at h1
  rcases mat_compat hkq h1 h2 with h' | h'
  · exact Or.inl (Subtype.ext h')
  · exact Or.inr h'

end Blocks

/-! ## Images of blocks -/

lemma img_injective (σ : Equiv.Perm (Fin n)) : Function.Injective (img σ) := by
  intro A B h
  rw [← img_symm_of (rfl : img σ A = img σ A), h, img_symm_of rfl]

lemma img_disjoint (σ : Equiv.Perm (Fin n)) {A A' : Finset (Fin n)} (h : Disjoint A A') :
    Disjoint (img σ A) (img σ A') := by
  rw [disjoint_left]; intro v hv hv'; rw [mem_img] at hv hv'; exact disjoint_left.1 h hv hv'

noncomputable def imgB (σ : Equiv.Perm (Fin n)) (B : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) := B.image (img σ)

lemma imgB_card (σ : Equiv.Perm (Fin n)) (B : Finset (Finset (Fin n))) :
    (imgB σ B).card = B.card := card_image_of_injective _ (img_injective σ)

lemma imgB_disjoint (σ : Equiv.Perm (Fin n)) {B B' : Finset (Finset (Fin n))} (h : Disjoint B B') :
    Disjoint (imgB σ B) (imgB σ B') := by
  rw [disjoint_left]
  intro A hA hA'
  obtain ⟨A1, h1, rfl⟩ := mem_image.1 hA
  obtain ⟨A2, h2, he⟩ := mem_image.1 hA'
  rw [img_injective σ he] at h2
  exact disjoint_left.1 h h1 h2

lemma imgB_mem_card (σ : Equiv.Perm (Fin n)) {B : Finset (Finset (Fin n))} {k : ℕ}
    (hB : ∀ A ∈ B, A.card = k) : ∀ A ∈ imgB σ B, A.card = k := by
  intro A hA
  obtain ⟨A1, h1, rfl⟩ := mem_image.1 hA
  rw [card_img]; exact hB A1 h1

lemma imgB_col (σ : Equiv.Perm (Fin n)) {B : Finset (Finset (Fin n))} {k : ℕ}
    (h : ∃ col : ↥B → Fin k, ∀ A A' : ↥B, col A = col A' → A = A' ∨ Disjoint A.1 A'.1) :
    ∃ col : ↥(imgB σ B) → Fin k,
      ∀ A A' : ↥(imgB σ B), col A = col A' → A = A' ∨ Disjoint A.1 A'.1 := by
  obtain ⟨col, hcol⟩ := h
  have hpre : ∀ A : ↥(imgB σ B), img σ⁻¹ A.1 ∈ B := by
    intro A
    obtain ⟨A1, h1, he⟩ := mem_image.1 A.2
    rw [← he, ← img_mul]; simpa [img_one] using h1
  refine ⟨fun A => col ⟨img σ⁻¹ A.1, hpre A⟩, fun A A' hc => ?_⟩
  have himg : ∀ A : ↥(imgB σ B), img σ (img σ⁻¹ A.1) = A.1 := by
    intro A; rw [← img_mul]; simp [img_one]
  rcases hcol _ _ hc with h' | h'
  · left
    apply Subtype.ext
    rw [← himg A, ← himg A']
    exact congrArg (fun X : ↥B => img σ X.1) h'
  · right
    rw [← himg A, ← himg A']
    exact img_disjoint σ h'

/-! ## Compatible pairs of a block and the cleaned graph -/

open scoped Classical in
noncomputable def CPs (X : Finset (Finset (Fin n))) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  (X ×ˢ X).filter (fun p => p.1 ≠ p.2 ∧ (p.1 ∩ p.2).Nonempty)

lemma CPs_img (σ : Equiv.Perm (Fin n)) (B : Finset (Finset (Fin n))) (g : Finset (Fin n) × Finset (Fin n) → ℕ) :
    ∑ p ∈ CPs (imgB σ B), g p = ∑ p ∈ CPs B, g (img σ p.1, img σ p.2) := by
  classical
  symm
  apply sum_nbij' (fun p => (img σ p.1, img σ p.2)) (fun p => (img σ⁻¹ p.1, img σ⁻¹ p.2))
  · intro p hp
    simp only [CPs, mem_filter, mem_product, imgB] at hp ⊢
    refine ⟨⟨mem_image_of_mem _ hp.1.1, mem_image_of_mem _ hp.1.2⟩,
      fun h => hp.2.1 (img_injective σ h), ?_⟩
    rw [← img_inter]; obtain ⟨v, hv⟩ := hp.2.2; exact ⟨σ v, by simp [hv]⟩
  · intro p hp
    simp only [CPs, mem_filter, mem_product, imgB] at hp ⊢
    have h1 : img σ⁻¹ p.1 ∈ B := by
      obtain ⟨A, hA, he⟩ := mem_image.1 hp.1.1
      rw [← he, ← img_mul]; simpa [img_one] using hA
    have h2 : img σ⁻¹ p.2 ∈ B := by
      obtain ⟨A, hA, he⟩ := mem_image.1 hp.1.2
      rw [← he, ← img_mul]; simpa [img_one] using hA
    refine ⟨⟨h1, h2⟩, fun h => hp.2.1 (img_injective σ⁻¹ h), ?_⟩
    rw [← img_inter]; obtain ⟨v, hv⟩ := hp.2.2
    exact ⟨σ⁻¹ v, by simpa [Equiv.Perm.inv_def] using hv⟩
  · intro p _; simp [← img_mul, img_one]
  · intro p _; simp [← img_mul, img_one]
  · intro p _; rfl

open scoped Classical in
/-- Edges `(A, e)` that obstruct a star for some compatible partner `A'`. -/
noncomputable def badE (G : Finset (Finset (Fin n))) (h0 : Fin n) (X : Finset (Finset (Fin n))) :
    Finset (↥X × Sym2 (Fin n)) :=
  univ.filter (fun p => ∃ A' ∈ X, A' ≠ p.1.1 ∧ (p.1.1 ∩ A').Nonempty ∧ PEdge G p.1.1 p.2 ∧
    PEdge G A' p.2 ∧ frc G h0 (p.1.1 \ A') (A' \ p.1.1) ∉ p.2 ∧
    frc G h0 (p.1.1 \ A') (A' \ p.1.1) ∉ p.1.1 ∩ A')

/-- The cleaned graph. -/
noncomputable def Hc (G : Finset (Finset (Fin n))) (h0 : Fin n) (X : Finset (Finset (Fin n))) :
    Finset (↥X × Sym2 (Fin n)) :=
  proj G X \ badE G h0 X

lemma Hc_sub (G : Finset (Finset (Fin n))) (h0 : Fin n) (X : Finset (Finset (Fin n))) :
    Hc G h0 X ⊆ proj G X := sdiff_subset

lemma Hc_cost (G : Finset (Finset (Fin n))) (h0 : Fin n) (X : Finset (Finset (Fin n))) :
    (proj G X).card ≤ (Hc G h0 X).card + ∑ p ∈ CPs X, gam G h0 p.1 p.2 := by
  classical
  have h1 : (proj G X).card ≤ (Hc G h0 X).card + (badE G h0 X).card := by
    have := card_sdiff_add_card_inter (proj G X) (badE G h0 X)
    have h2 := card_le_card (inter_subset_right (s₁ := proj G X) (s₂ := badE G h0 X))
    rw [Hc]; omega
  have hmem : ∀ p ∈ CPs X, p.1 ∈ X := fun p hp => (mem_product.1 (mem_filter.1 hp).1).1
  have h2 : (badE G h0 X).card ≤ ∑ p ∈ CPs X, gam G h0 p.1 p.2 := by
    rw [← sum_attach]
    calc (badE G h0 X).card ≤ ((CPs X).attach.biUnion (fun p =>
          (univ.filter (fun e : Sym2 (Fin n) => PEdge G p.1.1 e ∧ PEdge G p.1.2 e ∧
            frc G h0 (p.1.1 \ p.1.2) (p.1.2 \ p.1.1) ∉ e ∧
            frc G h0 (p.1.1 \ p.1.2) (p.1.2 \ p.1.1) ∉ p.1.1 ∩ p.1.2)).image
          (fun e => ((⟨p.1.1, hmem p.1 p.2⟩ : ↥X), e)))).card := by
          apply card_le_card
          rintro ⟨A, e⟩ hAe
          simp only [badE, mem_filter, mem_univ, true_and] at hAe
          obtain ⟨A', hA'X, hne, hint, h1, h2, h3, h4⟩ := hAe
          have hp : (A.1, A') ∈ CPs X := by
            simp only [CPs, mem_filter, mem_product]
            exact ⟨⟨A.2, hA'X⟩, Ne.symm hne, hint⟩
          refine mem_biUnion.2 ⟨⟨(A.1, A'), hp⟩, mem_attach _ _, mem_image.2 ⟨e, ?_, rfl⟩⟩
          simp only [mem_filter, mem_univ, true_and]
          exact ⟨h1, h2, h3, h4⟩
      _ ≤ ∑ p ∈ (CPs X).attach, (univ.filter (fun e : Sym2 (Fin n) => PEdge G p.1.1 e ∧
            PEdge G p.1.2 e ∧ frc G h0 (p.1.1 \ p.1.2) (p.1.2 \ p.1.1) ∉ e ∧
            frc G h0 (p.1.1 \ p.1.2) (p.1.2 \ p.1.1) ∉ p.1.1 ∩ p.1.2)).card :=
          card_biUnion_le.trans (sum_le_sum (fun p _ => card_image_le))
      _ = _ := by rfl
  omega

lemma Hc_alpha (G : Finset (Finset (Fin n))) (h0 : Fin n) (X : Finset (Finset (Fin n))) :
    (OMA_DL.alphaO (cmp X) (Hc G h0 X)).card ≤
      ((CPs X).filter (fun p => frc G h0 (p.1 \ p.2) (p.2 \ p.1) ∈ p.1 ∩ p.2)).card := by
  classical
  apply card_le_card_of_injOn (fun p => (p.1.1, p.2.1))
  · rintro ⟨A, A'⟩ hp
    simp only [OMA_DL.alphaO, coe_filter, mem_offDiag, mem_univ, true_and, Set.mem_setOf_eq] at hp
    obtain ⟨hne, hc, hns⟩ := hp
    simp only [coe_filter, CPs, mem_filter, mem_product, Set.mem_setOf_eq]
    refine ⟨⟨⟨A.2, A'.2⟩, fun h => hne (Subtype.ext h), hc⟩, ?_⟩
    by_contra hf
    apply hns
    refine ⟨frc G h0 (A.1 \ A'.1) (A'.1 \ A.1), fun e he => ?_⟩
    rw [mem_CNX] at he
    obtain ⟨h1, h2⟩ := he
    by_contra hfe
    have h1' := (mem_sdiff.1 h1)
    have h2p : PEdge G A'.1 e := mem_proj.1 (mem_sdiff.1 h2).1
    apply h1'.2
    simp only [badE, mem_filter, mem_univ, true_and]
    exact ⟨A'.1, A'.2, fun h => hne (Subtype.ext h.symm), hc, mem_proj.1 h1'.1, h2p, hfe, hf⟩
  · intro p _ p' _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)

end OMA_H2

/-!
# Erdős 643, CN-stability: assembly
-/

namespace OMA_H2

open Finset OMA_DL

variable {n : ℕ}

/-- The constant `2^(D+1)` with `D = (t-2)²`. -/
def cJ (t : ℕ) : ℕ := 2 ^ ((t - 2) * (t - 2) + 1)

/-- The bound for the leaves sum. -/
def ΛB (n t : ℕ) : ℕ := Nat.sqrt (n * cJ t * (2 * (n * n) + n * cJ t * n)) + 1

lemma lt_sqrt_succ {a b : ℕ} (h : a * a ≤ b) : a < Nat.sqrt b + 1 := by
  have := Nat.le_sqrt.2 h
  omega

open scoped Classical in
/-- **Per-block theorem**: cleaning, the deletion lemma, and the cluster lemma. -/
theorem block_cluster {t : ℕ} (ht : 4 ≤ t) {G : Finset (Finset (Fin n))}
    (hR : ¬ G.HasRepeatedDisjointUnion) (hL : LocStar t G) (h0 : Fin n)
    {X : Finset (Finset (Fin n))} (hX : ∀ A ∈ X, A.card = t - 2)
    (hcolX : ∃ col : ↥X → Fin (t - 2), ∀ A A' : ↥X, col A = col A' → A = A' ∨ Disjoint A.1 A'.1)
    (hXn : X.card ≤ n) (x0 : ↥X) {Kα : ℕ} (hα : (alphaO (cmp X) (Hc G h0 X)).card ≤ Kα)
    (δN : ℕ)
    (hδ : t * n.choose 2 + ∑ p ∈ CPs X, gam G h0 p.1 p.2 +
      (9 * (n * (alphaO (cmp X) (Hc G h0 X)).card) +
        10 * (n * ((t - 2) * (t - 2)) * ((t - 2) * (t - 2))) +
        n * ((t - 2) * (t - 2) * (alphaO (cmp X) (Hc G h0 X)).card)) ≤ (proj G X).card + δN)
    (hn24 : 24 * ((Kα * cJ t) * (Kα * cJ t) + 2) ≤ n)
    (hV3 : 16 * (4 * δN + ΛB n t + (Kα * cJ t * (t - 2)) * n) + (n - 8) * (Kα * cJ t * (t - 2)) +
      3 * (n - 8) ≤ (n - 8) * n) :
    ∃ S : Finset ↥X, ∃ W : Finset (Fin n), ∃ x m : ℕ,
      (W.Nonempty → S.card = t - 2) ∧
      (∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → ∀ c, Ctr t G w w' c → ∀ T ∈ S, c ∈ T.1) ∧
      n ≤ W.card + (Kα * cJ t) * (Kα * cJ t) + 2 + 2 * m + 2 * x ∧
      (n - x - 1) * m ≤ 2 * (4 * δN + ΛB n t + (Kα * cJ t * (t - 2)) * n) ∧
      (n - 8) * x ≤ 16 * (4 * δN + ΛB n t + (Kα * cJ t * (t - 2)) * n) +
        (n - 8) * (Kα * cJ t * (t - 2)) := by
  obtain ⟨col, hcol⟩ := hcolX
  set D := (t - 2) * (t - 2) with hD
  set F := Hc G h0 X with hF
  have hFp : F ⊆ proj G X := Hc_sub G h0 X
  have hg1p := proj_good1 ht hX hR h0 (G := G)
  have hg1 : Good1 (cmp X) F := hg1p.mono hFp
  have hg2 : Good2 (cmp X) F := (proj_good2 ht hX hL).mono hFp hg1p
  have hg3 : ∀ u v, u ≠ v → YDiag F u v → ∃ w, G3 (cmp X) F s(u, v) w := by
    intro u v huv _
    obtain ⟨w, hw⟩ := proj_G3 ht hX hL huv (B := X)
    exact ⟨w, G3_mono hFp hw⟩
  have hnd : ∀ p ∈ F, ¬ p.2.IsDiag := fun p hp => proj_nd p (hFp hp)
  have hDb : ∀ A, (cnb (cmp X) A).card ≤ D := fun A => cnb_card_le col hcol A (hX A.1 A.2)
  obtain ⟨Fs, hFsF, hcost, hS, hM⟩ :=
    deletion_lemma (cmp_symm X) hDb F hnd hg1 hg2 hg3 h0 x0
  have hFs : ∀ p ∈ Fs, PEdge G p.1.1 p.2 := fun p hp => mem_proj.1 (hFp (hFsF hp))
  -- density
  have hXc : Fintype.card ↥X ≤ n := by rw [Fintype.card_coe]; exact hXn
  have hch : (Fintype.card ↥X).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 hXc
  have hpr : (proj G X).card ≤ F.card + ∑ p ∈ CPs X, gam G h0 p.1 p.2 := Hc_cost G h0 X
  have hdens : (t - 2) * n.choose 2 ≤ Fs.card + δN := by
    have e1 : 9 * (Fintype.card ↥X * (alphaO (cmp X) F).card) ≤ 9 * (n * (alphaO (cmp X) F).card) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hXc)
    have e2 : 10 * (Fintype.card ↥X * D * D) ≤ 10 * (n * D * D) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hXc))
    have ht2 : t * n.choose 2 = (t - 2) * n.choose 2 + 2 * n.choose 2 := by
      rw [← add_mul]; congr 1; omega
    omega
  -- bounds for the cluster lemma
  have hj2 : (J2 Fs t).card ≤ Kα * cJ t :=
    (J2_card_le ht hX col hcol hFsF).trans (Nat.mul_le_mul_right _ hα)
  have hb : (Bst Fs t).card ≤ Kα * cJ t * (t - 2) :=
    (Bst_card_le ht hX).trans (Nat.mul_le_mul_right _ hj2)
  have hJ1 : (J1 Fs t).card ≤ n * cJ t := by
    calc (J1 Fs t).card ≤ (FamC X t).card := card_le_card (filter_subset _ _)
      _ ≤ (univ : Finset ↥X).card * cJ t := famC_card_le col hcol ht hX
      _ ≤ n * cJ t := by
          apply Nat.mul_le_mul_right; rw [card_univ]; exact hXc
  have hΛ : ∑ S ∈ J1 Fs t, (leaves Fs h0 S).card ≤ ΛB n t := by
    have hsq := leaves_sq ht hX col hcol hFs hL h0
    have : (∑ S ∈ J1 Fs t, (leaves Fs h0 S).card) * (∑ S ∈ J1 Fs t, (leaves Fs h0 S).card) ≤
        n * cJ t * (2 * (n * n) + n * cJ t * n) := by
      rw [← sq]
      refine hsq.trans ?_
      exact Nat.mul_le_mul hJ1 (Nat.add_le_add_left (Nat.mul_le_mul_right _ hJ1) _)
    exact (lt_sqrt_succ this).le
  have hn24' : 24 * ((J2 Fs t).card * (J2 Fs t).card + 2) ≤ n :=
    le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul hj2 hj2) _)) hn24
  have hMis : 4 * δN + (∑ S ∈ J1 Fs t, (leaves Fs h0 S).card) + (Bst Fs t).card * n ≤
      4 * δN + ΛB n t + (Kα * cJ t * (t - 2)) * n := by
    have := Nat.mul_le_mul_right n hb
    omega
  have hV3' : 16 * (4 * δN + (∑ S ∈ J1 Fs t, (leaves Fs h0 S).card) + (Bst Fs t).card * n) +
      (n - 8) * (Bst Fs t).card + 3 * (n - 8) ≤ (n - 8) * n := by
    have := Nat.mul_le_mul_left (n - 8) hb
    omega
  obtain ⟨S, v, v', W, x, m, hvv', hvW, hv'W, hWS, hFam, h1, h2, h3⟩ :=
    cluster ht hX col hcol hFs hL h0 hR hFsF hFp hg2 hS hM δN hdens hn24' hV3'
  refine ⟨S, W, x, m, fun hne => (mem_filter.1 (hFam hne)).2.1, ?_, ?_, ?_, ?_⟩
  · intro w hw w' hw' hww' c hc
    apply ctr_in_family ht hX hFs hc hww' hvv'
    intro T hT
    have e1 := hWS w hw
    have e2 := hWS w' hw'
    refine ⟨(mem_Nb Fs).1 (e1.1 ▸ hT), (mem_Nb Fs).1 (e1.2 ▸ hT), (mem_Nb Fs).1 (e2.1 ▸ hT),
      (mem_Nb Fs).1 (e2.2 ▸ hT)⟩
  · have := Nat.mul_le_mul hj2 hj2; omega
  · exact h2.trans (Nat.mul_le_mul_left _ hMis)
  · have := Nat.mul_le_mul_left 16 hMis
    have := Nat.mul_le_mul_left (n - 8) hb
    omega

open scoped Classical in
/-- On every block, `|proj| ≤ t C(n,2) + cleaning cost + error`. -/
theorem block_proj_le {t : ℕ} (ht : 4 ≤ t) {G : Finset (Finset (Fin n))}
    (hR : ¬ G.HasRepeatedDisjointUnion) (hL : LocStar t G) (h0 : Fin n)
    {X : Finset (Finset (Fin n))} (hX : ∀ A ∈ X, A.card = t - 2)
    (hcolX : ∃ col : ↥X → Fin (t - 2), ∀ A A' : ↥X, col A = col A' → A = A' ∨ Disjoint A.1 A'.1)
    (hXn : X.card ≤ n) (x0 : ↥X) :
    (proj G X).card ≤ t * n.choose 2 + ∑ p ∈ CPs X, gam G h0 p.1 p.2 +
      (9 * (n * (alphaO (cmp X) (Hc G h0 X)).card) +
        10 * (n * ((t - 2) * (t - 2)) * ((t - 2) * (t - 2))) +
        n * ((t - 2) * (t - 2) * (alphaO (cmp X) (Hc G h0 X)).card)) := by
  obtain ⟨col, hcol⟩ := hcolX
  set D := (t - 2) * (t - 2) with hD
  set F := Hc G h0 X with hF
  have hFp : F ⊆ proj G X := Hc_sub G h0 X
  have hg1p := proj_good1 ht hX hR h0 (G := G)
  have hg1 : Good1 (cmp X) F := hg1p.mono hFp
  have hg2 : Good2 (cmp X) F := (proj_good2 ht hX hL).mono hFp hg1p
  have hg3 : ∀ u v, u ≠ v → YDiag F u v → ∃ w, G3 (cmp X) F s(u, v) w := by
    intro u v huv _
    obtain ⟨w, hw⟩ := proj_G3 ht hX hL huv (B := X)
    exact ⟨w, G3_mono hFp hw⟩
  have hnd : ∀ p ∈ F, ¬ p.2.IsDiag := fun p hp => proj_nd p (hFp hp)
  have hDb : ∀ A, (cnb (cmp X) A).card ≤ D := fun A => cnb_card_le col hcol A (hX A.1 A.2)
  obtain ⟨Fs, hFsF, hcost, hS, -⟩ :=
    deletion_lemma (cmp_symm X) hDb F hnd hg1 hg2 hg3 h0 x0
  have hFs : ∀ p ∈ Fs, PEdge G p.1.1 p.2 := fun p hp => mem_proj.1 (hFp (hFsF hp))
  have hndFs : ∀ p ∈ Fs, ¬ p.2.IsDiag := fun p hp => hnd p (hFsF hp)
  have hS' : ∀ e, CompatSet (cmp X) (Nb Fs e) ∨ (Nb Fs e).card ≤ 2 := by
    intro e
    rcases hS e with h | ⟨x, x', hxx, -, -⟩
    · exact Or.inl h
    · right; rw [hxx]; exact card_le_two
  have hFsc := notmax_card hndFs (Nb_card_le ht col hcol hS')
  have hXc : Fintype.card ↥X ≤ n := by rw [Fintype.card_coe]; exact hXn
  have hch : (Fintype.card ↥X).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 hXc
  have hpr : (proj G X).card ≤ F.card + ∑ p ∈ CPs X, gam G h0 p.1 p.2 := Hc_cost G h0 X
  have e1 : 9 * (Fintype.card ↥X * (alphaO (cmp X) F).card) ≤ 9 * (n * (alphaO (cmp X) F).card) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hXc)
  have e2 : 10 * (Fintype.card ↥X * D * D) ≤ 10 * (n * D * D) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hXc))
  have ht2 : t * n.choose 2 = (t - 2) * n.choose 2 + 2 * n.choose 2 := by
    rw [← add_mul]; congr 1; omega
  omega

/-! ## Averages over permutations for a base block -/

open scoped Classical in
lemma proj_card_eq (G : Finset (Finset (Fin n))) (X : Finset (Finset (Fin n))) :
    (proj G X).card = ∑ A ∈ X, pdeg G A := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
  rw [← sum_coe_sort X (pdeg G)]
  apply sum_congr rfl
  intro A _
  rw [pdeg]
  apply card_bij (fun p _ => p.2)
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    rw [← hp.2]; exact mem_proj.1 hp.1
  · intro p hp p' hp' h
    simp only [mem_filter] at hp hp'
    exact Prod.ext (hp.2.trans hp'.2.symm) h
  · intro e he
    simp only [mem_filter, mem_univ, true_and] at he
    exact ⟨(A, e), mem_filter.2 ⟨mem_proj.2 he, rfl⟩, rfl⟩

lemma sum_imgB (σ : Equiv.Perm (Fin n)) (B : Finset (Finset (Fin n))) (f : Finset (Fin n) → ℕ) :
    ∑ A ∈ imgB σ B, f A = ∑ A ∈ B, f (img σ A) :=
  sum_image (fun A _ A' _ h => img_injective σ h)

lemma Pj_self_card (A : Finset (Fin n)) : (Pj A A).card = n.choose A.card := by
  classical
  have : Pj A A = (univ.powersetCard A.card).image (fun B => (B, B)) := by
    ext ⟨B1, B2⟩
    simp only [mem_Pj, mem_image, mem_powersetCard, subset_univ, true_and, Prod.mk.injEq, inter_self]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have e1 : B1 ∩ B2 = B1 := eq_of_subset_of_card_le inter_subset_left (by omega)
      have e2 : B1 ∩ B2 = B2 := eq_of_subset_of_card_le inter_subset_right (by omega)
      exact ⟨B1, h1, rfl, e1.symm.trans e2⟩
    · rintro ⟨B, hB, rfl, rfl⟩; simp [hB]
  rw [this, card_image_of_injective _ (fun B B' h => by simpa using h), card_powersetCard,
    card_univ, Fintype.card_fin]

lemma Pj_self_sum (A : Finset (Fin n)) (f : Finset (Fin n) → ℕ) :
    ∑ P ∈ Pj A A, f P.1 = ∑ B ∈ (univ : Finset (Fin n)).powersetCard A.card, f B := by
  classical
  have : Pj A A = (univ.powersetCard A.card).image (fun B => (B, B)) := by
    ext ⟨B1, B2⟩
    simp only [mem_Pj, mem_image, mem_powersetCard, subset_univ, true_and, Prod.mk.injEq, inter_self]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have e1 : B1 ∩ B2 = B1 := eq_of_subset_of_card_le inter_subset_left (by omega)
      have e2 : B1 ∩ B2 = B2 := eq_of_subset_of_card_le inter_subset_right (by omega)
      exact ⟨B1, h1, rfl, e1.symm.trans e2⟩
    · rintro ⟨B, hB, rfl, rfl⟩; simp [hB]
  rw [this, sum_image (fun B _ B' _ h => by simpa using h)]

/-- `Σ_σ |proj(σ B₀)| · C(n, t-2) ≥ n! · |B₀| · |G| C(t,2)`. -/
theorem avg_proj {t : ℕ} (ht : 4 ≤ t) {G : Finset (Finset (Fin n))} (hGt : ∀ E ∈ G, E.card = t)
    {B0 : Finset (Finset (Fin n))} (hB0 : ∀ A ∈ B0, A.card = t - 2) :
    Fintype.card (Equiv.Perm (Fin n)) * B0.card * (G.card * t.choose 2) ≤
      (∑ σ : Equiv.Perm (Fin n), (proj G (imgB σ B0)).card) * n.choose (t - 2) := by
  simp_rw [proj_card_eq, sum_imgB]
  rw [sum_comm, sum_mul]
  rw [mul_comm (Fintype.card _) B0.card, mul_assoc, card_eq_sum_ones B0, sum_mul, one_mul]
  apply sum_le_sum
  intro A hA
  have h1 := perm_avg A A (fun P => pdeg G P.1)
  simp only at h1
  rw [Pj_self_card, hB0 A hA, Pj_self_sum, hB0 A hA] at h1
  rw [h1]
  exact Nat.mul_le_mul_left _ (sum_pdeg (by omega) hGt)

lemma mem_CPs {X : Finset (Finset (Fin n))} {p : Finset (Fin n) × Finset (Fin n)} :
    p ∈ CPs X ↔ p.1 ∈ X ∧ p.2 ∈ X ∧ p.1 ≠ p.2 ∧ (p.1 ∩ p.2).Nonempty := by
  classical
  simp [CPs, and_assoc]

/-- `Σ_σ Σ_{CP(σB₀)} gam ≤ n! · |CP(B₀)| · cG`. -/
theorem avg_gam {t : ℕ} (ht : 4 ≤ t) {G : Finset (Finset (Fin n))} (hGt : ∀ E ∈ G, E.card = t)
    (hR : ¬ G.HasRepeatedDisjointUnion) (h0 : Fin n) (hn : 4 * t ≤ n)
    {B0 : Finset (Finset (Fin n))} (hB0 : ∀ A ∈ B0, A.card = t - 2) :
    ∑ σ : Equiv.Perm (Fin n), ∑ p ∈ CPs (imgB σ B0), gam G h0 p.1 p.2 ≤
      Fintype.card (Equiv.Perm (Fin n)) * (CPs B0).card * cG t := by
  rw [sum_congr rfl (fun σ _ => CPs_img σ B0 (fun p => gam G h0 p.1 p.2))]
  rw [sum_comm, mul_assoc, mul_comm (CPs B0).card, ← mul_assoc, card_eq_sum_ones (CPs B0),
    mul_sum]
  apply sum_le_sum
  intro p hp
  rw [mem_CPs] at hp
  obtain ⟨h1, h2, hne, hint⟩ := hp
  have hav := perm_avg p.1 p.2 (fun P => gam G h0 P.1 P.2)
  have hgs := gam_sum ht hGt hR h0 (hB0 _ h1) (hB0 _ h2) hne hint hn
  have hpos : 0 < (Pj p.1 p.2).card := card_pos.2 ⟨_, img_mem_Pj 1 p.1 p.2⟩
  have : (∑ σ : Equiv.Perm (Fin n), gam G h0 (img σ p.1) (img σ p.2)) * (Pj p.1 p.2).card ≤
      (Fintype.card (Equiv.Perm (Fin n)) * cG t * 1) * (Pj p.1 p.2).card := by
    rw [hav, mul_one, mul_assoc]; exact Nat.mul_le_mul_left _ hgs
  exact Nat.le_of_mul_le_mul_right this hpos

/-- `Σ_σ |αO(Hc(σB₀))| · (n - 2t) ≤ n! · |CP(B₀)| · t`. -/
theorem avg_alpha {t : ℕ} {G : Finset (Finset (Fin n))} (h0 : Fin n)
    {B0 : Finset (Finset (Fin n))} (hB0 : ∀ A ∈ B0, A.card = t - 2) :
    (∑ σ : Equiv.Perm (Fin n), (alphaO (cmp (imgB σ B0)) (Hc G h0 (imgB σ B0))).card) * (n - 2 * t) ≤
      Fintype.card (Equiv.Perm (Fin n)) * (CPs B0).card * t := by
  classical
  set g : Finset (Fin n) × Finset (Fin n) → ℕ :=
    fun P => if frc G h0 (P.1 \ P.2) (P.2 \ P.1) ∈ P.1 ∩ P.2 then 1 else 0 with hg
  have hstep : ∀ σ : Equiv.Perm (Fin n), (alphaO (cmp (imgB σ B0)) (Hc G h0 (imgB σ B0))).card ≤
      ∑ p ∈ CPs B0, g (img σ p.1, img σ p.2) := by
    intro σ
    refine (Hc_alpha G h0 (imgB σ B0)).trans ?_
    rw [card_filter, ← CPs_img σ B0 g]
  have hper : ∀ p ∈ CPs B0, (∑ σ : Equiv.Perm (Fin n), g (img σ p.1, img σ p.2)) * (n - 2 * t) ≤
      Fintype.card (Equiv.Perm (Fin n)) * t := by
    intro p hp
    rw [mem_CPs] at hp
    obtain ⟨h1, h2, hne, hint⟩ := hp
    have hAA : p.1.card = p.2.card := by rw [hB0 _ h1, hB0 _ h2]
    have hav := perm_avg p.1 p.2 g
    have hal := alph_sum (G := G) h0 hAA hint
    have hk' : (p.1 \ p.2).card ≤ t := (card_le_card sdiff_subset).trans (by rw [hB0 _ h1]; omega)
    have hj : (p.1 ∩ p.2).card ≤ t := (card_le_card inter_subset_left).trans (by rw [hB0 _ h1]; omega)
    have hpos : 0 < (Pj p.1 p.2).card := card_pos.2 ⟨_, img_mem_Pj 1 p.1 p.2⟩
    have key : (∑ σ : Equiv.Perm (Fin n), g (img σ p.1, img σ p.2)) * (n - 2 * t) *
        (Pj p.1 p.2).card ≤ Fintype.card (Equiv.Perm (Fin n)) * t * (Pj p.1 p.2).card := by
      calc _ = (∑ σ : Equiv.Perm (Fin n), g (img σ p.1, img σ p.2)) * (Pj p.1 p.2).card *
            (n - 2 * t) := by ring
        _ = Fintype.card (Equiv.Perm (Fin n)) * (∑ P ∈ Pj p.1 p.2, g P) * (n - 2 * t) := by
            rw [hav]
        _ ≤ Fintype.card (Equiv.Perm (Fin n)) * (∑ P ∈ Pj p.1 p.2, g P) *
            (n - 2 * (p.1 \ p.2).card) := Nat.mul_le_mul_left _ (by omega)
        _ = Fintype.card (Equiv.Perm (Fin n)) * ((∑ P ∈ Pj p.1 p.2, g P) *
            (n - 2 * (p.1 \ p.2).card)) := by ring
        _ ≤ Fintype.card (Equiv.Perm (Fin n)) * ((p.1 ∩ p.2).card * (Pj p.1 p.2).card) :=
            Nat.mul_le_mul_left _ hal
        _ ≤ Fintype.card (Equiv.Perm (Fin n)) * (t * (Pj p.1 p.2).card) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hj)
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right key hpos
  calc (∑ σ : Equiv.Perm (Fin n), (alphaO (cmp (imgB σ B0)) (Hc G h0 (imgB σ B0))).card) *
        (n - 2 * t) ≤ (∑ σ : Equiv.Perm (Fin n), ∑ p ∈ CPs B0, g (img σ p.1, img σ p.2)) *
        (n - 2 * t) := Nat.mul_le_mul_right _ (sum_le_sum (fun σ _ => hstep σ))
    _ = ∑ p ∈ CPs B0, (∑ σ : Equiv.Perm (Fin n), g (img σ p.1, img σ p.2)) * (n - 2 * t) := by
        rw [sum_comm, sum_mul]
    _ ≤ ∑ _p ∈ CPs B0, Fintype.card (Equiv.Perm (Fin n)) * t := sum_le_sum hper
    _ = _ := by rw [sum_const, smul_eq_mul]; ring

/-! ## Helper facts for the assembly -/

lemma binom_identity (n t : ℕ) (ht : 2 ≤ t) (hn : t ≤ n) :
    2 * n * (t.choose 2 * (n - 1).choose (t - 1)) =
      t * (n - t + 2) * (n - t + 1) * n.choose (t - 2) := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel, show s + 2 - 1 = s + 1 by omega]
  have e1 := Nat.add_one_mul_choose_eq m (s + 1)
  have e2 := Nat.choose_succ_right_eq (m + 1) (s + 1)
  have e3 := Nat.choose_succ_right_eq (m + 1) s
  have hc2 : (s + 2).choose 2 * 2 = (s + 2) * (s + 1) := by
    have := Nat.choose_two_right (s + 2)
    have hev : 2 ∣ (s + 2) * (s + 2 - 1) := (Nat.even_mul_pred_self _).two_dvd
    rw [this, Nat.div_mul_cancel hev]; simp
  have q1 : m + 1 - (s + 1) = m + 1 - (s + 2) + 1 := by omega
  have q2 : m + 1 - s = m + 1 - (s + 2) + 2 := by omega
  rw [q1] at e2
  rw [q2] at e3
  rw [show m + 1 - (s + 2) + 2 = (m + 1 - (s + 2)) + 2 from rfl]
  set a := m + 1 - (s + 2) with ha
  zify at e1 e2 e3 hc2 ⊢
  linear_combination (2 * ((s + 2).choose 2 : ℤ)) * e1 +
    (((m + 1).choose (s + 1 + 1) : ℤ) * (s + 1 + 1)) * hc2 +
    ((s + 2 : ℤ) * (s + 1)) * e2 + ((s + 2 : ℤ) * (a + 1)) * e3

lemma CPs_card_le {t : ℕ} (ht : 4 ≤ t) {B : Finset (Finset (Fin n))} (hB : ∀ A ∈ B, A.card = t - 2)
    (hcol : ∃ col : ↥B → Fin (t - 2), ∀ A A' : ↥B, col A = col A' → A = A' ∨ Disjoint A.1 A'.1) :
    (CPs B).card ≤ B.card * ((t - 2) * (t - 2)) := by
  classical
  obtain ⟨col, hcol⟩ := hcol
  calc (CPs B).card ≤ ((univ : Finset ↥B).biUnion (fun A => (cnb (cmp B) A).image
        (fun A' => (A.1, A'.1)))).card := by
        apply card_le_card
        intro p hp
        rw [mem_CPs] at hp
        obtain ⟨h1, h2, hne, hint⟩ := hp
        refine mem_biUnion.2 ⟨⟨p.1, h1⟩, mem_univ _, mem_image.2 ⟨⟨p.2, h2⟩, ?_, rfl⟩⟩
        simp only [cnb, mem_filter, mem_univ, true_and, ne_eq, Subtype.mk.injEq]
        exact ⟨fun h => hne h.symm, hint⟩
    _ ≤ ∑ A : ↥B, ((cnb (cmp B) A).image (fun A' => (A.1, A'.1))).card := card_biUnion_le
    _ ≤ ∑ _A : ↥B, (t - 2) * (t - 2) := sum_le_sum (fun A _ =>
        card_image_le.trans (cnb_card_le col hcol A (hB A.1 A.2)))
    _ = B.card * ((t - 2) * (t - 2)) := by rw [sum_const, card_univ, Fintype.card_coe, smul_eq_mul]

/-- Arithmetic of the cluster output. -/
lemma W_bound {n Wc j2 x m Mis b L : ℕ} (hL : 1000 ≤ L) (hn : 16 ≤ n) (hb : 4 * (b + 1) ≤ n)
    (hMis : L * Mis ≤ 6 * (n * n))
    (h1 : n ≤ Wc + j2 * j2 + 2 + 2 * m + 2 * x) (h2 : (n - x - 1) * m ≤ 2 * Mis)
    (h3 : (n - 8) * x ≤ 16 * Mis + (n - 8) * b) :
    (n : ℝ) - Wc ≤ 432 * n / L + (j2 * j2 + 2 + 2 * b : ℕ) := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hn8 : (n : ℝ) / 2 ≤ ((n - 8 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast
    have : (16 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hMisR : (L : ℝ) * Mis ≤ 6 * (n * n) := by exact_mod_cast hMis
  -- bound on `x`
  have hx : (x : ℝ) ≤ 192 * n / L + b := by
    have h3R : ((n - 8 : ℕ) : ℝ) * x ≤ 16 * Mis + ((n - 8 : ℕ) : ℝ) * b := by exact_mod_cast h3
    have hn8pos : (0 : ℝ) < ((n - 8 : ℕ) : ℝ) := by
      have : (0 : ℝ) < (n : ℝ) / 2 := by
        have : (16 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      linarith
    have h4 : (x : ℝ) ≤ 16 * Mis / ((n - 8 : ℕ) : ℝ) + b := by
      rw [div_add' _ _ _ hn8pos.ne', le_div_iff₀ hn8pos]; linarith
    have h5 : 16 * (Mis : ℝ) / ((n - 8 : ℕ) : ℝ) ≤ 192 * n / L := by
      rw [div_le_div_iff₀ hn8pos hLpos]
      have hn0 : (0 : ℝ) ≤ n := by positivity
      nlinarith
    linarith
  -- `n - x - 1 ≥ n / 2`
  have hbR : 4 * ((b : ℝ) + 1) ≤ n := by exact_mod_cast hb
  have hLR : (1000 : ℝ) ≤ L := by exact_mod_cast hL
  have h192 : 192 * (n : ℝ) / L ≤ 192 * n / 1000 := by
    apply div_le_div_of_nonneg_left (by positivity) (by norm_num) hLR
  have hxn : (x : ℝ) + 1 ≤ n / 2 := by linarith
  have hxn' : x + 1 ≤ n := by
    have : ((x + 1 : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  have hnx : (n : ℝ) / 2 ≤ ((n - x - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; linarith
  -- bound on `m`
  have hm : (m : ℝ) ≤ 24 * n / L := by
    have h2R : ((n - x - 1 : ℕ) : ℝ) * m ≤ 2 * Mis := by exact_mod_cast h2
    have hpos : (0 : ℝ) < (n : ℝ) / 2 := by
      have : (16 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hm0 : (0 : ℝ) ≤ m := by positivity
    have h6 : (n : ℝ) / 2 * m ≤ 2 * Mis := le_trans (by nlinarith) h2R
    rw [le_div_iff₀ hLpos]
    have hn0 : (0 : ℝ) < n := by linarith
    nlinarith
  have h1R : (n : ℝ) ≤ Wc + (j2 * j2 + 2 + 2 * b : ℕ) + 2 * m + 2 * x - 2 * b := by
    have : (n : ℝ) ≤ Wc + j2 * j2 + 2 + 2 * m + 2 * x := by exact_mod_cast h1
    push_cast; linarith
  have : 432 * (n : ℝ) / L = 2 * (24 * n / L) + 2 * (192 * n / L) := by ring
  linarith

/-! ## Markov for one base block -/

/-- The quantities attached to a placed block. -/
noncomputable def aQ (G : Finset (Finset (Fin n))) (h0 : Fin n) (t : ℕ) (X : Finset (Finset (Fin n))) : ℕ :=
  t * n.choose 2 + ∑ p ∈ CPs X, gam G h0 p.1 p.2 +
    (9 * (n * (alphaO (cmp X) (Hc G h0 X)).card) +
      10 * (n * ((t - 2) * (t - 2)) * ((t - 2) * (t - 2))) +
      n * ((t - 2) * (t - 2) * (alphaO (cmp X) (Hc G h0 X)).card))

noncomputable def dQ (G : Finset (Finset (Fin n))) (h0 : Fin n) (t : ℕ) (X : Finset (Finset (Fin n))) : ℕ :=
  aQ G h0 t X - (proj G X).card

/-- The real arithmetic behind the Markov bound (pure real inequalities). -/
lemma markov_real {n t L Kα N B0c Gc SAl SGm Sa SP cnt c2t cn1 cnk cg : ℝ}
    (ht : 4 ≤ t) (hL1 : 1 ≤ L) (hn4 : 4 * t ≤ n) (hN : 0 ≤ N) (hcg : 0 ≤ cg) (hSAl0 : 0 ≤ SAl)
    (hc2t : 0 ≤ c2t) (hcnk : 0 < cnk) (hGc : 0 ≤ Gc) (hcn1 : 0 ≤ cn1) (hcnt0 : 0 ≤ cnt)
    (hKα : 16 * t * ((t - 2) * (t - 2)) ≤ Kα)
    (hnC : 128 * (2 * t * (t - 2) + 10 * ((t - 2) * (t - 2)) * ((t - 2) * (t - 2)) +
      (t - 2) * (t - 2) * cg + (9 + (t - 2) * (t - 2)) * (2 * ((t - 2) * (t - 2)) * t) +
      t * (t - 2) ^ 3) * L ≤ n)
    (hB0big : n - (t - 2) ≤ B0c)
    (hSa : Sa = N * (t * (n * (n - 1) / 2)) + SGm + (9 * n + n * ((t - 2) * (t - 2))) * SAl +
      N * (10 * (n * ((t - 2) * (t - 2)) * ((t - 2) * (t - 2)))))
    (hAl : SAl * (n - 2 * t) ≤ N * (n * ((t - 2) * (t - 2))) * t)
    (hGm : SGm ≤ N * (n * ((t - 2) * (t - 2))) * cg)
    (hP : N * B0c * (Gc * c2t) ≤ SP * cnk)
    (hbin : 2 * n * (c2t * cn1) = t * (n - (t - 2)) * (n - (t - 2) - 1) * cnk)
    (hG : (1 - 1 / (64 * t * L)) * cn1 ≤ Gc)
    (hcnt : cnt * (n * n * Kα) ≤ L * Kα * (Sa - SP) + n * n * SAl) :
    5 * cnt ≤ N := by
  have hn0 : 0 < n := by linarith
  set k := t - 2 with hk
  have hk2 : 2 ≤ k := by linarith
  set ε : ℝ := 1 / (64 * t * L) with hε
  have hεpos : 0 < ε := by positivity
  have hεt : ε * t * L = 1 / 64 := by rw [hε]; field_simp
  -- (1) the α-sum
  have hSA : SAl ≤ 2 * N * (k * k) * t := by
    have h2 : n / 2 ≤ n - 2 * t := by linarith
    have h3 : SAl * (n / 2) ≤ N * (n * (k * k)) * t :=
      le_trans (mul_le_mul_of_nonneg_left h2 hSAl0) hAl
    have : SAl * n ≤ (2 * N * (k * k) * t) * n := by linarith
    exact le_of_mul_le_mul_right this hn0
  -- (2) the projection sum
  set Q : ℝ := t * (n - k) * (n - k - 1) / (2 * n) with hQ
  have hQkey : c2t * cn1 = Q * cnk := by
    rw [hQ, div_mul_eq_mul_div, eq_div_iff (by positivity)]
    linarith
  have hnk : 0 ≤ n - k := by linarith
  have hSPlow : N * (n - k) * ((1 - ε) * Q) ≤ SP := by
    have h1 : N * (n - k) * ((1 - ε) * Q) * cnk ≤ N * B0c * (Gc * c2t) := by
      have e1 : (1 - ε) * Q * cnk = c2t * ((1 - ε) * cn1) := by
        rw [mul_assoc, ← hQkey]; ring
      have e2 : c2t * ((1 - ε) * cn1) ≤ c2t * Gc := mul_le_mul_of_nonneg_left hG hc2t
      calc N * (n - k) * ((1 - ε) * Q) * cnk = N * (n - k) * ((1 - ε) * Q * cnk) := by ring
        _ = N * (n - k) * (c2t * ((1 - ε) * cn1)) := by rw [e1]
        _ ≤ N * (n - k) * (c2t * Gc) := mul_le_mul_of_nonneg_left e2 (mul_nonneg hN hnk)
        _ ≤ N * B0c * (c2t * Gc) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB0big hN) (mul_nonneg hc2t hGc)
        _ = _ := by ring
    exact le_of_mul_le_mul_right (h1.trans hP) hcnk
  -- (3) polynomial estimates
  have hpoly : t * (n * (n - 1) / 2) - (n - k) * Q ≤ 2 * t * k * n + t * k ^ 3 := by
    rw [hQ]
    have e : t * (n * (n - 1) / 2) - (n - k) * (t * (n - k) * (n - k - 1) / (2 * n)) =
        t * (3 * k * n ^ 2 - (3 * k ^ 2 + 2 * k) * n + k ^ 2 * (k + 1)) / (2 * n) := by
      field_simp; ring
    rw [e, div_le_iff₀ (by positivity)]
    have hk0 : 0 ≤ k := by linarith
    have h2 : k ^ 2 * (k + 1) ≤ 2 * k ^ 3 * n := by
      have a1 : k + 1 ≤ 2 * k * n := by nlinarith
      have a2 := mul_le_mul_of_nonneg_left a1 (by positivity : (0 : ℝ) ≤ k ^ 2)
      linarith
    have ht0 : 0 ≤ t := by linarith
    have hpos : 0 ≤ t * (k * n ^ 2 + (3 * k ^ 2 + 2 * k) * n + (2 * k ^ 3 * n - k ^ 2 * (k + 1))) := by
      apply mul_nonneg ht0
      have : 0 ≤ 2 * k ^ 3 * n - k ^ 2 * (k + 1) := by linarith
      positivity
    have key : (2 * t * k * n + t * k ^ 3) * (2 * n) -
        t * (3 * k * n ^ 2 - (3 * k ^ 2 + 2 * k) * n + k ^ 2 * (k + 1)) =
        t * (k * n ^ 2 + (3 * k ^ 2 + 2 * k) * n + (2 * k ^ 3 * n - k ^ 2 * (k + 1))) := by ring
    linarith
  have hεQ : (n - k) * (ε * Q) ≤ ε * t * (n * n) / 2 := by
    rw [hQ]
    have hnt1 : 0 ≤ n - k - 1 := by linarith
    have h1 : (n - k) * (t * (n - k) * (n - k - 1) / (2 * n)) ≤ t * (n * n) / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      have a1 : n - k ≤ n := by linarith
      have a2 : n - k - 1 ≤ n := by linarith
      have hq : (n - k) * (n - k - 1) ≤ n * n := mul_le_mul a1 a2 hnt1 hn0.le
      have hr : (n - k) * ((n - k) * (n - k - 1)) ≤ n * (n * n) :=
        mul_le_mul a1 hq (mul_nonneg hnk hnt1) hn0.le
      have ht0 : 0 ≤ t := by linarith
      calc (n - k) * (t * (n - k) * (n - k - 1)) = t * ((n - k) * ((n - k) * (n - k - 1))) := by ring
        _ ≤ t * (n * (n * n)) := mul_le_mul_of_nonneg_left hr ht0
        _ = t * (n * n) / 2 * (2 * n) := by ring
    calc (n - k) * (ε * (t * (n - k) * (n - k - 1) / (2 * n)))
        = ε * ((n - k) * (t * (n - k) * (n - k - 1) / (2 * n))) := by ring
      _ ≤ ε * (t * (n * n) / 2) := mul_le_mul_of_nonneg_left h1 hεpos.le
      _ = _ := by ring
  -- (4) the deficit sum
  set C1 : ℝ := 2 * t * k + 10 * (k * k) * (k * k) + k * k * cg + (9 + k * k) * (2 * (k * k) * t) +
    t * k ^ 3 with hC1
  have hdef : Sa - SP ≤ N * (ε * t * (n * n) / 2 + C1 * n) := by
    have hn1 : 1 ≤ n := by linarith
    have ht0 : 0 ≤ t := by linarith
    have hk0 : 0 ≤ k := by linarith
    have hk3 : 0 ≤ t * k ^ 3 := by positivity
    have e1 : N * (n - k) * ((1 - ε) * Q) = N * ((n - k) * Q) - N * ((n - k) * (ε * Q)) := by ring
    have hA := mul_le_mul_of_nonneg_left hpoly hN
    have hB := mul_le_mul_of_nonneg_left hεQ hN
    have hC : (9 * n + n * (k * k)) * SAl ≤ (9 * n + n * (k * k)) * (2 * N * (k * k) * t) :=
      mul_le_mul_of_nonneg_left hSA (by positivity)
    have hD3 : N * (t * k ^ 3) ≤ N * (t * k ^ 3 * n) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hk3 hn1) hN
    rw [hSa, hC1]
    linarith [hSPlow, hGm, e1, hA, hB, hC, hD3]
  -- (5) conclude
  have hKpos : 0 < Kα := by
    have ht0 : 0 < t := by linarith
    have hk0 : 0 < k := by linarith
    have : 0 < 16 * t * (k * k) := by positivity
    linarith
  have hCL : C1 * L ≤ n / 128 := by rw [hC1]; linarith
  have hDK : 2 * (k * k) * t ≤ Kα / 8 := by linarith
  have hnn : 0 < n * n * Kα := by positivity
  have h2 : L * Kα * (N * (ε * t * (n * n) / 2 + C1 * n)) + n * n * (2 * N * (k * k) * t) ≤
      (N / 5) * (n * n * Kα) := by
    have e1 : L * Kα * (N * (ε * t * (n * n) / 2 + C1 * n)) =
        N * Kα * (n * n) * ((ε * t * L) / 2) + N * Kα * n * (C1 * L) := by ring
    rw [e1, hεt]
    have e2 : N * Kα * n * (C1 * L) ≤ N * Kα * n * (n / 128) :=
      mul_le_mul_of_nonneg_left hCL (by positivity)
    have e3 : n * n * (2 * N * (k * k) * t) ≤ n * n * N * (Kα / 8) := by
      have := mul_le_mul_of_nonneg_left hDK (by positivity : (0 : ℝ) ≤ n * n * N)
      linarith
    have e4 : 0 ≤ N * Kα * (n * n) := by positivity
    linarith
  have h1 : cnt * (n * n * Kα) ≤ L * Kα * (N * (ε * t * (n * n) / 2 + C1 * n)) +
      n * n * (2 * N * (k * k) * t) := by
    have hLK : 0 ≤ L * Kα := by positivity
    have := add_le_add (mul_le_mul_of_nonneg_left hdef hLK)
      (mul_le_mul_of_nonneg_left hSA (by positivity : (0 : ℝ) ≤ n * n))
    linarith
  have h4 := le_of_mul_le_mul_right (h1.trans h2) hnn
  linarith

/-- The real arithmetic behind the Markov bound. -/
lemma markov_arith {n t L Kα N k D B0c Gc SAl SGm Sa SP cnt : ℕ} (ht : 4 ≤ t) (hL1 : 1 ≤ L)
    (hKα : 16 * t * D ≤ Kα) (hn4 : 4 * t ≤ n)
    (hnC : 128 * (2 * t * k + 10 * D * D + D * cG t + (9 + D) * (2 * D * t) + t * k ^ 3) * L ≤ n)
    (hD : D = (t - 2) * (t - 2)) (hk : k = t - 2)
    (hB0big : n - k ≤ B0c) (hSPa : SP ≤ Sa)
    (hSa : Sa = N * (t * n.choose 2) + SGm + (9 * n + n * D) * SAl + N * (10 * (n * D * D)))
    (hAl : SAl * (n - 2 * t) ≤ N * (n * D) * t) (hGm : SGm ≤ N * (n * D) * cG t)
    (hP : N * B0c * (Gc * t.choose 2) ≤ SP * n.choose k)
    (hbin : 2 * n * (t.choose 2 * (n - 1).choose (t - 1)) =
      t * (n - k) * (n - k - 1) * n.choose k)
    (hCnk : 0 < n.choose k)
    (hG : (1 - 1 / (64 * t * L : ℝ)) * (((n - 1).choose (t - 1) : ℕ) : ℝ) ≤ (Gc : ℝ))
    (hcnt : cnt * (n * n * Kα) ≤ L * Kα * (Sa - SP) + n * n * SAl) :
    5 * cnt ≤ N := by
  subst hD hk
  have ht2 : 2 ≤ t := by omega
  have hk2 : ((t - 2 : ℕ) : ℝ) = (t : ℝ) - 2 := by rw [Nat.cast_sub ht2]; norm_num
  have hn2t : ((n - 2 * t : ℕ) : ℝ) = n - 2 * t := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hnk : ((n - (t - 2) : ℕ) : ℝ) = n - ((t : ℝ) - 2) := by rw [Nat.cast_sub (by omega), hk2]
  have hnk1 : ((n - (t - 2) - 1 : ℕ) : ℝ) = n - ((t : ℝ) - 2) - 1 := by
    rw [Nat.cast_sub (by omega), hnk]; norm_num
  have hsub : ((Sa - SP : ℕ) : ℝ) = (Sa : ℝ) - SP := Nat.cast_sub hSPa
  have r1 : (cnt : ℝ) * (n * n * Kα) ≤ L * Kα * ((Sa - SP : ℕ) : ℝ) + n * n * SAl := by
    exact_mod_cast hcnt
  have r2 : ((16 * t * ((t - 2) * (t - 2)) : ℕ) : ℝ) ≤ Kα := by exact_mod_cast hKα
  have r3 : ((128 * (2 * t * (t - 2) + 10 * ((t - 2) * (t - 2)) * ((t - 2) * (t - 2)) +
      (t - 2) * (t - 2) * cG t + (9 + (t - 2) * (t - 2)) * (2 * ((t - 2) * (t - 2)) * t) +
      t * (t - 2) ^ 3) * L : ℕ) : ℝ) ≤ n := by exact_mod_cast hnC
  have r4 : (Sa : ℝ) = ((N * (t * n.choose 2) + SGm + (9 * n + n * ((t - 2) * (t - 2))) * SAl +
      N * (10 * (n * ((t - 2) * (t - 2)) * ((t - 2) * (t - 2)))) : ℕ) : ℝ) := by
    exact_mod_cast hSa
  have r5 : ((SAl * (n - 2 * t) : ℕ) : ℝ) ≤ ((N * (n * ((t - 2) * (t - 2))) * t : ℕ) : ℝ) := by
    exact_mod_cast hAl
  have r6 : (SGm : ℝ) ≤ ((N * (n * ((t - 2) * (t - 2))) * cG t : ℕ) : ℝ) := by exact_mod_cast hGm
  have r7 : ((N * B0c * (Gc * t.choose 2) : ℕ) : ℝ) ≤ ((SP * n.choose (t - 2) : ℕ) : ℝ) := by
    exact_mod_cast hP
  have r8 : ((2 * n * (t.choose 2 * (n - 1).choose (t - 1)) : ℕ) : ℝ) =
      ((t * (n - (t - 2)) * (n - (t - 2) - 1) * n.choose (t - 2) : ℕ) : ℝ) := by
    exact_mod_cast hbin
  have r9 : ((n - (t - 2) : ℕ) : ℝ) ≤ B0c := by exact_mod_cast hB0big
  have r10 : (0 : ℝ) < (n.choose (t - 2) : ℕ) := by exact_mod_cast hCnk
  push_cast at r2 r3 r4 r5 r6 r7 r8
  rw [hsub] at r1
  rw [hk2] at r2 r3 r4 r5 r6
  rw [hn2t] at r5
  rw [hnk, hnk1] at r8
  rw [hnk] at r9
  rw [Nat.cast_choose_two] at r4
  have := markov_real (n := n) (t := t) (L := L) (Kα := Kα) (N := N) (B0c := B0c) (Gc := Gc)
    (SAl := SAl) (SGm := SGm) (Sa := Sa) (SP := SP) (cnt := cnt) (c2t := (t.choose 2 : ℕ))
    (cn1 := ((n - 1).choose (t - 1) : ℕ)) (cnk := (n.choose (t - 2) : ℕ)) (cg := cG t)
    (by exact_mod_cast ht) (by exact_mod_cast hL1) (by exact_mod_cast hn4) (by positivity)
    (by positivity) (by positivity) (by positivity) r10 (by positivity) (by positivity)
    (by positivity) r2 r3 r9 r4 r5 r6 r7 r8 hG r1
  exact_mod_cast this

open scoped Classical in
theorem bad_count {t : ℕ} (ht : 4 ≤ t) {G : Finset (Finset (Fin n))} (hGt : ∀ E ∈ G, E.card = t)
    (hR : ¬ G.HasRepeatedDisjointUnion) (hL : LocStar t G) (h0 : Fin n) {L Kα : ℕ}
    (hL1 : 1 ≤ L) (hKα : 16 * t * ((t - 2) * (t - 2)) ≤ Kα)
    {B0 : Finset (Finset (Fin n))} (hB0 : ∀ A ∈ B0, A.card = t - 2)
    (hcol : ∃ col : ↥B0 → Fin (t - 2), ∀ A A' : ↥B0, col A = col A' → A = A' ∨ Disjoint A.1 A'.1)
    (hB0n : B0.card ≤ n) (hB0big : n - (t - 2) ≤ B0.card) (hB0ne : B0.Nonempty)
    (hn4 : 4 * t ≤ n)
    (hnC : 128 * (2 * t * (t - 2) + 10 * ((t - 2) * (t - 2)) * ((t - 2) * (t - 2)) +
      (t - 2) * (t - 2) * cG t + (9 + (t - 2) * (t - 2)) * (2 * ((t - 2) * (t - 2)) * t) +
      t * (t - 2) ^ 3) * L ≤ n)
    (hG : (1 - 1 / (64 * t * L : ℝ)) * (((n - 1).choose (t - 1) : ℕ) : ℝ) ≤ (G.card : ℝ)) :
    5 * ((univ : Finset (Equiv.Perm (Fin n))).filter (fun σ =>
      n * n < L * dQ G h0 t (imgB σ B0) ∨ Kα < (alphaO (cmp (imgB σ B0)) (Hc G h0 (imgB σ B0))).card)).card ≤
      Fintype.card (Equiv.Perm (Fin n)) := by
  set N := Fintype.card (Equiv.Perm (Fin n)) with hN
  set D := (t - 2) * (t - 2) with hD
  set k := t - 2 with hk
  set X : Equiv.Perm (Fin n) → Finset (Finset (Fin n)) := fun σ => imgB σ B0 with hX
  set Al : Equiv.Perm (Fin n) → ℕ := fun σ => (alphaO (cmp (X σ)) (Hc G h0 (X σ))).card with hAl
  set Gm : Equiv.Perm (Fin n) → ℕ := fun σ => ∑ p ∈ CPs (X σ), gam G h0 p.1 p.2 with hGm
  set P : Equiv.Perm (Fin n) → ℕ := fun σ => (proj G (X σ)).card with hP
  -- every placed block satisfies `P ≤ a`
  have hXprops : ∀ σ, (∀ A ∈ X σ, A.card = t - 2) ∧
      (∃ col : ↥(X σ) → Fin (t - 2), ∀ A A' : ↥(X σ), col A = col A' → A = A' ∨ Disjoint A.1 A'.1) ∧
      (X σ).card ≤ n ∧ (X σ).Nonempty := by
    intro σ
    refine ⟨imgB_mem_card σ hB0, imgB_col σ hcol, by rw [imgB_card]; exact hB0n, ?_⟩
    obtain ⟨A, hA⟩ := hB0ne
    exact ⟨img σ A, mem_image_of_mem _ hA⟩
  have hPa : ∀ σ, P σ ≤ aQ G h0 t (X σ) := by
    intro σ
    obtain ⟨h1, h2, h3, ⟨A, hA⟩⟩ := hXprops σ
    exact block_proj_le ht hR hL h0 h1 h2 h3 ⟨A, hA⟩
  -- per-σ Markov
  have hbad : ((univ : Finset (Equiv.Perm (Fin n))).filter (fun σ =>
      n * n < L * dQ G h0 t (X σ) ∨ Kα < Al σ)).card * (n * n * Kα) ≤
      L * Kα * ∑ σ, dQ G h0 t (X σ) + n * n * ∑ σ, Al σ := by
    rw [card_eq_sum_ones, sum_mul, sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro σ _
    split_ifs with h
    · rw [one_mul]
      rcases h with h | h
      · have : n * n * Kα ≤ L * dQ G h0 t (X σ) * Kα := Nat.mul_le_mul_right _ h.le
        rw [show L * dQ G h0 t (X σ) * Kα = L * Kα * dQ G h0 t (X σ) by ring] at this
        exact le_trans this (Nat.le_add_right _ _)
      · have : n * n * Kα ≤ n * n * Al σ := Nat.mul_le_mul_left _ h.le
        exact le_trans this (Nat.le_add_left _ _)
    · positivity
  -- averages
  have hCP : (CPs B0).card ≤ n * D := (CPs_card_le ht hB0 hcol).trans (Nat.mul_le_mul_right _ hB0n)
  have hAlsum : (∑ σ, Al σ) * (n - 2 * t) ≤ N * (n * D) * t :=
    (avg_alpha h0 hB0).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hCP))
  have hGmsum : ∑ σ, Gm σ ≤ N * (n * D) * cG t :=
    (avg_gam ht hGt hR h0 hn4 hB0).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hCP))
  have hPsum := avg_proj ht hGt hB0
  -- the sum of the deficits
  have hSd : ∑ σ, dQ G h0 t (X σ) = ∑ σ, aQ G h0 t (X σ) - ∑ σ, P σ :=
    sum_tsub_distrib _ (fun σ _ => hPa σ)
  have hpt : ∀ σ, aQ G h0 t (X σ) = t * n.choose 2 + Gm σ +
      (9 * (n * Al σ) + 10 * (n * D * D) + n * (D * Al σ)) := fun σ => rfl
  have hSa : ∑ σ, aQ G h0 t (X σ) = N * (t * n.choose 2) + ∑ σ, Gm σ +
      (9 * n + n * D) * ∑ σ, Al σ + N * (10 * (n * D * D)) := by
    rw [sum_congr rfl (fun σ _ => hpt σ)]
    simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← hN]
    rw [← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum]
    ring
  have hSPa : ∑ σ, P σ ≤ ∑ σ, aQ G h0 t (X σ) := sum_le_sum (fun σ _ => hPa σ)
  have hbin := binom_identity n t (by omega) (by omega)
  have hnk : n - t + 2 = n - k := by omega
  have hnk1 : n - t + 1 = n - k - 1 := by omega
  rw [hnk, hnk1] at hbin
  have hCnk : 0 < n.choose k := Nat.choose_pos (by omega)
  have hG' : (1 - 1 / (64 * t * L : ℝ)) * (((n - 1).choose (t - 1) : ℕ) : ℝ) ≤ (G.card : ℝ) := hG
  show 5 * ((univ : Finset (Equiv.Perm (Fin n))).filter (fun σ =>
    n * n < L * dQ G h0 t (X σ) ∨ Kα < Al σ)).card ≤ N
  have hD' : D = (t - 2) * (t - 2) := by rw [hD, hk]
  have hPsum' : N * B0.card * (G.card * t.choose 2) ≤ (∑ σ, P σ) * n.choose k := by
    rw [hk]; exact hPsum
  have hbin' : 2 * n * (t.choose 2 * (n - 1).choose (t - 1)) =
      t * (n - k) * (n - k - 1) * n.choose k := by rw [hk]; rw [hk] at hbin; exact hbin
  clear_value N D k X Al Gm P
  exact markov_arith ht hL1 hKα hn4 hnC hD' hk hB0big hSPa hSa hAlsum hGmsum hPsum' hbin' hCnk hG'
    (hSd ▸ hbad)


/-! ## Final assembly helpers -/

lemma exists_few_bad {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] (P : α → β → Prop)
    [∀ a b, Decidable (P a b)]
    (h : ∀ b, 5 * (univ.filter (fun a => P a b)).card ≤ Fintype.card α) :
    ∃ a, 5 * (univ.filter (fun b => P a b)).card ≤ Fintype.card β := by
  classical
  by_contra hcon
  push Not at hcon
  have h1 : ∑ _a : α, Fintype.card β < ∑ a : α, 5 * (univ.filter (fun b => P a b)).card :=
    sum_lt_sum_of_nonempty univ_nonempty (fun a _ => hcon a)
  have h2 : ∑ a : α, (univ.filter (fun b => P a b)).card =
      ∑ b : β, (univ.filter (fun a => P a b)).card := by
    simp only [card_eq_sum_ones, sum_filter]; exact sum_comm
  have h3 : ∑ b : β, 5 * (univ.filter (fun a => P a b)).card ≤ ∑ _b : β, Fintype.card α :=
    sum_le_sum (fun b _ => h b)
  rw [← mul_sum, h2, mul_sum] at h1
  simp only [sum_const, card_univ, smul_eq_mul] at h1 h3
  have := lt_of_lt_of_le h1 h3
  rw [mul_comm] at this
  exact lt_irrefl _ this

open scoped Classical in
lemma card_meet_two (T1 : Finset (Fin n)) (k : ℕ) (hT1 : T1.card = k) :
    ((univ.powersetCard k).filter (fun T : Finset (Fin n) => 2 ≤ (T1 ∩ T).card)).card ≤
      k * k * n ^ (k - 2) := by
  have hsub : (univ.powersetCard k).filter (fun T : Finset (Fin n) => 2 ≤ (T1 ∩ T).card) ⊆
      T1.offDiag.biUnion (fun p => (univ.powersetCard k).filter
        (fun T : Finset (Fin n) => ({p.1, p.2} : Finset (Fin n)) ⊆ T)) := by
    intro T hT
    rw [mem_filter] at hT
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (by omega : 1 < (T1 ∩ T).card)
    rw [mem_inter] at ha hb
    rw [mem_biUnion]
    refine ⟨(a, b), mem_offDiag.2 ⟨ha.1, hb.1, hab⟩, mem_filter.2 ⟨hT.1, ?_⟩⟩
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha.2
    · exact hb.2
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ∑ p ∈ T1.offDiag, ((univ.powersetCard k).filter
          (fun T : Finset (Fin n) => ({p.1, p.2} : Finset (Fin n)) ⊆ T)).card := card_biUnion_le
    _ ≤ ∑ p ∈ T1.offDiag, n ^ (k - 2) := by
        apply sum_le_sum
        intro p hp
        have h2 : ({p.1, p.2} : Finset (Fin n)).card = 2 := card_pair (mem_offDiag.1 hp).2.2
        have := card_supersets_le' k ({p.1, p.2} : Finset (Fin n))
        rw [h2] at this
        convert this using 2
    _ ≤ k * k * n ^ (k - 2) := by
        rw [sum_const, smul_eq_mul, offDiag_card, hT1]
        exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

lemma many_blocks {n k q : ℕ} (hk : 2 ≤ k) (hq0 : 5 * k ^ 3 * (2 * k) ^ (k - 2) + 6 * k ≤ q)
    (hn : n ≤ 2 * k * q) : k * (5 * (k * k * n ^ (k - 2)) + 6) ≤ q ^ (k - 1) := by
  have h1 : n ^ (k - 2) ≤ (2 * k) ^ (k - 2) * q ^ (k - 2) := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hn _
  have h2 : 1 ≤ q ^ (k - 2) := Nat.one_le_pow _ _ (by omega)
  have h3 : q ^ (k - 1) = q * q ^ (k - 2) := by
    rw [← pow_succ']; congr 1; omega
  rw [h3]
  calc k * (5 * (k * k * n ^ (k - 2)) + 6)
      ≤ k * (5 * (k * k * ((2 * k) ^ (k - 2) * q ^ (k - 2))) + 6 * q ^ (k - 2)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1))
          (by omega))
    _ = (5 * k ^ 3 * (2 * k) ^ (k - 2) + 6 * k) * q ^ (k - 2) := by ring
    _ ≤ q * q ^ (k - 2) := Nat.mul_le_mul_right _ hq0

lemma sqrt_bound {M P n : ℕ} (h : M * M * P ≤ n) : M * Nat.sqrt (P * n ^ 3) ≤ n * n := by
  have hs := Nat.sqrt_le (P * n ^ 3)
  have : (M * Nat.sqrt (P * n ^ 3)) * (M * Nat.sqrt (P * n ^ 3)) ≤ (n * n) * (n * n) := by
    calc (M * Nat.sqrt (P * n ^ 3)) * (M * Nat.sqrt (P * n ^ 3))
        = M * M * (Nat.sqrt (P * n ^ 3) * Nat.sqrt (P * n ^ 3)) := by ring
      _ ≤ M * M * (P * n ^ 3) := Nat.mul_le_mul_left _ hs
      _ = (M * M * P) * n ^ 3 := by ring
      _ ≤ n * n ^ 3 := Nat.mul_le_mul_right _ h
      _ = (n * n) * (n * n) := by ring
  exact Nat.mul_self_le_mul_self_iff.1 this

lemma size_conds {n L δ s b : ℕ} (hL : 1000 ≤ L) (hδ : L * δ ≤ n * n) (hs : L * s ≤ n * n)
    (hn : L * (b + 1) + 40 * b + 100 ≤ n) :
    16 * (4 * δ + (s + 1) + b * n) + (n - 8) * b + 3 * (n - 8) ≤ (n - 8) * n ∧
    L * (4 * δ + (s + 1) + b * n) ≤ 6 * (n * n) := by
  have hδ' : 1000 * δ ≤ n * n := le_trans (Nat.mul_le_mul_right _ hL) hδ
  have hs' : 1000 * s ≤ n * n := le_trans (Nat.mul_le_mul_right _ hL) hs
  constructor
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    rw [Nat.add_sub_cancel]
    have hm : 40 * b + 92 ≤ m := by omega
    have e2 : 40 * b * m ≤ m * m := Nat.mul_le_mul_right _ (by omega)
    have e3 : 92 * m ≤ m * m := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  · have a1 : L * (b + 1) ≤ n := by omega
    have a2 : L * (b + 1) * n ≤ n * n := Nat.mul_le_mul_right _ a1
    have hn1 : 1 ≤ n := by omega
    have a3 : L * 1 ≤ L * n := Nat.mul_le_mul_left _ hn1
    nlinarith

end OMA_H2

open Finset OMA_DL OMA_H2 in
open scoped Classical in

set_option maxHeartbeats 800000 in
theorem OMA_Align.alignment_h2 : OMA_Stab.H2 := by
  intro t ht γ hγ
  have ht2 : 2 ≤ t - 2 := by omega
  have hk0 : 0 < t - 2 := by omega
  obtain ⟨L, hLdef⟩ : ∃ L : ℕ, L = ⌈1728 / γ⌉₊ + 1000 := ⟨_, rfl⟩
  have hL1000 : 1000 ≤ L := by omega
  have hL1 : 1 ≤ L := by omega
  have hLγ : 1728 / γ ≤ (L : ℝ) := by
    have := Nat.le_ceil (1728 / γ)
    rw [hLdef]; push_cast; linarith
  obtain ⟨Kα, hKαdef⟩ : ∃ Kα : ℕ, Kα = 16 * t * ((t - 2) * (t - 2)) := ⟨_, rfl⟩
  have hKα : 16 * t * ((t - 2) * (t - 2)) ≤ Kα := hKαdef.ge
  obtain ⟨j2, hj2⟩ : ∃ j2 : ℕ, j2 = Kα * cJ t := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = Kα * cJ t * (t - 2) := ⟨_, rfl⟩
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℕ, c0 = j2 * j2 + 2 + 2 * b := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = cJ t * (2 + cJ t) := ⟨_, rfl⟩
  obtain ⟨Cn, hCn⟩ : ∃ Cn : ℕ, Cn = 128 * (2 * t * (t - 2) + 10 * ((t - 2) * (t - 2)) * ((t - 2) * (t - 2)) +
      (t - 2) * (t - 2) * cG t + (9 + (t - 2) * (t - 2)) * (2 * ((t - 2) * (t - 2)) * t) +
      t * (t - 2) ^ 3) * L := ⟨_, rfl⟩
  obtain ⟨q0, hq0⟩ : ∃ q0 : ℕ, q0 = 5 * (t - 2) ^ 3 * (2 * (t - 2)) ^ (t - 2 - 2) + 6 * (t - 2) :=
    ⟨_, rfl⟩
  obtain ⟨N24, hN24⟩ : ∃ N24 : ℕ, N24 = 24 * (j2 * j2 + 2) := ⟨_, rfl⟩
  obtain ⟨NLP, hNLP⟩ : ∃ NLP : ℕ, NLP = L * L * P := ⟨_, rfl⟩
  obtain ⟨NLb, hNLb⟩ : ∃ NLb : ℕ, NLb = L * (b + 1) := ⟨_, rfl⟩
  obtain ⟨Nq, hNq⟩ : ∃ Nq : ℕ, Nq = (t - 2) * (q0 + 1) := ⟨_, rfl⟩
  refine ⟨1 / (64 * t * L : ℝ), by positivity, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨4 * t + Cn + N24 + NLP + NLb + 40 * b + 100 + Nq + ⌈4 * (c0 : ℝ) / γ⌉₊ + 2 * c0 + 1,
    fun n hn => ?_⟩
  intro G hGu hR hG hLS
  have hGt : ∀ E ∈ G, E.card = t := fun E hE => hGu E hE
  have hL : LocStar t G := hLS
  have hn4 : 4 * t ≤ n := by omega
  have hnC : 128 * (2 * t * (t - 2) + 10 * ((t - 2) * (t - 2)) * ((t - 2) * (t - 2)) +
      (t - 2) * (t - 2) * cG t + (9 + (t - 2) * (t - 2)) * (2 * ((t - 2) * (t - 2)) * t) +
      t * (t - 2) ^ 3) * L ≤ n := by rw [← hCn]; omega
  have hn24 : 24 * ((Kα * cJ t) * (Kα * cJ t) + 2) ≤ n := by rw [← hj2, ← hN24]; omega
  have hnLP : L * L * P ≤ n := by rw [← hNLP]; omega
  have hnLb : L * (b + 1) + 40 * b + 100 ≤ n := by rw [← hNLb]; omega
  have hn16 : 16 ≤ n := by omega
  have hb4 : 4 * (b + 1) ≤ n := by
    have : 1000 * (b + 1) ≤ L * (b + 1) := Nat.mul_le_mul_right _ hL1000
    omega
  have hnc0 : 2 * c0 + 1 ≤ n := by omega
  have hnγ : 4 * (c0 : ℝ) ≤ γ * n := by
    have h1 := Nat.le_ceil (4 * (c0 : ℝ) / γ)
    have h2 : (⌈4 * (c0 : ℝ) / γ⌉₊ : ℝ) ≤ n := by exact_mod_cast (by omega : ⌈4 * (c0 : ℝ) / γ⌉₊ ≤ n)
    rw [div_le_iff₀ hγ] at h1
    nlinarith
  have hn0 : 0 < n := by omega
  -- blocks
  set q := n / (t - 2) with hqdef
  have hqq0 : q0 ≤ q := by
    rw [hqdef, Nat.le_div_iff_mul_le hk0]
    have : (t - 2) * (q0 + 1) ≤ n := by rw [← hNq]; omega
    nlinarith
  have hq : 0 < q := by omega
  have hkq : (t - 2) * q ≤ n := Nat.mul_div_le n (t - 2)
  have hnlt : n < (t - 2) * (q + 1) := by
    have := Nat.lt_mul_div_succ n hk0
    rw [hqdef]; linarith
  have hn2kq : n ≤ 2 * (t - 2) * q := by
    have h1 : t - 2 ≤ (t - 2) * q := Nat.le_mul_of_pos_right _ hq
    have h2 : n < (t - 2) * q + (t - 2) := by rw [mul_add, mul_one] at hnlt; exact hnlt
    have e : 2 * (t - 2) * q = (t - 2) * q + (t - 2) * q := by ring
    omega
  have hB0big : n - (t - 2) ≤ (t - 2) * q := by
    have : n < (t - 2) * q + (t - 2) := by rw [mul_add, mul_one] at hnlt; exact hnlt
    omega
  set M := (Reps hk0 hq).card / (t - 2) with hM
  obtain ⟨Zb, hZb⟩ : ∃ Zb : ℕ, Zb = (t - 2) * (t - 2) * n ^ (t - 2 - 2) := ⟨_, rfl⟩
  have hMbig : 5 * Zb + 6 ≤ M := by
    have h1 := many_blocks ht2 (hq0 ▸ hqq0) hn2kq
    have h2 := reps_card_ge hk0 hq
    have h3 := Nat.div_add_mod (Reps hk0 hq).card (t - 2)
    have h4 := Nat.mod_lt (Reps hk0 hq).card hk0
    rw [← hZb] at h1
    rw [← hM] at h3
    by_contra hcon
    push Not at hcon
    have : (t - 2) * M + (t - 2) ≤ (t - 2) * (5 * Zb + 6) := by
      rw [← mul_add_one]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  let h0 : Fin n := ⟨0, hn0⟩
  let XB : Equiv.Perm (Fin n) → Fin M → Finset (Finset (Fin n)) := fun σ β =>
    imgB σ (blk hkq hk0 hq β)
  let bad : Equiv.Perm (Fin n) → Fin M → Prop := fun σ β =>
    n * n < L * dQ G h0 t (XB σ β) ∨ Kα < (alphaO (cmp (XB σ β)) (Hc G h0 (XB σ β))).card
  have hblkne : ∀ β : Fin M, (blk hkq hk0 hq β).Nonempty := fun β =>
    card_pos.1 (by rw [blk_card]; positivity)
  have hbc : ∀ β, 5 * (univ.filter (fun σ => bad σ β)).card ≤ Fintype.card (Equiv.Perm (Fin n)) := by
    intro β
    exact bad_count ht hGt hR hL h0 hL1 hKα (B0 := blk hkq hk0 hq β) (fun A hA => blk_mem_card hA)
      (blk_col β) (by rw [blk_card]; exact hkq) (by rw [blk_card]; exact hB0big) (hblkne β) hn4 hnC hG
  obtain ⟨σ, hσ⟩ := exists_few_bad bad (h := hbc)
  rw [Fintype.card_fin] at hσ
  -- per-block outcome
  have hgood : ∀ β, ¬ bad σ β → ∃ S : Finset (Finset (Fin n)), ∃ W : Finset (Fin n),
      S ⊆ XB σ β ∧ (W.Nonempty → S.card = t - 2) ∧
      (∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → ∀ c, Ctr t G w w' c → ∀ T ∈ S, c ∈ T) ∧
      (n : ℝ) - W.card ≤ 432 * n / L + (c0 : ℝ) := by
    intro β hβ
    simp only [bad, not_or, not_lt] at hβ
    obtain ⟨hβ1, hβ2⟩ := hβ
    have hXm : ∀ A ∈ XB σ β, A.card = t - 2 := imgB_mem_card σ (fun A hA => blk_mem_card hA)
    have hXc := imgB_col σ (blk_col (hkq := hkq) (hk := hk0) (hq := hq) β)
    have hXn : (XB σ β).card ≤ n := by
      show (imgB σ (blk hkq hk0 hq β)).card ≤ n
      rw [imgB_card, blk_card]; exact hkq
    obtain ⟨A, hA⟩ := hblkne β
    have hδ' : aQ G h0 t (XB σ β) ≤ (proj G (XB σ β)).card + dQ G h0 t (XB σ β) := by
      unfold dQ; omega
    have hsq : L * Nat.sqrt (n * cJ t * (2 * (n * n) + n * cJ t * n)) ≤ n * n := by
      have e : n * cJ t * (2 * (n * n) + n * cJ t * n) = P * n ^ 3 := by rw [hP]; ring
      rw [e]; exact sqrt_bound hnLP
    obtain ⟨hV3, hMis⟩ := size_conds hL1000 hβ1 hsq hnLb
    rw [hb] at hV3 hMis
    obtain ⟨S, W, x, m, h1, h2, h3, h4, h5⟩ := block_cluster ht hR hL h0 hXm hXc hXn
      ⟨img σ A, mem_image_of_mem _ hA⟩ hβ2 (dQ G h0 t (XB σ β)) hδ' hn24 hV3
    refine ⟨S.map (Function.Embedding.subtype _), W, ?_, ?_, ?_, ?_⟩
    · intro T hT
      obtain ⟨T', _, rfl⟩ := mem_map.1 hT
      exact T'.2
    · intro hW; rw [card_map]; exact h1 hW
    · intro w hw w' hw' hne c hc T hT
      obtain ⟨T', hT', rfl⟩ := mem_map.1 hT
      exact h2 w hw w' hw' hne c hc T' hT'
    · have := W_bound hL1000 hn16 (hb ▸ hb4) hMis h3 h4 h5
      rw [hc0, ← hj2, ← hb] at *
      convert this using 3 <;> simp [hj2, hb]
  choose! Sf Wf hSX hSc hctr hWb using hgood
  -- good blocks
  set Good := (univ : Finset (Fin M)).filter (fun β => ¬ bad σ β) with hGood
  have hGoodc : 4 * M ≤ 5 * Good.card := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin M))) (fun β => bad σ β)
    rw [card_univ, Fintype.card_fin] at this
    have hσ' : 5 * ((univ : Finset (Fin M)).filter (fun β => bad σ β)).card ≤ M := by
      convert hσ using 4
    rw [hGood]
    omega
  have hGne : Good.Nonempty := card_pos.1 (by omega)
  obtain ⟨β1, hβ1⟩ := hGne
  have hβ1' : ¬ bad σ β1 := (mem_filter.1 hβ1).2
  -- the first block is nonempty in `W`
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have h432 : 432 * (n : ℝ) / L ≤ 432 * n / 1000 := by
    apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
    exact_mod_cast hL1000
  have hW1ne : (Wf β1).Nonempty := by
    rw [← card_pos]
    have h1 := hWb β1 hβ1'
    have h2 : (2 * c0 + 1 : ℝ) ≤ n := by exact_mod_cast hnc0
    have : (0 : ℝ) < (Wf β1).card := by nlinarith
    exact_mod_cast this
  have hS1c := hSc β1 hβ1' hW1ne
  obtain ⟨T1, hT1⟩ : (Sf β1).Nonempty := card_pos.1 (by omega)
  have hT1c : T1.card = t - 2 := imgB_mem_card σ (fun A hA => blk_mem_card hA) T1 (hSX β1 hβ1' hT1)
  let I : Fin M → Finset (Fin n) := fun β => univ.filter (fun c => ∀ T ∈ Sf β, c ∈ T)
  set Z := Good.filter (fun β => (Wf β).Nonempty ∧ 2 ≤ (I β1 ∩ I β).card) with hZ
  have hZc : Z.card ≤ Zb := by
    have hex : ∀ β ∈ Z, ∃ T ∈ Sf β, True := by
      intro β hβ
      rw [mem_filter] at hβ
      have hg : ¬ bad σ β := (mem_filter.1 hβ.1).2
      have := hSc β hg hβ.2.1
      obtain ⟨T, hT⟩ := card_pos.1 (by omega : 0 < (Sf β).card)
      exact ⟨T, hT, trivial⟩
    choose! Tf hTf _ using hex
    rw [hZb]
    refine le_trans ?_ (card_meet_two T1 (t - 2) hT1c)
    apply card_le_card_of_injOn Tf
    · intro β hβ
      have hβ' := hβ
      rw [mem_coe, mem_filter] at hβ'
      have hg : ¬ bad σ β := (mem_filter.1 hβ'.1).2
      have hTX := hSX β hg (hTf β hβ)
      rw [mem_coe, mem_filter, mem_powersetCard]
      refine ⟨⟨subset_univ _, imgB_mem_card σ (fun A hA => blk_mem_card hA) _ hTX⟩, ?_⟩
      refine le_trans hβ'.2.2 (card_le_card ?_)
      intro c hc
      rw [mem_inter] at hc ⊢
      exact ⟨(mem_filter.1 hc.1).2 T1 hT1, (mem_filter.1 hc.2).2 _ (hTf β hβ)⟩
    · intro β hβ β' hβ' heq
      by_contra hne
      have hd := imgB_disjoint σ (blk_disjoint (hkq := hkq) (hk := hk0) (hq := hq) hne)
      have hg : ¬ bad σ β := (mem_filter.1 (mem_filter.1 hβ).1).2
      have hg' : ¬ bad σ β' := (mem_filter.1 (mem_filter.1 hβ').1).2
      have a1 := hSX β hg (hTf β hβ)
      have a2 := hSX β' hg' (hTf β' hβ')
      rw [heq] at a1
      exact disjoint_left.1 hd a1 a2
  obtain ⟨β2, hβ2G, hβ2Z⟩ : ∃ β2 ∈ Good, β2 ∉ Z := by
    by_contra hcon
    push Not at hcon
    have : Good ⊆ Z := fun β hβ => hcon β hβ
    have := card_le_card this
    omega
  have hβ2' : ¬ bad σ β2 := (mem_filter.1 hβ2G).2
  -- the centre and the final set
  refine ⟨if h : (I β1 ∩ I β2).Nonempty then h.choose else h0, Wf β1 ∩ Wf β2, ?_, ?_⟩
  · have h1 := hWb β1 hβ1'
    have h2 := hWb β2 hβ2'
    have hu : (Wf β1 ∪ Wf β2).card ≤ n := by
      have := card_le_univ (Wf β1 ∪ Wf β2); rwa [Fintype.card_fin] at this
    have hui := card_union_add_card_inter (Wf β1) (Wf β2)
    have hR1 : ((Wf β1).card : ℝ) + (Wf β2).card ≤ n + (Wf β1 ∩ Wf β2).card := by
      exact_mod_cast (by omega : (Wf β1).card + (Wf β2).card ≤ n + (Wf β1 ∩ Wf β2).card)
    have hLg : 864 * (n : ℝ) / L ≤ γ * n / 2 := by
      rw [div_le_iff₀ hLpos]
      rw [div_le_iff₀ hγ] at hLγ
      have : (0 : ℝ) ≤ n := by positivity
      nlinarith
    have e : 432 * (n : ℝ) / L + 432 * n / L = 864 * n / L := by ring
    linarith
  · intro x hx y hy hxy
    rw [mem_inter] at hx hy
    obtain ⟨c, hc⟩ := hL x y hxy
    have hc1 : c ∈ I β1 := mem_filter.2 ⟨mem_univ _, hctr β1 hβ1' x hx.1 y hy.1 hxy c hc⟩
    have hc2 : c ∈ I β2 := mem_filter.2 ⟨mem_univ _, hctr β2 hβ2' x hx.2 y hy.2 hxy c hc⟩
    have hne : (I β1 ∩ I β2).Nonempty := ⟨c, mem_inter.2 ⟨hc1, hc2⟩⟩
    have hle : (I β1 ∩ I β2).card ≤ 1 := by
      by_contra h
      exact hβ2Z (mem_filter.2 ⟨hβ2G, ⟨x, hx.2⟩, by omega⟩)
    rw [dif_pos hne]
    have := card_le_one.1 hle c (mem_inter.2 ⟨hc1, hc2⟩) _ hne.choose_spec
    rw [← this]
    exact hc

end AlignSec

section DeficitSec

/-!
# Erdős 643: the quadratic deficit threshold

The proof follows Huang–Ma–Yang, arXiv:2609.37744, Section 3.2.
The auxiliary crude bound on induced hypergraphs uses a tripartite
specialization of the charge method in arXiv:2610.34038, Section 2,
together with rainbow coloring and coordinate-shift partitioning.

Credit: @justusklocke-cloud
-/

open Finset
open scoped BigOperators

namespace Erdos643CommonFiller

open scoped BigOperators

theorem forbidden_extensions {V : Type*} [DecidableEq V] {F : Finset (Finset V)}
    (hfree : ¬ F.HasRepeatedDisjointUnion) {v : V} {S T U X : Finset V}
    (hvS : v ∉ S) (hvT : v ∉ T) (hvU : v ∉ U) (hT : T.Nonempty)
    (hST : Disjoint S T) (hSU : Disjoint S U) (hTU : Disjoint T U)
    (hXS : Disjoint X S) (hXT : Disjoint X T) (hXU : Disjoint X U)
    (hA : S ∪ T ∈ F) (hC : S ∪ U ∈ F) :
    ¬ (insert v (X ∪ U) ∈ F ∧ insert v (X ∪ T) ∈ F) := by
  rintro ⟨hB,hD⟩
  have hvA : v ∉ S ∪ T := by simp [hvS, hvT]
  have hvC : v ∉ S ∪ U := by simp [hvS, hvU]
  have hAB : Disjoint (S ∪ T) (insert v (X ∪ U)) := by
    simp [Finset.disjoint_insert_right, hvS, hvT, Finset.disjoint_union_left,
      Finset.disjoint_union_right, hXS.symm, hSU, hXT.symm, hTU]
  have hCD : Disjoint (S ∪ U) (insert v (X ∪ T)) := by
    simp [Finset.disjoint_insert_right, hvS, hvU, Finset.disjoint_union_left,
      Finset.disjoint_union_right, hXS.symm, hST, hXU.symm, hTU.symm]
  have heq : (S ∪ T) ∪ insert v (X ∪ U) = (S ∪ U) ∪ insert v (X ∪ T) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_insert]
    tauto
  obtain ⟨x, hx⟩ := hT
  have hxS : x ∉ S := fun h => Finset.disjoint_left.mp hST h hx
  have hxX : x ∉ X := fun h => Finset.disjoint_left.mp hXT h hx
  have hxU : x ∉ U := Finset.disjoint_left.mp hTU hx
  have hxv : x ≠ v := fun h => hvT (h ▸ hx)
  have hAC : S ∪ T ≠ S ∪ U := by
    intro h
    have hj : x ∈ S ∪ U := h ▸ Finset.mem_union_right S hx
    exact (Finset.mem_union.mp hj).elim hxS hxU
  have hBD : insert v (X ∪ U) ≠ insert v (X ∪ T) := by
    intro h
    have hj : x ∈ insert v (X ∪ U) := h.symm ▸
      Finset.mem_insert_of_mem (Finset.mem_union_right X hx)
    simp [hxv, hxX, hxU] at hj
  have off_ne_center {A B : Finset V} (hv : v ∉ A) : A ≠ insert v B := by
    intro h
    exact hv (h.symm ▸ Finset.mem_insert_self v B)
  exact hfree ⟨_, hA, _, hB, _, hC, _, hD, hAB, hCD, heq,
    off_ne_center hvA, off_ne_center hvC, hAC, off_ne_center hvA,
    (off_ne_center hvC).symm, hBD⟩

/-- The two sets of missing extensions cover every admissible filler. -/
theorem filler_count_le_missing {V : Type*} [DecidableEq V] {F : Finset (Finset V)}
    (hfree : ¬ F.HasRepeatedDisjointUnion) {v : V} {S T U Y : Finset V} (k : ℕ)
    (hvS : v ∉ S) (hvT : v ∉ T) (hvU : v ∉ U) (hT : T.Nonempty)
    (hST : Disjoint S T) (hSU : Disjoint S U) (hTU : Disjoint T U)
    (hYS : Disjoint Y S) (hYT : Disjoint Y T) (hYU : Disjoint Y U)
    (hA : S ∪ T ∈ F) (hC : S ∪ U ∈ F) :
    let P := Y.powersetCard k
    P.card ≤ (P.filter (fun X => insert v (X ∪ T) ∉ F)).card +
      (P.filter (fun X => insert v (X ∪ U) ∉ F)).card := by
  dsimp only
  let P := Y.powersetCard k
  let missT := P.filter (fun X => insert v (X ∪ T) ∉ F)
  let missU := P.filter (fun X => insert v (X ∪ U) ∉ F)
  have hcover : P ⊆ missT ∪ missU := by
    intro X hX
    have hXY := (Finset.mem_powersetCard.mp hX).1
    have hmiss := forbidden_extensions hfree hvS hvT hvU hT hST hSU hTU
      (hYS.mono_left hXY) (hYT.mono_left hXY) (hYU.mono_left hXY) hA hC
    by_cases hXT : insert v (X ∪ T) ∈ F
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hX, fun h => hmiss ⟨h, hXT⟩⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hX, hXT⟩)
  exact (Finset.card_le_card hcover).trans (Finset.card_union_le missT missU)

/-- Count incidences between exceptional small sets and missing star links. -/
theorem exceptional_card_bound {V : Type*} [DecidableEq V] {M Q : Finset (Finset V)}
    {r i b : ℕ} (hM : ∀ A ∈ M, A.card = r) (hQ : ∀ T ∈ Q, T.card = i)
    (hmiss : ∀ T ∈ Q, b ≤ 2 * (M.filter (fun A => T ⊆ A)).card) :
    Q.card * b ≤ 2 * M.card * r.choose i := by
  have hswap : (∑ T ∈ Q, (M.filter (fun A => T ⊆ A)).card) =
      ∑ A ∈ M, (Q.filter (fun T => T ⊆ A)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hbound (A : Finset V) (hA : A ∈ M) :
      (Q.filter (fun T => T ⊆ A)).card ≤ r.choose i := by
    calc
      (Q.filter (fun T => T ⊆ A)).card ≤ (A.powersetCard i).card := by
        apply Finset.card_le_card
        intro T hT
        obtain ⟨hTQ, hTA⟩ := Finset.mem_filter.mp hT
        exact Finset.mem_powersetCard.mpr ⟨hTA, hQ T hTQ⟩
      _ = r.choose i := by rw [Finset.card_powersetCard, hM A hA]
  calc
    Q.card * b = ∑ _ ∈ Q, b := by simp
    _ ≤ ∑ T ∈ Q, 2 * (M.filter (fun A => T ⊆ A)).card := Finset.sum_le_sum hmiss
    _ = 2 * ∑ A ∈ M, (Q.filter (fun T => T ⊆ A)).card := by rw [← Finset.mul_sum, hswap]
    _ ≤ 2 * ∑ _ ∈ M, r.choose i := Nat.mul_le_mul_left 2 (Finset.sum_le_sum hbound)
    _ = 2 * M.card * r.choose i := by simp [Nat.mul_assoc]

end Erdos643CommonFiller

namespace Erdos643MissingLinkMap

/-- Adjoining the fixed remainder `T` injects missing fillers into missing star
links containing `T`. -/
theorem missing_fillers_card_le {α : Type*} [Fintype α] [DecidableEq α]
    (F : Finset (Finset α)) {Y T : Finset α} {v : α} {k i r : ℕ}
    (hYT : Disjoint Y T) (hvY : v ∉ Y) (hvT : v ∉ T)
    (hT : T.card = i) (hki : k + i = r - 1) :
    let P := Y.powersetCard k
    let M := ((Finset.univ.erase v).powersetCard (r - 1)).filter fun A => insert v A ∉ F
    (P.filter fun X => insert v (X ∪ T) ∉ F).card ≤ (M.filter fun A => T ⊆ A).card := by
  apply Finset.card_le_card_of_injOn (fun X => X ∪ T)
  · intro X hX
    obtain ⟨hXP, hmiss⟩ := Finset.mem_filter.mp hX
    obtain ⟨hXY, hXcard⟩ := Finset.mem_powersetCard.mp hXP
    have hvX : v ∉ X := fun h => hvY (hXY h)
    have hnot : v ∉ X ∪ T := by simp [hvX, hvT]
    have hsub : X ∪ T ⊆ Finset.univ.erase v := by
      intro x hx
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      rintro rfl
      exact hnot hx
    have hcard : (X ∪ T).card = r - 1 := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left hXY hYT), hXcard, hT, hki]
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩, hmiss⟩,
        Finset.subset_union_right⟩
  · intro X hX Z hZ heq
    have hXY := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hX).1).1
    have hZY := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hZ).1).1
    have hx : Disjoint X T := Finset.disjoint_of_subset_left hXY hYT
    have hz : Disjoint Z T := Finset.disjoint_of_subset_left hZY hYT
    exact Finset.disjoint_injOn_union_left T hx.symm hz.symm heq

end Erdos643MissingLinkMap

namespace Erdos643CommonFiller

/-- When two off-star edges have disjoint remainders, at least one remainder
has many missing star completions. -/
theorem disjoint_remainders_force_exceptional
    {V : Type*} [Fintype V] [DecidableEq V] {F : Finset (Finset V)} {v : V}
    {S T U : Finset V} {t i : ℕ} (hi : 1 ≤ i) (hit : i ≤ t - 1)
    (hS : S.card = t - i) (hT : T.card = i) (hU : U.card = i)
    (hvS : v ∉ S) (hvT : v ∉ T) (hvU : v ∉ U)
    (hST : Disjoint S T) (hSU : Disjoint S U) (hTU : Disjoint T U)
    (hfree : ¬ F.HasRepeatedDisjointUnion) (hA : S ∪ T ∈ F) (hC : S ∪ U ∈ F) :
    let M := ((Finset.univ.erase v).powersetCard (t - 1)).filter (fun E => insert v E ∉ F)
    let B := (Fintype.card V - 2 * t).choose (t - 1 - i)
    B ≤ 2 * (M.filter (fun E => T ⊆ E)).card ∨
    B ≤ 2 * (M.filter (fun E => U ⊆ E)).card := by
  let M := ((Finset.univ.erase v).powersetCard (t - 1)).filter (fun E => insert v E ∉ F)
  let k := t - 1 - i
  let B := (Fintype.card V - 2 * t).choose k
  let D := insert v ((S ∪ T) ∪ U)
  let Y := Finset.univ \ D
  have hD : D.card ≤ 2 * t := by
    have h1 := Finset.card_insert_le v ((S ∪ T) ∪ U)
    have h2 := Finset.card_union_le (S ∪ T) U
    have h3 := Finset.card_union_le S T
    change (insert v ((S ∪ T) ∪ U)).card ≤ 2 * t
    omega
  have hY : Fintype.card V - 2 * t ≤ Y.card := by
    dsimp [Y]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    exact Nat.sub_le_sub_left hD _
  have hchoose : B ≤ (Y.powersetCard k).card := by
    rw [Finset.card_powersetCard]
    exact Nat.choose_le_choose k hY
  have hYdis : Disjoint Y ((S ∪ T) ∪ U) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_insert_of_mem hy)
  obtain ⟨hYST, hYU⟩ := Finset.disjoint_union_right.mp hYdis
  obtain ⟨hYS, hYT⟩ := Finset.disjoint_union_right.mp hYST
  have hvY : v ∉ Y := by
    intro hv
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_insert_self v _)
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hmissing := hchoose.trans (filler_count_le_missing hfree k hvS hvT hvU hTne hST hSU hTU
    hYS hYT hYU hA hC)
  have hmissT := Erdos643MissingLinkMap.missing_fillers_card_le (r := t) (k := k) F hYT hvY hvT hT (by dsimp [k]; omega)
  have hmissU := Erdos643MissingLinkMap.missing_fillers_card_le (r := t) (k := k) F hYU hvY hvU hU (by dsimp [k]; omega)
  have hsum := hmissing.trans (Nat.add_le_add hmissT hmissU)
  change B ≤ (M.filter (fun E => T ⊆ E)).card + (M.filter (fun E => U ⊆ E)).card at hsum
  change B ≤ 2 * (M.filter (fun E => T ⊆ E)).card ∨ B ≤ 2 * (M.filter (fun E => U ⊆ E)).card
  omega

end Erdos643CommonFiller

namespace Erdos643ExceptionalBounds

theorem incidence_to_exceptional_bound_sharp {n t i m q : ℕ} (ht : 4 ≤ t) (hn : 6 * t ≤ n)
    (hi : i ≤ t - 1)
    (hinc : q * (n - 2 * t).choose (t - 1 - i) ≤ 2 * m * (t - 1).choose i) :
    q * n ^ (t - 1 - i) ≤ t ^ (2 * t) * m := by
  let r := t - 1
  let k := r - i
  let b := (n - 2 * t).choose k
  change q * b ≤ 2 * m * r.choose i at hinc
  change q * n ^ k ≤ t ^ (2 * t) * m
  have hk : k ≤ r := Nat.sub_le _ _
  have hr : r ≤ t := Nat.sub_le _ _
  have hbase : n ≤ 2 * ((n - 2 * t) + 1 - k) := by omega
  have hfac : ((n - 2 * t) + 1 - k) ^ k ≤ k.factorial * b := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.pow_sub_le_descFactorial _ _
  have hpowers : n ^ k ≤ 2 ^ k * (k.factorial * b) := by
    calc
      n ^ k ≤ (2 * ((n - 2 * t) + 1 - k)) ^ k := Nat.pow_le_pow_left hbase k
      _ = 2 ^ k * ((n - 2 * t) + 1 - k) ^ k := by rw [mul_pow]
      _ ≤ 2 ^ k * (k.factorial * b) := Nat.mul_le_mul_left _ hfac
  have htpos : 0 < t := by omega
  have htwo : 2 * 2 ^ k ≤ t ^ t := by
    calc
      2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ']
      _ ≤ t ^ (k + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ t ^ t := Nat.pow_le_pow_right htpos (by dsimp [r] at hk; omega)
  have hfact : k.factorial ≤ t ^ k :=
    (Nat.factorial_le_pow k).trans (Nat.pow_le_pow_left (hk.trans hr) _)
  have hchoose : r.choose i ≤ t ^ i :=
    (Nat.choose_le_pow r i).trans (Nat.pow_le_pow_left hr _)
  have hparts : k.factorial * r.choose i ≤ t ^ t := by
    have hsum : k + i = r := Nat.sub_add_cancel hi
    calc
      k.factorial * r.choose i ≤ t ^ k * t ^ i := Nat.mul_le_mul hfact hchoose
      _ = t ^ r := by rw [← pow_add, hsum]
      _ ≤ t ^ t := Nat.pow_le_pow_right htpos hr
  have hcoeff : (2 * 2 ^ k) * (k.factorial * r.choose i) ≤ t ^ (2 * t) := by
    calc
      _ ≤ t ^ t * t ^ t := Nat.mul_le_mul htwo hparts
      _ = _ := by rw [← pow_add, show t + t = 2 * t by omega]
  calc
    q * n ^ k ≤ q * (2 ^ k * (k.factorial * b)) := Nat.mul_le_mul_left q hpowers
    _ = (2 ^ k * k.factorial) * (q * b) := by ring
    _ ≤ (2 ^ k * k.factorial) * (2 * m * r.choose i) := Nat.mul_le_mul_left _ hinc
    _ = ((2 * 2 ^ k) * (k.factorial * r.choose i)) * m := by ring
    _ ≤ t ^ (2 * t) * m := Nat.mul_le_mul_right m hcoeff

theorem incidence_to_exceptional_bound {n t i m q : ℕ} (ht : 4 ≤ t) (hn : 6 * t ≤ n)
    (hi : i ≤ t - 1)
    (hinc : q * (n - 2 * t).choose (t - 1 - i) ≤ 2 * m * (t - 1).choose i) :
    q * n ^ (t - 1 - i) ≤ (4 * t ^ (2 * t)) * m :=
  (incidence_to_exceptional_bound_sharp ht hn hi hinc).trans
    (Nat.mul_le_mul_right m (Nat.le_mul_of_pos_left _ (by decide)))

end Erdos643ExceptionalBounds

namespace Erdos643StarLinks

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- All links of the prescribed size away from the star center. -/
def starLinks (v : V) (r : ℕ) : Finset (Finset V) :=
  (Finset.univ.erase v).powersetCard r

/-- Links whose corresponding edge at the center is absent. -/
def missingLinks (F : Finset (Finset V)) (v : V) (t : ℕ) : Finset (Finset V) :=
  (starLinks v (t - 1)).filter fun E => insert v E ∉ F

/-- Remainders with at least half as many missing completions as the guaranteed filler count. -/
def exceptional (F : Finset (Finset V)) (v : V) (t i : ℕ) : Finset (Finset V) :=
  (starLinks v i).filter fun T =>
    (Fintype.card V - 2 * t).choose (t - 1 - i) ≤
      2 * ((missingLinks F v t).filter fun E => T ⊆ E).card

theorem missing_uniform (F : Finset (Finset V)) (v : V) (t : ℕ) :
    (missingLinks F v t).IsUniform (t - 1) := by
  intro E hE
  exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hE).1).2

theorem exceptional_uniform (F : Finset (Finset V)) (v : V) (t i : ℕ) :
    (exceptional F v t i).IsUniform i := by
  intro E hE
  exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hE).1).2

theorem missing_card {F : Finset (Finset V)} {t : ℕ} (v : V) (hF : F.IsUniform t) :
    (missingLinks F v t).card =
      (Fintype.card V - 1).choose (t - 1) - (F.filter (fun E => v ∈ E)).card := by
  let L := starLinks v (t - 1)
  have hlcard : L.card = (Fintype.card V - 1).choose (t - 1) := by
    simp [L, starLinks, Finset.card_erase_of_mem (Finset.mem_univ v)]
  have hpresent : (L.filter (fun E => insert v E ∈ F)).card =
      (F.filter (fun E => v ∈ E)).card := by
    apply Finset.card_nbij' (insert v) (fun E => E.erase v)
    · intro E hE
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hE).2, Finset.mem_insert_self _ _⟩
    · intro E hE
      obtain ⟨hEF, hv⟩ := Finset.mem_filter.mp hE
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, by simpa [Finset.insert_erase hv] using hEF⟩
      · intro x hx
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩
      · rw [Finset.card_erase_of_mem hv, hF E hEF]
    · intro E hE
      have hs := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hE).1).1
      apply Finset.erase_insert
      intro hv
      exact (Finset.mem_erase.mp (hs hv)).1 rfl
    · intro E hE
      exact Finset.insert_erase (Finset.mem_filter.mp hE).2
  have hsplit := Finset.card_filter_add_card_filter_not (s := L) (fun E => insert v E ∈ F)
  rw [hpresent, hlcard] at hsplit
  change (L.filter (fun E => insert v E ∉ F)).card = _
  omega

theorem exceptional_full_eq_missing (F : Finset (Finset V)) (v : V) (t : ℕ) :
    exceptional F v t (t - 1) = missingLinks F v t := by
  ext T
  constructor
  · intro hT
    obtain ⟨hbase,hcount⟩ := Finset.mem_filter.mp hT
    have hpos : 0 < ((missingLinks F v t).filter (fun E => T ⊆ E)).card := by
      have hconst : (Fintype.card V - 2 * t).choose (t - 1 - (t - 1)) = 1 := by simp
      rw [hconst] at hcount
      omega
    obtain ⟨E,hE⟩ := Finset.card_pos.mp hpos
    obtain ⟨hEM,hTE⟩ := Finset.mem_filter.mp hE
    have heq : T = E := Finset.eq_of_subset_of_card_le hTE (by
      rw [missing_uniform F v t E hEM, (Finset.mem_powersetCard.mp hbase).2])
    exact heq ▸ hEM
  · intro hT
    have htL := (Finset.mem_filter.mp hT).1
    have hpos : 0 < ((missingLinks F v t).filter (fun E => T ⊆ E)).card :=
      Finset.card_pos.mpr ⟨T,Finset.mem_filter.mpr ⟨hT,Finset.Subset.refl _⟩⟩
    refine Finset.mem_filter.mpr ⟨htL, ?_⟩
    simp only [Nat.sub_self, Nat.choose_zero_right]
    omega

end Erdos643StarLinks

namespace Erdos643DeficitStructure

open Finset Erdos643StarLinks Erdos643CommonFiller

variable {V : Type*} [Fintype V] [DecidableEq V]

def exceptionalVertices (F : Finset (Finset V)) (v : V) (t : ℕ) : Finset V :=
  (Finset.univ.erase v).filter (fun u => {u} ∈ exceptional F v t 1)

theorem exceptional_vertices_card (F : Finset (Finset V)) (v : V) (t : ℕ) :
    (exceptionalVertices F v t).card = (exceptional F v t 1).card := by
  apply Finset.card_nbij (fun u : V => ({u} : Finset V))
  · intro u hu
    exact (Finset.mem_filter.mp hu).2
  · intro u _ w _ heq
    change ({u} : Finset V) = {w} at heq
    have hu : u ∈ ({w} : Finset V) := heq ▸ Finset.mem_singleton_self u
    exact Finset.mem_singleton.mp hu
  · intro T hT
    obtain ⟨u,rfl⟩ := Finset.card_eq_one.mp (exceptional_uniform F v t 1 T hT)
    have hsubset := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).1
    exact ⟨u, Finset.mem_filter.mpr ⟨hsubset (Finset.mem_singleton_self u), hT⟩, rfl⟩

theorem neighbor_count_outside_exceptional_le_one
    {F : Finset (Finset V)} {v : V} {t : ℕ} (ht : 2 ≤ t)
    (hfree : ¬ F.HasRepeatedDisjointUnion) {S : Finset V} (hS : S.card = t - 1) :
    let H := F.filter (fun E => v ∉ E)
    let U := exceptionalVertices F v t
    ((Finset.univ.filter (fun x => x ∉ S ∧ insert x S ∈ H)) \ U).card ≤ 1 := by
  let H := F.filter (fun E => v ∉ E)
  let U := exceptionalVertices F v t
  change ((Finset.univ.filter (fun x => x ∉ S ∧ insert x S ∈ H)) \ U).card ≤ 1
  apply Finset.card_le_one_iff.mpr
  intro x y hx hy
  by_contra hxy
  obtain ⟨hx,hxU⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hy,hyU⟩ := Finset.mem_sdiff.mp hy
  obtain ⟨hxS,hxH⟩ := (Finset.mem_filter.mp hx).2
  obtain ⟨hyS,hyH⟩ := (Finset.mem_filter.mp hy).2
  obtain ⟨hxF,hvxS⟩ := Finset.mem_filter.mp hxH
  obtain ⟨hyF,hvyS⟩ := Finset.mem_filter.mp hyH
  have hvS : v ∉ S := fun h => hvxS (Finset.mem_insert_of_mem h)
  have hxv : x ≠ v := fun h => hvxS (h ▸ Finset.mem_insert_self _ _)
  have hyv : y ≠ v := fun h => hvyS (h ▸ Finset.mem_insert_self _ _)
  have hxF' : S ∪ ({x} : Finset V) ∈ F := by simpa [Finset.union_comm] using hxF
  have hyF' : S ∪ ({y} : Finset V) ∈ F := by simpa [Finset.union_comm] using hyF
  have hQ := disjoint_remainders_force_exceptional (T := ({x} : Finset V))
    (U := ({y} : Finset V)) (i := 1) (by omega) (by omega) hS (by simp) (by simp)
    hvS (by simp [Ne.symm hxv]) (by simp [Ne.symm hyv])
    (Finset.disjoint_singleton_right.mpr hxS) (Finset.disjoint_singleton_right.mpr hyS)
    (Finset.disjoint_singleton.mpr hxy) hfree hxF' hyF'
  have exceptional_of_count {u : V} (hu : u ≠ v)
      (hcount : (Fintype.card V - 2 * t).choose (t - 1 - 1) ≤
        2 * ((missingLinks F v t).filter (fun E => ({u} : Finset V) ⊆ E)).card) :
      u ∈ U := by
    have hu' : u ∈ (Finset.univ : Finset V).erase v :=
      Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩
    refine Finset.mem_filter.mpr ⟨hu', Finset.mem_filter.mpr ⟨?_, hcount⟩⟩
    exact Finset.mem_powersetCard.mpr ⟨Finset.singleton_subset_iff.mpr hu', by simp⟩
  exact hQ.elim (fun h => hxU (exceptional_of_count hxv h)) (fun h => hyU (exceptional_of_count hyv h))

end Erdos643DeficitStructure


/- Passing from the numerical star deficit in Huang–Ma–Yang to the finite bound. -/

open Filter
open scoped Topology

namespace Erdos643DeficitBridge

theorem small_deficit_of_log_bound (c : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m : ℝ) ≤ (n : ℝ) * Real.log n →
      4 * c ^ 2 * m ≤ n ^ 2 := by
  have hlim : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa only [mul_one, one_mul, add_zero, pow_one] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
  have hnat := hlim.comp tendsto_natCast_atTop_atTop
  have hscaled : Tendsto
      (fun n : ℕ => (4 * (c : ℝ) ^ 2) * (Real.log n / (n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using hnat.const_mul (4 * (c : ℝ) ^ 2)
  have hlt : ∀ᶠ n : ℕ in atTop,
      (4 * (c : ℝ) ^ 2) * (Real.log n / (n : ℝ)) < 1 :=
    hscaled.eventually (Iio_mem_nhds zero_lt_one)
  filter_upwards [hlt, eventually_gt_atTop (0 : ℕ)] with n hn hnp m hm
  have hpos : (0 : ℝ) < n := by exact_mod_cast hnp
  have hnr : (4 * (c : ℝ) ^ 2) * Real.log n ≤ n := by
    rw [← mul_div_assoc] at hn
    simpa only [one_mul] using (div_lt_iff₀ hpos).mp hn |>.le
  have hreal : 4 * (c : ℝ) ^ 2 * (m : ℝ) ≤ (n : ℝ) ^ 2 := by
    calc
      _ ≤ (4 * (c : ℝ) ^ 2) * ((n : ℝ) * Real.log n) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      _ = (n : ℝ) * ((4 * (c : ℝ) ^ 2) * Real.log n) := by ring
      _ ≤ (n : ℝ) * n := mul_le_mul_of_nonneg_left hnr hpos.le
      _ = _ := by ring
  exact_mod_cast hreal

end Erdos643DeficitBridge


namespace Erdos643SmallDensity

theorem small_density_bounds {r : ℕ} (hr : 4 ≤ r) {C B : ℝ} (hC : 0 < C) (hB : 0 < B) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {n q m : ℝ}, 0 < n → 0 ≤ q → 0 ≤ m →
        q * n ^ (r - 2) ≤ C * m → m ≤ δ * n ^ (r - 1) →
        q ≤ n / (50 * (r : ℝ) ^ (4 * r + 3)) ∧ q ^ (r - 1) ≤ m / B := by
  let k := r - 2
  let A : ℝ := 50 * (r : ℝ) ^ (4 * r + 3)
  let δ : ℝ := min 1 (min (1 / (A * C)) (1 / (B * C ^ (k + 1))))
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hA : 0 < A := by dsimp [A]; positivity
  have hAC : 0 < A * C := mul_pos hA hC
  have hBC : 0 < B * C ^ (k + 1) := mul_pos hB (pow_pos hC _)
  have hδ : 0 < δ := by
    exact lt_min (by norm_num) (lt_min (one_div_pos.mpr hAC) (one_div_pos.mpr hBC))
  have hδone : δ ≤ 1 := min_le_left _ _
  have hδA : δ ≤ 1 / (A * C) := (min_le_right _ _).trans (min_le_left _ _)
  have hδB : δ ≤ 1 / (B * C ^ (k + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, hδ, ?_⟩
  intro n q m hn hq hm hqm hmd
  have hk : k ≠ 0 := by dsimp [k]; omega
  have hkr : k + 1 = r - 1 := by dsimp [k]; omega
  have hqlinear : q ≤ C * δ * n := by
    apply (mul_le_mul_iff_left₀ (pow_pos hn k)).mp
    calc
      q * n ^ k ≤ C * m := hqm
      _ ≤ C * (δ * n ^ (r - 1)) := mul_le_mul_of_nonneg_left hmd hC.le
      _ = (C * δ * n) * n ^ k := by rw [← hkr, pow_succ]; ring
  have hqpower : q ^ (k + 1) ≤ ((C * δ) ^ k * C) * m := by
    calc
      q ^ (k + 1) = q * q ^ k := pow_succ' _ _
      _ ≤ q * (C * δ * n) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hqlinear k) hq
      _ = (C * δ) ^ k * (q * n ^ k) := by rw [mul_pow]; ring
      _ ≤ (C * δ) ^ k * (C * m) :=
        mul_le_mul_of_nonneg_left hqm (pow_nonneg (mul_nonneg hC.le hδ.le) _)
      _ = ((C * δ) ^ k * C) * m := by ring
  have hcoefficient : ((C * δ) ^ k * C) * B ≤ 1 := by
    calc
      ((C * δ) ^ k * C) * B = δ ^ k * (B * C ^ (k + 1)) := by
        rw [mul_pow, pow_succ]
        ring
      _ ≤ δ * (B * C ^ (k + 1)) :=
        mul_le_mul_of_nonneg_right (pow_le_of_le_one hδ.le hδone hk) hBC.le
      _ ≤ 1 := (le_div_iff₀ hBC).mp hδB
  change q ≤ n / A ∧ q ^ (r - 1) ≤ m / B
  constructor
  · apply (le_div_iff₀ hA).mpr
    have hcoefficient' := (le_div_iff₀ hAC).mp hδA
    calc
      q * A ≤ (C * δ * n) * A := mul_le_mul_of_nonneg_right hqlinear hA.le
      _ = (δ * (A * C)) * n := by ring
      _ ≤ 1 * n := mul_le_mul_of_nonneg_right hcoefficient' hn.le
      _ = n := one_mul _
  · rw [← hkr]
    apply (le_div_iff₀ hB).mpr
    calc
      q ^ (k + 1) * B ≤ (((C * δ) ^ k * C) * m) * B :=
        mul_le_mul_of_nonneg_right hqpower hB.le
      _ = (((C * δ) ^ k * C) * B) * m := by ring
      _ ≤ 1 * m := mul_le_mul_of_nonneg_right hcoefficient hm
      _ = m := one_mul _

end Erdos643SmallDensity


namespace Erdos643DeficitApplication

open Filter
open Erdos643StarLinks Erdos643DeficitStructure
open Erdos643CommonFiller Erdos643ExceptionalBounds

/-- The specialization of Lemma 3.3 needed for the exact bound. -/
def StarDeficitEstimate (K : ℕ → ℕ) : Prop :=
  ∀ t : ℕ, 4 ≤ t → ∀ᶠ n : ℕ in atTop,
    ∀ F : Finset (Finset (Fin n)), F.IsUniform t → ¬ F.HasRepeatedDisjointUnion →
      ∀ (v : Fin n) (U : Finset (Fin n)), U ⊆ Finset.univ.erase v →
        let H := F.filter (fun E => v ∉ E)
        let m := (n - 1).choose (t - 1) - (F.filter (fun E => v ∈ E)).card
        (2 * t - 1) * m ≤ 2 * t * H.card →
        (U.card : ℝ) ≤ (n : ℝ) / (50 * (t : ℝ) ^ (4 * t + 3)) →
        (U.card : ℝ) ^ (t - 1) ≤ (m : ℝ) / ((3 * t * (1 + 2 * K t) : ℕ) : ℝ) →
        (∀ S : Finset (Fin n), S.card = t - 1 →
          ((Finset.univ.filter (fun x => x ∉ S ∧ insert x S ∈ H)) \ U).card ≤ 1) →
        (m : ℝ) ≤ (n : ℝ) * Real.log n

end Erdos643DeficitApplication


namespace Erdos643DeficitLinkDegree

open Finset Erdos643StarLinks Erdos643CommonFiller

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Remainders of size `i` that complete the fixed vertices to an off-star edge. -/
def offLinks (F : Finset (Finset V)) (v : V) (S : Finset V) (i : ℕ) :
    Finset (Finset V) :=
  (starLinks v i).filter fun T => Disjoint S T ∧ S ∪ T ∈ F ∧ v ∉ S ∪ T

/-- The largest number of ways to extend a set of size `t - i`. -/
def peak (F : Finset (Finset V)) (v : V) (t i : ℕ) : ℕ :=
  (starLinks v (t - i)).sup fun S => (offLinks F v S i).card

theorem mem_offLinks_iff {F : Finset (Finset V)} {v : V} {S T : Finset V} {i : ℕ} :
    T ∈ offLinks F v S i ↔
      T.card = i ∧ Disjoint S T ∧ S ∪ T ∈ F ∧ v ∉ S ∪ T := by
  simp only [offLinks, starLinks, Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨_, hcard⟩, h⟩
    exact ⟨hcard, h⟩
  · rintro ⟨hcard, hd, he, hv⟩
    have hsub : T ⊆ Finset.univ.erase v := by
      intro x hx
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      rintro rfl
      exact hv (Finset.mem_union_right _ hx)
    exact ⟨⟨hsub, hcard⟩, hd, he, hv⟩

theorem card_offLinks_le_peak {F : Finset (Finset V)} {v : V} {S : Finset V} {t i : ℕ}
    (hS : S.card = t - i) (hv : v ∉ S) :
    (offLinks F v S i).card ≤ peak F v t i := by
  unfold peak
  apply Finset.le_sup (f := fun T => (offLinks F v T i).card)
  exact Finset.mem_powersetCard.mpr ⟨fun x hx => Finset.mem_erase.mpr
    ⟨fun heq => hv (heq ▸ hx), Finset.mem_univ _⟩, hS⟩

theorem good_remainders_intersect {F : Finset (Finset V)} {v : V} {S T W : Finset V}
    {t i : ℕ} (hi : 1 ≤ i) (hit : i ≤ t - 1) (hS : S.card = t - i)
    (hfree : ¬ F.HasRepeatedDisjointUnion)
    (hT : T ∈ offLinks F v S i \ exceptional F v t i)
    (hW : W ∈ offLinks F v S i \ exceptional F v t i) :
    ¬ Disjoint T W := by
  intro hTW
  obtain ⟨hTmem, hTgood⟩ := Finset.mem_sdiff.mp hT
  obtain ⟨hWmem, hWgood⟩ := Finset.mem_sdiff.mp hW
  obtain ⟨hTc, hST, hTE, hvST⟩ := mem_offLinks_iff.mp hTmem
  obtain ⟨hWc, hSW, hWE, hvSW⟩ := mem_offLinks_iff.mp hWmem
  have hvS : v ∉ S := fun hv => hvST (Finset.mem_union_left _ hv)
  have hvT : v ∉ T := fun hv => hvST (Finset.mem_union_right _ hv)
  have hvW : v ∉ W := fun hv => hvSW (Finset.mem_union_right _ hv)
  rcases disjoint_remainders_force_exceptional hi hit hS hTc hWc hvS hvT hvW
    hST hSW hTW hfree hTE hWE with hbad | hbad
  · exact hTgood (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hTmem).1, hbad⟩)
  · exact hWgood (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hWmem).1, hbad⟩)

/-- Fixing one vertex of a remainder injects into a link of one lower order. -/
theorem card_remainders_containing_le_peak {F : Finset (Finset V)} {v x : V}
    {S : Finset V} {t i : ℕ}
    (hi : 1 ≤ i) (hit : i ≤ t) (hS : S.card = t - i) :
    ((offLinks F v S i).filter (fun T => x ∈ T)).card ≤ peak F v t (i - 1) := by
  let K := (offLinks F v S i).filter (fun T => x ∈ T)
  change K.card ≤ _
  by_cases hk : K.Nonempty
  · obtain ⟨T₀, hT₀⟩ := hk
    obtain ⟨hT₀m, hx₀⟩ := Finset.mem_filter.mp hT₀
    obtain ⟨_, hd₀, _, hv₀⟩ := mem_offLinks_iff.mp hT₀m
    have hxS : x ∉ S := fun h => Finset.disjoint_left.mp hd₀ h hx₀
    have hv : v ∉ insert x S := by
      intro hv
      refine hv₀ ?_
      rcases Finset.mem_insert.mp hv with heq | hvs
      · exact Finset.mem_union_right _ (heq.symm ▸ hx₀)
      · exact Finset.mem_union_left _ hvs
    have hcard : (insert x S).card = t - (i - 1) := by
      rw [Finset.card_insert_of_notMem hxS, hS]
      omega
    refine (Finset.card_le_card_of_injOn (fun T => T.erase x) ?_ ?_).trans
      (card_offLinks_le_peak (F := F) (v := v) hcard hv)
    · intro T hTk
      obtain ⟨hT, hx⟩ := Finset.mem_filter.mp hTk
      obtain ⟨hc, hd, he, hvE⟩ := mem_offLinks_iff.mp hT
      have hE : insert x S ∪ T.erase x = S ∪ T := by
        rw [Finset.insert_union, ← Finset.union_insert, Finset.insert_erase hx]
      exact mem_offLinks_iff.mpr ⟨by rw [Finset.card_erase_of_mem hx, hc],
        Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase x T,
          Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hd⟩,
        hE.symm ▸ he, hE.symm ▸ hvE⟩
    · intro T hT W hW heq
      have hxT := (Finset.mem_filter.mp hT).2
      have hxW := (Finset.mem_filter.mp hW).2
      change T.erase x = W.erase x at heq
      rw [← Finset.insert_erase hxT, ← Finset.insert_erase hxW, heq]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hk]

/-- A nonexceptional link can be covered by the vertices in any of its remainders. -/
theorem card_good_remainders_le {F : Finset (Finset V)} {v : V} {S : Finset V}
    {t i : ℕ} (hi : 1 ≤ i) (hit : i ≤ t - 1) (hS : S.card = t - i)
    (hfree : ¬ F.HasRepeatedDisjointUnion) :
    (offLinks F v S i \ exceptional F v t i).card ≤ i * peak F v t (i - 1) := by
  let K := offLinks F v S i
  let G := K \ exceptional F v t i
  change G.card ≤ _
  by_cases hg : G.Nonempty
  · obtain ⟨T₀, hT₀⟩ := hg
    let M (x : V) := K.filter (fun T => x ∈ T)
    have hs : G ⊆ T₀.biUnion M := by
      intro T hT
      obtain ⟨x, hx₀, hx⟩ := Finset.not_disjoint_iff.mp
        (good_remainders_intersect hi hit hS hfree hT₀ hT)
      exact Finset.mem_biUnion.mpr ⟨x, hx₀,
        Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hT).1, hx⟩⟩
    have hTc := (mem_offLinks_iff.mp (Finset.mem_sdiff.mp hT₀).1).1
    calc
      G.card ≤ (T₀.biUnion M).card := Finset.card_le_card hs
      _ ≤ ∑ x ∈ T₀, (M x).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ T₀, peak F v t (i - 1) :=
        Finset.sum_le_sum (fun _ _ => card_remainders_containing_le_peak hi (by omega) hS)
      _ = _ := by rw [Finset.sum_const_nat (fun _ _ => rfl), hTc]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hg]

theorem peak_zero_le_one (F : Finset (Finset V)) (v : V) (t : ℕ) :
    peak F v t 0 ≤ 1 := by
  apply Finset.sup_le
  intro S _
  have hsub : offLinks F v S 0 ⊆ {∅} := by
    intro T hT
    simpa using Finset.card_eq_zero.mp (mem_offLinks_iff.mp hT).1
  simpa using Finset.card_le_card hsub

theorem peak_succ_bound {F : Finset (Finset V)} {v : V} {t i : ℕ}
    (hi : 1 ≤ i) (hit : i ≤ t - 1) (hfree : ¬ F.HasRepeatedDisjointUnion) :
    peak F v t i ≤ (exceptional F v t i).card + i * peak F v t (i - 1) := by
  apply Finset.sup_le
  intro S hS
  have hgood := card_good_remainders_le (v := v) hi hit (Finset.mem_powersetCard.mp hS).2 hfree
  have hcard := Finset.card_le_card_sdiff_add_card (s := offLinks F v S i)
    (t := exceptional F v t i)
  omega

end Erdos643DeficitLinkDegree


namespace Erdos643DeficitLinkDegree

open Finset Erdos643StarLinks

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The degree recurrence with the baseline power removed before scaling. -/
theorem peak_bound_scaled {F : Finset (Finset V)} {v : V} {t n c m : ℕ}
    (htn : t ≤ n) (hfree : ¬ F.HasRepeatedDisjointUnion)
    (hQ : ∀ j, 1 ≤ j → j ≤ t - 1 →
      (exceptional F v t j).card * n ^ (t - 1 - j) ≤ c * m)
    {i : ℕ} (hi : i ≤ t - 1) :
    peak F v t i * n ^ (t - 1 - i) ≤ i * c * m + t ^ i * n ^ (t - 1 - i) := by
  let A (j : ℕ) := peak F v t j - t ^ j
  have hrestore (j : ℕ) : peak F v t j ≤ A j + t ^ j := by
    dsimp [A]
    omega
  have hscaled (j : ℕ) (hj : j ≤ t - 1) : A j * n ^ (t - 1 - j) ≤ j * c * m := by
    induction j with
    | zero =>
      have hzero := peak_zero_le_one F v t
      have hz : A 0 = 0 := by
        simp [A, Nat.sub_eq_zero_of_le hzero]
      simp [hz]
    | succ j ih =>
      have hj' : j ≤ t - 1 := by omega
      have hprev := ih hj'
      have hsucc := peak_succ_bound (v := v) (show 1 ≤ j + 1 by omega) hj hfree
      simp only [Nat.add_sub_cancel] at hsucc
      have htj : j + 1 ≤ t := by omega
      have hc : (j + 1) * t ^ j ≤ t ^ (j + 1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ htj
      have hAj : A (j + 1) ≤ (exceptional F v t (j + 1)).card + (j + 1) * A j := by
        dsimp only [A]
        apply Nat.sub_le_iff_le_add.mpr
        have hprevBound := Nat.mul_le_mul_left (j + 1) (hrestore j)
        rw [Nat.mul_add] at hprevBound
        dsimp only [A] at hprevBound
        omega
      let k := t - 1 - (j + 1)
      have hk : t - 1 - j = k + 1 := by dsimp [k]; omega
      rw [hk, pow_succ'] at hprev
      change A (j + 1) * n ^ k ≤ (j + 1) * c * m
      calc
        _ ≤ ((exceptional F v t (j + 1)).card + (j + 1) * A j) * n ^ k :=
          Nat.mul_le_mul_right _ hAj
        _ = (exceptional F v t (j + 1)).card * n ^ k + (j + 1) * (A j * n ^ k) := by ring
        _ ≤ c * m + n * (A j * n ^ k) :=
          Nat.add_le_add (hQ (j + 1) (by omega) hj)
            (Nat.mul_le_mul_right _ (htj.trans htn))
        _ = c * m + A j * (n * n ^ k) := by ring
        _ ≤ c * m + j * c * m := Nat.add_le_add_left hprev _
        _ = _ := by ring
  calc
    _ ≤ (A i + t ^ i) * n ^ (t - 1 - i) := Nat.mul_le_mul_right _ (hrestore i)
    _ = A i * n ^ (t - 1 - i) + t ^ i * n ^ (t - 1 - i) := by ring
    _ ≤ _ := Nat.add_le_add_right (hscaled i hi) _

end Erdos643DeficitLinkDegree


namespace Erdos643Rectangle

theorem not_all_four_of_disjoint {V : Type*} [DecidableEq V] {F : Finset (Finset V)}
    (hfree : ¬ F.HasRepeatedDisjointUnion) {S₁ S₂ T U : Finset V}
    (hS : Disjoint S₁ S₂) (hR : Disjoint T U) (hSneq : S₁ ≠ S₂) (hRneq : T ≠ U)
    (hS₁ : Disjoint S₁ (T ∪ U)) (hS₂ : Disjoint S₂ (T ∪ U))
    (hA : S₁ ∪ T ∈ F) (hB : S₂ ∪ U ∈ F) (hC : S₁ ∪ U ∈ F) :
    S₂ ∪ T ∉ F := by
  intro hD
  have hRightT : T ⊆ T ∪ U := Finset.subset_union_left
  have hRightU : U ⊆ T ∪ U := Finset.subset_union_right
  have proj₁ {S R : Finset V} (hSd : Disjoint S (T ∪ U)) (hRsub : R ⊆ T ∪ U) :
      (S ∪ R) \ (T ∪ U) = S := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hx, hn⟩
      exact hx.elim id (fun hr => (hn (Finset.mem_union.mp (hRsub hr))).elim)
    · intro hx
      exact ⟨Or.inl hx, fun hr => Finset.disjoint_left.mp hSd hx (Finset.mem_union.mpr hr)⟩
  have proj₂ {S R : Finset V} (hSd : Disjoint S (T ∪ U)) (hRsub : R ⊆ T ∪ U) :
      (S ∪ R) ∩ (T ∪ U) = R := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hx, hr⟩
      exact hx.elim (fun hs => (Finset.disjoint_left.mp hSd hs (Finset.mem_union.mpr hr)).elim) id
    · intro hx
      exact ⟨Or.inr hx, Finset.mem_union.mp (hRsub hx)⟩
  have left_ne {S₁' S₂' R₁ R₂ : Finset V}
      (h₁ : Disjoint S₁' (T ∪ U)) (h₂ : Disjoint S₂' (T ∪ U))
      (hR₁ : R₁ ⊆ T ∪ U) (hR₂ : R₂ ⊆ T ∪ U) (hne : S₁' ≠ S₂') :
      S₁' ∪ R₁ ≠ S₂' ∪ R₂ := by
    intro heq
    exact hne ((proj₁ h₁ hR₁).symm.trans ((congrArg (fun E => E \ (T ∪ U)) heq).trans (proj₁ h₂ hR₂)))
  have right_ne {S₁' S₂' R₁ R₂ : Finset V}
      (h₁ : Disjoint S₁' (T ∪ U)) (h₂ : Disjoint S₂' (T ∪ U))
      (hR₁ : R₁ ⊆ T ∪ U) (hR₂ : R₂ ⊆ T ∪ U) (hne : R₁ ≠ R₂) :
      S₁' ∪ R₁ ≠ S₂' ∪ R₂ := by
    intro heq
    exact hne ((proj₂ h₁ hR₁).symm.trans ((congrArg (fun E => E ∩ (T ∪ U)) heq).trans (proj₂ h₂ hR₂)))
  obtain ⟨hS₁T,hS₁U⟩ := Finset.disjoint_union_right.mp hS₁
  obtain ⟨hS₂T,hS₂U⟩ := Finset.disjoint_union_right.mp hS₂
  have hAB : Disjoint (S₁ ∪ T) (S₂ ∪ U) := by
    simp [Finset.disjoint_union_left, Finset.disjoint_union_right, hS, hS₁U, hS₂T.symm, hR]
  have hCD : Disjoint (S₁ ∪ U) (S₂ ∪ T) := by
    simp [Finset.disjoint_union_left, Finset.disjoint_union_right, hS, hS₁T, hS₂U.symm, hR.symm]
  have hUnion : (S₁ ∪ T) ∪ (S₂ ∪ U) = (S₁ ∪ U) ∪ (S₂ ∪ T) := by
    ext x
    simp only [Finset.mem_union]
    tauto
  exact hfree ⟨_, hA, _, hB, _, hC, _, hD, hAB, hCD, hUnion,
    left_ne hS₁ hS₂ hRightT hRightU hSneq,
    left_ne hS₁ hS₂ hRightU hRightT hSneq,
    right_ne hS₁ hS₁ hRightT hRightU hRneq,
    left_ne hS₁ hS₂ hRightT hRightT hSneq,
    left_ne hS₂ hS₁ hRightU hRightU hSneq.symm,
    right_ne hS₂ hS₂ hRightU hRightT hRneq.symm⟩

end Erdos643Rectangle

namespace Erdos643

theorem card_le_three_or_common_vertex
    {α : Type*} [DecidableEq α] (H : Finset (Finset α))
    (hunif : ∀ E ∈ H, E.card = 2)
    (hinter : ∀ E ∈ H, ∀ F ∈ H, E ≠ F → (E ∩ F).Nonempty) :
    H.card ≤ 3 ∨ ∃ x, ∀ E ∈ H, x ∈ E := by
  classical
  by_cases hsmall : H.card ≤ 3
  · exact Or.inl hsmall
  by_cases hcommon : ∃ x, ∀ E ∈ H, x ∈ E
  · exact Or.inr hcommon
  have hshared {E F : Finset α} (hE : E ∈ H) (hF : F ∈ H) (hne : E ≠ F) :
      ∃ x, x ∈ E ∧ x ∈ F := by
    obtain ⟨x, hx⟩ := hinter E hE F hF hne
    exact ⟨x, Finset.mem_inter.mp hx⟩
  have hpair {E : Finset α} (hE : E ∈ H) {x y : α} (hx : x ∈ E) (hy : y ∈ E)
      (hne : x ≠ y) : E = {x, y} := by
    apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · exact Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
    · rw [hunif E hE, Finset.card_pair hne]
  have horient {E : Finset α} (hE : E ∈ H) {x : α} (hx : x ∈ E) :
      ∃ a, a ≠ x ∧ E = {x, a} := by
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hunif E hE)
    rcases (show x = a ∨ x = b by simpa using hx) with rfl | rfl
    · exact ⟨b, hab.symm, rfl⟩
    · exact ⟨a, hab, Finset.pair_comm _ _⟩
  obtain ⟨E, hE, F, hF, hEF⟩ := Finset.one_lt_card.mp (show 1 < H.card by omega)
  obtain ⟨x, hxE, hxF⟩ := hshared hE hF hEF
  obtain ⟨a, hax, hEa⟩ := horient hE hxE
  obtain ⟨b, hbx, hFb⟩ := horient hF hxF
  have hab : a ≠ b := by
    intro heq
    apply hEF
    rw [hEa, hFb, heq]
  have havoids {K : Finset α} (hK : K ∈ H) (hxK : x ∉ K) : K = {a, b} := by
    have hKE : K ≠ E := fun heq => hxK (heq.symm ▸ hxE)
    have hKF : K ≠ F := fun heq => hxK (heq.symm ▸ hxF)
    obtain ⟨u, huK, huE⟩ := hshared hK hE hKE
    obtain ⟨v, hvK, hvF⟩ := hshared hK hF hKF
    have hua : u = a := (show u = x ∨ u = a by simpa [hEa] using huE).resolve_left
      (fun heq => hxK (heq ▸ huK))
    have hvb : v = b := (show v = x ∨ v = b by simpa [hFb] using hvF).resolve_left
      (fun heq => hxK (heq ▸ hvK))
    exact hpair hK (hua ▸ huK) (hvb ▸ hvK) hab
  have hmissing : ∃ G ∈ H, x ∉ G := by
    by_contra hm
    exact hcommon ⟨x, fun K hK => not_not.mp (fun hxK => hm ⟨K, hK, hxK⟩)⟩
  obtain ⟨G, hG, hxG⟩ := hmissing
  have hGab := havoids hG hxG
  have htriangle : H ⊆ ({{x, a}, {x, b}, {a, b}} : Finset (Finset α)) := by
    intro K hK
    by_cases hxK : x ∈ K
    · have hKG : K ≠ G := fun heq => hxG (heq ▸ hxK)
      obtain ⟨w, hwK, hwG⟩ := hshared hK hG hKG
      rcases (show w = a ∨ w = b by simpa [hGab] using hwG) with rfl | rfl
      · simp [hpair hK hxK hwK hax.symm]
      · simp [hpair hK hxK hwK hbx.symm]
    · simp [havoids hK hxK]
  exact Or.inl ((Finset.card_le_card htriangle).trans Finset.card_le_three)

end Erdos643

namespace Erdos643PathCountUpper

open Finset Erdos643StarLinks

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private theorem pair_form_of_mem {S : Finset V} {z : V} (hcard : S.card = 2)
    (hz : z ∈ S) : ∃ x : V, x ≠ z ∧ S = insert z {x} := by
  have hsingle : (S.erase z).card = 1 := by rw [Finset.card_erase_of_mem hz, hcard]
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp hsingle
  have hxmem : x ∈ S.erase z := hx.symm ▸ Finset.mem_singleton_self x
  exact ⟨x, (Finset.mem_erase.mp hxmem).1,
    (Finset.insert_erase hz).symm.trans (congrArg (insert z) hx)⟩

/-- A pair of disjoint remainders has at most three common two-sets, or those
two-sets share a vertex and the outside-neighbor estimate bounds their number. -/
theorem common_two_sets_bound {F : Finset (Finset V)} {v : V} {t : ℕ}
    {T W U : Finset V} (ht : 4 ≤ t) (hT : T.card = t - 2) (hTW : Disjoint T W)
    (hfree : ¬ F.HasRepeatedDisjointUnion)
    (hOutside : ∀ S : Finset V, S.card = t - 1 →
      ((Finset.univ.filter (fun x => x ∉ S ∧ insert x S ∈ F.filter (fun E => v ∉ E))) \ U).card ≤ 1) :
    let H := F.filter (fun E => v ∉ E)
    ((starLinks v 2).filter (fun S => Disjoint S (T ∪ W) ∧ S ∪ T ∈ H ∧ S ∪ W ∈ H)).card ≤
      U.card + 3 := by
  classical
  let H := F.filter (fun E => v ∉ E)
  let C := (starLinks v 2).filter (fun S => Disjoint S (T ∪ W) ∧ S ∪ T ∈ H ∧ S ∪ W ∈ H)
  have get {S : Finset V} (hS : S ∈ C) :
      S.card = 2 ∧ Disjoint S (T ∪ W) ∧ S ∪ T ∈ H ∧ S ∪ W ∈ H := by
    obtain ⟨hlink,hcond⟩ := Finset.mem_filter.mp hS
    exact ⟨(Finset.mem_powersetCard.mp hlink).2, hcond⟩
  have hTWne : T ≠ W := by
    intro heq
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
    exact Finset.disjoint_left.mp hTW hx (heq ▸ hx)
  have hinter (S₁ : Finset V) (h₁ : S₁ ∈ C) (S₂ : Finset V) (h₂ : S₂ ∈ C) (hne : S₁ ≠ S₂) :
      (S₁ ∩ S₂).Nonempty := by
    by_contra hno
    have hd := Finset.disjoint_iff_inter_eq_empty.mpr
      (Finset.not_nonempty_iff_eq_empty.mp hno)
    obtain ⟨_,hs₁,h₁T,h₁W⟩ := get h₁
    obtain ⟨_,hs₂,h₂T,h₂W⟩ := get h₂
    exact Erdos643Rectangle.not_all_four_of_disjoint hfree hd hTW hne hTWne hs₁ hs₂
      (Finset.mem_filter.mp h₁T).1 (Finset.mem_filter.mp h₂W).1
      (Finset.mem_filter.mp h₁W).1 (Finset.mem_filter.mp h₂T).1
  change C.card ≤ U.card + 3
  rcases Erdos643.card_le_three_or_common_vertex C (fun S hS => (get hS).1) hinter with hsmall | ⟨z,hz⟩
  · omega
  by_cases hC : C.Nonempty
  · obtain ⟨S₀,hS₀⟩ := hC
    have hzT : z ∉ T := fun h => Finset.disjoint_left.mp (get hS₀).2.1
      (hz S₀ hS₀) (Finset.mem_union_left W h)
    let S := insert z T
    have hS : S.card = t - 1 := by
      dsimp [S]
      rw [Finset.card_insert_of_notMem hzT, hT]
      omega
    let N := Finset.univ.filter (fun x => x ∉ S ∧ insert x S ∈ H)
    have hnU : (N \ U).card ≤ 1 := hOutside S hS
    have hsub : N ⊆ U ∪ (N \ U) := by
      intro x hx
      by_cases h : x ∈ U
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
    have hN : N.card ≤ U.card + 1 :=
      ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans (Nat.add_le_add_left hnU _)
    have other (p : {P : Finset V // P ∈ C}) : ∃ x, x ≠ z ∧ p.val = insert z {x} :=
      pair_form_of_mem (get p.property).1 (hz p.val p.property)
    let f (p : {P : Finset V // P ∈ C}) := Classical.choose (other p)
    have hf (p : {P : Finset V // P ∈ C}) : f p ≠ z ∧ p.val = insert z {f p} :=
      Classical.choose_spec (other p)
    have hInjCount : C.attach.card ≤ N.card := by
      apply Finset.card_le_card_of_injOn f
      · intro p _
        have hxP : f p ∈ p.val := by rw [(hf p).2]; simp
        have hxT : f p ∉ T := fun hx =>
          Finset.disjoint_left.mp (get p.property).2.1 hxP (Finset.mem_union_left W hx)
        have hxS : f p ∉ S := by simp [S, (hf p).1, hxT]
        have hEdge : insert (f p) S = p.val ∪ T := by
          rw [(hf p).2]
          ext y
          simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
          tauto
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS, hEdge ▸ (get p.property).2.2.1⟩
      · intro p _ q _ heq
        apply Subtype.ext
        exact (hf p).2.trans ((congrArg (fun x => insert z ({x} : Finset V)) heq).trans (hf q).2.symm)
    rw [Finset.card_attach] at hInjCount
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hC]

end Erdos643PathCountUpper

namespace Erdos643PathCountUpper

open Finset Erdos643StarLinks

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Ordered disjoint exceptional remainders, together with their common two-set. -/
def orderedPaths (F : Finset (Finset V)) (v : V) (t : ℕ) :
    Finset (Σ _ : Finset V × Finset V, Finset V) :=
  let Q := exceptional F v t (t - 2)
  let H := F.filter (fun E => v ∉ E)
  ((Q ×ˢ Q).filter (fun p => Disjoint p.1 p.2)).sigma fun p =>
    (starLinks v 2).filter fun S =>
      Disjoint S (p.1 ∪ p.2) ∧ S ∪ p.1 ∈ H ∧ S ∪ p.2 ∈ H

/-- Summing the common-neighborhood bound over all ordered pairs. -/
theorem ordered_paths_card_le {F : Finset (Finset V)} {v : V} {t : ℕ} {U : Finset V}
    (ht : 4 ≤ t) (hfree : ¬ F.HasRepeatedDisjointUnion)
    (hOutside : ∀ S : Finset V, S.card = t - 1 →
      ((Finset.univ.filter (fun x => x ∉ S ∧ insert x S ∈ F.filter (fun E => v ∉ E))) \ U).card ≤ 1) :
    (orderedPaths F v t).card ≤ (exceptional F v t (t - 2)).card ^ 2 * (U.card + 3) := by
  classical
  unfold orderedPaths
  dsimp only
  rw [Finset.card_sigma]
  let Q := exceptional F v t (t - 2)
  let pairs := (Q ×ˢ Q).filter (fun p => Disjoint p.1 p.2)
  have hcount : pairs.card ≤ Q.card ^ 2 := by
    simpa [pairs, pow_two] using Finset.card_filter_le (s := Q ×ˢ Q) (fun p => Disjoint p.1 p.2)
  have hbound (p : Finset V × Finset V) (hp : p ∈ pairs) :
      ((starLinks v 2).filter (fun S =>
         Disjoint S (p.1 ∪ p.2) ∧ (S ∪ p.1) ∈ F.filter (fun E => v ∉ E) ∧
           (S ∪ p.2) ∈ F.filter (fun E => v ∉ E))).card ≤ U.card + 3 := by
    obtain ⟨hpQ, hdisj⟩ := Finset.mem_filter.mp hp
    exact common_two_sets_bound ht (exceptional_uniform F v t (t - 2) p.1
      (Finset.mem_product.mp hpQ).1) hdisj hfree hOutside
  calc
    _ ≤ ∑ _p ∈ pairs, (U.card + 3) := Finset.sum_le_sum hbound
    _ = pairs.card * (U.card + 3) := Finset.sum_const_nat (fun _ _ => rfl)
    _ ≤ _ := Nat.mul_le_mul_right _ hcount

end Erdos643PathCountUpper


/- Disjoint ordered pairs of exceptional remainders in a fixed link. -/

namespace Erdos643DeficitPairs

open Finset Erdos643StarLinks Erdos643DeficitLinkDegree

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exceptional remainders in the off-star link of a fixed set. -/
def exceptionalLink (F : Finset (Finset V)) (v : V) (t : ℕ) (S : Finset V) (i : ℕ) :
    Finset (Finset V) :=
  (offLinks F v S i).filter fun T => T ∈ exceptional F v t i

/-- Ordered pairs of disjoint exceptional remainders in the link. -/
def pairedRemainders (F : Finset (Finset V)) (v : V) (t : ℕ) (S : Finset V) (i : ℕ) :
    Finset (Finset V × Finset V) :=
  let K := exceptionalLink F v t S i
  (K ×ˢ K).filter fun p => Disjoint p.1 p.2

/-- Count all ordered pairs, then charge every intersecting pair to a shared
vertex in its first remainder. -/
theorem paired_remainders_card_lower {F : Finset (Finset V)} {v : V} {t i : ℕ}
    {S : Finset V} (hi : 1 ≤ i) (hit : i ≤ t) (hS : S.card = t - i) :
    let K := exceptionalLink F v t S i
    (K.card : ℝ) ^ 2 - (t : ℝ) * (peak F v t (i - 1) : ℝ) * (K.card : ℝ) ≤
      ((pairedRemainders F v t S i).card : ℝ) := by
  let K := exceptionalLink F v t S i
  let Δ := peak F v t (i - 1)
  let overlaps (T : Finset V) := K.filter fun W => ¬ Disjoint T W
  have hK : K ⊆ offLinks F v S i := Finset.filter_subset _ _
  have hoverlaps (T : Finset V) (hT : T ∈ K) : (overlaps T).card ≤ i * Δ := by
    let C (x : V) := K.filter fun W => x ∈ W
    have hcover : overlaps T ⊆ T.biUnion C := by
      intro W hW
      obtain ⟨hWK, hNot⟩ := Finset.mem_filter.mp hW
      obtain ⟨x, hxT, hxW⟩ := Finset.not_disjoint_iff.mp hNot
      exact Finset.mem_biUnion.mpr ⟨x, hxT, Finset.mem_filter.mpr ⟨hWK, hxW⟩⟩
    have hC (x : V) : (C x).card ≤ Δ :=
      (Finset.card_le_card (Finset.filter_subset_filter (fun W => x ∈ W) hK)).trans
        (card_remainders_containing_le_peak hi hit hS)
    have hTc := (mem_offLinks_iff.mp (hK hT)).1
    calc
      (overlaps T).card ≤ (T.biUnion C).card := Finset.card_le_card hcover
      _ ≤ T.card * Δ := Finset.card_biUnion_le_card_mul T C Δ (fun x _ => hC x)
      _ = i * Δ := by rw [hTc]
  let bad := (K ×ˢ K).filter fun p => ¬ Disjoint p.1 p.2
  let B (T : Finset V) := (overlaps T).image fun W => (T, W)
  have hbadCover : bad ⊆ K.biUnion B := by
    rintro ⟨T, W⟩ h
    obtain ⟨hTW, hnd⟩ := Finset.mem_filter.mp h
    obtain ⟨hT, hW⟩ := Finset.mem_product.mp hTW
    exact Finset.mem_biUnion.mpr ⟨T, hT,
      Finset.mem_image.mpr ⟨W, Finset.mem_filter.mpr ⟨hW, hnd⟩, rfl⟩⟩
  have hbad : bad.card ≤ t * Δ * K.card := by
    calc
      bad.card ≤ (K.biUnion B).card := Finset.card_le_card hbadCover
      _ ≤ K.card * (i * Δ) := Finset.card_biUnion_le_card_mul K B (i * Δ)
        (fun T hT => Finset.card_image_le.trans (hoverlaps T hT))
      _ ≤ K.card * (t * Δ) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hit)
      _ = _ := Nat.mul_comm _ _
  have hsplit := Finset.card_filter_add_card_filter_not (s := K ×ˢ K)
    (fun p => Disjoint p.1 p.2)
  change (pairedRemainders F v t S i).card + bad.card = (K ×ˢ K).card at hsplit
  rw [Finset.card_product] at hsplit
  have hnat : K.card ^ 2 ≤ (pairedRemainders F v t S i).card + t * Δ * K.card := by
    rw [pow_two, ← hsplit]
    exact Nat.add_le_add_left hbad _
  apply (sub_le_iff_le_add).mpr
  exact_mod_cast hnat

end Erdos643DeficitPairs


namespace Erdos643DeficitLocalLower

open Finset Erdos643StarLinks Erdos643DeficitLinkDegree Erdos643PathCountUpper
open Erdos643DeficitPairs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- At a vertex, retain links whose matching star edge is present. -/
def goodLinks (F : Finset (Finset V)) (v : V) (t : ℕ) (u : V) :
    Finset (Finset V) :=
  offLinks F v {u} (t - 1) \ exceptional F v t (t - 1)

/-- A bucket of good links that all contain another given vertex. -/
def goodBucket (F : Finset (Finset V)) (v : V) (t : ℕ) (u x : V) :
    Finset (Finset V) :=
  (goodLinks F v t u).filter (fun T => x ∈ T)

theorem bucket_cover {F : Finset (Finset V)} {v u : V} {t : ℕ} {T₀ : Finset V}
    (ht : 4 ≤ t) (hfree : ¬ F.HasRepeatedDisjointUnion) (hT₀ : T₀ ∈ goodLinks F v t u) :
    (goodLinks F v t u).card ≤ ∑ x ∈ T₀, (goodBucket F v t u x).card := by
  have hsub : goodLinks F v t u ⊆ T₀.biUnion (goodBucket F v t u) := by
    intro T hT
    have hinter := good_remainders_intersect (show 1 ≤ t - 1 by omega) (le_refl (t - 1))
      (show ({u} : Finset V).card = t - (t - 1) by simp; omega) hfree hT₀ hT
    obtain ⟨x, hx₀, hx⟩ := Finset.not_disjoint_iff.mp hinter
    exact Finset.mem_biUnion.mpr ⟨x, hx₀, Finset.mem_filter.mpr ⟨hT, hx⟩⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

theorem good_bucket_le_link {F : Finset (Finset V)} {v u x : V} {t : ℕ} (ht : 4 ≤ t) :
    (goodBucket F v t u x).card ≤ (offLinks F v (insert x {u}) (t - 2)).card := by
  apply Finset.card_le_card_of_injOn (fun T => T.erase x)
  · intro T hT
    obtain ⟨hG, hx⟩ := Finset.mem_filter.mp hT
    obtain ⟨hc, hd, he, hv⟩ := mem_offLinks_iff.mp (Finset.mem_sdiff.mp hG).1
    have hE : insert x ({u} : Finset V) ∪ T.erase x = {u} ∪ T := by
      rw [Finset.insert_union, ← Finset.union_insert, Finset.insert_erase hx]
    refine mem_offLinks_iff.mpr ⟨?_, ?_, hE.symm ▸ he, hE.symm ▸ hv⟩
    · rw [Finset.card_erase_of_mem hx, hc]
      omega
    · exact Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase x T,
        Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hd⟩
  · intro T hT W hW heq
    change T.erase x = W.erase x at heq
    have hxT := (Finset.mem_filter.mp hT).2
    have hxW := (Finset.mem_filter.mp hW).2
    rw [← Finset.insert_erase hxT, ← Finset.insert_erase hxW, heq]

theorem good_bucket_le_exceptional_plus_peak {F : Finset (Finset V)} {v u x : V} {t : ℕ}
    (ht : 4 ≤ t) (hxu : x ≠ u) (hfree : ¬ F.HasRepeatedDisjointUnion) :
    (goodBucket F v t u x).card ≤
      (exceptionalLink F v t (insert x {u}) (t - 2)).card +
        t * peak F v t (t - 3) := by
  let S : Finset V := insert x {u}
  let L := offLinks F v S (t - 2)
  let Q := exceptional F v t (t - 2)
  have hS : S.card = t - (t - 2) := by
    have hc : S.card = 2 := by simp [S, hxu]
    omega
  have hGood := card_good_remainders_le (v := v) (show 1 ≤ t - 2 by omega)
    (show t - 2 ≤ t - 1 by omega) hS hfree
  have hN : t - 2 - 1 = t - 3 := by omega
  rw [hN] at hGood
  have hSplit : (L.filter (fun T => T ∈ Q)).card + (L \ Q).card = L.card := by
    rw [show L \ Q = L.filter (fun T => T ∉ Q) by ext T; simp]
    exact Finset.card_filter_add_card_filter_not (s := L) _
  change (L \ Q).card ≤ (t - 2) * peak F v t (t - 3) at hGood
  have hGood' := hGood.trans (Nat.mul_le_mul_right (peak F v t (t - 3)) (Nat.sub_le t 2))
  have hG := good_bucket_le_link (F := F) (v := v) (u := u) (x := x) ht
  change (goodBucket F v t u x).card ≤ L.card at hG
  change (goodBucket F v t u x).card ≤ (L.filter (fun T => T ∈ Q)).card +
    t * peak F v t (t - 3)
  omega

theorem bucket_pairs_le_paths {F : Finset (Finset V)} {v u : V} {t : ℕ}
    {T₀ : Finset V} (hT₀ : T₀ ∈ goodLinks F v t u) :
    (∑ x ∈ T₀, (pairedRemainders F v t (insert x {u}) (t - 2)).card) ≤
      ((orderedPaths F v t).filter (fun p => u ∈ p.2)).card := by
  let L (x : V) := pairedRemainders F v t (insert x {u}) (t - 2)
  let Q := exceptional F v t (t - 2)
  let f (a : Σ _ : V, Finset V × Finset V) :
      Σ _ : Finset V × Finset V, Finset V := ⟨a.2, insert a.1 {u}⟩
  have hne : ∀ x ∈ T₀, x ≠ u := by
    intro x hx heq
    obtain ⟨_, hd, _, _⟩ := mem_offLinks_iff.mp (Finset.mem_sdiff.mp hT₀).1
    exact Finset.disjoint_left.mp hd (by simp) (heq ▸ hx)
  change (∑ x ∈ T₀, (L x).card) ≤ _
  rw [← Finset.card_sigma]
  apply Finset.card_le_card_of_injOn f
  · rintro ⟨x, T, W⟩ ha
    obtain ⟨hx, hp⟩ := Finset.mem_sigma.mp ha
    change (T,W) ∈ ((exceptionalLink F v t (insert x {u}) (t - 2)) ×ˢ
      (exceptionalLink F v t (insert x {u}) (t - 2))).filter (fun p => Disjoint p.1 p.2) at hp
    obtain ⟨hpL, hd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hT, hW⟩ := Finset.mem_product.mp hpL
    obtain ⟨hTL, hTQ⟩ := Finset.mem_filter.mp hT
    obtain ⟨hWL, hWQ⟩ := Finset.mem_filter.mp hW
    obtain ⟨_, hST, heT, hvT⟩ := mem_offLinks_iff.mp hTL
    obtain ⟨_, hSW, heW, hvW⟩ := mem_offLinks_iff.mp hWL
    let S : Finset V := insert x {u}
    have hSsub : S ⊆ Finset.univ.erase v := by
      intro y hy
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      rintro rfl
      exact hvT (Finset.mem_union_left _ hy)
    have hS2 : S.card = 2 := by simp [S, hne x hx]
    have hSp : S ∈ starLinks v 2 := Finset.mem_powersetCard.mpr ⟨hSsub, hS2⟩
    apply Finset.mem_filter.mpr
    refine ⟨?_, by simp [f]⟩
    change (⟨(T, W), S⟩ : Σ _ : Finset V × Finset V, Finset V) ∈ orderedPaths F v t
    apply Finset.mem_sigma.mpr
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hTQ, hWQ⟩, hd⟩,
      Finset.mem_filter.mpr ⟨hSp, Finset.disjoint_union_right.mpr ⟨hST, hSW⟩,
        Finset.mem_filter.mpr ⟨heT, hvT⟩, Finset.mem_filter.mpr ⟨heW, hvW⟩⟩⟩
  · rintro ⟨x,p⟩ hx ⟨y,q⟩ hy heq
    have hpq : p = q := congrArg Sigma.fst heq
    have hm : (insert x {u} : Finset V) = insert y {u} := congrArg
      (fun a : Σ _ : Finset V × Finset V, Finset V => a.2) heq
    have hxmem : x ∈ (insert y {u} : Finset V) := hm ▸ Finset.mem_insert_self x {u}
    have hxy : x = y := by
      rcases Finset.mem_insert.mp hxmem with h | h
      · exact h
      · exact False.elim (hne x (Finset.mem_sigma.mp hx).1 (Finset.mem_singleton.mp h))
    subst y
    subst q
    rfl

end Erdos643DeficitLocalLower


/- The ordered-pair lower bound from Claim 3.7 of Huang–Ma–Yang. -/

namespace Erdos643DeficitClaim37Algebra

open scoped BigOperators

/-- Removing at most `b` possible remainders and at most `b` partners per
remaining remainder costs at most `3 * b * g` ordered pairs. -/
theorem ordered_pairs_lower {g k a b : ℝ} (hg : 0 ≤ g) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (hremove : g ≤ k + b) (hpairs : k ^ 2 - b * k ≤ a) :
    g ^ 2 - 3 * b * g ≤ a := by
  by_cases hsmall : g ≤ 2 * b
  · have hneg := mul_nonneg hg (show 0 ≤ 3 * b - g by linarith)
    nlinarith only [hneg, ha]
  · have hmono := mul_nonneg (show 0 ≤ k - (g - b) by linarith)
      (show 0 ≤ k + (g - b) - b by linarith)
    calc
      g ^ 2 - 3 * b * g ≤ (g - b) ^ 2 - b * (g - b) := by nlinarith [sq_nonneg b]
      _ ≤ k ^ 2 - b * k := by nlinarith only [hmono]
      _ ≤ a := hpairs

/-- A covered mass squared, divided by an upper bound on the number of
buckets, is bounded by the sum of squared bucket sizes. -/
theorem covered_square_div_le_sum_sq {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    {r d : ℝ} (hr : 0 < r) (hd : 0 ≤ d) (hcard : (s.card : ℝ) ≤ r)
    (hcover : d ≤ ∑ i ∈ s, g i) :
    d ^ 2 / r ≤ ∑ i ∈ s, (g i) ^ 2 := by
  have hcauchy : (∑ i ∈ s, g i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (g i) ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) g
  apply (div_le_iff₀ hr).mpr
  calc
    d ^ 2 ≤ (∑ i ∈ s, g i) ^ 2 := pow_le_pow_left₀ hd hcover _
    _ ≤ (s.card : ℝ) * ∑ i ∈ s, (g i) ^ 2 := hcauchy
    _ ≤ r * ∑ i ∈ s, (g i) ^ 2 :=
      mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = (∑ i ∈ s, (g i) ^ 2) * r := mul_comm _ _

/-- Combining the ordered-pair bound in each bucket with Cauchy–Schwarz. -/
theorem ordered_bucket_count_lower {ι : Type*} (s : Finset ι) (g k a : ι → ℝ)
    {r d b : ℝ} (hr : 0 < r) (hd : 0 ≤ d) (hb : 0 ≤ b)
    (hcard : (s.card : ℝ) ≤ r) (hcover : d ≤ ∑ i ∈ s, g i)
    (hg : ∀ i ∈ s, 0 ≤ g i ∧ g i ≤ d) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hremove : ∀ i ∈ s, g i ≤ k i + b)
    (hpairs : ∀ i ∈ s, (k i) ^ 2 - b * k i ≤ a i) :
    d ^ 2 / r - 3 * b * r * d ≤ ∑ i ∈ s, a i := by
  have hsum : (∑ i ∈ s, g i) ≤ r * d := by
    calc
      (∑ i ∈ s, g i) ≤ ∑ _i ∈ s, d := Finset.sum_le_sum fun i hi => (hg i hi).2
      _ = (s.card : ℝ) * d := by simp
      _ ≤ r * d := mul_le_mul_of_nonneg_right hcard hd
  have hcost : 3 * b * (∑ i ∈ s, g i) ≤ 3 * b * (r * d) :=
    mul_le_mul_of_nonneg_left hsum (by positivity)
  calc
    d ^ 2 / r - 3 * b * r * d ≤ (∑ i ∈ s, (g i) ^ 2) - 3 * b * (∑ i ∈ s, g i) := by
      rw [mul_assoc (3 * b) r d]
      exact sub_le_sub (covered_square_div_le_sum_sq s g hr hd hcard hcover) hcost
    _ = ∑ i ∈ s, ((g i) ^ 2 - 3 * b * g i) := by rw [Finset.sum_sub_distrib, Finset.mul_sum]
    _ ≤ ∑ i ∈ s, a i := Finset.sum_le_sum fun i hi =>
      ordered_pairs_lower (hg i hi).1 hb (ha i hi) (hremove i hi) (hpairs i hi)

/-- Summing the local lower bounds and using the two vertices of each path
gives the global lower bound, once the degree error is small relative to the
covered mass. -/
theorem ordered_total_lower {ι : Type*} (s : Finset ι) (d a : ι → ℝ)
    {r n m Δ p : ℝ} (hr : 0 < r) (hn : 0 < n) (hm : 0 ≤ m)
    (hcard : (s.card : ℝ) ≤ n)
    (hmass : m / (3 * r) ≤ ∑ i ∈ s, d i)
    (hsmall : 6 * r ^ 3 * n * Δ ≤ ∑ i ∈ s, d i)
    (hlocal : ∀ i ∈ s, (d i) ^ 2 / r - 3 * r ^ 2 * Δ * d i ≤ a i)
    (hdouble : ∑ i ∈ s, a i ≤ 2 * p) :
    m ^ 2 / (36 * r ^ 3 * n) ≤ p := by
  let D := ∑ i ∈ s, d i
  have hD : 0 ≤ D := (div_nonneg hm (by positivity)).trans hmass
  have hcs := covered_square_div_le_sum_sq s d hn hD hcard (le_refl D)
  have hprincipal : D ^ 2 / (r * n) ≤ (∑ i ∈ s, (d i) ^ 2) / r := by
    rw [mul_comm r n, ← div_div]
    exact div_le_div_of_nonneg_right hcs hr.le
  have hscaled : D ^ 2 / (r * n) - 3 * r ^ 2 * Δ * D ≤ 2 * p := by
    calc
      _ ≤ (∑ i ∈ s, (d i) ^ 2) / r - 3 * r ^ 2 * Δ * D :=
        sub_le_sub_right hprincipal _
      _ = ∑ i ∈ s, ((d i) ^ 2 / r - 3 * r ^ 2 * Δ * d i) := by
        rw [Finset.sum_sub_distrib, Finset.sum_div, ← Finset.mul_sum]
      _ ≤ ∑ i ∈ s, a i := Finset.sum_le_sum hlocal
      _ ≤ 2 * p := hdouble
  have hloss : 3 * r ^ 2 * Δ * D ≤ D ^ 2 / (2 * r * n) := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ = (6 * r ^ 3 * n * Δ) * D := by ring
      _ ≤ D * D := mul_le_mul_of_nonneg_right hsmall hD
      _ = D ^ 2 := (pow_two _).symm
  have hquarter : D ^ 2 / (4 * r * n) ≤ p := by
    have h1 : D ^ 2 / (r * n) = 2 * (D ^ 2 / (2 * r * n)) := by field_simp
    have h2 : D ^ 2 / (2 * r * n) = 2 * (D ^ 2 / (4 * r * n)) := by field_simp; norm_num
    linarith only [hscaled, hloss, h1, h2]
  calc
    m ^ 2 / (36 * r ^ 3 * n) = (m / (3 * r)) ^ 2 / (4 * r * n) := by field_simp; ring
    _ ≤ D ^ 2 / (4 * r * n) := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (div_nonneg hm (by positivity)) hmass _) (by positivity)
    _ ≤ p := hquarter

/-- A bound of the form `Δ ≤ C * m / n^2 + B` supplies the error estimate
in `ordered_total_lower` under explicit thresholds on `n` and `log n`. -/
theorem degree_error_small {r n m C B Δ D : ℝ} (hr : 0 < r) (hn : 0 < n)
    (hm : 0 ≤ m) (hnC : 36 * r ^ 4 * C ≤ n) (hnB : 36 * r ^ 4 * B ≤ Real.log n)
    (hlog : n * Real.log n ≤ m) (hΔ : Δ ≤ C * m / n ^ 2 + B)
    (hD : m / (3 * r) ≤ D) :
    6 * r ^ 3 * n * Δ ≤ D := by
  have hlinear : 36 * r ^ 4 * C * (m / n) ≤ m := by
    calc
      _ ≤ n * (m / n) := mul_le_mul_of_nonneg_right hnC (div_nonneg hm hn.le)
      _ = m := by field_simp
  have hconstant : 36 * r ^ 4 * B * n ≤ m := by
    calc
      _ ≤ Real.log n * n := mul_le_mul_of_nonneg_right hnB hn.le
      _ = n * Real.log n := mul_comm _ _
      _ ≤ m := hlog
  calc
    6 * r ^ 3 * n * Δ ≤ 6 * r ^ 3 * n * (C * m / n ^ 2 + B) :=
      mul_le_mul_of_nonneg_left hΔ (by positivity)
    _ = (36 * r ^ 4 * C * (m / n) + 36 * r ^ 4 * B * n) / (6 * r) := by
      field_simp
      ring
    _ ≤ (m + m) / (6 * r) := div_le_div_of_nonneg_right
      (add_le_add hlinear hconstant) (by positivity)
    _ = m / (3 * r) := by field_simp; ring
    _ ≤ D := hD

open Filter

/-- The degree-error estimate is uniform in every deficit above `n log n`
for all sufficiently large natural orders. -/
theorem eventually_degree_error_small {r : ℝ} (hr : 0 < r) (C B : ℝ) :
    ∀ᶠ n : ℕ in atTop, (0 : ℝ) < n ∧
      ∀ {m Δ D : ℝ}, 0 ≤ m → (n : ℝ) * Real.log n ≤ m →
        Δ ≤ C * m / (n : ℝ) ^ 2 + B → m / (3 * r) ≤ D →
        6 * r ^ 3 * (n : ℝ) * Δ ≤ D := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hcast
  filter_upwards [hcast.eventually_gt_atTop 0, hcast.eventually_ge_atTop (36 * r ^ 4 * C),
    hlog.eventually_ge_atTop (36 * r ^ 4 * B)] with n hn hnC hnB
  exact ⟨hn, fun hm hlarge hΔ hmass => degree_error_small hr hn hm hnC hnB hlarge hΔ hmass⟩

end Erdos643DeficitClaim37Algebra


/- The incidence mass bound in Claim 3.6 of Huang–Ma–Yang. -/

open Finset
open scoped BigOperators

namespace Erdos643DeficitClaim36

/-- If each link has at most one extension outside `U`, every such extension is determined
by its erased link. Edges with two or more outside vertices contribute twice, while edges
with a single outside vertex contribute a link in `U`. -/
theorem clean_edges_incidence_bound {α : Type*} [DecidableEq α]
    (H M : Finset (Finset α)) (U : Finset α) (r : ℕ)
    (hunif : ∀ E ∈ H, E.card = r)
    (houtside : ∀ (S : Finset α), S.card = r - 1 → ∀ x y : α,
      x ∉ U → y ∉ U → x ∉ S → y ∉ S →
      insert x S ∈ H → insert y S ∈ H → x = y) :
    let B := ∑ E ∈ H, (E.filter (fun x => E.erase x ∉ M)).card
    let HI := H.filter (fun E => E ⊆ U)
    2 * H.card ≤ 2 * B + M.card + U.card.choose (r - 1) + 2 * HI.card := by
  classical
  let clean := H.filter (fun E => ∀ x ∈ E, E.erase x ∈ M)
  let dirty : Finset (Σ _ : Finset α, α) :=
    H.sigma (fun E => E.filter (fun x => E.erase x ∉ M))
  let outside : Finset (Σ _ : Finset α, α) := clean.sigma (fun E => E \ U)
  let single := clean.filter (fun E => (E \ U).card = 1)
  let inside := clean.filter (fun E => E ⊆ U)
  have hH : H.card ≤ clean.card + dirty.card := by
    have hcover : H ⊆ clean ∪ dirty.image Sigma.fst := by
      intro E hE
      by_cases hclean : ∀ x ∈ E, E.erase x ∈ M
      · exact mem_union_left _ (mem_filter.mpr ⟨hE, hclean⟩)
      · push Not at hclean
        obtain ⟨x, hx, hm⟩ := hclean
        have hdirty : (⟨E, x⟩ : Σ _ : Finset α, α) ∈ dirty :=
          mem_sigma.mpr ⟨hE, mem_filter.mpr ⟨hx, hm⟩⟩
        exact mem_union_right _ (mem_image.mpr ⟨_, hdirty, rfl⟩)
    exact (card_le_card hcover).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have herase {E G : Finset α} {x y : α} (hE : E ∈ H) (hG : G ∈ H)
      (hx : x ∈ E \ U) (hy : y ∈ G \ U) (heq : E.erase x = G.erase y) :
      x = y ∧ E = G := by
    obtain ⟨hxE, hxU⟩ := mem_sdiff.mp hx
    obtain ⟨hyG, hyU⟩ := mem_sdiff.mp hy
    have hinx : insert x (E.erase x) = E := insert_erase hxE
    have hiny : insert y (E.erase x) = G := by rw [heq, insert_erase hyG]
    have hny : y ∉ E.erase x := by rw [heq]; exact notMem_erase _ _
    have hcard : (E.erase x).card = r - 1 := by rw [card_erase_of_mem hxE, hunif E hE]
    have hxy := houtside (E.erase x) hcard x y hxU hyU (notMem_erase _ _) hny
      (hinx.symm ▸ hE) (hiny.symm ▸ hG)
    exact ⟨hxy, hinx.symm.trans (hxy ▸ hiny)⟩
  have hout : outside.card ≤ M.card := by
    apply card_le_card_of_injOn (fun p => p.1.erase p.2)
    · intro p hp
      obtain ⟨hE, hx⟩ := mem_sigma.mp hp
      exact (mem_filter.mp hE).2 _ (mem_sdiff.mp hx).1
    · rintro ⟨E, x⟩ ha ⟨G, y⟩ hb heq
      obtain ⟨hE, hx⟩ := mem_sigma.mp ha
      obtain ⟨hG, hy⟩ := mem_sigma.mp hb
      obtain ⟨rfl, rfl⟩ := herase (mem_filter.mp hE).1 (mem_filter.mp hG).1 hx hy heq
      rfl
  have hsingle : single.card ≤ U.card.choose (r - 1) := by
    rw [← card_powersetCard]
    have hrep {E : Finset α} (hE : E ∈ single) :
        ∃ x ∈ E \ U, E.erase x = E ∩ U := by
      obtain ⟨x, hx⟩ := card_eq_one.mp (mem_filter.mp hE).2
      have hxEU : x ∈ E \ U := by simp [hx]
      refine ⟨x, hxEU, ?_⟩
      ext y
      simp only [mem_erase, mem_inter]
      constructor
      · rintro ⟨hyx, hyE⟩
        refine ⟨hyE, ?_⟩
        by_contra hyU
        exact hyx (by simpa [hx] using (mem_sdiff.mpr ⟨hyE, hyU⟩ : y ∈ E \ U))
      · rintro ⟨hyE, hyU⟩
        exact ⟨fun heq => (mem_sdiff.mp hxEU).2 (heq ▸ hyU), hyE⟩
    apply card_le_card_of_injOn (fun E => E ∩ U)
    · intro E hE
      obtain ⟨x, hx, heq⟩ := hrep hE
      exact mem_powersetCard.mpr ⟨inter_subset_right, by
        change (E ∩ U).card = r - 1
        rw [← heq, card_erase_of_mem (mem_sdiff.mp hx).1,
          hunif E (mem_filter.mp (mem_filter.mp hE).1).1]⟩
    · intro E hE G hG hEq
      obtain ⟨x, hx, he⟩ := hrep hE
      obtain ⟨y, hy, hg⟩ := hrep hG
      exact (herase (mem_filter.mp (mem_filter.mp hE).1).1
        (mem_filter.mp (mem_filter.mp hG).1).1 hx hy (he.trans (hEq.trans hg.symm))).2
  have hinside : inside.card ≤ (H.filter (fun E => E ⊆ U)).card := by
    apply card_le_card
    intro E hE
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hE).1).1, (mem_filter.mp hE).2⟩
  have hclean : 2 * clean.card ≤ outside.card + single.card + 2 * inside.card := by
    change _ ≤ (clean.sigma (fun E => E \ U)).card + _ + _
    rw [card_sigma]
    have hsingleSum : single.card = ∑ E ∈ clean, if (E \ U).card = 1 then 1 else 0 := by
      exact card_filter _ _
    have hinsideSum : inside.card = ∑ E ∈ clean, if E ⊆ U then 1 else 0 := by
      exact card_filter _ _
    rw [hsingleSum, hinsideSum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    calc
      2 * clean.card = ∑ _ ∈ clean, 2 := by simp [mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro E _
        by_cases hs : E ⊆ U
        · simp [hs]
        have hpos : 0 < (E \ U).card := by
          apply card_pos.mpr
          exact sdiff_nonempty.mpr hs
        by_cases h1 : (E \ U).card = 1
        · simp [h1]
        · have h2 : 2 ≤ (E \ U).card := by omega
          exact h2.trans (by simp [h1, hs])
  have hdirty : dirty.card = ∑ E ∈ H, (E.filter (fun x => E.erase x ∉ M)).card :=
    card_sigma _ _
  dsimp only
  omega

/-- Claim 3.6 with an explicit allowable cost for the edges supported on `U`. -/
theorem claim36_of_induced_cost {α : Type*} [DecidableEq α]
    (H M : Finset (Finset α)) (U : Finset α) (r : ℕ) (hr : 3 ≤ r)
    (hunif : ∀ E ∈ H, E.card = r)
    (houtside : ∀ (S : Finset α), S.card = r - 1 → ∀ x y : α,
      x ∉ U → y ∉ U → x ∉ S → y ∉ S →
      insert x S ∈ H → insert y S ∈ H → x = y)
    (hdensity : (2 * r - 1) * M.card ≤ 2 * r * H.card)
    (hsmall : 3 * r * (U.card.choose (r - 1) + 2 * (H.filter (fun E => E ⊆ U)).card) ≤
      M.card) :
    M.card ≤ 3 * r * ∑ E ∈ H, (E.filter (fun x => E.erase x ∉ M)).card := by
  have hc := clean_edges_incidence_bound H M U r hunif houtside
  dsimp only at hc
  have hdensity' : 2 * r * M.card ≤ 2 * r * H.card + M.card := by
    rw [Nat.sub_mul, Nat.one_mul] at hdensity
    omega
  have hcount := Nat.mul_le_mul_left (3 * r) hc
  have hdensityScaled := Nat.mul_le_mul_left 3 hdensity'
  have hrm := Nat.mul_le_mul_right M.card hr
  nlinarith only [hcount, hdensityScaled, hsmall, hrm]

/-- The same bound with any uniform estimate of order `U.card ^ (r - 1)`
for the induced family. -/
theorem claim36_of_induced_power_bound {α : Type*} [DecidableEq α]
    (H M : Finset (Finset α)) (U : Finset α) (r C : ℕ) (hr : 3 ≤ r)
    (hunif : ∀ E ∈ H, E.card = r)
    (houtside : ∀ (S : Finset α), S.card = r - 1 → ∀ x y : α,
      x ∉ U → y ∉ U → x ∉ S → y ∉ S →
      insert x S ∈ H → insert y S ∈ H → x = y)
    (hdensity : (2 * r - 1) * M.card ≤ 2 * r * H.card)
    (hinduced : (H.filter (fun E => E ⊆ U)).card ≤ C * U.card ^ (r - 1))
    (hsmall : 3 * r * (1 + 2 * C) * U.card ^ (r - 1) ≤ M.card) :
    M.card ≤ 3 * r * ∑ E ∈ H, (E.filter (fun x => E.erase x ∉ M)).card := by
  apply claim36_of_induced_cost H M U r hr hunif houtside hdensity
  have hcost : U.card.choose (r - 1) + 2 * (H.filter (fun E => E ⊆ U)).card ≤
      (1 + 2 * C) * U.card ^ (r - 1) := by
    nlinarith only [hinduced, Nat.choose_le_pow U.card (r - 1)]
  exact (Nat.mul_le_mul_left (3 * r) hcost).trans (by simpa [Nat.mul_assoc] using hsmall)

/-- Count nonmissing one-vertex deletions either by the edge or by the deleted vertex. -/
theorem bad_link_mass_eq_vertex_sum {α : Type*} [DecidableEq α]
    (H M : Finset (Finset α)) (W : Finset α) (hW : ∀ E ∈ H, E ⊆ W) :
    (∑ E ∈ H, (E.filter (fun x => E.erase x ∉ M)).card) =
    ∑ x ∈ W, (((H.filter (fun E => x ∈ E)).image (fun E => E.erase x)) \ M).card := by
  have himage (x : α) : ((H.filter (fun E => x ∈ E)).image (fun E => E.erase x)) \ M =
      (H.filter (fun E => x ∈ E ∧ E.erase x ∉ M)).image (fun E => E.erase x) := by
    ext S
    simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨E, ⟨hE, hx⟩, rfl⟩, hM⟩
      exact ⟨E, ⟨hE, hx, hM⟩, rfl⟩
    · rintro ⟨E, ⟨hE, hx, hM⟩, rfl⟩
      exact ⟨⟨E, ⟨hE, hx⟩, rfl⟩, hM⟩
  have himageCard (x : α) :
      (((H.filter (fun E => x ∈ E)).image (fun E => E.erase x)) \ M).card =
      (H.filter (fun E => x ∈ E ∧ E.erase x ∉ M)).card := by
    rw [himage]
    apply card_image_of_injOn
    intro E hE G hG heq
    have hE' := (mem_filter.mp hE).2.1
    have hG' := (mem_filter.mp hG).2.1
    change E.erase x = G.erase x at heq
    exact (insert_erase hE').symm.trans (by rw [heq, insert_erase hG'])
  classical
  calc
    _ = ∑ E ∈ H, ∑ x ∈ W, if x ∈ E ∧ E.erase x ∉ M then 1 else 0 := by
      apply sum_congr rfl
      intro E hE
      rw [← card_filter]
      congr 1
      ext x
      simp only [mem_filter]
      exact ⟨fun h => ⟨hW E hE h.1, h⟩, And.right⟩
    _ = ∑ x ∈ W, ∑ E ∈ H, if x ∈ E ∧ E.erase x ∉ M then 1 else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro x _
      rw [himageCard, card_filter]

end Erdos643DeficitClaim36


/- Counting paths by the vertices of their two-element middle sets. -/

open scoped BigOperators

namespace Erdos643DeficitMiddleCounting

/-- Reindex the number of incidences between a finite family and its middle sets. -/
theorem sum_middle_incidence_card {V P : Type*} [DecidableEq V]
    (paths : Finset P) (middle : P → Finset V) (W : Finset V) (k : ℕ)
    (hW : ∀ p ∈ paths, middle p ⊆ W) (hcard : ∀ p ∈ paths, (middle p).card = k) :
    (∑ x ∈ W, (paths.filter (fun p => x ∈ middle p)).card) = k * paths.card := by
  calc
    _ = ∑ x ∈ W, ∑ p ∈ paths, if x ∈ middle p then 1 else 0 := by
      simp only [Finset.card_filter]
    _ = ∑ p ∈ paths, ∑ x ∈ W, if x ∈ middle p then 1 else 0 := Finset.sum_comm
    _ = ∑ _p ∈ paths, k := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (hW p hp), hcard p hp]
    _ = _ := by simp [Nat.mul_comm]

/-- A path with a two-element middle set contributes two to the sum over vertices. -/
theorem sum_middle_incidence_card_two {V P : Type*} [Fintype V] [DecidableEq V]
    (paths : Finset P) (middle : P → Finset V)
    (hcard : ∀ p ∈ paths, (middle p).card = 2) :
    (∑ x ∈ Finset.univ, (paths.filter (fun p => x ∈ middle p)).card) = 2 * paths.card :=
  sum_middle_incidence_card paths middle Finset.univ 2 (fun _ _ => Finset.subset_univ _) hcard

/-- The incidence identity in the real numbers, for the quadratic estimate. -/
theorem sum_middle_incidence_card_two_real {V P : Type*} [Fintype V] [DecidableEq V]
    (paths : Finset P) (middle : P → Finset V)
    (hcard : ∀ p ∈ paths, (middle p).card = 2) :
    (∑ x ∈ Finset.univ, ((paths.filter (fun p => x ∈ middle p)).card : ℝ)) =
      2 * (paths.card : ℝ) := by
  exact_mod_cast sum_middle_incidence_card_two paths middle hcard

end Erdos643DeficitMiddleCounting


/- The numerical conclusion of the star-deficit path count in Lemma 3.3. -/

namespace Erdos643DeficitFinalAlgebra

/-- The upper and lower counts in Lemma 3.3 contradict the assumed size of the
exceptional vertex set once the order of the hypergraph exceeds the indicated
threshold. -/
theorem incompatible_path_counts {r : ℕ} (hr : 0 < r) {n m u o : ℝ}
    (hn : 600 * (r : ℝ) ^ (4 * r + 3) < n) (hm : 0 < m)
    (hu : u ≤ n / (50 * (r : ℝ) ^ (4 * r + 3)))
    (hUpper : o ≤ (r : ℝ) ^ (4 * r) * (m ^ 2 / n ^ 2) * (u + 3))
    (hLower : m ^ 2 / (40 * (r : ℝ) ^ 3 * n) ≤ o) : False := by
  let R : ℝ := (r : ℝ) ^ (4 * r)
  let D : ℝ := (r : ℝ) ^ (4 * r + 3)
  let K : ℝ := m ^ 2 / (40 * (r : ℝ) ^ 3 * n ^ 2)
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hD : 0 < D := pow_pos hr' _
  have hn' : 0 < n := (mul_pos (by norm_num) hD).trans hn
  have hK : 0 < K := by dsimp [K]; positivity
  have hprod : D = R * (r : ℝ) ^ 3 := pow_add _ _ _
  have hcomp : K * n ≤ K * (40 * D * (u + 3)) := by
    calc
      K * n = m ^ 2 / (40 * (r : ℝ) ^ 3 * n) := by
        dsimp [K]
        field_simp
      _ ≤ o := hLower
      _ ≤ R * (m ^ 2 / n ^ 2) * (u + 3) := hUpper
      _ = K * (40 * D * (u + 3)) := by
        rw [hprod]
        dsimp [K]
        field_simp
  have hcount : n ≤ 40 * D * (u + 3) := (mul_le_mul_iff_right₀ hK).mp hcomp
  have hu' : u * (50 * D) ≤ n := (le_div_iff₀ (mul_pos (by norm_num) hD)).mp hu
  have hsmall : 40 * D * (u + 3) < n := by
    change 600 * D < n at hn
    nlinarith only [hu', hn]
  exact (not_lt_of_ge hcount) hsmall

/-- Conditional on the two path counts, the star deficit is at most
`n * Real.log n`. -/
theorem deficit_le_n_log_n {r : ℕ} (hr : 0 < r) {n m u : ℝ}
    (hn : 600 * (r : ℝ) ^ (4 * r + 3) < n)
    (hu : u ≤ n / (50 * (r : ℝ) ^ (4 * r + 3)))
    (hCounts : n * Real.log n < m → ∃ o : ℝ,
      o ≤ (r : ℝ) ^ (4 * r) * (m ^ 2 / n ^ 2) * (u + 3) ∧
      m ^ 2 / (40 * (r : ℝ) ^ 3 * n) ≤ o) :
    m ≤ n * Real.log n := by
  by_contra! hlarge
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hpow : (1 : ℝ) ≤ (r : ℝ) ^ (4 * r + 3) := one_le_pow₀ hr'
  have hn' : 1 ≤ n := by linarith
  have hm : 0 < m := (mul_nonneg (by linarith) (Real.log_nonneg hn')).trans_lt hlarge
  obtain ⟨o, hUpper, hLower⟩ := hCounts hlarge
  exact incompatible_path_counts hr hn hm hu hUpper hLower

end Erdos643DeficitFinalAlgebra


namespace Erdos643DeficitPaths

open Finset Erdos643StarLinks Erdos643DeficitLinkDegree Erdos643PathCountUpper
open Erdos643DeficitPairs Erdos643DeficitLocalLower Erdos643DeficitClaim37Algebra

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem local_path_count {F : Finset (Finset V)} {v u : V} {t : ℕ} (ht : 4 ≤ t)
    (hfree : ¬ F.HasRepeatedDisjointUnion) :
    let d : ℝ := (goodLinks F v t u).card
    let Δ : ℝ := peak F v t (t - 3)
    d ^ 2 / (t : ℝ) - 3 * (t : ℝ) ^ 2 * Δ * d ≤
      (((orderedPaths F v t).filter (fun p => u ∈ p.2)).card : ℝ) := by
  classical
  let G := goodLinks F v t u
  let Δ : ℝ := peak F v t (t - 3)
  change (G.card : ℝ) ^ 2 / (t : ℝ) - 3 * (t : ℝ) ^ 2 * Δ * G.card ≤ _
  by_cases hG : G.Nonempty
  · obtain ⟨T₀,hT₀⟩ := hG
    have hTm := mem_offLinks_iff.mp (Finset.mem_sdiff.mp hT₀).1
    have hcx : ∀ x ∈ T₀, x ≠ u := by
      intro x hx heq
      exact Finset.disjoint_left.mp hTm.2.1 (by simp) (heq ▸ hx)
    have htpos : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    have hTcard : (T₀.card : ℝ) ≤ t := by
      exact_mod_cast (hTm.1.le.trans (Nat.sub_le t 1))
    let g (x : V) : ℝ := (goodBucket F v t u x).card
    let k (x : V) : ℝ := (exceptionalLink F v t (insert x {u}) (t - 2)).card
    let a (x : V) : ℝ := (pairedRemainders F v t (insert x {u}) (t - 2)).card
    have hcover : (G.card : ℝ) ≤ ∑ x ∈ T₀, g x := by
      dsimp only [G, g]
      exact_mod_cast (bucket_cover ht hfree hT₀)
    have hg : ∀ x ∈ T₀, 0 ≤ g x ∧ g x ≤ (G.card : ℝ) := by
      intro x _
      exact ⟨by dsimp [g]; positivity,
        by dsimp only [g, goodBucket, G]; exact_mod_cast (Finset.card_filter_le (s := G) (fun T => x ∈ T))⟩
    have hremove : ∀ x ∈ T₀, g x ≤ k x + (t : ℝ) * Δ := by
      intro x hx
      dsimp only [g, k, Δ]
      exact_mod_cast (good_bucket_le_exceptional_plus_peak (v := v) ht (hcx x hx) hfree)
    have hpairs : ∀ x ∈ T₀, (k x) ^ 2 - ((t : ℝ) * Δ) * k x ≤ a x := by
      intro x hx
      have hsize : (insert x ({u} : Finset V)).card = t - (t - 2) := by
        rw [Finset.card_insert_of_notMem (by simp [hcx x hx]), Finset.card_singleton]
        omega
      simpa only [show t - 2 - 1 = t - 3 by omega] using paired_remainders_card_lower
        (F := F) (v := v) (show 1 ≤ t - 2 by omega) (Nat.sub_le t 2) hsize
    have hlow := ordered_bucket_count_lower T₀ g k a htpos (by positivity)
      (show 0 ≤ (t : ℝ) * Δ by dsimp [Δ]; positivity) hTcard hcover hg
      (fun x _ => by dsimp [a]; positivity) hremove hpairs
    have hpath : (∑ x ∈ T₀, a x) ≤ (((orderedPaths F v t).filter (fun p => u ∈ p.2)).card : ℝ) := by
      dsimp only [a]
      exact_mod_cast (bucket_pairs_le_paths hT₀)
    rw [show 3 * ((t : ℝ) * Δ) * (t : ℝ) * (G.card : ℝ) =
      3 * (t : ℝ) ^ 2 * Δ * G.card by ring] at hlow
    exact hlow.trans hpath
  · have hz := Finset.not_nonempty_iff_eq_empty.mp hG
    simp [hz]

theorem singleton_link_eq_deletions {F : Finset (Finset V)} {v u : V} {t : ℕ}
    (hF : F.IsUniform t) :
    offLinks F v {u} (t - 1) =
      ((F.filter (fun E => v ∉ E)).filter (fun E => u ∈ E)).image (fun E => E.erase u) := by
  ext T
  constructor
  · intro hT
    obtain ⟨_, hd, he, hv⟩ := mem_offLinks_iff.mp hT
    have hu : u ∉ T := fun h => Finset.disjoint_left.mp hd (by simp) h
    refine Finset.mem_image.mpr ⟨insert u T, ?_, Finset.erase_insert hu⟩
    rw [Finset.singleton_union] at he hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨he, hv⟩, by simp⟩
  · intro hT
    obtain ⟨E,hE,rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨hIn,hu⟩ := Finset.mem_filter.mp hE
    obtain ⟨hEF,hv⟩ := Finset.mem_filter.mp hIn
    have hEq : ({u} : Finset V) ∪ E.erase u = E := by
      rw [Finset.singleton_union, Finset.insert_erase hu]
    apply mem_offLinks_iff.mpr
    refine ⟨by rw [Finset.card_erase_of_mem hu, hF E hEF], ?_, hEq.symm ▸ hEF, hEq.symm ▸ hv⟩
    simp

theorem good_link_mass_eq {F : Finset (Finset V)} {v : V} {t : ℕ}
    (hF : F.IsUniform t) :
    let H := F.filter (fun E => v ∉ E)
    let M := missingLinks F v t
    (∑ E ∈ H, (E.filter (fun u => E.erase u ∉ M)).card) =
      ∑ u ∈ (Finset.univ : Finset V), (goodLinks F v t u).card := by
  dsimp only
  rw [Erdos643DeficitClaim36.bad_link_mass_eq_vertex_sum _ _ Finset.univ
    (fun E _ => Finset.subset_univ E)]
  apply Finset.sum_congr rfl
  intro u _
  simp only [goodLinks, exceptional_full_eq_missing, singleton_link_eq_deletions hF]

end Erdos643DeficitPaths


namespace Erdos643DeficitPaths

open Finset Filter Erdos643StarLinks Erdos643DeficitLinkDegree Erdos643PathCountUpper
open Erdos643DeficitLocalLower Erdos643DeficitClaim37Algebra
open Erdos643CommonFiller Erdos643ExceptionalBounds

/- A coefficient depending only on the uniformity for the induced-family edge bound. -/
def InducedBound (K : ℕ → ℕ) : Prop :=
  ∀ t : ℕ, 4 ≤ t → ∀ (n : ℕ) (U : Finset (Fin n)) (G : Finset (Finset (Fin n))),
    G.IsUniform t → ¬ G.HasRepeatedDisjointUnion → (∀ E ∈ G, E ⊆ U) →
      G.card ≤ K t * U.card ^ (t - 1)

private theorem exceptional_scaled {n t : ℕ} {F : Finset (Finset (Fin n))} {v : Fin n}
    (ht : 4 ≤ t) (hn : 6 * t ≤ n) (i : ℕ) (hi : i ≤ t - 1) :
    (exceptional F v t i).card * n ^ (t - 1 - i) ≤ t ^ (2 * t) * (missingLinks F v t).card := by
  apply incidence_to_exceptional_bound_sharp ht hn hi
  apply exceptional_card_bound (missing_uniform F v t) (exceptional_uniform F v t i)
  intro T hT
  simpa only [Fintype.card_fin] using (Finset.mem_filter.mp hT).2

theorem path_count_upper {n t : ℕ} {F : Finset (Finset (Fin n))} {v : Fin n}
    {U : Finset (Fin n)} (ht : 4 ≤ t) (hn : 6 * t ≤ n)
    (hfree : ¬ F.HasRepeatedDisjointUnion)
    (hOutside : ∀ S : Finset (Fin n), S.card = t - 1 →
      ((Finset.univ.filter (fun x => x ∉ S ∧ insert x S ∈ F.filter (fun E => v ∉ E))) \ U).card ≤ 1) :
    let m : ℝ := (missingLinks F v t).card
    ((orderedPaths F v t).card : ℝ) ≤
      (t : ℝ) ^ (4 * t) * (m ^ 2 / (n : ℝ) ^ 2) * ((U.card : ℝ) + 3) := by
  dsimp only
  let m : ℝ := (missingLinks F v t).card
  let q : ℝ := (exceptional F v t (t - 2)).card
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hq := exceptional_scaled (F := F) (v := v) ht hn (t - 2) (by omega)
  rw [show t - 1 - (t - 2) = 1 by omega, pow_one] at hq
  have hq' : q * (n : ℝ) ≤ (t : ℝ) ^ (2 * t) * m := by
    dsimp only [q, m]
    exact_mod_cast hq
  have hqle : q ≤ (t : ℝ) ^ (2 * t) * m / (n : ℝ) := (le_div_iff₀ hnpos).mpr hq'
  have hcount : ((orderedPaths F v t).card : ℝ) ≤ q ^ 2 * ((U.card : ℝ) + 3) := by
    dsimp only [q]
    exact_mod_cast (ordered_paths_card_le (v := v) ht hfree hOutside)
  calc
    _ ≤ q ^ 2 * ((U.card : ℝ) + 3) := hcount
    _ ≤ ((t : ℝ) ^ (2 * t) * m / (n : ℝ)) ^ 2 * ((U.card : ℝ) + 3) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by dsimp [q]; positivity) hqle _) (by positivity)
    _ = _ := by
      rw [div_pow, mul_pow, ← pow_mul]
      congr 1
      rw [show 2 * t * 2 = 4 * t by omega]
      ring

theorem path_degree_bound {n t : ℕ} {F : Finset (Finset (Fin n))} {v : Fin n}
    (ht : 4 ≤ t) (hn : 6 * t ≤ n) (hfree : ¬ F.HasRepeatedDisjointUnion) :
    (peak F v t (t - 3) : ℝ) ≤
      ((t - 3 : ℕ) : ℝ) * (t : ℝ) ^ (2 * t) * ((missingLinks F v t).card : ℝ) /
      (n : ℝ) ^ 2 + (t : ℝ) ^ (t - 3) := by
  have hbound := peak_bound_scaled (F := F) (v := v) (m := (missingLinks F v t).card)
    (c := t ^ (2 * t)) (show t ≤ n by omega) hfree
    (fun j _ hj => exceptional_scaled ht hn j hj) (i := t - 3) (by omega)
  rw [show t - 1 - (t - 3) = 2 by omega] at hbound
  have hcast : (peak F v t (t - 3) : ℝ) * (n : ℝ) ^ 2 ≤
      ((t - 3 : ℕ) : ℝ) * (t : ℝ) ^ (2 * t) * ((missingLinks F v t).card : ℝ) +
        (t : ℝ) ^ (t - 3) * (n : ℝ) ^ 2 := by exact_mod_cast hbound
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hdiv := (le_div_iff₀ (pow_pos hnpos 2)).mpr hcast
  calc
    _ ≤ _ := hdiv
    _ = _ := by field_simp

theorem path_mass_lower {K : ℕ → ℕ} (hinduced : InducedBound K)
    {n t : ℕ} {F : Finset (Finset (Fin n))} {v : Fin n} {U : Finset (Fin n)}
    (ht : 4 ≤ t) (hF : F.IsUniform t) (hfree : ¬ F.HasRepeatedDisjointUnion)
    (hOutside : ∀ S : Finset (Fin n), S.card = t - 1 →
      ((Finset.univ.filter (fun x => x ∉ S ∧ insert x S ∈ F.filter (fun E => v ∉ E))) \ U).card ≤ 1)
    (hden : (2 * t - 1) * (missingLinks F v t).card ≤ 2 * t * (F.filter (fun E => v ∉ E)).card)
    (hsmall : 3 * t * (1 + 2 * K t) * U.card ^ (t - 1) ≤ (missingLinks F v t).card) :
    ((missingLinks F v t).card : ℝ) / (3 * (t : ℝ)) ≤
      ∑ u ∈ (Finset.univ : Finset (Fin n)), ((goodLinks F v t u).card : ℝ) := by
  let H := F.filter (fun E => v ∉ E)
  let M := missingLinks F v t
  let I := H.filter (fun E => E ⊆ U)
  have hH : H.IsUniform t := fun E hE => hF E (Finset.mem_filter.mp hE).1
  have hIsub : I ⊆ F := fun E hE => (Finset.mem_filter.mp (Finset.mem_filter.mp hE).1).1
  have hIfree : ¬ I.HasRepeatedDisjointUnion := by
    intro hI
    obtain ⟨A,hA,B,hB,C,hC,D,hD,hRest⟩ := hI
    exact hfree ⟨A,hIsub hA,B,hIsub hB,C,hIsub hC,D,hIsub hD,hRest⟩
  have hI := hinduced t ht n U I (fun E hE => hF E (hIsub hE)) hIfree
    (fun E hE => (Finset.mem_filter.mp hE).2)
  have hOut : ∀ (S : Finset (Fin n)), S.card = t - 1 → ∀ x y : Fin n,
      x ∉ U → y ∉ U → x ∉ S → y ∉ S → insert x S ∈ H → insert y S ∈ H → x = y := by
    intro S hS x y hxU hyU hxS hyS hx hy
    have hcount := hOutside S hS
    let L := (Finset.univ.filter (fun x => x ∉ S ∧ insert x S ∈ H)) \ U
    have hxL : x ∈ L := Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS, hx⟩, hxU⟩
    have hyL : y ∈ L := Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyS, hy⟩, hyU⟩
    exact Finset.card_le_one_iff.mp hcount hxL hyL

  have hmass := Erdos643DeficitClaim36.claim36_of_induced_power_bound H M U t (K t)
    (show 3 ≤ t by omega) hH hOut hden hI hsmall
  rw [good_link_mass_eq hF] at hmass
  apply (div_le_iff₀ (show (0 : ℝ) < 3 * (t : ℝ) by exact_mod_cast (show 0 < 3 * t by omega))).mpr
  rw [mul_comm]
  exact_mod_cast hmass

end Erdos643DeficitPaths


namespace Erdos643DeficitPaths

open Finset Filter Erdos643StarLinks Erdos643DeficitLinkDegree Erdos643PathCountUpper
open Erdos643DeficitLocalLower Erdos643DeficitClaim37Algebra Erdos643DeficitFinalAlgebra

/-- The full star-deficit estimate follows from a coarse bound on induced subgraphs. -/
theorem star_deficit_bound {K : ℕ → ℕ} (hinduced : InducedBound K) :
    Erdos643DeficitApplication.StarDeficitEstimate K := by
  intro t ht
  have htpos : 0 < t := by omega
  have htr : (0 : ℝ) < t := by exact_mod_cast htpos
  let C : ℝ := ((t - 3 : ℕ) : ℝ) * (t : ℝ) ^ (2 * t)
  let B : ℝ := (t : ℝ) ^ (t - 3)
  filter_upwards [eventually_ge_atTop (6 * t), eventually_gt_atTop (600 * t ^ (4 * t + 3)),
    eventually_degree_error_small htr C B] with n hn hthreshold herror
  intro F hF hfree v U _
  dsimp only
  intro hmH hU hUcost hOut
  let M := missingLinks F v t
  let m := (n - 1).choose (t - 1) - (F.filter (fun E => v ∈ E)).card
  have hM : M.card = m := by simpa [M, m] using missing_card v hF
  have hUpper := path_count_upper (v := v) ht hn hfree hOut
  change ((orderedPaths F v t).card : ℝ) ≤
    (t : ℝ) ^ (4 * t) * ((M.card : ℝ) ^ 2 / (n : ℝ) ^ 2) * ((U.card : ℝ) + 3) at hUpper
  rw [hM] at hUpper
  change (m : ℝ) ≤ (n : ℝ) * Real.log n
  refine deficit_le_n_log_n htpos (by exact_mod_cast hthreshold) hU ?_
  intro hlarge
  let P := orderedPaths F v t
  refine ⟨(P.card : ℝ), hUpper, ?_⟩
  let d (u : Fin n) : ℝ := (goodLinks F v t u).card
  let a (u : Fin n) : ℝ := ((P.filter (fun p => u ∈ p.2)).card : ℝ)
  let Δ : ℝ := peak F v t (t - 3)
  let V : Finset (Fin n) := Finset.univ
  let b : ℕ := 3 * t * (1 + 2 * K t)
  have hb' : 0 < b := by dsimp only [b]; positivity
  have hb : (0 : ℝ) < b := by exact_mod_cast hb'
  have hcostReal : (U.card : ℝ) ^ (t - 1) ≤ (m : ℝ) / (b : ℝ) := hUcost
  have hsmall : b * U.card ^ (t - 1) ≤ M.card := by
    rw [hM]
    have this := (le_div_iff₀ hb).mp hcostReal
    rw [mul_comm] at this
    exact_mod_cast this
  have hmass : (m : ℝ) / (3 * (t : ℝ)) ≤ ∑ u ∈ V, d u := by
    rw [← hM]
    exact path_mass_lower hinduced ht hF hfree hOut (hM ▸ hmH) hsmall
  have hdeg : Δ ≤ C * (m : ℝ) / (n : ℝ) ^ 2 + B := by
    have hD := path_degree_bound (v := v) ht hn hfree
    change Δ ≤ C * (M.card : ℝ) / (n : ℝ) ^ 2 + B at hD
    simpa only [hM] using hD
  have herr := herror.2 (by positivity : 0 ≤ (m : ℝ)) hlarge.le hdeg hmass
  have hlocal : ∀ u ∈ V, (d u) ^ 2 / (t : ℝ) - 3 * (t : ℝ) ^ 2 * Δ * d u ≤ a u :=
    fun u _ => local_path_count (v := v) (u := u) ht hfree
  have hmid (p) (hp : p ∈ P) : p.2.card = 2 := by
    change p ∈ orderedPaths F v t at hp
    unfold orderedPaths at hp
    exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).1).2
  have hdouble : (∑ u ∈ V, a u) ≤ 2 * (P.card : ℝ) :=
    (Erdos643DeficitMiddleCounting.sum_middle_incidence_card_two_real P Sigma.snd hmid).le
  have hncard : (V.card : ℝ) ≤ n := by simp [V]
  have hLower := ordered_total_lower V d a htr herror.1 (show 0 ≤ (m : ℝ) by positivity)
    hncard hmass herr hlocal hdouble
  have hden : 36 * (t : ℝ) ^ 3 * (n : ℝ) ≤ 40 * (t : ℝ) ^ 3 * (n : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
      herror.1.le
  have hdenpos : 0 < 36 * (t : ℝ) ^ 3 * (n : ℝ) :=
    mul_pos (mul_pos (by norm_num) (pow_pos htr _)) herror.1
  exact (div_le_div_of_nonneg_left (sq_nonneg (m : ℝ)) hdenpos hden).trans hLower

end Erdos643DeficitPaths

/- Total charge for disjoint-union-free tripartite triples. -/

open scoped BigOperators

namespace Erdos643.CrudeBound

abbrev Triple (α : Type*) := Fin 3 → α
abbrev Replacement (α : Type*) := Fin 3 × α

variable {α : Type*} [DecidableEq α]

def replacements [Fintype α] (H : Finset (Triple α)) (e : Triple α) : Finset (Replacement α) :=
  Finset.univ.filter fun p => p.2 ≠ e p.1 ∧ Function.update e p.1 p.2 ∈ H

def commonLink (H : Finset (Triple α)) (i : Fin 3) (x y : α) : Finset (Triple α) :=
  H.filter fun u => u i = x ∧ Function.update u i y ∈ H

def localAdj (H : Finset (Triple α)) (e : Triple α) (p q : Replacement α) : Prop :=
  p.1 ≠ q.1 ∧ Function.update (Function.update e p.1 p.2) q.1 q.2 ∈ H

def tupleDisjointUnionFree {ι : Type*} (H : Finset (ι → α)) : Prop :=
  ∀ e ∈ H, ∀ f ∈ H, ∀ g ∈ H, ∀ h ∈ H,
    (∀ i, e i ≠ f i) →
    (∀ i, (e i = g i ∧ f i = h i) ∨ (e i = h i ∧ f i = g i)) →
    (e = g ∧ f = h) ∨ (e = h ∧ f = g)

abbrev disjointUnionFree (H : Finset (Triple α)) : Prop := tupleDisjointUnionFree H

variable [Fintype α]

noncomputable def charge (H : Finset (Triple α)) (e : Triple α) : ℝ :=
  ∑ p ∈ replacements H e, 1 / ((commonLink H p.1 (e p.1) p.2).card : ℝ)

theorem sum_charge_eq (H : Finset (Triple α)) :
    (∑ e ∈ H, charge H e) = ∑ p : Replacement α, ∑ x : α,
      if x ≠ p.2 ∧ (commonLink H p.1 x p.2).Nonempty then (1 : ℝ) else 0 := by
  classical
  simp only [charge, replacements, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.sum_fiberwise H (fun e => e p.1)]
  apply Finset.sum_congr rfl
  intro x _
  have hreplace : (∑ e ∈ H.filter (fun e => e p.1 = x),
      if p.2 ≠ e p.1 ∧ Function.update e p.1 p.2 ∈ H then
        1 / ((commonLink H p.1 (e p.1) p.2).card : ℝ) else 0) =
      ∑ e ∈ H.filter (fun e => e p.1 = x),
        if p.2 ≠ x ∧ Function.update e p.1 p.2 ∈ H then
          1 / ((commonLink H p.1 x p.2).card : ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro e he
    rw [(Finset.mem_filter.mp he).2]
  rw [hreplace]
  by_cases hne : x ≠ p.2
  · simp only [ne_eq, hne, Ne.symm hne, not_false_eq_true, true_and]
    rw [← Finset.sum_filter]
    change (∑ _ ∈ (H.filter (fun e => e p.1 = x)).filter
        (fun e => Function.update e p.1 p.2 ∈ H),
      1 / ((commonLink H p.1 x p.2).card : ℝ)) = _
    rw [Finset.filter_filter]
    change (∑ _ ∈ commonLink H p.1 x p.2,
      1 / ((commonLink H p.1 x p.2).card : ℝ)) = _
    rw [Finset.sum_const, nsmul_eq_mul]
    by_cases hpositive : (commonLink H p.1 x p.2).Nonempty
    · have hcard : ((commonLink H p.1 x p.2).card : ℝ) ≠ 0 := by
        exact_mod_cast hpositive.card_ne_zero
      simp [hpositive, hcard, div_eq_mul_inv]
    · have hempty : commonLink H p.1 x p.2 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hpositive
      simp [hempty]
  · have heq : x = p.2 := not_ne_iff.mp hne
    simp [heq]

theorem sum_charge_le (H : Finset (Triple α)) :
    (∑ e ∈ H, charge H e) ≤ 3 * (Fintype.card α : ℝ) ^ 2 := by
  classical
  rw [sum_charge_eq]
  calc
    _ ≤ ∑ _ : Replacement α, ∑ _ : α, (1 : ℝ) := by
      refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun x _ => ?_
      split <;> norm_num
    _ = _ := by simp [Fintype.card_prod, pow_two, mul_assoc]

theorem card_inactive_le (H : Finset (Triple α)) :
    (H.filter fun e => ¬ (replacements H e).Nonempty).card ≤ (Fintype.card α) ^ 2 := by
  classical
  have hcap : (H.filter fun e => ¬ (replacements H e).Nonempty).card ≤
      (Finset.univ : Finset (α × α)).card := by
    apply Finset.card_le_card_of_injOn (fun e : Triple α => (e 0, e 1))
    · intro e _
      exact Finset.mem_univ _
    · intro e he f hf heq
      by_contra hne
      have h0 : e 0 = f 0 := congrArg Prod.fst heq
      have h1 : e 1 = f 1 := congrArg Prod.snd heq
      have h2 : f 2 ≠ e 2 := by
        intro h
        apply hne
        funext i
        fin_cases i
        · exact h0
        · exact h1
        · exact h.symm
      have hup : Function.update e 2 (f 2) = f := by
        funext i
        fin_cases i
        · simpa using h0
        · simpa using h1
        · simp
      have hfH := (Finset.mem_filter.mp hf).1
      have htag : ((2 : Fin 3), f 2) ∈ replacements H e := by
        simp [replacements, h2, hup, hfH]
      exact (Finset.mem_filter.mp he).2 ⟨_, htag⟩
  simpa [Fintype.card_prod, pow_two] using hcap

theorem card_le_of_charge_ge_one (H : Finset (Triple α))
    (hpoint : ∀ e ∈ H, (replacements H e).Nonempty → 1 ≤ charge H e) :
    H.card ≤ 4 * (Fintype.card α) ^ 2 := by
  classical
  let active := H.filter fun e => (replacements H e).Nonempty
  have hactive : (active.card : ℝ) ≤ 3 * (Fintype.card α : ℝ) ^ 2 := calc
    (active.card : ℝ) = ∑ _ ∈ active, (1 : ℝ) := by simp
    _ ≤ ∑ e ∈ active, charge H e := by
      apply Finset.sum_le_sum
      intro e he
      exact hpoint e (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2
    _ ≤ ∑ e ∈ H, charge H e := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro e _ _
      exact Finset.sum_nonneg fun _ _ => by positivity
    _ ≤ _ := sum_charge_le H
  have hactive' : active.card ≤ 3 * (Fintype.card α) ^ 2 := by exact_mod_cast hactive
  have hpartition := Finset.card_filter_add_card_filter_not (s := H)
    (fun e => (replacements H e).Nonempty)
  have hinactive := card_inactive_le H
  change active.card + (H.filter fun e => ¬ (replacements H e).Nonempty).card = H.card at hpartition
  omega

theorem card_sum_tuple_le_of_tripartite_bound [AddGroup α] {k C : ℕ}
    (F : Finset (Sum (Fin k) (Fin 3) → α)) (hF : tupleDisjointUnionFree F)
    (hbase : ∀ H : Finset (Triple α), disjointUnionFree H →
      H.card ≤ C * (Fintype.card α) ^ 2) :
    F.card ≤ C * (Fintype.card α) ^ (k + 2) := by
  classical
  let shift (e : Sum (Fin k) (Fin 3) → α) (i : Fin k) := e (.inl i) - e (.inr 0)
  let project (e : Sum (Fin k) (Fin 3) → α) : Triple α := fun i => e (.inr i)
  have hfiber (σ : Fin k → α) :
      (F.filter fun e => shift e = σ).card ≤ C * (Fintype.card α) ^ 2 := by
    let fiber := F.filter fun e => shift e = σ
    have hcoord {e f : Sum (Fin k) (Fin 3) → α} (he : e ∈ fiber) (hf : f ∈ fiber)
        (i : Fin k) : e (.inl i) = f (.inl i) ↔ project e 0 = project f 0 := by
      have hshift := (Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm
      have hi := congrFun hshift i
      change e (.inl i) - project e 0 = f (.inl i) - project f 0 at hi
      constructor
      · intro h
        rw [h] at hi
        simp only [sub_eq_add_neg] at hi
        exact neg_injective (add_left_cancel hi)
      · intro h
        rw [h] at hi
        simp only [sub_eq_add_neg] at hi
        exact add_right_cancel hi
    have hinj : Set.InjOn project fiber := by
      intro e he f hf h
      funext i
      rcases i with i | i
      · exact (hcoord he hf i).mpr (congrFun h 0)
      · exact congrFun h i
    have hfree : disjointUnionFree (fiber.image project) := by
      intro E hE G hG A hA B hB HD HUnion
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hE
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hG
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hB
      have hd : ∀ i, e i ≠ g i := by
        intro i
        rcases i with i | i
        · exact fun hi => HD 0 ((hcoord he hg i).mp hi)
        · exact HD i
      have hu : ∀ i, (e i = a i ∧ g i = b i) ∨ (e i = b i ∧ g i = a i) := by
        intro i
        rcases i with i | i
        · rcases HUnion 0 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
          · exact Or.inl ⟨(hcoord he ha i).mpr h₁, (hcoord hg hb i).mpr h₂⟩
          · exact Or.inr ⟨(hcoord he hb i).mpr h₁, (hcoord hg ha i).mpr h₂⟩
        · exact HUnion i
      rcases hF e (Finset.mem_filter.mp he).1 g (Finset.mem_filter.mp hg).1
          a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hd hu with
          ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Or.inl ⟨congrArg project h₁, congrArg project h₂⟩
      · exact Or.inr ⟨congrArg project h₁, congrArg project h₂⟩
    rw [← Finset.card_image_of_injOn hinj]
    exact hbase _ hfree
  have hcount := Finset.card_eq_sum_card_fiberwise (s := F) (t := Finset.univ)
    (f := shift) (fun _ _ => Finset.mem_univ _)
  calc
    F.card = ∑ σ : Fin k → α, (F.filter fun e => shift e = σ).card := hcount
    _ ≤ ∑ _ : Fin k → α, C * (Fintype.card α) ^ 2 := Finset.sum_le_sum fun σ _ => hfiber σ
    _ = _ := by simp [pow_add, Nat.mul_left_comm]

theorem card_fin_tuple_le_of_tripartite_bound [AddGroup α] {k C : ℕ}
    (F : Finset (Fin (k + 3) → α)) (hF : tupleDisjointUnionFree F)
    (hbase : ∀ H : Finset (Triple α), disjointUnionFree H →
      H.card ≤ C * (Fintype.card α) ^ 2) :
    F.card ≤ C * (Fintype.card α) ^ (k + 2) := by
  classical
  let coord : Sum (Fin k) (Fin 3) ≃ Fin (k + 3) := finSumFinEquiv
  let rearrange (e : Fin (k + 3) → α) : Sum (Fin k) (Fin 3) → α := e ∘ coord
  have hinj : Function.Injective rearrange := by
    intro e f heq
    funext i
    simpa [rearrange] using congrFun heq (coord.symm i)
  have hfree : tupleDisjointUnionFree (F.image rearrange) := by
    intro E hE G hG A hA B hB HD HUnion
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hG
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hB
    have hd : ∀ i, e i ≠ g i := by
      intro i
      simpa [rearrange] using HD (coord.symm i)
    have hu : ∀ i, (e i = a i ∧ g i = b i) ∨ (e i = b i ∧ g i = a i) := by
      intro i
      simpa [rearrange] using HUnion (coord.symm i)
    rcases hF e he g hg a ha b hb hd hu with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl ⟨congrArg rearrange h₁, congrArg rearrange h₂⟩
    · exact Or.inr ⟨congrArg rearrange h₁, congrArg rearrange h₂⟩
  rw [← Finset.card_image_of_injective F hinj]
  exact card_sum_tuple_le_of_tripartite_bound _ hfree hbase

end Erdos643.CrudeBound

namespace Erdos643.CrudeBound

variable {α : Type*} [DecidableEq α] [Fintype α]

private theorem reciprocal_degrees_ge_one {P I : Type*} [DecidableEq P] [DecidableEq I]
    (A : Finset P) (tag : P → I) (R : P → P → Prop) (hne : A.Nonempty)
    (hsymm : ∀ ⦃p q⦄, R p q → R q p) (hdiff : ∀ p q, R p q → tag p ≠ tag q)
    (hconcentrated : ∀ p ∈ A, ∀ q ∈ A, ∀ r ∈ A, R p q → R p r → tag q = tag r) :
    letI : DecidableRel R := Classical.decRel _
    1 ≤ ∑ p ∈ A, 1 / (((A.filter (R p)).card : ℝ) + 1) := by
  classical
  let neighbors (p : P) := A.filter (R p)
  let weight (p : P) : ℝ := 1 / ((neighbors p).card + 1)
  change 1 ≤ ∑ p ∈ A, weight p
  by_cases he : ∃ p ∈ A, ∃ q ∈ A, R p q
  · obtain ⟨p, hp, q, hq, hpq⟩ := he
    let active (i j : I) := A.filter fun x => tag x = i ∧ ∃ y ∈ A, tag y = j ∧ R x y
    let L := active (tag p) (tag q)
    let K := active (tag q) (tag p)
    have hpL : p ∈ L := Finset.mem_filter.mpr ⟨hp, rfl, q, hq, rfl, hpq⟩
    have hqK : q ∈ K := Finset.mem_filter.mpr ⟨hq, rfl, p, hp, rfl, hsymm hpq⟩
    have hsub (i j : I) {x : P} (hx : x ∈ active i j) : neighbors x ⊆ active j i := by
      intro y hy
      obtain ⟨hxA, hxi, z, hzA, hzj, hxz⟩ := Finset.mem_filter.mp hx
      obtain ⟨hyA, hxy⟩ := Finset.mem_filter.mp hy
      have hyj : tag y = j := (hconcentrated x hxA y hyA z hzA hxy hxz).trans hzj
      exact Finset.mem_filter.mpr ⟨hyA, hyj, x, hxA, hxi, hsymm hxy⟩
    have hcharge (i j : I) :
        ((active i j).card : ℝ) / ((active j i).card + 1) ≤
          ∑ x ∈ active i j, weight x := by
      calc
        _ = ∑ _x ∈ active i j, 1 / (((active j i).card : ℝ) + 1) := by
          simp [div_eq_mul_inv]
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro x hx
          apply one_div_le_one_div_of_le (by positivity)
          gcongr
          exact hsub i j hx
    have hdis : Disjoint L K := by
      refine Finset.disjoint_left.mpr ?_
      intro x hx hy
      exact hdiff p q hpq
        ((Finset.mem_filter.mp hx).2.1.symm.trans (Finset.mem_filter.mp hy).2.1)
    have hcover : L ∪ K ⊆ A :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have ha : (1 : ℝ) ≤ L.card := by exact_mod_cast Finset.card_pos.mpr ⟨p, hpL⟩
    have hb : (1 : ℝ) ≤ K.card := by exact_mod_cast Finset.card_pos.mpr ⟨q, hqK⟩
    let a : ℝ := L.card
    let b : ℝ := K.card
    have hpos : 0 < (a + 1) * (b + 1) := by positivity
    have hab : 1 ≤ a * b := one_le_mul_of_one_le_of_one_le ha hb
    have hfrac : 1 ≤ a / (b + 1) + b / (a + 1) := by
      calc
        (1 : ℝ) = ((a + 1) * (b + 1)) / ((a + 1) * (b + 1)) :=
          (div_self (ne_of_gt hpos)).symm
        _ ≤ (a * (a + 1) + b * (b + 1)) / ((a + 1) * (b + 1)) := by
          apply div_le_div_of_nonneg_right _ hpos.le
          nlinarith only [hab, sq_nonneg (a - b)]
        _ = _ := by
          have ha' : (a + 1) ≠ 0 := by positivity
          have hb' : (b + 1) ≠ 0 := by positivity
          field_simp
    calc
      1 ≤ a / (b + 1) + b / (a + 1) := hfrac
      _ ≤ (∑ x ∈ L, weight x) + (∑ x ∈ K, weight x) :=
        (add_le_add (hcharge _ _) (hcharge _ _))
      _ = ∑ x ∈ L ∪ K, weight x := (Finset.sum_union hdis).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => by
        dsimp [weight]
        positivity
  · obtain ⟨p, hp⟩ := hne
    have hempty : neighbors p = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨hqA, hpq⟩ := Finset.mem_filter.mp hq
      exact he ⟨p, hp, q, hqA, hpq⟩
    calc
      1 = weight p := by simp [weight, hempty]
      _ ≤ _ := Finset.single_le_sum (f := weight) (fun _ _ => by
        dsimp [weight]
        positivity) hp

private theorem mem_replacements_iff {H : Finset (Triple α)} {e : Triple α}
    {p : Replacement α} :
    p ∈ replacements H e ↔ p.2 ≠ e p.1 ∧ Function.update e p.1 p.2 ∈ H := by
  simp [replacements]

omit [DecidableEq α] [Fintype α] in
private theorem local_adj_symm {H : Finset (Triple α)} {e : Triple α}
    {p q : Replacement α} (h : localAdj H e p q) : localAdj H e q p := by
  obtain ⟨hne, hmem⟩ := h
  exact ⟨hne.symm, Function.update_comm hne _ _ _ ▸ hmem⟩

private theorem local_adj_concentrated {H : Finset (Triple α)} {e : Triple α}
    (hfree : disjointUnionFree H) {p q r : Replacement α}
    (hp : p ∈ replacements H e) (hq : q ∈ replacements H e) (hr : r ∈ replacements H e)
    (hpq : localAdj H e p q) (hpr : localAdj H e p r) : q.1 = r.1 := by
  obtain ⟨hpVal, _⟩ := mem_replacements_iff.mp hp
  obtain ⟨hqVal, hqH⟩ := mem_replacements_iff.mp hq
  obtain ⟨hrVal, hrH⟩ := mem_replacements_iff.mp hr
  obtain ⟨hpq, hpqH⟩ := hpq
  obtain ⟨hpr, hprH⟩ := hpr
  by_contra hqr
  have hrq : r.1 ≠ q.1 := fun h => hqr h.symm
  let qe := Function.update e q.1 q.2
  let re := Function.update e r.1 r.2
  let pqe := Function.update (Function.update e p.1 p.2) q.1 q.2
  let pre := Function.update (Function.update e p.1 p.2) r.1 r.2
  have hcases (i : Fin 3) : i = p.1 ∨ i = q.1 ∨ i = r.1 := by omega
  have hdiag : ∀ i, qe i ≠ pre i := by
    intro i
    rcases hcases i with rfl | rfl | rfl
    · simpa [qe, pre, Function.update_of_ne hpq, Function.update_of_ne hpr] using hpVal.symm
    · simpa [qe, pre, Function.update_of_ne hqr, Function.update_of_ne hpq.symm] using hqVal
    · simpa [qe, pre, Function.update_of_ne hrq] using hrVal.symm
  have hswap : ∀ i, (qe i = pqe i ∧ pre i = re i) ∨ (qe i = re i ∧ pre i = pqe i) := by
    intro i
    rcases hcases i with rfl | rfl | rfl
    · exact Or.inr (by simp [qe, re, pre, pqe, Function.update_of_ne hpq,
        Function.update_of_ne hpr])
    · exact Or.inl (by simp [qe, re, pre, pqe, Function.update_of_ne hqr,
        Function.update_of_ne hpq.symm])
    · exact Or.inl (by simp [qe, re, pre, pqe, Function.update_of_ne hrq,
        Function.update_of_ne hpr.symm])
  rcases hfree qe hqH pre hprH pqe hpqH re hrH hdiag hswap with ⟨heq, _⟩ | ⟨heq, _⟩
  · exact hpVal.symm (by simpa [qe, pqe, Function.update_of_ne hpq] using congrFun heq p.1)
  · exact hqVal (by simpa [qe, re, Function.update_of_ne hqr] using congrFun heq q.1)

private theorem one_change_of_common_link {H : Finset (Triple α)} {e u : Triple α}
    (hfree : disjointUnionFree H) (he : e ∈ H) {p : Replacement α}
    (hp : p ∈ replacements H e)
    (hu : u ∈ commonLink H p.1 (e p.1) p.2) {j k : Fin 3}
    (hj : u j ≠ e j) (hk : u k ≠ e k) : j = k := by
  obtain ⟨hpVal, hpH⟩ := mem_replacements_iff.mp hp
  obtain ⟨huH, hui, hpuH⟩ := Finset.mem_filter.mp hu
  change u p.1 = e p.1 at hui
  by_contra hjk
  have hjp : j ≠ p.1 := fun h => hj (h ▸ hui)
  have hkp : k ≠ p.1 := fun h => hk (h ▸ hui)
  let pe := Function.update e p.1 p.2
  let pu := Function.update u p.1 p.2
  have hcases (i : Fin 3) : i = p.1 ∨ i = j ∨ i = k := by omega
  have hdiag : ∀ i, e i ≠ pu i := by
    intro i
    rcases hcases i with rfl | rfl | rfl
    · simpa [pu] using hpVal.symm
    · simpa [pu, Function.update_of_ne hjp] using hj.symm
    · simpa [pu, Function.update_of_ne hkp] using hk.symm
  have hswap : ∀ i, (e i = u i ∧ pu i = pe i) ∨ (e i = pe i ∧ pu i = u i) := by
    intro i
    by_cases hi : i = p.1
    · subst i
      exact Or.inl (by simpa [pu, pe] using hui.symm)
    · exact Or.inr (by simp [pu, pe, Function.update_of_ne hi])
  rcases hfree e he pu hpuH u huH pe hpH hdiag hswap with ⟨heq, _⟩ | ⟨heq, _⟩
  · exact hj.symm (congrFun heq j)
  · exact hpVal.symm (by simpa [pe] using congrFun heq p.1)

/-- A common link contains the root triple and one triple for each local neighbor. -/
theorem common_link_card_eq_one_add {H : Finset (Triple α)} {e : Triple α}
    (hfree : disjointUnionFree H) (he : e ∈ H) {p : Replacement α}
    (hp : p ∈ replacements H e) :
    letI : DecidableRel (localAdj H e) := Classical.decRel _
    (commonLink H p.1 (e p.1) p.2).card =
      ((replacements H e).filter (localAdj H e p)).card + 1 := by
  classical
  let N := (replacements H e).filter (localAdj H e p)
  let extend (q : Replacement α) := Function.update e q.1 q.2
  change (commonLink H p.1 (e p.1) p.2).card = N.card + 1
  have hnot : e ∉ N.image extend := by
    intro hem
    obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp hem
    have hqVal := (mem_replacements_iff.mp (Finset.mem_filter.mp hq).1).1
    exact hqVal (by simpa [extend] using congrFun heq q.1)
  have hinj : Set.InjOn extend N := by
    intro q hq r hr heq
    have hqVal := (mem_replacements_iff.mp (Finset.mem_filter.mp hq).1).1
    have hcoord : q.1 = r.1 := by
      by_contra hn
      exact hqVal (by simpa [extend, Function.update_of_ne hn] using congrFun heq q.1)
    exact Prod.ext hcoord (by simpa [extend, hcoord] using congrFun heq q.1)
  have hlink : commonLink H p.1 (e p.1) p.2 = insert e (N.image extend) := by
    ext u
    constructor
    · intro hu
      by_cases hue : u = e
      · simp [hue]
      have huH := (Finset.mem_filter.mp hu).1
      have hup := (Finset.mem_filter.mp hu).2
      have hex : ∃ j, u j ≠ e j := by
        by_contra! hEq
        exact hue (funext hEq)
      obtain ⟨j, hj⟩ := hex
      let q : Replacement α := (j, u j)
      have hcoord : p.1 ≠ q.1 := by
        change p.1 ≠ j
        intro h
        exact hj (by simpa [h] using hup.1)
      have hrepresent : extend q = u := by
        funext k
        by_cases hk : k = j
        · simp [extend, q, hk]
        · change Function.update e j (u j) k = u k
          rw [Function.update_of_ne hk]
          by_contra hbad
          exact hk (one_change_of_common_link hfree he hp hu (Ne.symm hbad) hj)
      have hq : q ∈ replacements H e := by
        refine mem_replacements_iff.mpr ⟨hj, ?_⟩
        change extend q ∈ H
        rw [hrepresent]
        exact huH
      have hAdj : localAdj H e p q := by
        refine ⟨hcoord, ?_⟩
        rw [Function.update_comm hcoord]
        change Function.update (extend q) p.1 p.2 ∈ H
        rw [hrepresent]
        exact hup.2
      exact Finset.mem_insert_of_mem <|
        Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hAdj⟩, hrepresent⟩
    · intro hu
      rcases Finset.mem_insert.mp hu with rfl | himage
      · exact Finset.mem_filter.mpr ⟨he, rfl, (mem_replacements_iff.mp hp).2⟩
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp himage
      obtain ⟨hqA, hqAdj⟩ := Finset.mem_filter.mp hq
      refine Finset.mem_filter.mpr
        ⟨(mem_replacements_iff.mp hqA).2, Function.update_of_ne hqAdj.1 _ _, ?_⟩
      change Function.update (Function.update e q.1 q.2) p.1 p.2 ∈ H
      rw [← Function.update_comm hqAdj.1]
      exact hqAdj.2
  rw [hlink, Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn hinj]

/-- Each triple with a one-coordinate replacement contributes at least one. -/
theorem one_le_charge_of_replacement {H : Finset (Triple α)} {e : Triple α}
    (hfree : disjointUnionFree H) (he : e ∈ H) (hA : (replacements H e).Nonempty) :
    1 ≤ charge H e := by
  classical
  have hbound := reciprocal_degrees_ge_one (replacements H e) Prod.fst (localAdj H e) hA
    (by intro _ _ h; exact local_adj_symm h) (fun _ _ h => h.1)
    (fun _ hp _ hq _ hr hpq hpr => local_adj_concentrated hfree hp hq hr hpq hpr)
  refine hbound.trans_eq ?_
  unfold charge
  apply Finset.sum_congr rfl
  intro p hp
  rw [common_link_card_eq_one_add hfree he hp, Nat.cast_add, Nat.cast_one]

end Erdos643.CrudeBound

/- Averaging over colorings finds a large multipartite subfamily. -/

namespace Erdos643Rainbow

open Finset
open scoped BigOperators Classical

/-- Some coloring with `r` colors is injective on at least a fraction
`1 / r^r` of the edges of an `r`-uniform family. -/
theorem exists_rainbow_subfamily {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (hr : 0 < r) {H : Finset (Finset V)} (hH : H.IsUniform r) :
    ∃ c : V → Fin r, H.card ≤ (H.filter fun (E : Finset V) => Set.InjOn c (↑E : Set V)).card * r ^ r := by
  by_cases hHne : H.Nonempty
  · let n := Fintype.card V
    let X : Finset (V → Fin r) := Finset.univ
    let count (c : V → Fin r) := (H.filter fun (E : Finset V) => Set.InjOn c (↑E : Set V)).card
    have hrn : r ≤ n := by
      obtain ⟨E, hE⟩ := hHne
      rw [← hH E hE]
      exact Finset.card_le_univ _
    have rainbow_count (E : Finset V) (hE : E ∈ H) :
        r ^ (n - r) ≤ (X.filter fun c => Set.InjOn c (↑E : Set V)).card := by
      let encode : E ≃ Fin r := Finset.equivFinOfCardEq (hH E hE)
      let Outside := {x : V // x ∉ E}
      let paint (f : Outside → Fin r) (x : V) : Fin r :=
        if hx : x ∈ E then encode ⟨x, hx⟩ else f ⟨x, hx⟩
      have hOutside : Fintype.card Outside = n - r := by
        change Fintype.card {x : V // ¬ x ∈ E} = Fintype.card V - r
        rw [Fintype.card_subtype_compl, ← hH E hE, Fintype.card_coe]
      have hcard : (Finset.univ : Finset (Outside → Fin r)).card = r ^ (n - r) := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hOutside]
      rw [← hcard]
      apply Finset.card_le_card_of_injOn paint
      · intro f _
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        intro x hx y hy heq
        change x ∈ E at hx
        change y ∈ E at hy
        have henc : encode ⟨x, hx⟩ = encode ⟨y, hy⟩ := by
          simpa only [paint, dif_pos hx, dif_pos hy] using heq
        exact congrArg Subtype.val (encode.injective henc)
      · intro f _ g _ hfg
        funext x
        simpa only [paint, dif_neg x.property] using congrFun hfg (x : V)
    have hsum : H.card * r ^ (n - r) ≤ ∑ c ∈ X, count c := by
      calc
        H.card * r ^ (n - r) = ∑ _E ∈ H, r ^ (n - r) := by simp
        _ ≤ ∑ E ∈ H, (X.filter fun c => Set.InjOn c (↑E : Set V)).card :=
          Finset.sum_le_sum rainbow_count
        _ = ∑ c ∈ X, count c := by
          simp_rw [count, Finset.card_filter]
          exact Finset.sum_comm
    have hX : X.card = r ^ r * r ^ (n - r) := by
      dsimp [X]
      rw [Fintype.card_fun, Fintype.card_fin, ← pow_add, Nat.add_sub_cancel' hrn]
    by_contra! h
    have hXne : X.Nonempty := ⟨fun _ => ⟨0, hr⟩, Finset.mem_univ _⟩
    have hlt : (∑ c ∈ X, count c * r ^ r) < ∑ _c ∈ X, H.card :=
      Finset.sum_lt_sum_of_nonempty hXne fun c _ => h c
    rw [← Finset.sum_mul, Finset.sum_const_nat (fun _ _ => rfl)] at hlt
    have hlow : X.card * H.card ≤ (∑ c ∈ X, count c) * r ^ r := by
      calc
        X.card * H.card = (H.card * r ^ (n - r)) * r ^ r := by rw [hX]; ac_rfl
        _ ≤ _ := Nat.mul_le_mul_right _ hsum
    exact (not_lt_of_ge hlow) hlt
  · exact ⟨fun _ => ⟨0, hr⟩, by simp [Finset.not_nonempty_iff_eq_empty.mp hHne]⟩

end Erdos643Rainbow

/- Encoding each rainbow edge by its unique vertex of each color. -/

namespace Erdos643RainbowTuples

open Erdos643.CrudeBound

/-- On a rainbow edge of size `r`, each of the `r` colors occurs exactly once. -/
noncomputable def colorEquivOnEdge {V : Type*} [DecidableEq V] {r : ℕ}
    (c : V → Fin r) (E : Finset V) (hEc : E.card = r) (hEr : Set.InjOn c (E : Set V)) :
    E ≃ Fin r :=
  Equiv.ofBijective (fun x : E => c x)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun x y h => Subtype.ext (hEr x.property y.property h),
        by rw [Fintype.card_coe, hEc, Fintype.card_fin]⟩)

/-- The tuple encoding preserves the number of edges and the absence of
repeated disjoint unions. The coordinates may be relabeled by an embedding. -/
theorem exists_tuple_family_of_rainbow {V W : Type*} [DecidableEq V] [DecidableEq W]
    {r : ℕ} (hr : 0 < r) (c : V → Fin r) (emb : V ↪ W) {H : Finset (Finset V)}
    (hH : H.IsUniform r) (hrainbow : ∀ E ∈ H, Set.InjOn c (E : Set V))
    (hfree : ¬ H.HasRepeatedDisjointUnion) :
    ∃ F : Finset (Fin r → W), F.card = H.card ∧ tupleDisjointUnionFree F := by
  let colors (E : H) := colorEquivOnEdge c E.1 (hH E.1 E.2) (hrainbow E.1 E.2)
  let atColor (E : H) (i : Fin r) : V := ((colors E).symm i).1
  let tuple (E : H) (i : Fin r) : W := emb (atColor E i)
  have hmem (E : H) (x : V) : x ∈ E.1 ↔ atColor E (c x) = x := by
    constructor
    · intro hx
      exact congrArg Subtype.val ((colors E).symm_apply_apply ⟨x, hx⟩)
    · intro he
      rw [← he]
      exact ((colors E).symm (c x)).property
  have hinj : Function.Injective tuple := by
    intro E D h
    apply Subtype.ext
    ext x
    simp only [hmem]
    rw [emb.injective (congrFun h (c x))]
  let F := H.attach.image tuple
  refine ⟨F, by rw [Finset.card_image_of_injective _ hinj, Finset.card_attach], ?_⟩
  intro a ha b hb d hd e he hab hmatch
  obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨D, _, rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨E, _, rfl⟩ := Finset.mem_image.mp he
  have matching (i : Fin r) :
      (atColor A i = atColor D i ∧ atColor B i = atColor E i) ∨
      (atColor A i = atColor E i ∧ atColor B i = atColor D i) := by
    rcases hmatch i with h | h
    · exact Or.inl ⟨emb.injective h.1, emb.injective h.2⟩
    · exact Or.inr ⟨emb.injective h.1, emb.injective h.2⟩
  have hab' (i : Fin r) : atColor A i ≠ atColor B i :=
    fun heq => hab i (congrArg (fun x => emb x) heq)
  have hde' (i : Fin r) : atColor D i ≠ atColor E i := by
    intro heq
    rcases matching i with h | h
    · exact hab' i (h.1.trans (heq.trans h.2.symm))
    · exact hab' i (h.1.trans (heq.symm.trans h.2.symm))
  have disjoint_of_coordinate_ne {I J : H} (hne : ∀ i, atColor I i ≠ atColor J i) :
      Disjoint I.1 J.1 := by
    apply Finset.disjoint_left.mpr
    intro x hxI hxJ
    exact hne (c x) (((hmem I x).mp hxI).trans ((hmem J x).mp hxJ).symm)
  have habDis := disjoint_of_coordinate_ne hab'
  have hdeDis := disjoint_of_coordinate_ne hde'
  have hunion : A.1 ∪ B.1 = D.1 ∪ E.1 := by
    ext x
    simp only [Finset.mem_union, hmem]
    rcases matching (c x) with h | h
    · rw [h.1, h.2]
    · rw [h.1, h.2, or_comm]
  have disjoint_ne {I J : H} (hdis : Disjoint I.1 J.1) : I.1 ≠ J.1 := by
    intro heq
    have hx := ((colors I).symm (⟨0, hr⟩ : Fin r)).property
    exact Finset.disjoint_left.mp hdis hx (heq ▸ hx)
  have hcancel {I J K L : H} (heq : I.1 = K.1) (hIJ : Disjoint I.1 J.1)
      (hKL : Disjoint K.1 L.1) (hu : I.1 ∪ J.1 = K.1 ∪ L.1) :
      tuple I = tuple K ∧ tuple J = tuple L := by
    rw [← heq] at hu hKL
    have hdiff := congrArg (fun S : Finset V => S \ I.1) hu
    rw [Finset.union_sdiff_cancel_left hIJ, Finset.union_sdiff_cancel_left hKL] at hdiff
    exact ⟨congrArg tuple (Subtype.ext heq), congrArg tuple (Subtype.ext hdiff)⟩
  by_contra hn
  have hswapRight : A.1 ∪ B.1 = E.1 ∪ D.1 := hunion.trans (Finset.union_comm _ _)
  have hswapLeft : B.1 ∪ A.1 = D.1 ∪ E.1 := (Finset.union_comm _ _).trans hunion
  have hswapBoth : B.1 ∪ A.1 = E.1 ∪ D.1 := (Finset.union_comm _ _).trans hswapRight
  exact hfree ⟨_, A.2, _, B.2, _, D.2, _, E.2, habDis, hdeDis, hunion,
    disjoint_ne habDis, disjoint_ne hdeDis,
    fun h => hn (Or.inl (hcancel h habDis hdeDis hunion)),
    fun h => hn (Or.inr (hcancel h habDis hdeDis.symm hswapRight)),
    fun h => hn (Or.inr (hcancel h habDis.symm hdeDis hswapLeft).symm),
    fun h => hn (Or.inl (hcancel h habDis.symm hdeDis.symm hswapBoth).symm)⟩

end Erdos643RainbowTuples

/- Transfer the ambient hypergraph bound to an arbitrary finite vertex set. -/

universe u

namespace Erdos643DeficitInducedBound

/-- Restrict the ambient vertex type to `U` before applying the bound. -/
theorem induced_bound_of_ambient_bound {K : ℕ → ℕ}
    (hambient : ∀ (α : Type u) [Fintype α] [DecidableEq α],
      ∀ t : ℕ, 4 ≤ t → ∀ H : Finset (Finset α),
        H.IsUniform t → ¬ H.HasRepeatedDisjointUnion →
          H.card ≤ K t * Fintype.card α ^ (t - 1))
    {V : Type u} [DecidableEq V] {t : ℕ} (ht : 4 ≤ t)
    {U : Finset V} {G : Finset (Finset V)} (hunif : G.IsUniform t)
    (hfree : ¬ G.HasRepeatedDisjointUnion) (hU : ∀ E ∈ G, E ⊆ U) :
    G.card ≤ K t * U.card ^ (t - 1) := by
  let inclusion : U ↪ V := Function.Embedding.subtype _
  let restrictEdge (E : Finset V) : Finset U := E.subtype (· ∈ U)
  let restricted := G.image restrictEdge
  have hmap (E : Finset V) (hE : E ∈ G) : (restrictEdge E).map inclusion = E :=
    Finset.subtype_map_of_mem (fun _ hx => hU E hE hx)
  have hmem (A : Finset U) (hA : A ∈ restricted) : A.map inclusion ∈ G := by
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hA
    simpa only [hmap E hE] using hE
  have hcard : restricted.card = G.card := by
    apply Finset.card_image_of_injOn
    intro E hE F hF heq
    exact (hmap E hE).symm.trans ((congrArg (Finset.map inclusion) heq).trans (hmap F hF))
  have hunif' : restricted.IsUniform t := by
    intro A hA
    simpa only [Finset.card_map] using hunif _ (hmem A hA)
  have hfree' : ¬ restricted.HasRepeatedDisjointUnion := by
    rintro ⟨A, hA, B, hB, C, hC, D, hD, hAB, hCD, hEq, hnAB, hnCD, hnAC, hnAD, hnBC, hnBD⟩
    have hEq' : A.map inclusion ∪ B.map inclusion = C.map inclusion ∪ D.map inclusion := by
      simpa only [Finset.map_union] using congrArg (Finset.map inclusion) hEq
    have hinj := Finset.map_injective inclusion
    exact hfree ⟨_, hmem A hA, _, hmem B hB, _, hmem C hC, _, hmem D hD,
      (Finset.disjoint_map inclusion).mpr hAB, (Finset.disjoint_map inclusion).mpr hCD,
      hEq', hinj.ne hnAB, hinj.ne hnCD, hinj.ne hnAC, hinj.ne hnAD, hinj.ne hnBC, hinj.ne hnBD⟩
  simpa only [hcard, Fintype.card_coe] using hambient U t ht restricted hunif' hfree'

end Erdos643DeficitInducedBound

/- A crude ambient bound on uniform disjoint-union-free families. -/

namespace Erdos643CrudeAmbient

open Erdos643.CrudeBound

theorem card_uniform_le (V : Type*) [Fintype V] [DecidableEq V]
    (t : ℕ) (ht : 4 ≤ t) (H : Finset (Finset V))
    (hH : H.IsUniform t) (hfree : ¬ H.HasRepeatedDisjointUnion) :
    H.card ≤ (4 * t ^ t) * Fintype.card V ^ (t - 1) := by
  classical
  by_cases hne : H.Nonempty
  · obtain ⟨k, rfl⟩ : ∃ k, t = k + 3 := ⟨t - 3, by omega⟩
    let n := Fintype.card V
    have hn : n ≠ 0 := by
      obtain ⟨E, hE⟩ := hne
      have hle := Finset.card_le_univ E
      rw [hH E hE] at hle
      change k + 3 ≤ n at hle
      omega
    let _ : NeZero n := ⟨hn⟩
    let emb : V ↪ ZMod n := (Fintype.equivOfCardEq (ZMod.card n).symm).toEmbedding
    obtain ⟨c, hcount⟩ := Erdos643Rainbow.exists_rainbow_subfamily (by omega : 0 < k + 3) hH
    let G := H.filter fun (E : Finset V) => Set.InjOn c (E : Set V)
    have hG : G.IsUniform (k + 3) := fun E hE => hH E (Finset.mem_filter.mp hE).1
    have hrainbow : ∀ E ∈ G, Set.InjOn c (E : Set V) := fun _ hE => (Finset.mem_filter.mp hE).2
    have hGfree : ¬ G.HasRepeatedDisjointUnion := by
      rintro ⟨A, hA, B, hB, C, hC, D, hD, hrest⟩
      exact hfree ⟨A, (Finset.mem_filter.mp hA).1, B, (Finset.mem_filter.mp hB).1,
        C, (Finset.mem_filter.mp hC).1, D, (Finset.mem_filter.mp hD).1, hrest⟩
    obtain ⟨F, hcard, hF⟩ := Erdos643RainbowTuples.exists_tuple_family_of_rainbow
      (by omega : 0 < k + 3) c emb hG hrainbow hGfree
    have hbound : F.card ≤ 4 * n ^ (k + 2) := by
      have htup := card_fin_tuple_le_of_tripartite_bound (C := 4) F hF fun L hL =>
        card_le_of_charge_ge_one L fun _ he hA => one_le_charge_of_replacement hL he hA
      rwa [ZMod.card] at htup
    calc
      H.card ≤ G.card * (k + 3) ^ (k + 3) := hcount
      _ = F.card * (k + 3) ^ (k + 3) := by rw [hcard]
      _ ≤ (4 * n ^ (k + 2)) * (k + 3) ^ (k + 3) := Nat.mul_le_mul_right _ hbound
      _ = _ := by change _ = (4 * (k + 3) ^ (k + 3)) * n ^ (k + 2); ac_rfl
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

end Erdos643CrudeAmbient

namespace Erdos643DeficitApplication

open Filter Erdos643StarLinks Erdos643DeficitStructure
open Erdos643CommonFiller Erdos643ExceptionalBounds

/-- For large orders, a logarithmic deficit is below the quadratic
missing-face threshold. -/
private theorem quadratic_threshold_of_log (r : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m : ℝ) ≤ (n : ℝ) * Real.log n →
      4 * r * m < (n - 1 - 2 * r).choose 2 := by
  filter_upwards [eventually_ge_atTop (4 * r + 4),
    Erdos643DeficitBridge.small_deficit_of_log_bound (8 * r + 1)] with n hn hEnd
  intro m hm
  let b := n - 1 - 2 * r
  have hleft : n ≤ 2 * b := by dsimp [b]; omega
  have hright : n ≤ 2 * (b - 1) := by dsimp [b]; omega
  have hproduct : 2 * b.choose 2 = b * (b - 1) := by
    calc
      2 * b.choose 2 = (2 : ℕ).factorial * b.choose 2 := by norm_num
      _ = b.descFactorial 2 := (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
      _ = b * (b - 1) := by rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.mul_comm]
  have hchoose : n ^ 2 ≤ 8 * b.choose 2 := by
    calc
      n ^ 2 = n * n := pow_two _
      _ ≤ (2 * b) * (2 * (b - 1)) := Nat.mul_le_mul hleft hright
      _ = 4 * (b * (b - 1)) := by ring
      _ = 8 * b.choose 2 := by rw [← hproduct]; ring
  have hsmall : 32 * r * m < n ^ 2 := by
    by_cases hm₀ : m = 0
    · rw [hm₀, Nat.mul_zero]
      exact Nat.pow_pos (by omega)
    · have hsq : 8 * r + 1 ≤ (8 * r + 1) ^ 2 := by
        rw [pow_two]
        exact Nat.le_mul_of_pos_right _ (by omega)
      have hcoef : 32 * r < 4 * (8 * r + 1) ^ 2 :=
        (show 32 * r < 4 * (8 * r + 1) by omega).trans_le (Nat.mul_le_mul_left 4 hsq)
      exact (Nat.mul_lt_mul_of_pos_right hcoef (Nat.pos_of_ne_zero hm₀)).trans_le (hEnd m hm)
  apply Nat.lt_of_mul_lt_mul_left (a := 8)
  calc
    8 * (4 * r * m) = 32 * r * m := by ring
    _ < n ^ 2 := hsmall
    _ ≤ 8 * b.choose 2 := hchoose

/-- The logarithmic estimate applies as soon as the reciprocal of the
integer near-star parameter is below the real density tolerance. -/
theorem asymptotic_h2_of_star_deficit {K : ℕ → ℕ} (hEstimate : StarDeficitEstimate K) :
    OMA_NearStar.H2 := by
  intro t ht
  let c := t ^ (2 * t)
  have hcReal : (0 : ℝ) < (c : ℝ) := by
    exact_mod_cast (show 0 < c by dsimp [c]; positivity)
  have hbReal : (0 : ℝ) < ((3 * t * (1 + 2 * K t) : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < 3 * t * (1 + 2 * K t) by positivity)
  obtain ⟨δ, hδ, hdensity⟩ := Erdos643SmallDensity.small_density_bounds ht hcReal hbReal
  obtain ⟨a, ha⟩ := exists_nat_gt (1 / δ)
  have haReal : (0 : ℝ) < (a : ℝ) := (one_div_pos.mpr hδ).trans ha
  have haNat : 0 < a := by exact_mod_cast haReal
  have hainv : 1 / (a : ℝ) ≤ δ := by
    apply (div_le_iff₀ haReal).mpr
    exact (mul_comm (a : ℝ) δ) ▸ ((div_lt_iff₀ hδ).mp ha).le
  refine ⟨a, haNat, ?_⟩
  filter_upwards [eventually_ge_atTop (6 * t), hEstimate t ht, quadratic_threshold_of_log t] with
    n hn hEstimate hEnd
  intro F v hF hfree hLarge
  dsimp only
  intro hNear
  let S := (n - 1).choose (t - 1)
  let H := F.filter (fun E => v ∉ E)
  let M := missingLinks F v t
  let U := exceptionalVertices F v t
  let m := S - (F.filter (fun E => v ∈ E)).card
  have hMS : M.card = m := by simpa [M, m, S] using missing_card v hF
  change a * M.card ≤ S at hNear
  change 4 * t * M.card < (n - 1 - 2 * t).choose 2
  rw [hMS] at hNear ⊢
  have hNearReal : (m : ℝ) ≤ δ * (S : ℝ) := by
    have hmul : (a : ℝ) * (m : ℝ) ≤ (S : ℝ) := by exact_mod_cast hNear
    calc
      (m : ℝ) ≤ (S : ℝ) / (a : ℝ) :=
        (le_div_iff₀ haReal).mpr (by simpa only [mul_comm] using hmul)
      _ = (1 / (a : ℝ)) * (S : ℝ) := by ring
      _ ≤ δ * (S : ℝ) := mul_le_mul_of_nonneg_right hainv (by positivity)
  have hsplit : (F.filter (fun E => v ∈ E)).card + H.card = F.card :=
    Finset.card_filter_add_card_filter_not (s := F) (fun E => v ∈ E)
  have hmH : m ≤ H.card := by
    dsimp only [m]
    rw [Nat.sub_le_iff_le_add, Nat.add_comm, hsplit]
    exact hLarge
  have hSle : S ≤ n ^ (t - 1) :=
    (Nat.choose_le_pow (n - 1) (t - 1)).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  have hSreal : (S : ℝ) ≤ (n : ℝ) ^ (t - 1) := by exact_mod_cast hSle
  have hNear' : (m : ℝ) ≤ δ * (n : ℝ) ^ (t - 1) :=
    hNearReal.trans (mul_le_mul_of_nonneg_left hSreal hδ.le)
  have hinc : (exceptional F v t 1).card * (n - 2 * t).choose (t - 1 - 1) ≤
      2 * M.card * (t - 1).choose 1 := by
    apply exceptional_card_bound (missing_uniform F v t) (exceptional_uniform F v t 1)
    intro T hT
    simpa only [Fintype.card_fin] using (Finset.mem_filter.mp hT).2
  rw [hMS] at hinc
  have hq := incidence_to_exceptional_bound_sharp ht hn (show 1 ≤ t - 1 by omega) hinc
  rw [← exceptional_vertices_card F v t, show t - 1 - 1 = t - 2 by omega] at hq
  have hUbound : U.card * n ^ (t - 2) ≤ c * m := hq
  have hUboundReal : (U.card : ℝ) * (n : ℝ) ^ (t - 2) ≤ (c : ℝ) * (m : ℝ) := by
    exact_mod_cast hUbound
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨hUSize, hUPower⟩ := hdensity hnpos (by positivity) (by positivity) hUboundReal hNear'
  have hUsubset : U ⊆ Finset.univ.erase v := Finset.filter_subset _ _
  have hLog : (m : ℝ) ≤ (n : ℝ) * Real.log n :=
    hEstimate F hF hfree v U hUsubset ((Nat.mul_le_mul_right m (Nat.sub_le _ _)).trans (Nat.mul_le_mul_left _ hmH)) hUSize hUPower
      (fun S hS => neighbor_count_outside_exceptional_le_one (by omega) hfree hS)
  exact hEnd m hLog

end Erdos643DeficitApplication

theorem OMA_Deficit.deficit_h3 : OMA_Stab.H3 := by
  let K₀ : ℕ → ℕ := fun t => 4 * t ^ t
  have hEst : Erdos643DeficitApplication.StarDeficitEstimate K₀ := by
    apply Erdos643DeficitPaths.star_deficit_bound (K := K₀)
    intro t ht _n _U _G hunif hfree hU
    exact Erdos643DeficitInducedBound.induced_bound_of_ambient_bound
      Erdos643CrudeAmbient.card_uniform_le ht hunif hfree hU
  refine ⟨fun t => 3 * t * (1 + 2 * K₀ t), ?_, ?_⟩
  · intro t ht
    dsimp [K₀]
    positivity
  · intro t ht
    filter_upwards [hEst t ht] with n hn
    intro G hG hfree v U hU
    dsimp only
    intro hden hUsize hUcost hOut
    have hbpos : (0 : ℝ) < ((3 * t * (1 + 2 * K₀ t) : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < 3 * t * (1 + 2 * K₀ t) by dsimp [K₀]; positivity)
    have hUcost' : (U.card : ℝ) ^ (t - 1) ≤
        ((((n - 1).choose (t - 1) - (G.filter (fun E => v ∈ E)).card : ℕ) : ℝ)) /
          ((3 * t * (1 + 2 * K₀ t) : ℕ) : ℝ) := by
      rw [le_div_iff₀ hbpos, mul_comm]
      exact hUcost
    exact hn G hG hfree v U hU hden hUsize hUcost' hOut

theorem OMA_Deficit.quad_h2 : OMA_NearStar.H2 := by
  apply Erdos643DeficitApplication.asymptotic_h2_of_star_deficit
    (Erdos643DeficitPaths.star_deficit_bound (K := fun t => 4 * t ^ t) ?_)
  intro t ht _n _U _G hunif hfree hU
  exact Erdos643DeficitInducedBound.induced_bound_of_ambient_bound
    Erdos643CrudeAmbient.card_uniform_le ht hunif hfree hU

end DeficitSec


theorem OMA.rank2 : OMA.R_Erdos643_erdos_643_parts_ii_R1.H2 :=
  OMA_NearStar.main
    (OMA_Stab.main OMA_LocalStar.local_starification OMA_Align.alignment_h2 OMA_Deficit.deficit_h3)
    OMA_Deficit.quad_h2

namespace P643Port
open Finset Erdos643

theorem singleton_threshold (n : ℕ) : forcingThreshold n 1 = n + 1 := by
  classical
  let S := (univ : Finset (Fin n)).powersetCard 1
  have hcard : S.card = n := by simp [S]
  have hfree : ¬ S.HasRepeatedDisjointUnion := by
    rintro ⟨A,hA,B,hB,C,hC,D,hD,_,_,he,_,_,hac,had,_⟩
    obtain ⟨a,rfl⟩ := card_eq_one.mp (mem_powersetCard.mp hA).2
    obtain ⟨c,rfl⟩ := card_eq_one.mp (mem_powersetCard.mp hC).2
    obtain ⟨d,rfl⟩ := card_eq_one.mp (mem_powersetCard.mp hD).2
    have h : a ∈ ({c} : Finset (Fin n)) ∪ {d} := he ▸ mem_union_left _ (mem_singleton_self _)
    simp only [mem_union, mem_singleton] at h
    rcases h with rfl | rfl
    · exact hac rfl
    · exact had rfl
  unfold forcingThreshold Hypergraph.extremalNumber
  congr 1
  apply le_antisymm
  · apply Finset.sup_le
    intro H hH
    have h : H ∈ S.powerset ∧ ¬ H.HasRepeatedDisjointUnion := by simpa only [mem_filter] using hH
    exact (card_le_card (mem_powerset.mp h.1)).trans hcard.le
  · apply hcard.ge.trans
    apply Finset.le_sup (b := S)
    simpa [S] using hfree

open scoped Classical in
theorem threshold_eq_frozen (n t : ℕ) :
    letI := Classical.propDecidable;
    let free (H : Finset (Finset (Fin n))) := ¬ ∃ A ∈ H, ∃ B ∈ H, ∃ C ∈ H, ∃ D ∈ H,
      ({A,B,C,D} : Finset (Finset (Fin n))).card = 4 ∧
      Disjoint A B ∧ Disjoint C D ∧ A ∪ B = C ∪ D
    forcingThreshold n t =
      (((univ : Finset (Fin n)).powersetCard t).powerset.filter free).sup Finset.card + 1 := by
  dsimp only
  classical
  unfold forcingThreshold Hypergraph.extremalNumber
  congr 2
  ext H
  simp only [mem_filter]
  apply and_congr_right
  intro _
  apply not_congr
  unfold HasRepeatedDisjointUnion
  apply exists_congr; intro A; apply and_congr_right; intro _
  apply exists_congr; intro B; apply and_congr_right; intro _
  apply exists_congr; intro C; apply and_congr_right; intro _
  apply exists_congr; intro D; apply and_congr_right; intro _
  by_cases hab : A = B <;> by_cases hac : A = C <;> by_cases had : A = D <;>
    by_cases hbc : B = C <;> by_cases hbd : B = D <;> by_cases hcd : C = D <;>
    simp_all [Finset.card_insert_of_notMem]
  intro _ _
  constructor <;> intro h <;> ext x <;>
    simpa only [Finset.mem_union] using Finset.ext_iff.mp h x

end P643Port

namespace P643Port
open Finset Erdos643
variable {V : Type*} [Fintype V] [DecidableEq V]

def uniqueCommon (G : SimpleGraph V) : Prop :=
  ∀ ⦃a b x y⦄, a ≠ b → G.Adj a x → G.Adj b x → G.Adj a y → G.Adj b y → x = y

def familyGraph (H : Finset (Finset V)) : SimpleGraph V where
  Adj a b := a ≠ b ∧ {a,b} ∈ H
  symm := ⟨fun a b ⟨hne, h⟩ => ⟨hne.symm, by rwa [Finset.pair_comm]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

omit [Fintype V] in
lemma pair_eq {a b c d : V} :
    ({a,b} : Finset V) = {c,d} ↔ a = c ∧ b = d ∨ a = d ∧ b = c := by
  rw [← Finset.coe_inj]
  simpa only [Finset.coe_insert, Finset.coe_singleton] using
    (Set.pair_eq_pair_iff (x := a) (y := b) (z := c) (w := d))

omit [Fintype V] in
theorem common_of_free (H : Finset (Finset V)) (hf : ¬ H.HasRepeatedDisjointUnion) :
    uniqueCommon (familyGraph H) := by
  intro a b x y hab hax hbx hay hby
  obtain ⟨hax, h₁⟩ := hax
  obtain ⟨hbx, h₂⟩ := hbx
  obtain ⟨hay, h₃⟩ := hay
  obtain ⟨hby, h₄⟩ := hby
  by_contra hxy
  apply hf
  refine ⟨_,h₁,_,h₄,_,h₃,_,h₂,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp; grind
  · simp; grind
  · ext z; simp only [mem_union, mem_insert, mem_singleton]; tauto
  all_goals rw [ne_eq, pair_eq]; tauto

open scoped Classical in
noncomputable def graphFamily (G : SimpleGraph V) : Finset (Finset V) :=
  G.edgeFinset.image Sym2.toFinset

lemma mem_graphFamily {G : SimpleGraph V} {E : Finset V} :
    E ∈ graphFamily G ↔ ∃ a b, G.Adj a b ∧ E = {a,b} := by
  classical
  constructor
  · intro h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    induction e using Sym2.inductionOn with
    | _ a b => exact ⟨a,b,(SimpleGraph.mem_edgeFinset.mp he),Sym2.toFinset_mk_eq⟩
  · rintro ⟨a,b,hab,rfl⟩
    exact mem_image.mpr ⟨s(a,b),SimpleGraph.mem_edgeFinset.mpr hab,Sym2.toFinset_mk_eq⟩

lemma graphFamily_card (G : SimpleGraph V) [DecidableRel G.Adj] :
    (graphFamily G).card = G.edgeFinset.card := by
  classical
  unfold graphFamily
  have hi : Function.Injective (Sym2.toFinset (α := V)) := by
    intro a b h
    apply Sym2.ext
    intro x
    rw [← Sym2.mem_toFinset, ← Sym2.mem_toFinset, h]
  rw [card_image_of_injective _ hi]
  congr 1
  ext e
  simp only [SimpleGraph.mem_edgeFinset]

lemma graphFamily_uniform (G : SimpleGraph V) : (graphFamily G).IsUniform 2 := by
  intro E h
  obtain ⟨a,b,hab,rfl⟩ := mem_graphFamily.mp h
  simp [hab.ne]

lemma graphFamily_familyGraph {H : Finset (Finset V)} (hu : H.IsUniform 2) :
    graphFamily (familyGraph H) = H := by
  ext E
  rw [mem_graphFamily]
  constructor
  · rintro ⟨a,b,h,rfl⟩; exact h.2
  · intro h
    obtain ⟨a,b,hab,he⟩ := card_eq_two.mp (hu E h)
    exact ⟨a,b,⟨hab, he ▸ h⟩,he⟩

lemma pair_adj_of_mem {G : SimpleGraph V} {a b : V} (h : {a,b} ∈ graphFamily G) :
    G.Adj a b := by
  obtain ⟨x,y,hadj,hxy⟩ := mem_graphFamily.mp h
  rcases pair_eq.mp hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hadj
  · exact hadj.symm

lemma graphFamily_free {G : SimpleGraph V} (hu : uniqueCommon G) :
    ¬ (graphFamily G).HasRepeatedDisjointUnion := by
  classical
  rintro ⟨A,hA,B,hB,C,hC,D,hD,hAB,hCD,he,_,_,hac,had,hbc,hbd⟩
  have hc := graphFamily_uniform G
  have meet {S T U : Finset V} (hS : S.card = 2) (hU : U.card = 2)
      (hne : S ≠ U) (hsub : S ⊆ T ∪ U) : ∃ x ∈ S, x ∈ T := by
    by_contra! h
    apply hne
    apply eq_of_subset_of_card_le _ (by omega)
    intro x hx
    exact (mem_union.mp (hsub hx)).resolve_left (h x hx)
  obtain ⟨a,haA,haC⟩ := meet (hc A hA) (hc D hD) had (he ▸ subset_union_left (s₂ := B))
  obtain ⟨b,hbA,hbD⟩ := meet (hc A hA) (hc C hC) hac
    (show A ⊆ D ∪ C by rw [Finset.union_comm D, ← he]; exact subset_union_left)
  obtain ⟨c,hcB,hcC⟩ := meet (hc B hB) (hc D hD) hbd
    (show B ⊆ C ∪ D by rw [← he]; exact subset_union_right)
  obtain ⟨d,hdB,hdD⟩ := meet (hc B hB) (hc C hC) hbc
    (show B ⊆ D ∪ C by rw [Finset.union_comm D, ← he]; exact subset_union_right)
  have apart {S T : Finset V} {x y : V} (h : Disjoint S T) (hx : x ∈ S) (hy : y ∈ T) : x ≠ y :=
    fun eq => Finset.disjoint_left.mp h hx (eq ▸ hy)
  have adj {S : Finset V} {x y : V} (hS : S ∈ graphFamily G) (hx : x ∈ S) (hy : y ∈ S)
      (hne : x ≠ y) : G.Adj x y := by
    apply pair_adj_of_mem
    have hs : ({x,y} : Finset V) = S := eq_of_subset_of_card_le
      (by simp [insert_subset_iff,hx,hy]) (by simp [hc S hS,hne])
    rwa [hs]
  exact apart hAB hbA hcB (hu (apart hAB haA hdB)
    (adj hA haA hbA (apart hCD haC hbD)) (adj hD hdD hbD (apart hAB hbA hdB).symm)
    (adj hC haC hcC (apart hAB haA hcB)) (adj hB hdB hcB (apart hCD hcC hdD).symm))

end P643Port

namespace P643Port
open Finset Erdos643

theorem cycle_free_iff {n : ℕ} (G : SimpleGraph (Fin n)) :
    (SimpleGraph.cycleGraph 4).Free G ↔ uniqueCommon G := by
  constructor
  · intro hf a b x y hab hax hbx hay hby
    by_contra hxy
    let f : Fin 4 → Fin n := ![a,x,b,y]
    have h₁ := hax.ne
    have h₂ := hbx.ne
    have h₃ := hay.ne
    have h₄ := hby.ne
    have hi : Function.Injective f := by
      intro i j e
      fin_cases i <;> fin_cases j <;> simp [f] at e ⊢ <;> grind
    apply hf
    refine ⟨⟨⟨f,?_⟩,hi⟩⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [SimpleGraph.cycleGraph_adj] at hij <;>
      first | exact absurd hij (by decide) | exact hax | exact hax.symm | exact hbx |
        exact hbx.symm | exact hay | exact hay.symm | exact hby | exact hby.symm
  · rintro h ⟨f⟩
    have adj (a b : Fin 4) (hab : a-b = 1 ∨ b-a = 1) :
        G.Adj (f a) (f b) := f.toHom.map_rel (SimpleGraph.cycleGraph_adj.mpr hab)
    have he := h (show f 0 ≠ f 2 from f.injective.ne (by decide)) (adj 0 1 (by decide))
      (adj 2 1 (by decide)) (adj 0 3 (by decide)) (adj 2 3 (by decide))
    exact (by decide : (1 : Fin 4) ≠ 3) (f.injective he)

theorem threshold_eq_extremal_cycle (n : ℕ) :
    forcingThreshold n 2 = SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 4) + 1 := by
  classical
  unfold forcingThreshold
  congr 1
  apply le_antisymm
  · unfold Hypergraph.extremalNumber
    apply Finset.sup_le
    intro H hH
    have h : H ∈ ((univ : Finset (Fin n)).powersetCard 2).powerset ∧ ¬ H.HasRepeatedDisjointUnion := by
      simpa only [mem_filter] using hH
    have hU : H.IsUniform 2 := fun E hE => (mem_powersetCard.mp (mem_powerset.mp h.1 hE)).2
    have he := SimpleGraph.card_edgeFinset_le_extremalNumber
      ((cycle_free_iff _).mpr (common_of_free H h.2))
    simpa only [Fintype.card_fin, ← graphFamily_card,graphFamily_familyGraph hU] using he
  · nth_rw 1 [← Fintype.card_fin n]
    apply (SimpleGraph.extremalNumber_le_iff _ _).mpr
    intro G dec hG
    rw [← graphFamily_card]
    unfold Hypergraph.extremalNumber
    apply Finset.le_sup (b := graphFamily G)
    simp only [mem_filter,mem_powerset]
    exact ⟨fun E hE => mem_powersetCard.mpr ⟨subset_univ _,graphFamily_uniform G E hE⟩,
      graphFamily_free ((cycle_free_iff _).mp hG)⟩

end P643Port

namespace P643Port
open Finset Erdos643

theorem reiman {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hu : uniqueCommon G) (hn : 0 < n) :
    (G.edgeFinset.card : ℝ) ≤ n * (1 + Real.sqrt (4 * n - 3)) / 4 := by
  let N := G.neighborFinset
  have hdisj : Set.PairwiseDisjoint (univ : Finset (Fin n)) (fun v => (N v).offDiag) := by
    intro u _ v _ huv
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨h₁,h₂,hne⟩ := mem_offDiag.mp hp
    obtain ⟨h₃,h₄,_⟩ := mem_offDiag.mp hq
    exact huv (hu hne ((G.mem_neighborFinset _ _).mp h₁).symm
      ((G.mem_neighborFinset _ _).mp h₂).symm ((G.mem_neighborFinset _ _).mp h₃).symm
      ((G.mem_neighborFinset _ _).mp h₄).symm)
  have hs : (univ.biUnion fun v => (N v).offDiag) ⊆ (univ : Finset (Fin n)).offDiag := by
    intro p hp
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp hp
    exact mem_offDiag.mpr ⟨mem_univ _,mem_univ _,(mem_offDiag.mp hv).2.2⟩
  have hb := card_le_card hs
  rw [card_biUnion hdisj, offDiag_card] at hb
  simp only [card_univ, Fintype.card_fin] at hb
  have hsum : (∑ v, G.degree v ^ 2) ≤ n * n - n + 2 * G.edgeFinset.card := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    apply le_trans _ (Nat.add_le_add_right hb _)
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro v _
    simp only [N,offDiag_card,SimpleGraph.card_neighborFinset_eq_degree]
    have : G.degree v ≤ G.degree v * G.degree v := by
      cases hd : G.degree v with
      | zero => simp
      | succ k => nlinarith
    rw [Nat.sub_add_cancel this, sq]
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n))) (f := fun v => G.degree v)
  simp only [card_univ,Fintype.card_fin,G.sum_degrees_eq_twice_card_edges] at hcs
  have hnat := hcs.trans (Nat.mul_le_mul_left n hsum)
  have hnle : n ≤ n * n := by nlinarith
  have hcast : ((2 * (G.edgeFinset.card : ℝ)) ^ 2) ≤
      (n : ℝ) * (((n : ℝ) * n - n) + 2 * G.edgeFinset.card) := by
    have h : ((2 * G.edgeFinset.card : ℕ) : ℝ)^2 ≤
        (n : ℝ) * (((n*n-n : ℕ) : ℝ) + 2*G.edgeFinset.card) := by exact_mod_cast hnat
    simpa [Nat.cast_sub hnle] using h
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq := Real.sq_sqrt (show 0 ≤ 4*(n:ℝ)-3 by linarith)
  have hroot : 0 ≤ (n:ℝ) * Real.sqrt (4*n-3) := by positivity
  have hsqle : (4*(G.edgeFinset.card : ℝ)-n)^2 ≤ ((n:ℝ)*Real.sqrt (4*n-3))^2 := by
    rw [mul_pow, hsq]
    nlinarith only [hcast]
  have h := le_of_sq_le_sq hsqle hroot
  linarith

theorem threshold_upper {n : ℕ} (hn : 0 < n) :
    (forcingThreshold n 2 : ℝ) ≤ n * (1 + Real.sqrt n) / 2 + 1 := by
  classical
  rw [threshold_eq_extremal_cycle, Nat.cast_add, Nat.cast_one]
  apply add_le_add _ le_rfl
  have hr : 0 ≤ (n : ℝ)*(1+Real.sqrt n)/2 := by positivity
  nth_rw 1 [← Fintype.card_fin n]
  apply (SimpleGraph.extremalNumber_le_iff_of_nonneg _ hr).mpr
  intro G _ hf
  have h := reiman G ((cycle_free_iff _).mp hf) hn
  have hs : Real.sqrt (4*(n:ℝ)-3) ≤ 2*Real.sqrt n := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) n)]

end P643Port

namespace P643Port
open Finset Erdos643
variable {V W : Type*}

def affineGraph (K : Type*) [Field K] : SimpleGraph (K × K) where
  Adj u v := u ≠ v ∧ u.2 + v.2 = u.1 * v.1
  symm := ⟨fun u v ⟨hne,h⟩ => ⟨hne.symm,by simpa only [add_comm v.2,mul_comm v.1] using h⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem affine_common (K : Type*) [Field K] : uniqueCommon (affineGraph K) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ ⟨x,y⟩ ⟨z,w⟩ hne ⟨_,h₁⟩ ⟨_,h₂⟩ ⟨_,h₃⟩ ⟨_,h₄⟩
  change b+y = a*x at h₁
  change d+y = c*x at h₂
  change b+w = a*z at h₃
  change d+w = c*z at h₄
  have hac : a ≠ c := by
    rintro rfl
    exact hne (Prod.ext rfl (by linear_combination h₁ - h₂))
  have hprod : (a-c)*(x-z) = 0 := by linear_combination -h₁+h₂+h₃-h₄
  have hx := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hac))
  subst z
  exact Prod.ext rfl (by linear_combination h₁-h₃)

theorem affine_degree (q : ℕ) [Fact q.Prime] (v : ZMod q × ZMod q)
    [DecidableRel (affineGraph (ZMod q)).Adj] :
    q - 1 ≤ (affineGraph (ZMod q)).degree v := by
  classical
  let f (x : ZMod q) : ZMod q × ZMod q := (x,v.1*x-v.2)
  have hi : Function.Injective f := fun _ _ h => congrArg Prod.fst h
  have hs : ((univ.erase v.1).image f) ⊆ (affineGraph (ZMod q)).neighborFinset v := by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    rw [SimpleGraph.mem_neighborFinset]
    refine ⟨fun h => (mem_erase.mp hx).1 (congrArg Prod.fst h).symm,?_⟩
    dsimp [f]; ring
  simpa only [card_image_of_injective _ hi,card_erase_of_mem (mem_univ _),card_univ,
    ZMod.card,SimpleGraph.card_neighborFinset_eq_degree] using card_le_card hs

theorem common_map {G : SimpleGraph V} (hu : uniqueCommon G) (f : V ↪ W) :
    uniqueCommon (G.map f) := by
  intro a b x y hab hax hbx hay hby
  obtain ⟨a',x',hax',rfl,rfl⟩ := (SimpleGraph.map_adj f G _ _).mp hax
  obtain ⟨b',y',hby',rfl,rfl⟩ := (SimpleGraph.map_adj f G _ _).mp hby
  exact congrArg f (hu (fun h => hab (congrArg f h)) hax'
    (SimpleGraph.map_adj_apply.mp hbx) (SimpleGraph.map_adj_apply.mp hay) hby')

theorem threshold_lower {q n : ℕ} (hq : q.Prime) (hn : q^2 ≤ n) :
    q^2*(q-1) ≤ 2 * forcingThreshold n 2 := by
  classical
  let : Fact q.Prime := ⟨hq⟩
  let V := ZMod q × ZMod q
  have hc : Fintype.card V = q^2 := by simp [V, pow_two]
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card V ≤ Fintype.card (Fin n) by simpa [hc] using hn)
  let G := affineGraph (ZMod q)
  have hsum : q^2 * (q-1) ≤ 2*G.edgeFinset.card := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    calc q^2*(q-1) = ∑ _v : V, (q-1) := by simp [hc]
         _ ≤ _ := Finset.sum_le_sum fun v _ => affine_degree q v
  let M := G.map f
  have hf : (SimpleGraph.cycleGraph 4).Free M :=
    (cycle_free_iff M).mpr (common_map (affine_common _) f)
  have hle := SimpleGraph.card_edgeFinset_le_extremalNumber hf
  rw [Fintype.card_fin] at hle
  have he : M.edgeFinset.card = G.edgeFinset.card := by
    convert SimpleGraph.card_edgeFinset_map f G using 2
  rw [threshold_eq_extremal_cycle]
  omega

end P643Port

namespace P643Port
open Filter Asymptotics Erdos643

theorem rank_two :
    (fun n : ℕ => (forcingThreshold n 2 : ℝ)) ~[atTop]
      (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ) / 2) := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have scale (n : ℕ) : (n : ℝ) ^ (3 / 2 : ℝ) = Real.sqrt (n : ℝ)^3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    norm_num
  apply isEquivalent_of_tendsto_one
  apply tendsto_order.mpr
  constructor
  · intro a ha
    let δ := min ((1-a)/8) (1/8 : ℝ)
    have hd : 0 < δ := lt_min (by linarith) (by norm_num)
    have hd₁ : δ ≤ (1-a)/8 := min_le_left _ _
    have hd₂ : δ ≤ 1/8 := min_le_right _ _
    have ht : 0 < 1-2*δ := by linarith
    have ha' : a < (1-2*δ)^3 := by
      nlinarith only [hd,hd₁,mul_nonneg (sq_nonneg δ) (by linarith : 0 ≤ 12-8*δ)]
    filter_upwards [hs.eventually (Nat.eventually_exists_prime_mem_Ioc_sub hd),
      hs.eventually (eventually_gt_atTop (1/δ))] with n hp hx
    obtain ⟨q,hq,hlo,hhi⟩ := hp
    let x := Real.sqrt (n : ℝ)
    change (1-δ)*x < (q : ℝ) at hlo
    change (q : ℝ) ≤ x at hhi
    change 1 / δ < x at hx
    have hxδ := (div_lt_iff₀ hd).mp hx
    have hxpos : 0 < x := (div_pos one_pos hd).trans hx
    have hsq : x^2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
    have hqn : q^2 ≤ n := by
      exact_mod_cast (pow_le_pow_left₀ (Nat.cast_nonneg q) hhi 2).trans_eq hsq
    have hfin := threshold_lower hq hqn
    have hbound : (q : ℝ)^2 * (q-1 : ℝ) ≤ 2*(forcingThreshold n 2 : ℝ) := by
      have h : (q : ℝ)^2 * ((q-1 : ℕ) : ℝ) ≤ 2*(forcingThreshold n 2 : ℝ) := by exact_mod_cast hfin
      simpa [Nat.cast_sub hq.one_le] using h
    have hz : 0 ≤ (1-2*δ)*x := (mul_pos ht hxpos).le
    have hzq : (1-2*δ)*x ≤ (q : ℝ)-1 := by linarith
    have hh : ((1-2*δ)*x)^3 ≤ (q : ℝ)^2*(q-1 : ℝ) := by
      rw [pow_succ]
      exact mul_le_mul (pow_le_pow_left₀ hz (by linarith : (1-2*δ)*x ≤ (q:ℝ)) 2)
        hzq hz (sq_nonneg _)
    rw [mul_pow] at hh
    change a < (forcingThreshold n 2 : ℝ) / ((n : ℝ) ^ (3 / 2 : ℝ) / 2)
    rw [scale]
    apply (lt_div_iff₀ (show 0 < x^3/2 by positivity)).mpr
    have hh' := mul_lt_mul_of_pos_right ha' (show 0 < x^3 by positivity)
    linarith
  · intro b hb
    have hb' : 0 < b-1 := by linarith
    filter_upwards [hs.eventually (eventually_gt_atTop (4/(b-1))),
      eventually_ge_atTop 1] with n hx hn
    let x := Real.sqrt (n : ℝ)
    change 4 / (b-1) < x at hx
    have hx' := (div_lt_iff₀ hb').mp hx
    have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hxpos : 0 < x := Real.sqrt_pos.mpr (by linarith)
    have hsq : x^2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
    have hU := threshold_upper (show 0 < n by omega)
    change (forcingThreshold n 2 : ℝ) ≤ n*(1+x)/2+1 at hU
    change (forcingThreshold n 2 : ℝ) / ((n : ℝ) ^ (3 / 2 : ℝ) / 2) < b
    rw [scale]
    apply (div_lt_iff₀ (show 0 < x^3/2 by positivity)).mpr
    rw [← hsq] at hnr hU
    nlinarith only [hU,hnr,mul_lt_mul_of_pos_right hx' (sq_pos_of_pos hxpos)]

end P643Port

theorem Conjectures.Erdos.P643 : (
open scoped Classical in
letI := Classical.propDecidable;
open Filter Asymptotics in
let F (n t : ℕ) :=
  let free (H : Finset (Finset (Fin n))) := ¬ ∃ A ∈ H, ∃ B ∈ H, ∃ C ∈ H, ∃ D ∈ H,
    ({A,B,C,D} : Finset (Finset (Fin n))).card = 4 ∧ Disjoint A B ∧ Disjoint C D ∧ A ∪ B = C ∪ D
  (((Finset.univ : Finset (Fin n)).powersetCard t).powerset.filter free).sup Finset.card + 1;
(∀ n, F n 1 = n + 1) ∧
((fun n : ℕ => (F n 2 : ℝ)) ~[atTop] (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ) / 2)) ∧
(∀ t : ℕ, 3 ≤ t → (fun n : ℕ => (F n t : ℝ)) ~[atTop] (fun n : ℕ => (n.choose (t-1) : ℝ)))
) := by
  intro F
  have he (n t : ℕ) : F n t = Erdos643.forcingThreshold n t :=
    (P643Port.threshold_eq_frozen n t).symm
  have h := And.intro P643Port.singleton_threshold
    (And.intro P643Port.rank_two (OMA.R_Erdos643_erdos_643_parts_ii_R1.main OMA.rank1 OMA.rank2))
  simpa only [he] using h
