import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

/-! Conditional implications for the frozen Linnik tasks in weak-results-2-linnik.json. -/

namespace WeakResultsTwo

private abbrev Three : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 3 → ℕ, N = p + q + ∑ i : Fin 3, 2 ^ (a i + 1)

private abbrev Two : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 2 → ℕ, N = p + q + ∑ i : Fin 2, 2 ^ (a i + 1)

private abbrev One : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 1 → ℕ, N = p + q + ∑ i : Fin 1, 2 ^ (a i + 1)

private abbrev ThirdSupport : Prop :=
  by
    classical
    exact
      let W := fun m : ℕ => ∃ p a : ℕ, p.Prime ∧ m = p + 2^(a+1)
      ∃ T : ℕ, ∀ N ≥ T, Even N →
        let U := (Finset.Ioo 0 N).filter Odd
        U.card < 3 * (U.filter W).card

private abbrev TwoThirdsSupport : Prop :=
  by
    classical
    exact
      let V := fun m : ℕ => ∃ p a b : ℕ, p.Prime ∧ m = p + 2^(a+1) + 2^(b+1)
      ∃ T : ℕ, ∀ N ≥ T, Even N →
        let U := (Finset.Ioo 0 N).filter Odd
        2 * U.card ≤ 3 * (U.filter V).card

private abbrev ClassMajority : Prop :=
  by
    classical
    exact
      let W := fun m : ℕ => ∃ p a : ℕ, p.Prime ∧ m = p + 2^(a+1)
      ∃ T : ℕ, ∀ N ≥ T, Even N → 3 ∣ N →
        let U := (Finset.Ioo 0 N).filter (fun m => Odd m ∧ 3 ∣ m)
        U.card < 2 * (U.filter W).card

private abbrev OffClass : Prop :=
  by
    classical
    exact
      let W := fun m : ℕ => ∃ p a : ℕ, p.Prime ∧ m = p + 2^(a+1)
      ∃ T : ℕ, ∀ N ≥ T, Even N → ¬ 3 ∣ N →
        let U := (Finset.Ioo 0 N).filter (fun m => Odd m ∧ 3 ∣ m)
        let A := U.filter W
        A.card ≤ 10 * (A.filter (fun m => W (N-m))).card

private abbrev Escape : Prop :=
  by
    classical
    exact
      let P := fun N d : ℕ => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p+q+d
      ∃ T : ℕ, ∀ N ≥ T, Even N → ¬ P N 2 → ¬ P N 4 →
        let I := Finset.Icc 3 (max 3 (Nat.log 2 N / 2))
        I.card ≤ 4 * (I.filter (fun e => P N (2^e))).card

private abbrev AdjacentCount : Prop :=
  by
    classical
    exact
      let bad := fun m : ℕ => ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p+q
      ∃ T : ℕ, ∀ X ≥ T,
        let A := (Finset.Ico X (2*X)).filter (fun m => Even m ∧ bad m ∧ bad (m+2))
        A.card ^ 9 ≤ X

private def W (m : ℕ) := ∃ p a : ℕ, p.Prime ∧ m = p + 2^(a+1)
private def V (m : ℕ) := ∃ p a b : ℕ, p.Prime ∧ m = p + 2^(a+1) + 2^(b+1)
private def P (N d : ℕ) := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p+q+d

private noncomputable def odds (N : ℕ) := (Finset.Ioo 0 N).filter Odd
private noncomputable def thirds (N : ℕ) :=
  (Finset.Ioo 0 N).filter (fun m => Odd m ∧ 3 ∣ m)

private lemma mem_odds {m N : ℕ} :
    m ∈ odds N ↔ 0 < m ∧ m < N ∧ Odd m := by
  simp [odds, and_assoc]

private lemma mem_thirds {m N : ℕ} :
    m ∈ thirds N ↔ 0 < m ∧ m < N ∧ Odd m ∧ 3 ∣ m := by
  simp [thirds, and_assoc]

private lemma reflect_odd {m N : ℕ} (he : Even N) (hm : m ∈ odds N) :
    N-m ∈ odds N := by
  obtain ⟨h₁, h₂, k, hk⟩ := mem_odds.mp hm
  obtain ⟨t, ht⟩ := he
  exact mem_odds.mpr ⟨by omega, by omega, t-k-1, by omega⟩

private lemma reflect_third {m N : ℕ} (he : Even N) (h₃ : 3 ∣ N) (hm : m ∈ thirds N) :
    N-m ∈ thirds N := by
  obtain ⟨ha, hb, ho, hd⟩ := mem_thirds.mp hm
  obtain ⟨ha', hb', ho'⟩ := mem_odds.mp (reflect_odd he (mem_odds.mpr ⟨ha, hb, ho⟩))
  exact mem_thirds.mpr ⟨ha', hb', ho', Nat.dvd_sub h₃ hd⟩

/-- Reflection injects any disjoint left support into the complement of the right support. -/
private lemma meet (N : ℕ) (U : Finset ℕ) (L R : ℕ → Prop)
    [DecidablePred L] [DecidablePred R]
    (bound : ∀ m ∈ U, m ≤ N) (stable : ∀ m ∈ U, N-m ∈ U)
    (surplus : U.card < (U.filter L).card + (U.filter R).card) :
    ∃ m ∈ U, L m ∧ R (N-m) := by
  classical
  by_contra h
  have le : (U.filter L).card ≤ (U.filter (fun x => ¬ R x)).card := by
    apply Finset.card_le_card_of_injOn (fun m => N-m)
    · intro m hm
      obtain ⟨hu, hl⟩ := Finset.mem_filter.mp hm
      exact Finset.mem_filter.mpr ⟨stable m hu, fun hr => h ⟨m, hu, hl, hr⟩⟩
    · intro x hx y hy eq
      have bx := bound x (Finset.mem_filter.mp hx).1
      have by' := bound y (Finset.mem_filter.mp hy).1
      change N-x = N-y at eq
      omega
  have parts := Finset.card_filter_add_card_filter_not (s := U) R
  omega

theorem three_of_supports : ThirdSupport → TwoThirdsSupport → Three := by
  classical
  rintro ⟨T, hl⟩ ⟨S, hr⟩
  refine ⟨max T S, ?_⟩
  intro N hN he
  have l : (odds N).card < 3*((odds N).filter W).card := hl N (by omega) he
  have r : 2*(odds N).card ≤ 3*((odds N).filter V).card := hr N (by omega) he
  obtain ⟨m, hm, ⟨p,a,hp,ha⟩, ⟨q,b,c,hq,hbc⟩⟩ :=
    meet N (odds N) W V (fun _ h => (mem_odds.mp h).2.1.le)
      (fun _ h => reflect_odd he h) (by omega)
  have hmN := (mem_odds.mp hm).2.1
  refine ⟨p,q,hp,hq,![a,b,c], ?_⟩
  simp [Fin.sum_univ_succ]
  omega

private lemma two_of_hit {N m : ℕ} (hm : m ≤ N) (h₁ : W m) (h₂ : W (N-m)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      ∃ a : Fin 2 → ℕ, N = p+q+∑ i, 2^(a i+1) := by
  obtain ⟨p,a,hp,ha⟩ := h₁
  obtain ⟨q,b,hq,hb⟩ := h₂
  refine ⟨p,q,hp,hq,![a,b], ?_⟩
  simp [Fin.sum_univ_succ]
  omega

theorem two_of_residue_bounds : ClassMajority → OffClass → Two := by
  classical
  rintro ⟨T, h₀⟩ ⟨S, h₁⟩
  refine ⟨max 10 (max T S), ?_⟩
  intro N hN he
  by_cases hd : 3 ∣ N
  · have h : (thirds N).card < 2*((thirds N).filter W).card := h₀ N (by omega) he hd
    obtain ⟨m,hm,hl,hr⟩ := meet N (thirds N) W W
      (fun _ h => (mem_thirds.mp h).2.1.le) (fun _ h => reflect_third he hd h) (by omega)
    exact two_of_hit (mem_thirds.mp hm).2.1.le hl hr
  · let A := (thirds N).filter W
    have h : A.card ≤ 10 * (A.filter (fun m => W (N-m))).card := h₁ N (by omega) he hd
    have hnine : 9 ∈ A := by
      apply Finset.mem_filter.mpr
      exact ⟨mem_thirds.mpr ⟨by decide, by omega, by decide, by decide⟩,
        7, 0, by decide, by decide⟩
    have hA := Finset.card_pos.mpr ⟨9, hnine⟩
    obtain ⟨m, hm⟩ := Finset.card_pos.mp (show 0 < (A.filter (fun m => W (N-m))).card by omega)
    obtain ⟨hmA, hr⟩ := Finset.mem_filter.mp hm
    obtain ⟨hu, hl⟩ := Finset.mem_filter.mp hmA
    exact two_of_hit (mem_thirds.mp hu).2.1.le hl hr

private lemma one_of_hit {N e : ℕ} (he : 0 < e) (h : P N (2^e)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      ∃ a : Fin 1 → ℕ, N = p+q+∑ i, 2^(a i+1) := by
  obtain ⟨p,q,hp,hq,hw⟩ := h
  refine ⟨p,q,hp,hq,fun _ => e-1, ?_⟩
  simpa [Fin.sum_univ_one, Nat.sub_add_cancel he] using hw

theorem one_of_escape : Escape → One := by
  classical
  rintro ⟨T,h⟩
  refine ⟨T, ?_⟩
  intro N hN he
  by_cases h₂ : P N 2
  · exact one_of_hit (e := 1) (by decide) h₂
  by_cases h₄ : P N 4
  · exact one_of_hit (e := 2) (by decide) h₄
  let I := Finset.Icc 3 (max 3 (Nat.log 2 N / 2))
  have pos : 0 < I.card := Finset.card_pos.mpr ⟨3, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left ..⟩⟩
  have hcard : I.card ≤ 4 * (I.filter (fun e => P N (2^e))).card := h N hN he h₂ h₄
  obtain ⟨e,hm⟩ := Finset.card_pos.mp (show 0 < (I.filter (fun e => P N (2^e))).card by omega)
  obtain ⟨hi, hit⟩ := Finset.mem_filter.mp hm
  have low := (Finset.mem_Icc.mp hi).1
  exact one_of_hit (by omega) hit

/-- Padding takes place at N-2, so the witness exponents need no special cases. -/
private abbrev Linnik (k : ℕ) :=
  ∃ T : ℕ, ∀ N ≥ T, Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
    ∃ a : Fin k → ℕ, N = p+q+∑ i, 2^(a i+1)

theorem add_one_power (k : ℕ) : Linnik k → Linnik (k+1) := by
  rintro ⟨T,h⟩
  refine ⟨T+2, ?_⟩
  intro N hN he
  obtain ⟨t, ht⟩ := he
  obtain ⟨p,q,hp,hq,a,ha⟩ := h (N-2) (by omega) ⟨t-1, by omega⟩
  refine ⟨p,q,hp,hq,Fin.cons 0 a, ?_⟩
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  omega

example : One → Two := add_one_power 1
example : Two → Three := add_one_power 2
example : Three → Linnik 4 := add_one_power 3

end WeakResultsTwo
