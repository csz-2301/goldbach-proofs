import Mathlib

-- CRUX LEMMA (the remaining gap): for even v ≤ 2(m−1) with Prime(m + v/2) and
-- Prime(m − v/2) and ¬Prime(v/2), using the full leftₘ hypothesis, v has a
-- left-witness b ≤ 2(m−1).  Verified computationally for m ≤ 2000.
-- Reduction: equivalent to right(v) ∨ (∃ prime s < m − v/2, Prime(v + s)).
--
-- TWO-STEP STRUCTURE (verified m ≤ 1500, see CRUX_NOTES.md):
--   q := m − v/2 (prime).  Both u := 2m−2 and u' := 2m−4 have FORCED rep
--   witnesses (Maillet impossible at u: needs σ ≤ 1; at u': σ = 2 gives
--   Prime(2m−2), even composite).  Writing leftₘ(u) as rep (A,B):
--     Step1: A − 2(q−1) ≥ 3 prime  ∨  B − 2(q−1) ≥ 3 prime  →  rep of v
--     Step2: C − 2(q−2) ≥ 3 prime  ∨  D − 2(q−2) ≥ 3 prime  →  rep of v
--            (rep (C,D) of 2m−4)
--   Step1 ∨ Step2 holds for every crux config (1033 + 215).  The open
--   content is the implication ¬Step1 ⟹ Step2, which in pure (v,q) form
--   (p = v + q) is the self-contained lemma, verified on 139 configs:
--     ¬Prime(v/2) ∧ Prime(v+q) ∧ Prime(q) ∧
--     (∀ σ prime ≤ q−1, ¬Prime(v+σ)) ∧
--     (∀ e prime ≤ v−3, Prime(e+2(q−1)) → ¬Prime(v−e)) ⊢
--     ∃ d prime ≤ v−3, Prime(d) ∧ Prime(d+2(q−2)).
--   G is equivalent to: 2m−4 has a rep with small part ≤ v−3.
theorem Conjectures.Goldbach.R20Crux
    (m : ℕ) (hm3 : 3 ≤ m) (v : ℕ) (hv6 : 6 ≤ v) (hv2m1 : v ≤ 2 * (m - 1)) (hev : Even v)
    (hp : (m + v / 2).Prime) (hq : (m - v / 2).Prime) (hv2 : ¬(v / 2).Prime)
    (hleft : ∀ v, 6 ≤ v → v ≤ 2 * m → Even v →
        ∃ b, Even b ∧ b ≤ 2 * m ∧ Odd ((v + b) / 2) ∧ ((v + b) / 2).Prime ∧
          Odd (Nat.dist v b / 2) ∧ (Nat.dist v b / 2).Prime) :
    ∃ b, Even b ∧ b ≤ 2 * (m - 1) ∧ Odd ((v + b) / 2) ∧ ((v + b) / 2).Prime ∧
      Odd (Nat.dist v b / 2) ∧ (Nat.dist v b / 2).Prime := by
  sorry

theorem Conjectures.Goldbach.R20GoldbachGraphFiniteTruncationEquivalence : (by
    classical
    exact ∀ (n : ℕ) (_ : 3 ≤ n),
      ((∀ v : ℕ, 6 ≤ v → v ≤ 2 * n → Even v →
        ∃ b : ℕ, Even b ∧ b ≤ 2 * n ∧
          Odd ((v + b) / 2) ∧ ((v + b) / 2).Prime ∧
          Odd (Nat.dist v b / 2) ∧ (Nat.dist v b / 2).Prime)) ↔
       (∀ v : ℕ, 6 ≤ v → v ≤ 2 * n → Even v →
        ∃ p q : ℕ, p.Prime ∧ Odd p ∧ q.Prime ∧ Odd q ∧ p + q = v)) := by
  intro n hn
  constructor
  · -- (⇒) left → right, by strong induction on n
    intro hleft v hv6 hv2n hvEven
    have key : ∀ m, 3 ≤ m →
      (∀ v, 6 ≤ v → v ≤ 2 * m → Even v →
        ∃ b, Even b ∧ b ≤ 2 * m ∧ Odd ((v + b) / 2) ∧ ((v + b) / 2).Prime ∧
          Odd (Nat.dist v b / 2) ∧ (Nat.dist v b / 2).Prime) →
      ∀ v, 6 ≤ v → v ≤ 2 * m → Even v →
        ∃ p q, p.Prime ∧ Odd p ∧ q.Prime ∧ Odd q ∧ p + q = v := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro hm3 hleft v hv6 hv2n hvEven
        obtain ⟨v2, hv2⟩ := hvEven
        -- Bridge: build left at level m-1 (uses crux for witnesses b = 2m)
        have hleftm1 : ∀ v, 6 ≤ v → v ≤ 2 * (m - 1) → Even v →
            ∃ b, Even b ∧ b ≤ 2 * (m - 1) ∧ Odd ((v + b) / 2) ∧ ((v + b) / 2).Prime ∧
              Odd (Nat.dist v b / 2) ∧ (Nat.dist v b / 2).Prime := by
          intro v' hv6' hv2m1' hvEven'
          obtain ⟨v'2, hv'2⟩ := hvEven'
          have hv2m' : v' ≤ 2 * m := by omega
          obtain ⟨b, hbEven, hb2n, hOdd1, hP1, hOdd2, hP2⟩ :=
            hleft v' hv6' hv2m' ⟨v'2, hv'2⟩
          by_cases hb2m2 : b ≤ 2 * (m - 1)
          · exact ⟨b, hbEven, hb2m2, hOdd1, hP1, hOdd2, hP2⟩
          · -- b = 2 * m : crux case for v'
            obtain ⟨b2, hb2_eq⟩ := hbEven
            have hb2m : b = 2 * m := by omega
            subst hb2m
            have hp : (m + v' / 2).Prime := by
              rw [show (v' + 2 * m) / 2 = m + v' / 2 from by omega] at hP1
              exact hP1
            have hq : (m - v' / 2).Prime := by
              have hd : v'.dist (2 * m) = 2 * m - v' := Nat.dist_eq_sub_of_le hv2m'
              rw [hd] at hP2
              rw [show (2 * m - v') / 2 = m - v' / 2 from by omega] at hP2
              exact hP2
            by_cases hv2' : (v' / 2).Prime
            · have ho : Odd (v' / 2) := (Nat.Prime.odd_iff hv2').mpr (by omega)
              have h1 : (v' + 0) / 2 = v' / 2 := by simp
              have h2 : Nat.dist v' 0 / 2 = v' / 2 := by simp [Nat.dist]
              exact ⟨0, ⟨0, by decide⟩, by omega, h1 ▸ ho, h1 ▸ hv2', h2 ▸ ho, h2 ▸ hv2'⟩
            · exact Conjectures.Goldbach.R20Crux
                m hm3 v' hv6' hv2m1' ⟨v'2, hv'2⟩ hp hq hv2' hleft
        by_cases hv2m : v = 2 * m
        · obtain ⟨b, hbEven, hb2n, hOdd1, hP1, hOdd2, hP2⟩ :=
            hleft v hv6 hv2n ⟨v2, hv2⟩
          have hbv : b ≤ v := by rw [hv2m]; exact hb2n
          refine ⟨(v + b) / 2, Nat.dist v b / 2, hP1, hOdd1, hP2, hOdd2, ?_⟩
          obtain ⟨c, hc⟩ := hbEven
          rw [hv2, hc]
          have hle : c + c ≤ v2 + v2 := by rw [hc, hv2] at hbv; exact hbv
          simp [Nat.dist, hle]
          have h1 : (v2 + v2 + (c + c)) / 2 = v2 + c := by
            rw [show v2 + v2 + (c + c) = 2 * (v2 + c) from by ring]; simp
          have h2 : (v2 + v2 - (c + c)) / 2 = v2 - c := by
            rw [show v2 + v2 - (c + c) = 2 * (v2 - c) from by omega]; simp
          rw [h1, h2]
          omega
        · -- v ≤ 2 * (m - 1)
          have hv2m2 : v ≤ 2 * (m - 1) := by omega
          exact ih (m - 1) (by omega) (by omega) hleftm1 v hv6 hv2m2 ⟨v2, hv2⟩
    exact key n hn hleft v hv6 hv2n hvEven
  · -- (⇐) right → left
    intro hright v hv6 hv2n hvEven
    obtain ⟨p, q, ⟨hpP, hpOdd, hqP, hqOdd, hpq⟩⟩ := hright v hv6 hv2n hvEven
    by_cases hpq_le : p ≤ q
    · have ⟨pk, hpv⟩ := hpOdd
      have ⟨qk, hqv⟩ := hqOdd
      refine ⟨q - p, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine ⟨qk - pk, by omega⟩
      · have hpv' : p ≤ v := by linarith [hpq]
        have hqv' : q ≤ v := by linarith [hpq]
        omega
      · rw [hpq.symm]
        have : (p + q + (q - p)) / 2 = q := by omega
        rw [this]
        exact hqOdd
      · rw [hpq.symm]
        have : (p + q + (q - p)) / 2 = q := by omega
        rw [this]
        exact hqP
      · rw [hpq.symm]
        have hdist : Nat.dist (p + q) (q - p) = (p + q) - (q - p) := by simp [Nat.dist] <;> omega
        rw [hdist]
        have : ((p + q) - (q - p)) / 2 = p := by omega
        rw [this]
        exact hpOdd
      · rw [hpq.symm]
        have hdist : Nat.dist (p + q) (q - p) = (p + q) - (q - p) := by simp [Nat.dist] <;> omega
        rw [hdist]
        have : ((p + q) - (q - p)) / 2 = p := by omega
        rw [this]
        exact hpP
    · have ⟨pk, hpv⟩ := hpOdd
      have ⟨qk, hqv⟩ := hqOdd
      refine ⟨p - q, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine ⟨pk - qk, by omega⟩
      · have hpv' : p ≤ v := by linarith [hpq]
        have hqv' : q ≤ v := by linarith [hpq]
        omega
      · rw [hpq.symm]
        have : (p + q + (p - q)) / 2 = p := by omega
        rw [this]
        exact hpOdd
      · rw [hpq.symm]
        have : (p + q + (p - q)) / 2 = p := by omega
        rw [this]
        exact hpP
      · rw [hpq.symm]
        have hdist : Nat.dist (p + q) (p - q) = (p + q) - (p - q) := by simp [Nat.dist] <;> omega
        rw [hdist]
        have : ((p + q) - (p - q)) / 2 = q := by omega
        rw [this]
        exact hqOdd
      · rw [hpq.symm]
        have hdist : Nat.dist (p + q) (p - q) = (p + q) - (p - q) := by simp [Nat.dist] <;> omega
        rw [hdist]
        have : ((p + q) - (p - q)) / 2 = q := by omega
        rw [this]
        exact hqP
