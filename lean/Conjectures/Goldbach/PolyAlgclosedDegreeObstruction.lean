import Mathlib

theorem Conjectures.Goldbach.PolyAlgclosedDegreeObstruction : (by
    classical
    exact ∀ (K : Type) [Field K] [IsAlgClosed K] (f : Polynomial K), 2 ≤ f.natDegree →
      ¬ ∃ g h : Polynomial K, Irreducible g ∧ Irreducible h ∧ f = g + h) := by
  intro K _ _ f hf ⟨g, h, hg, hh, hfg⟩
  have hgd : g.natDegree ≤ 1 := by
    have h1 := IsAlgClosed.degree_eq_one_of_irreducible K hg
    exact (Polynomial.natDegree_eq_of_degree_eq_some h1).le
  have hhd : h.natDegree ≤ 1 := by
    have h1 := IsAlgClosed.degree_eq_one_of_irreducible K hh
    exact (Polynomial.natDegree_eq_of_degree_eq_some h1).le
  have hfd : f.natDegree ≤ 1 := by
    rw [hfg]
    exact (Polynomial.natDegree_add_le g h).trans (max_le hgd hhd)
  omega
