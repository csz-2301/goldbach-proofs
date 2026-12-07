import Mathlib
import Conjectures.Goldbach.LaurentIrreducibleSupportLeTwo

theorem Conjectures.Goldbach.LaurentFiveTermsObstruction : (by
    classical
    exact ∀ (K : Type) [Field K] [IsAlgClosed K] (f : LaurentPolynomial K),
      5 ≤ (f.coeff).support.card →
      ¬ ∃ g h : LaurentPolynomial K, Irreducible g ∧ Irreducible h ∧ f = g + h) := by
  intro K _ _ f hfive
  rintro ⟨g, h, hg, hh, rfl⟩
  have hg' := Conjectures.Goldbach.LaurentIrreducibleSupportLeTwo K g hg
  have hh' := Conjectures.Goldbach.LaurentIrreducibleSupportLeTwo K h hh
  have hle : (g + h).coeff.support.card ≤ g.coeff.support.card + h.coeff.support.card := by
    calc
      _ ≤ (g.coeff.support ∪ h.coeff.support).card :=
        Finset.card_le_card (Finsupp.support_add)
      _ ≤ _ := Finset.card_union_le _ _
  omega
