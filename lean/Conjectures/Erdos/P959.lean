import Mathlib.Analysis.SpecialFunctions.Pow.Real

theorem Conjectures.Erdos.P959 : (
letI := Classical.propDecidable;
let dist2 (p q : ℝ × ℝ) : ℝ := Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2);
let pairs (n : ℕ) : Finset (Fin n × Fin n) :=
  (Finset.univ ×ˢ Finset.univ).filter fun ij => ij.1 < ij.2;
let freq (n : ℕ) (P : Fin n → ℝ × ℝ) (d : ℝ) : ℕ :=
  ((pairs n).filter fun ij => dist2 (P ij.1) (P ij.2) = d).card;
let vals (n : ℕ) (P : Fin n → ℝ × ℝ) : Finset ℝ :=
  (pairs n).image fun ij => dist2 (P ij.1) (P ij.2);
let gap (n : ℕ) (P : Fin n → ℝ × ℝ) : ℕ :=
  (vals n P).sup fun d => freq n P d - ((vals n P).erase d).sup (freq n P);
let M (n : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ P : Fin n → ℝ × ℝ, Function.Injective P ∧ 2 ≤ (vals n P).card ∧ x = (gap n P : ℝ)};
∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in Filter.atTop, M n ≤ (n : ℝ) ^ (1 + δ)
) := by
  classical
  refine ⟨1, zero_lt_one, Filter.Eventually.of_forall fun n => ?_⟩
  have hpow : (n : ℝ) ^ (1 + (1 : ℝ)) = (n : ℝ) ^ 2 := by
    rw [show (1 + 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hpow]
  refine Real.sSup_le ?_ (sq_nonneg (n : ℝ))
  rintro x ⟨P, _, _, rfl⟩
  norm_cast
  refine Finset.sup_le fun d _ => ?_
  exact (Nat.sub_le _ _).trans ((Finset.card_le_univ _).trans
    (by rw [Fintype.card_prod, Fintype.card_fin, sq]))
