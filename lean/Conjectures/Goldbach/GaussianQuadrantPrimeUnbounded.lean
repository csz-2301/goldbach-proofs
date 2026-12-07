import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open ArithmeticFunction ArithmeticFunction.vonMangoldt

private theorem primeOfNorm (z : GaussianInt) (h : z.norm.natAbs.Prime) : Prime z := by
  apply irreducible_iff_prime.mp
  refine ⟨fun hu => h.ne_one (Zsqrtd.norm_eq_one_iff.mpr hu), ?_⟩
  intro a b e
  have eq : z.norm.natAbs = a.norm.natAbs * b.norm.natAbs := by
    rw [e, Zsqrtd.norm_mul, Int.natAbs_mul]
  have hu := (Nat.prime_iff.mp h).irreducible.isUnit_or_isUnit eq
  simpa only [Nat.isUnit_iff, Zsqrtd.norm_eq_one_iff] using hu

private theorem stripBound {p b : ℝ} (hp : 0 < p) (hb : 0 < b) (h : b ^ 2 ≤ p) :
    Real.log p / p ≤ 4 * (1 / b ^ (3 / 2 : ℝ)) := by
  have key : b ^ (3 / 2 : ℝ) ≤ p ^ (3 / 4 : ℝ) := by
    rw [show (3 / 2 : ℝ) = (↑(2 : ℕ) * (3 / 4 : ℝ)) by norm_num,
      Real.rpow_natCast_mul hb.le]
    exact Real.rpow_le_rpow (sq_nonneg b) h (by norm_num)
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ hp (by positivity)]
  have lp := Real.log_le_rpow_div hp.le (show (0 : ℝ) < 1/4 by norm_num)
  calc
    _ ≤ (p ^ (1/4 : ℝ) / (1/4)) * p ^ (3/4 : ℝ) :=
      mul_le_mul lp key (by positivity) (by positivity)
    _ = 4 * (p ^ (1/4 : ℝ) * p ^ (3/4 : ℝ)) := by ring
    _ = 4 * p := by rw [← Real.rpow_add hp]; norm_num

theorem Conjectures.Goldbach.GaussianQuadrantPrimeUnbounded : (by
    classical
    exact ∀ n : ℕ, ∃ z : GaussianInt, Prime z ∧ n < z.re ∧ n < z.im) := by
  classical
  intro n
  by_contra bad
  let S := {p : ℕ | p.Prime ∧ (p : ZMod 4) = 1}
  have rep (p : S) : ∃ x : Fin (n+1) × ℕ,
      0 < x.2 ∧ x.1.val ^ 2 + x.2 ^ 2 = p.val := by
    have hp : p.val.Prime := p.property.1
    haveI : Fact p.val.Prime := ⟨hp⟩
    have h4 : p.val % 4 = 1 := by
      rw [← ZMod.val_natCast 4 p.val, p.property.2]
      rfl
    obtain ⟨a,b,h⟩ := Nat.Prime.sq_add_sq (p := p.val) (by omega)
    have sm : a ≤ n ∨ b ≤ n := by
      by_contra! hc
      let z : GaussianInt := ⟨a,b⟩
      have hz : z.norm.natAbs = p.val := by
        rw [GaussianInt.natAbs_norm_eq]
        simpa only [z, Int.natAbs_natCast, sq] using h
      exact bad ⟨z, primeOfNorm z (hz.symm ▸ hp), Int.ofNat_lt.mpr hc.1, Int.ofNat_lt.mpr hc.2⟩
    rcases le_total a b with hab | hab
    · refine ⟨(⟨a,by omega⟩,b), ?_, h⟩
      change 0 < b
      by_contra! hv
      have := hp.pos
      simp [show a = 0 by omega, show b = 0 by omega] at h
      omega
    · refine ⟨(⟨b,by omega⟩,a), ?_, by simpa only [add_comm] using h⟩
      change 0 < a
      by_contra! hv
      have := hp.pos
      simp [show a = 0 by omega, show b = 0 by omega] at h
      omega
  choose f hf using rep
  have inj : Function.Injective f := by
    intro p q e
    exact Subtype.ext ((hf p).2.symm.trans (e.symm ▸ (hf q).2))
  let g : Fin (n+1) × ℕ → ℝ := fun x => 4 * (1 / (x.2 : ℝ) ^ (3/2 : ℝ))
  have gs : Summable g := by
    rw [summable_prod_of_nonneg (show 0 ≤ g from fun x => by dsimp [g]; positivity)]
    refine ⟨fun _ => ?_, (hasSum_fintype _).summable⟩
    exact (Real.summable_one_div_nat_rpow.mpr (show (1 : ℝ) < 3/2 by norm_num)).mul_left 4
  let w : ℕ → ℝ := fun p => (if p.Prime then residueClass (1 : ZMod 4) p else 0) / p
  have hsub : Summable (w ∘ (Subtype.val : S → ℕ)) := by
    refine Summable.of_nonneg_of_le ?_ ?_ (gs.comp_injective inj)
    · intro p
      simp only [Function.comp_apply, w, if_pos p.property.1]
      exact div_nonneg (residueClass_nonneg _ _) (by positivity)
    · intro p
      simp only [Function.comp_apply, w, if_pos p.property.1, residueClass,
        Set.indicator_of_mem (show p.val ∈ {n : ℕ | (n : ZMod 4) = 1} from p.property.2),
        vonMangoldt_apply_prime p.property.1]
      apply stripBound (by exact_mod_cast p.property.1.pos) (by exact_mod_cast (hf p).1)
      exact_mod_cast (show (f p).2 ^ 2 ≤ p.val by rw [← (hf p).2]; omega)
  have hs := summable_subtype_iff_indicator.mp hsub
  have he : S.indicator w = w := by
    ext p
    by_cases h : p ∈ S
    · exact Set.indicator_of_mem h _
    rw [Set.indicator_of_notMem h]
    symm
    by_contra hn
    apply h
    have heq : Function.support w = S := support_residueClass_prime_div _
    rw [← heq]
    exact hn
  rw [he] at hs
  exact not_summable_residueClass_prime_div (a := (1 : ZMod 4)) isUnit_one hs
