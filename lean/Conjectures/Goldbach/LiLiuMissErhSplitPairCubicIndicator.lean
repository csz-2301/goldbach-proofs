import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic

open Polynomial

namespace GoldbachCubicIndicator

private noncomputable def cubic (K : Type*) [Field K] : K[X] := X ^ 3 - C 4 * X + C 1

private theorem lower_degree (K : Type*) [Field K] :
    (C (4 : K) * X - C 1).degree ≤ 1 :=
  (degree_sub_le _ _).trans (max_le (degree_C_mul_X_le _) (degree_C_le.trans (by decide)))

private theorem cubic_monic (K : Type*) [Field K] : (cubic K).Monic := by
  have h : (C (4 : K) * X - C 1).degree < 3 := (lower_degree K).trans_lt (by decide)
  have hm := monic_X_pow_sub h
  rw [show cubic K = X ^ 3 - (C (4 : K) * X - C 1) by dsimp [cubic]; ring]
  exact hm

private theorem cubic_degree (K : Type*) [Field K] : (cubic K).natDegree = 3 := by
  have h : (C (4 : K) * X - C 1).natDegree < 3 :=
    (natDegree_le_of_degree_le (lower_degree K)).trans_lt (by decide)
  rw [show cubic K = X ^ 3 - (C (4 : K) * X - C 1) by dsimp [cubic]; ring,
    natDegree_sub_eq_left_of_natDegree_lt (by simpa using h), natDegree_X_pow]

private theorem split_cubic (K : Type*) [Field K] [IsAlgClosed K] :
    ∃ a b c : K, cubic K = (X - C a) * (X - C b) * (X - C c) := by
  classical
  have hs := IsAlgClosed.splits (cubic K)
  have h3 := hs.natDegree_eq_card_roots
  rw [cubic_degree] at h3
  obtain ⟨a, b, c, h⟩ := Multiset.card_eq_three.mp h3.symm
  refine ⟨a, b, c, ?_⟩
  calc
    cubic K = ((cubic K).roots.map fun a => X - C a).prod :=
      hs.eq_prod_roots_of_monic (cubic_monic K)
    _ = _ := by rw [h]; simp [mul_assoc]

private theorem cubic_coefficients {K : Type*} [Field K] {a b c : K}
    (h : cubic K = (X - C a) * (X - C b) * (X - C c)) :
    a + b + c = 0 ∧ a * b + a * c + b * c = -4 ∧ a * b * c = -1 := by
  have hr : (X - C a) * (X - C b) * (X - C c) =
      (X ^ 3 : K[X]) - C (a + b + c) * X ^ 2 + C (a * b + a * c + b * c) * X - C (a * b * c) := by
    simp only [map_add, map_mul]
    ring
  rw [hr] at h
  have h₂ := congrArg (fun P : K[X] => P.coeff 2) h
  have h₁ := congrArg (fun P : K[X] => P.coeff 1) h
  have h₀ := congrArg (fun P : K[X] => P.coeff 0) h
  norm_num only [cubic, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow,
    coeff_C_mul_X, coeff_C, ↓reduceIte, add_zero, zero_add, sub_zero, zero_sub] at h₂ h₁ h₀
  exact ⟨by linear_combination h₂, by linear_combination -h₁, by linear_combination h₀⟩

private theorem cubic_vandermonde {K : Type*} [Field K] {a b c : K}
    (h : cubic K = (X - C a) * (X - C b) * (X - C c)) :
    ((a - b) * (b - c) * (c - a)) ^ 2 = (229 : K) := by
  obtain ⟨hSum, hPair, hProd⟩ := cubic_coefficients h
  have hc : c = -(a + b) := by linear_combination hSum
  rw [hc] at hPair hProd ⊢
  have h₂ : a ^ 2 + a * b + b ^ 2 = 4 := by linear_combination -hPair
  have h₃ : a * b * (a + b) = 1 := by linear_combination -hProd
  calc
    _ = 4 * (a ^ 2 + a * b + b ^ 2) ^ 3 - 27 * (a * b * (a + b)) ^ 2 := by ring
    _ = _ := by rw [h₂, h₃]; norm_num

private theorem cubic_root_iff {K : Type*} [Field K] {a b c x : K}
    (h : cubic K = (X - C a) * (X - C b) * (X - C c)) :
    x ^ 3 + 1 = 4 * x ↔ x = a ∨ x = b ∨ x = c := by
  have he := congrArg (fun P : K[X] => P.eval x) h
  simp only [cubic, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_add] at he
  rw [← sub_eq_zero (a := x ^ 3 + 1), show x ^ 3 + 1 - 4 * x = x ^ 3 - 4 * x + 1 by ring, he]
  simp only [mul_eq_zero, sub_eq_zero, or_assoc]

private theorem fixed_frobenius_range (p : ℕ) [hprime : Fact p.Prime]
    {L : Type*} [Field L] [Algebra (ZMod p) L] (x : L) :
    x ^ p = x ↔ ∃ y : ZMod p, algebraMap (ZMod p) L y = x := by
  classical
  constructor
  · intro hx
    let F : (ZMod p)[X] := X ^ p - X
    have hroots : F.roots = (Finset.univ : Finset (ZMod p)).val := by
      simpa only [ZMod.card] using FiniteField.roots_X_pow_card_sub_X (K := ZMod p)
    have hmonic : F.Monic := monic_X_pow_sub (by simpa [degree_X] using hprime.out.one_lt)
    have hdeg : F.natDegree = p := natDegree_X_pow_sub_X hprime.out.one_lt
    have hprod := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic
      (by rw [hroots, hdeg]; simp)
    rw [hroots] at hprod
    have hp : ∏ y : ZMod p, (x - algebraMap (ZMod p) L y) = 0 := by
      have he := congrArg (fun P : (ZMod p)[X] => P.eval₂ (algebraMap (ZMod p) L) x) hprod
      change (∏ y : ZMod p, (X - C y : (ZMod p)[X])).eval₂ (algebraMap (ZMod p) L) x =
        F.eval₂ (algebraMap (ZMod p) L) x at he
      simpa [F, eval₂_finsetProd, hx] using he
    obtain ⟨y, _, hy⟩ := Finset.prod_eq_zero_iff.mp hp
    exact ⟨y, (sub_eq_zero.mp hy).symm⟩
  · rintro ⟨y, rfl⟩
    rw [← map_pow, ZMod.pow_card]

private theorem cubic_orbit_parity {K : Type*} [Field K] (φ : K →+* K) (a b c : K)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : φ a = a ∨ φ a = b ∨ φ a = c)
    (hb : φ b = a ∨ φ b = b ∨ φ b = c)
    (hc : φ c = a ∨ φ c = b ∨ φ c = c) :
    haveI := Classical.decEq K
    haveI := Classical.propDecidable
    let n := (({a, b, c} : Finset K).filter (fun x => φ x = x)).card
    let d := (a - b) * (b - c) * (c - a)
    (n = 0 ∧ φ d = d) ∨ (n = 1 ∧ φ d = -d) ∨ (n = 3 ∧ φ d = d) := by
  classical
  dsimp only
  have hba := hab.symm
  have hca := hac.symm
  have hcb := hbc.symm
  have hφab : φ a ≠ φ b := fun h => hab (φ.injective h)
  have hφac : φ a ≠ φ c := fun h => hac (φ.injective h)
  have hφbc : φ b ≠ φ c := fun h => hbc (φ.injective h)
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rcases hc with hc | hc | hc
  all_goals try solve
    | exact False.elim (hφab (ha.trans hb.symm))
    | exact False.elim (hφac (ha.trans hc.symm))
    | exact False.elim (hφbc (hb.trans hc.symm))
  all_goals
    simp only [Finset.filter_insert, Finset.filter_singleton, ha, hb, hc, hab, hac, hbc, hba, hca,
      hcb, ite_false, ite_true, Finset.card_empty, Finset.card_singleton, map_mul,
      map_sub]
  · exact Or.inr (Or.inr ⟨by simp [hab, hac, hbc], trivial⟩)
  · exact Or.inr (Or.inl ⟨rfl, by ring⟩)
  · exact Or.inr (Or.inl ⟨trivial, by ring⟩)
  · exact Or.inl ⟨trivial, by ring⟩
  · exact Or.inl ⟨trivial, by ring⟩
  · exact Or.inr (Or.inl ⟨rfl, by ring⟩)

private def countRoots (p : ℕ) : ℕ :=
  ((Finset.range p).filter (fun a => (a ^ 3 + 1) % p = (4 * a) % p)).card

private theorem modular_cubic_equation (p a : ℕ) :
    (a ^ 3 + 1) % p = (4 * a) % p ↔
      (a : ZMod p) ^ 3 + 1 = 4 * (a : ZMod p) := by
  constructor
  · intro h
    simpa only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      using congrArg (fun t : ℕ => (t : ZMod p)) h
  · intro h
    change ((a : ZMod p) ^ 3 + (1 : ZMod p)) = (4 : ZMod p) * (a : ZMod p) at h
    have h' : ((a ^ 3 + 1 : ℕ) : ZMod p) = ((4 * a : ℕ) : ZMod p) := by
      exact_mod_cast h
    simpa only [ZMod.val_natCast] using congrArg ZMod.val h'

private theorem count_fixed_roots (p : ℕ) [Fact p.Prime]
    {L : Type*} [Field L] [Algebra (ZMod p) L] {a b c : L}
    (h : cubic L = (X - C a) * (X - C b) * (X - C c)) :
    haveI := Classical.decEq L
    haveI := Classical.propDecidable
    countRoots p = (({a, b, c} : Finset L).filter (fun x => x ^ p = x)).card := by
  classical
  let i := algebraMap (ZMod p) L
  let A := (Finset.range p).filter (fun a => (a ^ 3 + 1) % p = (4 * a) % p)
  let B := ({a, b, c} : Finset L).filter (fun x => x ^ p = x)
  change A.card = B.card
  refine Finset.card_bij (fun n _ => i (n : ZMod p)) ?_ ?_ ?_
  · intro n hn
    have hEq := (modular_cubic_equation p n).mp (Finset.mem_filter.mp hn).2
    have hRoot : (i (n : ZMod p)) ^ 3 + 1 = 4 * i (n : ZMod p) := by
      simpa only [map_add, map_mul, map_pow, map_one, map_ofNat] using congrArg i hEq
    refine Finset.mem_filter.mpr ⟨?_, (fixed_frobenius_range p _).mpr ⟨_, rfl⟩⟩
    simpa only [Finset.mem_insert, Finset.mem_singleton] using (cubic_root_iff h).mp hRoot
  · intro n hn m hm he
    have he' := i.injective he
    have hNM := congrArg ZMod.val he'
    rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hn).1),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)] at hNM
  · intro x hx
    obtain ⟨hxABC, hxFix⟩ := Finset.mem_filter.mp hx
    obtain ⟨y, hy⟩ := (fixed_frobenius_range p x).mp hxFix
    have hRoot := (cubic_root_iff h).mpr (by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hxABC)
    rw [← hy] at hRoot
    have hyR : y ^ 3 + 1 = 4 * y := i.injective (by
      simpa only [map_add, map_mul, map_pow, map_one, map_ofNat] using hRoot)
    refine ⟨y.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr y.val_lt, ?_⟩, ?_⟩
    · exact (modular_cubic_equation p y.val).mpr (by simpa only [ZMod.natCast_zmod_val] using hyR)
    · simpa only [ZMod.natCast_zmod_val] using hy

private theorem cubicOdd (p : ℕ) (hprime : p.Prime) (hp2 : p ≠ 2) (hp229 : p ≠ 229) :
    (countRoots p = 0 ∨ countRoots p = 1 ∨ countRoots p = 3) ∧
      (if countRoots p = 3 then (1 : ℝ) else 0) =
        (1 + 2 * ((countRoots p : ℝ) - 1) + (jacobiSym (p : ℤ) 229 : ℝ)) / 6 := by
  classical
  let : Fact p.Prime := ⟨hprime⟩
  let L := AlgebraicClosure (ZMod p)
  let φ : L →+* L := frobenius L p
  let i : ZMod p →+* L := algebraMap (ZMod p) L
  have hi229 : (229 : ZMod p) ≠ 0 := by
    intro h
    have hdiv := (ZMod.natCast_eq_zero_iff 229 p).mp h
    exact hp229 ((Nat.prime_dvd_prime_iff_eq hprime (by norm_num : Nat.Prime 229)).mp hdiv)
  have hi2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdiv := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp hdiv)
  have hL2 : (2 : L) ≠ 0 := by
    intro h
    exact hi2 (i.injective (by simpa only [map_ofNat, map_zero] using h))
  have hL229 : (229 : L) ≠ 0 := by
    intro h
    exact hi229 (i.injective (by simpa only [map_ofNat, map_zero] using h))
  obtain ⟨a, b, c, h⟩ := split_cubic L
  let D := (a - b) * (b - c) * (c - a)
  have hDisc : D ^ 2 = (229 : L) := cubic_vandermonde h
  have hD0 : D ≠ 0 := by
    intro h0
    exact hL229 (by simpa [h0] using hDisc.symm)
  have hab : a ≠ b := fun hab => hD0 (by simp [D, hab])
  have hac : a ≠ c := fun hac => hD0 (by simp [D, hac])
  have hbc : b ≠ c := fun hbc => hD0 (by simp [D, hbc])
  have hPerm (x : L) (hx : x = a ∨ x = b ∨ x = c) : φ x = a ∨ φ x = b ∨ φ x = c := by
    have hRoot := (cubic_root_iff h).mpr hx
    apply (cubic_root_iff h).mp
    simpa only [map_add, map_pow, map_mul, map_one, map_ofNat] using congrArg φ hRoot
  have horbit := cubic_orbit_parity φ a b c hab hac hbc
    (hPerm a (Or.inl rfl)) (hPerm b (Or.inr (Or.inl rfl))) (hPerm c (Or.inr (Or.inr rfl)))
  have hcount := count_fixed_roots p h
  change countRoots p = (({a, b, c} : Finset L).filter (fun x => φ x = x)).card at hcount
  have hjac : jacobiSym (p : ℤ) 229 = legendreSym p 229 := by
    rw [jacobiSym.legendreSym.to_jacobiSym]
    exact jacobiSym.quadratic_reciprocity_one_mod_four' (hprime.odd_of_ne_two hp2) (by decide)
  have hSquare : IsSquare (229 : ZMod p) ↔ φ D = D := by
    constructor
    · rintro ⟨y, hy⟩
      have hi : (i y) ^ 2 = (229 : L) := by
        simpa only [pow_two, map_mul, map_ofNat] using (congrArg i hy).symm
      have hfix := (fixed_frobenius_range p (i y)).mpr ⟨y, rfl⟩
      change φ (i y) = i y at hfix
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hDisc.trans hi.symm) with hD | hD
      · rwa [hD]
      · rw [hD, map_neg, hfix]
    · intro hf
      obtain ⟨y, hy⟩ := (fixed_frobenius_range p D).mp hf
      change i y = D at hy
      refine ⟨y, i.injective ?_⟩
      simpa only [map_mul, map_ofNat, hy, pow_two] using hDisc.symm
  have hPositive (hD : φ D = D) : jacobiSym (p : ℤ) 229 = 1 := by
    rw [hjac]
    exact (legendreSym.eq_one_iff' p hi229).mpr (hSquare.mpr hD)
  have hNegative (hD : φ D = -D) : jacobiSym (p : ℤ) 229 = -1 := by
    rw [hjac]
    apply (legendreSym.eq_neg_one_iff' p).mpr
    intro hs
    have he : D = -D := (hSquare.mp hs).symm.trans hD
    have hz : (2 : L) * D = 0 := by linear_combination he
    exact (mul_ne_zero hL2 hD0) hz
  dsimp only at horbit
  rw [← hcount] at horbit
  rcases horbit with ⟨hn, hd⟩ | ⟨hn, hd⟩ | ⟨hn, hd⟩
  · have hj := hPositive hd
    norm_num [hn, hj]
  · have hj := hNegative hd
    norm_num [hn, hj]
  · have hj := hPositive hd
    norm_num [hn, hj]

set_option maxRecDepth 4096 in
private theorem countRoots_229 : countRoots 229 = 2 := by decide

private theorem cubicTwo :
    (countRoots 2 = 0 ∨ countRoots 2 = 1 ∨ countRoots 2 = 3) ∧
      (if countRoots 2 = 3 then (1 : ℝ) else 0) =
        (1 + 2 * ((countRoots 2 : ℝ) - 1) + (jacobiSym (2 : ℤ) 229 : ℝ)) / 6 := by
  have hcount : countRoots 2 = 1 := by decide
  have hj : jacobiSym (2 : ℤ) 229 = -1 := by
    rw [jacobiSym.at_two (by decide : Odd 229)]
    decide
  norm_num [hcount, hj]

end GoldbachCubicIndicator

theorem Conjectures.Goldbach.LiLiuMissErhSplitPairCubicIndicator : (by
  classical
  exact
    let rootCount : ℕ → ℕ := fun p =>
      ((Finset.range p).filter (fun a => (a ^ 3 + 1) % p = (4 * a) % p)).card
    rootCount 229 = 2 ∧
    ∀ (p : ℕ), p.Prime → p ≠ 229 →
      (rootCount p = 0 ∨ rootCount p = 1 ∨ rootCount p = 3) ∧
      (if rootCount p = 3 then (1 : ℝ) else 0) =
        (1 + 2 * ((rootCount p : ℝ) - 1) + (jacobiSym (p : ℤ) 229 : ℝ)) / 6) := by
  change GoldbachCubicIndicator.countRoots 229 = 2 ∧ _
  refine ⟨GoldbachCubicIndicator.countRoots_229, ?_⟩
  intro p hp hp229
  by_cases h2 : p = 2
  · subst p
    exact GoldbachCubicIndicator.cubicTwo
  · exact GoldbachCubicIndicator.cubicOdd p hp h2 hp229
