import Mathlib
import Conjectures.Goldbach.FareyHyperbolaRectangles


namespace CubicSlices
noncomputable section
open Polynomial
variable {K : Type*} [Field K]

def line (a : K) : K[X] := C (a^2) - C 4 * X
def quad (A B D : K) : K[X] := C A * X^2 + C B * X + C D
def cubicDisc (a : K) : K[X] := quad (-27) (50-18*a) (a^2+4*a^3+18*a-23)

theorem eval_cubicDisc (a b : K) :
    (cubicDisc a).eval b = (⟨1,-1,-a,1-b⟩ : Cubic K).discr := by
  simp [cubicDisc, quad, Cubic.discr]
  ring

theorem disc_identity (a : K) :
    (50-18*a)^2 - 4*(-27)*(a^2+4*a^3+18*a-23) = 16*(3*a+1)^3 := by ring

theorem disc_exceptional (h : (3:K)=0) : cubicDisc (-1:K) = line (-1:K) := by
  have hA : (-27:K)=0 := by linear_combination -9*h
  have hB : (50:K)-18*(-1) = -4 := by linear_combination 24*h
  have hD : (-1:K)^2+4*(-1)^3+18*(-1)-23 = 1 := by linear_combination -15*h
  unfold cubicDisc quad line
  rw [hA, hB, hD]
  simp
  ring

theorem quad_not_square {A B D : K} (h : B^2-4*A*D ≠ 0) :
    ¬ IsSquare (quad A B D) := by
  rintro ⟨f,hf⟩
  have hd : (quad A B D).natDegree ≤ 2 := by unfold quad; compute_degree
  have hf1 : f.natDegree ≤ 1 := by
    by_cases hz : f=0
    · simp [hz]
    rw [hf, natDegree_mul hz hz] at hd
    omega
  let u := f.coeff 1
  let v := f.coeff 0
  have hlin : f = C u * X + C v := eq_X_add_C_of_natDegree_le_one hf1
  have hs : f*f = quad (u^2) (2*u*v) (v^2) := by
    conv_lhs => rw [hlin]
    simp [quad, map_mul, map_pow, map_ofNat]
    ring
  have eq := hf.trans hs
  have coeffEq (i : ℕ) := congrArg (fun p : K[X] => p.coeff i) eq
  have h2 := coeffEq 2
  have h1 := coeffEq 1
  have h0 := coeffEq 0
  have c2 (a b d : K) : (quad a b d).coeff 2 = a := by simp [quad, coeff_X, coeff_X_pow]
  have c1 (a b d : K) : (quad a b d).coeff 1 = b := by simp [quad, coeff_X, coeff_X_pow]
  have c0 (a b d : K) : (quad a b d).coeff 0 = d := by simp [quad, coeff_X, coeff_X_pow]
  simp only [c2] at h2
  simp only [c1] at h1
  simp only [c0] at h0
  apply h
  rw [h2,h1,h0]
  ring

theorem cubicDisc_not_square (a : K) (h2 : (2:K) ≠ 0) (ha : 3*a+1 ≠ 0) :
    ¬ IsSquare (cubicDisc a) := by
  apply quad_not_square
  rw [disc_identity]
  exact mul_ne_zero (by convert pow_ne_zero 4 h2 using 1 <;> norm_num) (pow_ne_zero 3 ha)

theorem not_square_odd_degree {p : K[X]} (h : Odd p.natDegree) : ¬ IsSquare p := by
  rintro ⟨f,rfl⟩
  by_cases hz : f=0
  · simp [hz] at h
  rw [natDegree_mul hz hz] at h
  obtain ⟨k,h⟩ := h
  omega

theorem char_three_forms (a : K) (h : (3:K)=0) :
    line a = C (a^2) - X ∧ cubicDisc a = C (a^2+a^3+1) - X := by
  have h4 : (4:K)=1 := by linear_combination h
  have hA : (-27:K)=0 := by linear_combination -9*h
  have hB : 50-18*a = -1 := by linear_combination (17-6*a)*h
  have hD : a^2+4*a^3+18*a-23 = a^2+a^3+1 := by linear_combination (a^3+6*a-8)*h
  unfold line cubicDisc quad
  rw [hA,hB,hD,h4]
  simp
  ring

theorem mixed_three_not_square (a : K) (h : (3:K)=0) (ha : a ≠ -1) :
    ¬ IsSquare (line a * cubicDisc a) := by
  obtain ⟨h1,h2⟩ := char_three_forms a h
  rw [h1,h2]
  let u := a^2
  let v := a^2+a^3+1
  change ¬ IsSquare ((C u-X)*(C v-X))
  have he : (C u-X)*(C v-X) = quad 1 (-(u+v)) (u*v) := by simp [quad]; ring
  rw [he]
  apply quad_not_square
  have hDelta : (-(u+v))^2 - 4*1*(u*v) = (a^3+1)^2 := by dsimp [u,v]; ring
  rw [hDelta]
  have hc : a^3+1 = (a+1)^3 := by linear_combination -(a^2+a)*h
  rw [hc]
  exact pow_ne_zero _ (pow_ne_zero _ (by intro e; apply ha; linear_combination e))

def rootValue (a : K) : K[X] := X^3-X^2-C a*X+1

theorem root_eval (a t : K) : (rootValue a).eval t = t^3-t^2-a*t+1 := by simp [rootValue]

theorem linear_at_root_degree (a : K) (h2 : (2:K) ≠ 0) :
    ((line a).comp (rootValue a)).natDegree = 3 := by
  have h4 : (4:K) ≠ 0 := by convert pow_ne_zero 2 h2 using 1 <;> norm_num
  simp only [line, rootValue, sub_comp, mul_comp, C_comp, X_comp]
  compute_degree!

theorem mixed_degree (a : K) (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0) :
    (line a * cubicDisc a).natDegree = 3 := by
  have h4 : (4:K) ≠ 0 := by convert pow_ne_zero 2 h2 using 1 <;> norm_num
  have h27 : (27:K) ≠ 0 := by convert pow_ne_zero 3 h3 using 1 <;> norm_num
  unfold line cubicDisc quad
  compute_degree!
  convert mul_ne_zero h4 h27 using 1 <;> norm_num

@[simp] theorem line_map {E : Type*} [Field E] (f : K →+* E) (a : K) :
    (line a).map f = line (f a) := by simp [line, map_ofNat]

@[simp] theorem cubicDisc_map {E : Type*} [Field E] (f : K →+* E) (a : K) :
    (cubicDisc a).map f = cubicDisc (f a) := by simp [cubicDisc, quad, map_ofNat]

@[simp] theorem rootValue_map {E : Type*} [Field E] (f : K →+* E) (a : K) :
    (rootValue a).map f = rootValue (f a) := by simp [rootValue]

theorem mixed_geometric {E : Type*} [Field E] (f : K →+* E) (a : K) (h2 : (2:K) ≠ 0)
    (hreg : (3:K) ≠ 0 ∨ a ≠ -1) :
    ¬ IsSquare ((line a*cubicDisc a).map f) := by
  simp only [Polynomial.map_mul, line_map, cubicDisc_map]
  have hh2 := fun hh : f 2 = 0 => h2 ((map_eq_zero f).mp hh)
  simp only [map_ofNat] at hh2
  by_cases h3 : (3:K)=0
  · have hh3 : (3:E)=0 := by simpa only [map_ofNat, map_zero] using congrArg f h3
    apply mixed_three_not_square _ hh3
    intro ha
    apply hreg.resolve_left (not_not_intro h3)
    exact f.injective (by simpa using ha)
  · have hh3 := fun hh : f 3 = 0 => h3 ((map_eq_zero f).mp hh)
    simp only [map_ofNat] at hh3
    apply not_square_odd_degree
    rw [mixed_degree _ hh2 hh3]
    decide

theorem root_geometric {E : Type*} [Field E] (f : K →+* E) (a : K) (h2 : (2:K) ≠ 0) :
    ¬ IsSquare (((line a).comp (rootValue a)).map f) := by
  rw [Polynomial.map_comp, line_map, rootValue_map]
  apply not_square_odd_degree
  have hh2 := fun hh : f 2 = 0 => h2 ((map_eq_zero f).mp hh)
  simp only [map_ofNat] at hh2
  rw [linear_at_root_degree _ hh2]
  decide

end
end CubicSlices


namespace CubicSlices
open Polynomial Finset
open scoped Polynomial
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem char_sum_le (f : F[X]) (hq : Odd (Fintype.card F))
    (hlo : 1 ≤ f.natDegree) (hhi : f.natDegree ≤ 3)
    (hns : ¬ IsSquare (f.map (algebraMap F (AlgebraicClosure F)))) :
    |∑ x : F, (quadraticChar F (f.eval x) : ℝ)| ≤ 72 * Real.sqrt (Fintype.card F) := by
  classical
  have hcard : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
  have hroot : 1 ≤ Real.sqrt (Fintype.card F) := by
    simpa using Real.sqrt_le_sqrt hcard
  by_cases small : Fintype.card F ≤ 54
  · calc
      _ ≤ ∑ x : F, |(quadraticChar F (f.eval x) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x : F, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro x _
        by_cases h : f.eval x = 0
        · simp [h]
        · rcases (sq_eq_one_iff.mp (quadraticChar_sq_one h)) with h | h <;> simp [h]
      _ = Fintype.card F := by simp
      _ ≤ 72 * Real.sqrt (Fintype.card F) := by
        have hc : (Fintype.card F : ℝ) ≤ 54 := by exact_mod_cast small
        linarith
  have hf : f ≠ 0 := by rintro rfl; simp at hlo
  obtain ⟨a, ha⟩ : ∃ a : F, f.eval a ≠ 0 := by
    by_contra! h
    exact hf (eq_zero_of_natDegree_lt_card_of_eval_eq_zero f Function.injective_id h (by omega))
  let g := (taylor a f)^3
  have hd : g.natDegree = 3 * f.natDegree := by
    simp [g, natDegree_pow, natDegree_taylor]
  have hg0 : g.eval 0 ≠ 0 := by simpa [g, eval_pow, taylor_eval] using pow_ne_zero 3 ha
  let φ := algebraMap F (AlgebraicClosure F)
  have htn : ¬ IsSquare ((taylor a f).map φ) := by
    rw [map_taylor]
    rintro ⟨v, hv⟩
    apply hns
    refine ⟨taylor (-(φ a)) v, ?_⟩
    simpa [taylor_taylor, taylor_mul, taylor_zero] using congrArg (taylor (-(φ a))) hv
  have hgn : ¬ IsSquare (g.map φ) := by
    let h := (taylor a f).map φ
    have hn : h ≠ 0 := by intro he; apply htn; change IsSquare h; simp [he]
    intro he
    apply htn
    apply IsSquare.of_mul_right (pow_ne_zero 2 hn) (y := h^2)
    · simpa [g, Polynomial.map_pow, h, pow_succ, mul_comm, mul_assoc] using he
    · exact ⟨h, pow_two h⟩
  have hs := stepanov_quadraticChar_sum_bound_of_eval_zero_ne g hq hg0 hgn (by omega) (by omega)
  have he := Nat.ceil_lt_add_one (Real.sqrt_nonneg (Fintype.card F : ℝ))
  change (stepanovEll (Fintype.card F) : ℝ) < _ at he
  have hd9 : (g.natDegree : ℝ) ≤ 9 := by exact_mod_cast (show g.natDegree ≤ 9 by omega)
  have hbudget : 4 * (g.natDegree : ℝ) * stepanovEll (Fintype.card F) ≤
      72 * Real.sqrt (Fintype.card F) := by
    have hpos : (0 : ℝ) ≤ stepanovEll (Fintype.card F) := by positivity
    nlinarith only [mul_le_mul_of_nonneg_right hd9 hpos, he, hroot]
  convert hs.le.trans hbudget using 1
  congr 1
  calc
    (∑ x : F, (quadraticChar F (f.eval x) : ℝ)) =
        ∑ x : F, (quadraticChar F (f.eval (x+a)) : ℝ) :=
      (Equiv.sum_comp (Equiv.addRight a) (fun x => (quadraticChar F (f.eval x) : ℝ))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [g, eval_pow, taylor_eval, map_pow]
      by_cases hx : f.eval (x+a) = 0
      · simp [hx]
      · rw [pow_succ, quadraticChar_sq_one hx, one_mul]

end CubicSlices


namespace CubicSlices
open Finset Polynomial
noncomputable section
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [Fintype F] [DecidableEq F] in
theorem line_degree (a : F) (ht : (2:F) ≠ 0) : (line a).natDegree = 1 := by
  have h4 : (4:F) ≠ 0 := by convert pow_ne_zero 2 ht using 1 <;> norm_num
  unfold line
  compute_degree!

theorem disc_degree_bounds (a : F) : 1 ≤ (cubicDisc a).natDegree ∧ (cubicDisc a).natDegree ≤ 2 := by
  by_cases h3 : (3:F)=0
  · rw [(char_three_forms a h3).2]
    have h : (C (a^2+a^3+1) - X).natDegree = 1 := by compute_degree!
    omega
  · have h27 : (27:F) ≠ 0 := by convert pow_ne_zero 3 h3 using 1 <;> norm_num
    have h : (cubicDisc a).natDegree = 2 := by unfold cubicDisc quad; compute_degree!
    omega

theorem four_char_bounds (a : F) (h2 : (2:F) ≠ 0)
    (hreg : ((3:F) ≠ 0 ∧ 3*a+1 ≠ 0) ∨ ((3:F) = 0 ∧ a ≠ -1)) :
    let u := fun b : F => (quadraticChar F ((line a).eval b) : ℝ)
    let v := fun b : F => (quadraticChar F ((cubicDisc a).eval b) : ℝ)
    let M := 72 * Real.sqrt (Fintype.card F)
    |∑ b : F, u b| ≤ M ∧ |∑ b : F, v b| ≤ M ∧ |∑ b : F, u b * v b| ≤ M ∧
    |∑ x : F, u ((rootValue a).eval x)| ≤ M := by
  classical
  dsimp only
  let E := AlgebraicClosure F
  let f := algebraMap F E
  have ht : (2:E) ≠ 0 := by
    intro hz
    exact h2 (f.injective (by simpa only [map_ofNat,map_zero] using hz))
  have oddq : Odd (Fintype.card F) := by
    apply Nat.odd_iff.mpr
    apply FiniteField.odd_card_of_char_ne_two
    intro h
    exact h2 (by simpa [h] using (CharP.cast_eq_zero F (ringChar F)))
  have ha : 3*a+1 ≠ 0 := by
    rcases hreg with h|h
    · exact h.2
    · simp [h.1]
  have dl := line_degree a h2
  obtain ⟨dlo,dhi⟩ := disc_degree_bounds a
  have nz1 : line a ≠ 0 := by intro hz; simp [hz] at dl
  have nz2 : cubicDisc a ≠ 0 := by intro hz; simp [hz] at dlo
  have dm := natDegree_mul nz1 nz2
  have df := linear_at_root_degree a h2
  refine ⟨char_sum_le _ oddq (by omega) (by omega) ?_,
    char_sum_le _ oddq dlo (by omega) ?_, ?_, ?_⟩
  · rw [line_map]
    apply not_square_odd_degree
    rw [line_degree _ ht]
    decide
  · rw [cubicDisc_map]
    apply cubicDisc_not_square _ ht
    have hinj := fun h : f (3*a+1) = 0 => ha ((map_eq_zero f).mp h)
    simpa only [map_add,map_one,map_mul,map_ofNat] using hinj
  · have h := char_sum_le (line a*cubicDisc a) oddq (by omega) (by omega)
        (mixed_geometric f a h2 (hreg.imp And.left And.right))
    simpa only [eval_mul, map_mul, Int.cast_mul] using h
  · have h := char_sum_le ((line a).comp (rootValue a)) oddq (by omega) (by omega)
        (root_geometric f a h2)
    simpa only [eval_comp] using h
end
end CubicSlices


namespace CubicSlices
open Polynomial Finset
noncomputable section
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def firstPoly (a b : F) : F[X] := X^2 + C a * X + C b
def param (a x : F) := x^3 - x^2 - a*x + 1
def secondPoly (a b : F) : F[X] := X^3 + 1 - firstPoly a b
def discriminant1 (a b : F) := a^2 - 4*b

theorem firstPoly_irred (h2 : (2:F) ≠ 0) (a b : F) :
    Irreducible (firstPoly a b) ↔ quadraticChar F (discriminant1 a b) = -1 := by
  classical
  letI : NeZero (2:F) := ⟨h2⟩
  have hd : (firstPoly a b).natDegree = 2 := by unfold firstPoly; compute_degree!
  have he (x : F) : (firstPoly a b).eval x = 1*(x*x)+a*x+b := by simp [firstPoly,sq]
  have heq : discrim 1 a b = discriminant1 a b := by simp [discrim, discriminant1, sq]
  rw [quadraticChar_neg_one_iff_not_isSquare]
  constructor
  · intro hi hs
    obtain ⟨x,hx⟩ := exists_quadratic_eq_zero (a := (1:F)) one_ne_zero (heq ▸ hs)
    have hr : (firstPoly a b).IsRoot x := (he x).trans hx
    have := Polynomial.degree_eq_one_of_irreducible_of_root hi hr
    rw [degree_eq_natDegree (fun hh => by simp [hh] at hd), hd] at this
    norm_num at this
  · intro hn
    apply irreducible_of_degree_le_three_of_not_isRoot (by simp [hd])
    intro x hx
    change (firstPoly a b).eval x = 0 at hx
    exact hn ⟨_, by rw [← heq, discrim_eq_sq_of_quadratic_eq_zero ((he x).symm.trans hx), sq]⟩
end
end CubicSlices


namespace CubicSlices
open Finset

/-- Each root contributes once to the unique slice with parameter f(x). -/
theorem sum_fiber_weight {F : Type*} [Fintype F] [DecidableEq F]
    (f : F → F) (weight : F → ℝ) :
    ∑ b : F, weight b * ((univ.filter (fun x => f x = b)).card : ℝ) =
      ∑ x : F, weight (f x) := by
  classical
  calc
    _ = ∑ b : F, ∑ x : F, if f x = b then weight b else 0 := by
      apply sum_congr rfl
      intro b _
      rw [← sum_filter]
      simp [mul_comm]
    _ = _ := by rw [sum_comm]; simp

/-- Expand the joint indicator into four character sums and a bounded
error at the ramified parameters. This treats all field sizes uniformly. -/
theorem joint_bound {F : Type*} [Fintype F] [DecidableEq F]
    (f : F → F) (u v z : F → ℝ) (M E : ℝ)
    (hu : |∑ b, u b| ≤ M) (hv : |∑ b, v b| ≤ M)
    (huv : |∑ b, u b * v b| ≤ M)
    (huf : |∑ x, u (f x)| ≤ M)
    (hr : |∑ b, (6 * z b - (1 - u b) *
      (2 + v b - ((univ.filter (fun x => f x = b)).card : ℝ)))| ≤ E) :
    |(∑ b, z b) - (Fintype.card F : ℝ)/6| ≤ (5*M+E)/6 := by
  classical
  let R (b : F) : ℝ := ((univ.filter (fun x => f x = b)).card : ℝ)
  have rsum : ∑ b, R b = (Fintype.card F : ℝ) := by
    simpa [R] using sum_fiber_weight f (fun _ => (1 : ℝ))
  have rusum : ∑ b, u b * R b = ∑ x, u (f x) := sum_fiber_weight f u
  have eqn (b : F) : 6*z b - (1-u b)*(2+v b-R b) =
      6*z b - 2 - v b + R b + 2*u b + u b*v b - u b*R b := by ring
  change |∑ b, (6*z b - (1-u b)*(2+v b-R b))| ≤ E at hr
  simp_rw [eqn] at hr
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, rsum, rusum,
    sum_const, card_univ, nsmul_eq_mul] at hr
  rw [abs_le] at hu hv huv huf hr ⊢
  constructor <;> linarith
end CubicSlices


namespace CubicSlices
open Finset Polynomial
open scoped Classical
noncomputable section
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def rootsAt (a b : F) := univ.filter (fun x => param a x = b)
def good (a b : F) : Prop := Irreducible (firstPoly a b) ∧ Irreducible (secondPoly a b)
open scoped Classical in
def hit (a b : F) : ℝ := if good a b then 1 else 0
def sign1 (a b : F) : ℝ := quadraticChar F ((line a).eval b)
def sign3 (a b : F) : ℝ := quadraticChar F ((cubicDisc a).eval b)

theorem poly_root_card (p : F[X]) (hp : p ≠ 0) :
    (univ.filter (fun x => p.eval x = 0)).card ≤ p.natDegree := by
  calc
    _ ≤ p.roots.toFinset.card := Finset.card_le_card (by
      intro x hx
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).2 (Finset.mem_filter.mp hx).2))
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ _ := p.card_roots'

theorem root_card_three (a b : F) : (rootsAt a b).card ≤ 3 := by
  let p := rootValue a - C b
  have hd : p.natDegree = 3 := by dsimp [p,rootValue]; compute_degree!
  have hh : rootsAt a b = univ.filter (fun x => p.eval x = 0) := by
    apply Finset.ext; intro x; unfold rootsAt; rw [Finset.mem_filter, Finset.mem_filter]; simp only [mem_filter, mem_univ, true_and,p,eval_sub,eval_C,root_eval,param,sub_eq_zero]
  rw [hh, ← hd]
  exact poly_root_card p (fun h => by simp [h] at hd)

theorem signed_abs (t : F) : |((quadraticChar F t : ℤ) : ℝ)| ≤ 1 := by
  by_cases hz : t=0
  · simp [hz]
  rcases quadraticChar_dichotomy hz with h|h <;> simp [h]

theorem residual_bound (a : F) (h2 : (2:F) ≠ 0)
    (ha : 3*a+1 ≠ 0)
    (hind : ∀ b : F, (cubicDisc a).eval b ≠ 0 →
      (3:ℝ)*(if Irreducible (secondPoly a b) then 1 else 0) =
        2 + sign3 a b - ((rootsAt a b).card : ℝ)) :
    |∑ b, (6 * hit a b - (1-sign1 a b)*(2+sign3 a b-((rootsAt a b).card : ℝ)))| ≤ 54 := by
  classical
  let p := line a * cubicDisc a
  have hl : (line a).natDegree = 1 := by
    unfold line; compute_degree! <;> simp_all [show (4:F) = 2*2 by norm_num]
  have hl0 : line a ≠ 0 := fun h => by simp [h] at hl
  have hc0 : cubicDisc a ≠ 0 := fun h => cubicDisc_not_square a h2 ha (h ▸ IsSquare.zero)
  have hp : p ≠ 0 := mul_ne_zero hl0 hc0
  have hd : p.natDegree ≤ 3 := by
    rw [show p = _ from rfl, natDegree_mul hl0 hc0, hl]
    have hc : (cubicDisc a).natDegree ≤ 2 := by unfold cubicDisc quad; compute_degree
    omega
  let B := univ.filter (fun b => p.eval b = 0)
  have hb : (B.card : ℝ) ≤ 3 := by exact_mod_cast (poly_root_card p hp).trans hd
  let e := fun b => 6 * hit a b - (1-sign1 a b)*(2+sign3 a b-((rootsAt a b).card : ℝ))
  have he (b : F) (hout : b ∉ B) : e b = 0 := by
    have hn : (line a).eval b ≠ 0 ∧ (cubicDisc a).eval b ≠ 0 := by
      simpa [B,p,not_or] using hout
    have hh := hind b hn.2
    have heval : (line a).eval b = discriminant1 a b := by simp [line,discriminant1]
    rcases quadraticChar_dichotomy hn.1 with h|h
    · have hg : ¬ Irreducible (firstPoly a b) := by
        rw [firstPoly_irred h2, ← heval, h]; decide
      have h1 : sign1 a b = 1 := by unfold sign1; exact_mod_cast h
      simp [e,hit,good,hg,h1]
    · have hg := (firstPoly_irred h2 a b).2 (heval ▸ h)
      have h1 : sign1 a b = -1 := by unfold sign1; exact_mod_cast h
      by_cases hi : Irreducible (secondPoly a b) <;>
        simp [hi] at hh <;> simp [e,hit,good,hg,hi,h1] <;> linarith
  have hbound (b : F) : |e b| ≤ 18 := by
    have hx := abs_le.mp (signed_abs ((line a).eval b))
    have hy := abs_le.mp (signed_abs ((cubicDisc a).eval b))
    change -1 ≤ sign1 a b ∧ sign1 a b ≤ 1 at hx
    change -1 ≤ sign3 a b ∧ sign3 a b ≤ 1 at hy
    have hr : ((rootsAt a b).card : ℝ) ≤ 3 := by exact_mod_cast root_card_three a b
    have h0 : 0 ≤ ((rootsAt a b).card : ℝ) := by positivity
    have h1 : |1-sign1 a b| ≤ 2 := abs_le.mpr (by constructor <;> linarith)
    have h3 : |2+sign3 a b-((rootsAt a b).card : ℝ)| ≤ 6 := abs_le.mpr (by constructor <;> linarith)
    have hprod := mul_le_mul h1 h3 (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at hprod
    dsimp [e]
    calc
      _ ≤ |6*hit a b|+|(1-sign1 a b)*(2+sign3 a b-((rootsAt a b).card:ℝ))| := abs_sub _ _
      _ ≤ 18 := by unfold hit; split <;> norm_num at * <;> linarith
  change |∑ b, e b| ≤ 54
  rw [← sum_subset (subset_univ B) (fun b _ h => he b h)]
  calc
    _ ≤ ∑ b ∈ B, |e b| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b ∈ B, (18:ℝ) := sum_le_sum (fun b _ => hbound b)
    _ ≤ _ := by simp; linarith
end
end CubicSlices

open Polynomial
namespace CubicSlices
variable {F : Type*} [Field F] [Fintype F]

theorem square_discr_irred (P : Cubic F) (ha : P.a = 1)
    (hi : Irreducible P.toPoly) (hd : P.discr ≠ 0) : IsSquare P.discr := by
  classical
  let K := AdjoinRoot P.toPoly
  letI : Fact (Irreducible P.toPoly) := ⟨hi⟩
  letI : Field K := AdjoinRoot.instField
  have hne : P.a ≠ 0 := by simp [ha]
  have hm : P.toPoly.Monic := by
    rw [Polynomial.Monic, P.leadingCoeff_of_a_ne_zero hne, ha]
  have hdim : Module.finrank F K = 3 := by
    change Module.finrank F (AdjoinRoot P.toPoly) = 3
    rw [PowerBasis.finrank (AdjoinRoot.powerBasis hi.ne_zero), AdjoinRoot.powerBasis_dim,
      P.natDegree_of_a_ne_zero hne]
  haveI : Module.Finite F K := Module.finite_of_finrank_pos (by rw [hdim]; decide)
  haveI : Finite K := Module.finite_of_finite F
  have hsplit : (P.toPoly.map (algebraMap F K)).Splits := by
    have h := (inferInstance : Normal F K).splits (AdjoinRoot.root P.toPoly)
    rwa [AdjoinRoot.minpoly_root hi.ne_zero, hm.leadingCoeff, inv_one, map_one, mul_one] at h
  obtain ⟨x,y,z,hxyz⟩ := (P.splits_iff_roots_eq_three (φ := algebraMap F K) hne).mp hsplit
  have hsq := P.discr_eq_prod_three_roots (φ := algebraMap F K) hne hxyz
  apply (isSquare_iff_exists_sq _).mpr
  let v := algebraMap F K P.a * algebraMap F K P.a * (x-y)*(x-z)*(y-z)
  have hn := congrArg (Algebra.norm F) (show algebraMap F K P.discr = v^2 from hsq)
  rw [Algebra.norm_algebraMap, hdim, map_pow] at hn
  refine ⟨Algebra.norm F v / P.discr, ?_⟩
  field_simp
  linear_combination hn
end CubicSlices
namespace CubicSlices
open Polynomial Finset
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem quad_count (B C : F) (h2 : (2:F) ≠ 0) :
    ((univ.filter (fun x:F => x^2 + B*x + C = 0)).card : ℤ) =
      quadraticChar F (B^2-4*C) + 1 := by
  classical
  have hchar : ringChar F ≠ 2 := by
    intro h
    have he := CharP.cast_eq_zero F (ringChar F)
    rw [h] at he
    exact h2 (by simpa using he)
  rw [← quadraticChar_card_sqrts hchar]
  congr 1
  apply Finset.card_bij' (fun x _ => 2*x+B) (fun y _ => (y-B)/2)
  · intro x hx
    have h := (Finset.mem_filter.mp hx).2
    change 2*x+B ∈ ({y:F | y^2=B^2-4*C}:Set F).toFinset
    rw [Set.mem_toFinset, Set.mem_setOf_eq]
    linear_combination 4*h
  · intro y hy
    rw [Set.mem_toFinset, Set.mem_setOf_eq] at hy
    apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    field_simp
    linear_combination hy
  · intro x hx
    field_simp
    ring
  · intro y hy
    field_simp
    ring

theorem cubic_indicator (u v w : F) (h2 : (2:F) ≠ 0)
    (hd : (⟨1,u,v,w⟩ : Cubic F).discr ≠ 0) [Decidable (Irreducible (⟨1,u,v,w⟩ : Cubic F).toPoly)] :
    (3:ℤ)*(if Irreducible (⟨1,u,v,w⟩ : Cubic F).toPoly then 1 else 0) =
    2 + quadraticChar F (⟨1,u,v,w⟩ : Cubic F).discr -
      ((univ.filter (fun x:F => x^3+u*x^2+v*x+w=0)).card:ℤ) := by
  classical
  let P : Cubic F := ⟨1,u,v,w⟩
  let f := fun x:F => x^3+u*x^2+v*x+w
  have hdeg : P.toPoly.natDegree = 3 := P.natDegree_of_a_ne_zero (by simp [P])
  have hev (x:F) : P.toPoly.IsRoot x ↔ f x = 0 := by simp [P,Cubic.toPoly,Polynomial.IsRoot,f]
  have hir : Irreducible P.toPoly ↔ ∀ x:F, f x ≠ 0 := by
    rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
    constructor
    · intro e x h
      have hh := (Polynomial.mem_roots (P.ne_zero_of_a_ne_zero (by simp [P]))).mpr ((hev x).mpr h)
      simpa [e] using hh
    · intro h
      apply Multiset.eq_zero_of_forall_notMem
      intro x hx
      exact h x ((hev x).mp ((Polynomial.mem_roots (P.ne_zero_of_a_ne_zero (by simp [P]))).mp hx))
  change 3*(if Irreducible P.toPoly then 1 else 0) =
    2 + quadraticChar F P.discr - ((univ.filter (fun x:F => f x=0)).card:ℤ)
  by_cases hi : Irreducible P.toPoly
  · have he : (univ.filter (fun x:F => f x=0)) = ∅ := by ext x; simp [(hir.mp hi) x]
    have hh : quadraticChar F P.discr = 1 := (quadraticChar_one_iff_isSquare hd).mpr (square_discr_irred P rfl hi hd)
    rw [if_pos hi, he, hh]
    norm_num
  · obtain ⟨t,ht⟩ : ∃ t:F, f t=0 := by simpa only [hir,not_forall,not_not] using hi
    let B := u+t
    let C := v+u*t+t^2
    let Q := fun x:F => x^2+B*x+C
    have hwt : w = -(t^3+u*t^2+v*t) := by dsimp [f] at ht; linear_combination ht
    have hfact (x:F) : f x = (x-t)*Q x := by dsimp [f,Q,B,C];rw [hwt];ring
    have hdisc : P.discr = (B^2-4*C)*(Q t)^2 := by dsimp [P,Cubic.discr,B,C,Q]; rw [hwt];ring
    have hqt : Q t ≠ 0 := by intro h;apply hd;rw [hdisc,h];ring
    have hset : univ.filter (fun x:F => f x=0) = insert t (univ.filter (fun x:F => Q x=0)) := by
      ext x
      simp [hfact,mul_eq_zero,sub_eq_zero]
    have hn : t ∉ univ.filter (fun x:F => Q x=0) := by simp [hqt]
    have hcount := quad_count B C h2
    change ((univ.filter (fun x:F => Q x=0)).card:ℤ)=_ at hcount
    rw [if_neg hi,hset,card_insert_of_notMem hn,hdisc,map_mul,quadraticChar_sq_one' hqt,mul_one]
    push_cast
    omega
end CubicSlices
namespace CubicSlices
open Polynomial Finset
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem quad_irred_iff (u v:F) (h2:(2:F) ≠ 0) :
    Irreducible ((X:F[X])^2+Polynomial.C u*X+Polynomial.C v) ↔
      ¬ IsSquare (u^2-4*v) := by
  classical
  let p := (X:F[X])^2+Polynomial.C u*X+Polynomial.C v
  have hd:p.natDegree=2 := by dsimp [p];compute_degree!
  rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by change 2 ≤ p.natDegree; omega)
    (by change p.natDegree ≤ 3; omega)]
  have hp:p ≠ 0 := by intro h; simp [h] at hd
  change p.roots=0 ↔ _
  have hev (x:F) : x ∈ p.roots ↔ x^2+u*x+v=0 := by
    rw [Polynomial.mem_roots hp]; simp [p,Polynomial.IsRoot]
  have hc := quad_count u v h2
  rw [← quadraticChar_neg_one_iff_not_isSquare]
  constructor
  · intro h
    have he : (univ.filter (fun x:F => x^2+u*x+v=0)) = ∅ := by ext x; simp [← hev x,h]
    rw [he] at hc
    simp only [card_empty,Nat.cast_zero] at hc
    omega
  · intro h
    rw [h] at hc
    have hzero : (univ.filter (fun x:F => x^2+u*x+v=0)).card = 0 := by omega
    apply Multiset.eq_zero_of_forall_notMem
    intro x hx
    have hm : x ∈ univ.filter (fun t:F => t^2+u*t+v=0) := mem_filter.mpr ⟨mem_univ _,(hev x).mp hx⟩
    simpa [card_eq_zero.mp hzero] using hm

theorem quad_indicator (u v:F) (h2:(2:F) ≠ 0) (hd:u^2-4*v≠0)
    [Decidable (Irreducible ((X:F[X])^2+Polynomial.C u*X+Polynomial.C v))] :
    (2:ℤ)*(if Irreducible ((X:F[X])^2+Polynomial.C u*X+Polynomial.C v) then 1 else 0) =
      1 - quadraticChar F (u^2-4*v) := by
  classical
  by_cases h : IsSquare (u^2-4*v)
  · rw [if_neg (fun h' => (quad_irred_iff u v h2).mp h' h), (quadraticChar_one_iff_isSquare hd).mpr h]
    norm_num
  · rw [if_pos ((quad_irred_iff u v h2).mpr h), quadraticChar_neg_one_iff_not_isSquare.mpr h]
    norm_num
end CubicSlices
namespace CubicSlices
open Polynomial Finset
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem exceptional (a b:F) (h2:(2:F) ≠ 0) (h3:(3:F)=0) (ha:a = -1) :
    ¬ (Irreducible ((X:F[X])^2+Polynomial.C a*X+Polynomial.C b) ∧
      Irreducible ((X:F[X])^3+1-((X:F[X])^2+Polynomial.C a*X+Polynomial.C b))) := by
  classical
  rintro ⟨hqa,hca⟩
  have hns := (quad_irred_iff a b h2).mp hqa
  let P : Cubic F := ⟨1,-1,-a,1-b⟩
  have hpoly : P.toPoly = (X:F[X])^3+1-((X:F[X])^2+Polynomial.C a*X+Polynomial.C b) := by
    simp [P,Cubic.toPoly];ring
  have hd : P.discr = a^2-4*b := by
    subst a
    dsimp [P,Cubic.discr]
    linear_combination (-9*b^2+24*b-15) * h3
  have hdn : P.discr ≠ 0 := by
    rw [hd]; intro h; exact hns (h.symm ▸ IsSquare.zero)
  exact hns (hd ▸ square_discr_irred P rfl (hpoly ▸ hca) hdn)

open scoped Classical in
theorem exceptional_count (a:F) (h2:(2:F) ≠ 0) (h3:(3:F)=0) (ha:a = -1) :
    (univ.filter (fun b:F =>
      let g := (X:F[X])^2+Polynomial.C a*X+Polynomial.C b
      Irreducible g ∧ Irreducible ((X:F[X])^3+1-g))).card = 0 := by
  classical
  rw [card_eq_zero]
  ext b
  simp [exceptional a b h2 h3 ha]
end CubicSlices


namespace CubicSlices
open Finset Polynomial
open scoped Classical
noncomputable section
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem regular (a : F) (h2 : (2:F) ≠ 0)
    (hreg : ((3:F) ≠ 0 ∧ 3*a+1 ≠ 0) ∨ ((3:F)=0 ∧ a ≠ -1)) :
    |((univ.filter (good a)).card : ℝ)-(Fintype.card F : ℝ)/6| ≤ 69*Real.sqrt (Fintype.card F) := by
  classical
  have ha : 3*a+1 ≠ 0 := by rcases hreg with h|h; exact h.2; simp [h.1]
  have hi (b : F) (hn : (cubicDisc a).eval b ≠ 0) :
      (3:ℝ)*(if Irreducible (secondPoly a b) then 1 else 0) =
        2+sign3 a b-((rootsAt a b).card:ℝ) := by
    have hd := cubic_indicator (-1:F) (-a) (1-b) h2 (by rwa [← eval_cubicDisc])
    have hp : (⟨1,-1,-a,1-b⟩ : Cubic F).toPoly = secondPoly a b := by
      simp [Cubic.toPoly,secondPoly,firstPoly]; ring
    have hr : (univ.filter (fun x:F => x^3+(-1)*x^2+(-a)*x+(1-b)=0)) = rootsAt a b := by
      apply Finset.ext; intro x; unfold rootsAt; rw [mem_filter,mem_filter]
      simp only [mem_univ,true_and,param]; constructor <;> intro h <;> linear_combination h
    rw [hp,hr,← eval_cubicDisc] at hd
    unfold sign3
    split_ifs at hd ⊢ <;> norm_cast at * <;> omega
  obtain ⟨hu,hv,huv,huf⟩ := four_char_bounds a h2 hreg
  have h := joint_bound (param a) (sign1 a) (sign3 a) (hit a) _ _ hu hv huv
    (by simpa only [root_eval,param,sign1] using huf) (residual_bound a h2 ha hi)
  have eq : ∑ b, hit a b = ((univ.filter (good a)).card : ℝ) := by
    simp [hit, ← Finset.sum_filter]
  rw [eq] at h
  have hq : (1:ℝ) ≤ Real.sqrt (Fintype.card F) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    norm_num; exact_mod_cast Fintype.card_pos (α := F)
  linarith
end
end CubicSlices

theorem Conjectures.Goldbach.BlueCubicQuadraticGoldbachSlices : (by
  classical
  exact
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 →
      ∀ a : F,
        let count := (Finset.univ.filter (fun b : F =>
          let g := (Polynomial.X : Polynomial F)^2 + Polynomial.C a*Polynomial.X + Polynomial.C b
          Irreducible g ∧ Irreducible ((Polynomial.X : Polynomial F)^3 + 1 - g))).card
        let q : ℝ := Fintype.card F
        (((3 : F) ≠ 0 ∧ 3*a+1 ≠ 0) ∨ ((3 : F) = 0 ∧ a ≠ -1) →
          |(count : ℝ)-q/6| ≤ C*Real.sqrt q) ∧
        ((3 : F) = 0 → a = -1 → count = 0)) := by
  classical
  refine ⟨69, by norm_num, ?_⟩
  intro F _ _ h2 a
  constructor
  · intro hr
    have h := CubicSlices.regular a h2 hr
    have e : Finset.univ.filter (CubicSlices.good a) = Finset.univ.filter (fun b : F =>
        let g := (Polynomial.X : Polynomial F)^2 + Polynomial.C a*Polynomial.X + Polynomial.C b
        Irreducible g ∧ Irreducible ((Polynomial.X : Polynomial F)^3 + 1 - g)) := by
      apply Finset.ext
      intro b
      simp only [Finset.mem_filter,CubicSlices.good,CubicSlices.firstPoly,CubicSlices.secondPoly]
    rw [e] at h
    exact h
  · exact CubicSlices.exceptional_count a h2
