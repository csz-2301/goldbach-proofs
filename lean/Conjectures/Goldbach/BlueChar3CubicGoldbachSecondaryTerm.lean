import Mathlib
open Polynomial Finset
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

end CubicSlices


namespace Char3Slices
open Finset
open scoped Classical
noncomputable section
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 3]

private theorem sq_weight (A : F) (g : F → ℤ) :
    2*(∑ b, if ¬IsSquare (A-b) then g b else 0) =
    2*(∑ b,g b) - (∑ s, g (A-s^2)) - g A := by
  classical
  let n := fun b : F => ((univ.filter (fun s:F => s^2=A-b)).card : ℤ)
  have hch : ringChar F ≠ 2 := by rw [ringChar.eq F 3]; decide
  have hn (b : F) : n b = quadraticChar F (A-b)+1 := by
    simpa [n] using quadraticChar_card_sqrts hch (A-b)
  have hw (b : F) : 2*(if ¬IsSquare (A-b) then g b else 0) =
      2*g b - n b*g b - (if b=A then g b else 0) := by
    rw [hn]
    by_cases hb : b=A
    · subst b; simp; ring
    have hne : A-b ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
    by_cases hs : IsSquare (A-b)
    · simp [hs,hb,(quadraticChar_one_iff_isSquare hne).2 hs]
    · simp [hs,hb,quadraticChar_neg_one_iff_not_isSquare.mpr hs]
  have hf : ∑ b, n b*g b = ∑ s, g (A-s^2) := by
    calc
      _ = ∑ b:F, ∑ s:F, if b=A-s^2 then g b else 0 := by
        apply sum_congr rfl
        intro b _
        rw [← sum_filter]; simp only [sum_const,nsmul_eq_mul]; unfold n
        congr 2
        apply congrArg Finset.card
        apply Finset.ext; intro x; simp only [mem_filter,mem_univ,true_and]
        constructor <;> intro h <;> linear_combination h
      _ = _ := by rw [sum_comm]; simp
  simpa only [← mul_sum,sum_sub_distrib,hf,sum_ite_eq',mem_univ,ite_true] using
    Finset.sum_congr (s₁:=univ) rfl (fun b _ => hw b)

theorem local_mass (A : F) (t : F → ℤ)
    (ht : ∀ b, t b = 2 ∨ t b = -1) (hz : ∑ b, t b = 0) :
    6*((univ.filter (fun b:F => ¬IsSquare (A-b) ∧ t b = -1)).card : ℤ) =
      2*((Fintype.card F : ℤ)-1) + (∑ s, t (A-s^2)) + t A := by
  classical
  have h := sq_weight A (fun b => 2-t b)
  have he (b : F) : (if ¬IsSquare (A-b) then 2-t b else 0) =
      3*(if ¬IsSquare (A-b) ∧ t b = -1 then (1:ℤ) else 0) := by
    rcases ht b with h|h <;> by_cases hs : IsSquare (A-b) <;> simp [h,hs]
  simp_rw [he] at h
  simp only [← mul_sum, sum_sub_distrib, hz, sub_zero,sum_const,card_univ,nsmul_eq_mul] at h
  have hcard : (∑ b:F, if ¬IsSquare (A-b) ∧ t b = -1 then (1:ℤ) else 0) =
      ((univ.filter (fun b:F => ¬IsSquare (A-b) ∧ t b = -1)).card : ℤ) := by simp
  rw [hcard] at h
  linarith
end
end Char3Slices


namespace Char3Slices
open Finset
open scoped Classical
noncomputable section
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 3]

theorem traced_slice (r : F → ℤ) (cube : ∀ x y, r (x^3+y) = r (x+y))
    (dich : ∀ x, r x = 2 ∨ r x = -1) (total : ∑ x, r x = 0)
    (c d e u : F) (he : e^3=c^2-d) (hu : u ≠ 0) :
    6*((univ.filter (fun b:F => ¬IsSquare ((c+u^2)^2-b) ∧ r ((b-d)/u^3) = -1)).card : ℤ) =
      2*((Fintype.card F : ℤ)-1) +
      (∑ z:F, r (u+(e-c-z^2)/u)) + r (u+(e-c)/u) := by
  classical
  have bij : Function.Bijective (fun b:F => (b-d)/u^3) := by
    constructor
    · intro a b h; have := (div_left_inj₀ (pow_ne_zero 3 hu)).mp h; exact sub_left_inj.mp this
    · intro y; exact ⟨y*u^3+d, by field_simp; ring⟩
  have hz : ∑ b:F, r ((b-d)/u^3) = 0 := (bij.sum_comp r).trans total
  have ident (z:F) : r (((c+u^2)^2-(u*z)^2-d)/u^3) = r (u+(e-c-z^2)/u) := by
    have h3 : (3:F)=0 := by exact CharP.cast_eq_zero F 3
    have left : ((c+u^2)^2-(u*z)^2-d)/u^3 =
        (e/u)^3 + (u+(-c-z^2)/u) := by
      field_simp [hu]
      linear_combination -he + (c*u^2)*h3
    rw [left,cube]
    congr 1; ring
  have hsum : ∑ s:F, r (((c+u^2)^2-s^2-d)/u^3) = ∑ z:F, r (u+(e-c-z^2)/u) := by
    let m : F ≃ F := Equiv.mulLeft₀ u hu
    calc
      _ = ∑ z:F, r (((c+u^2)^2-(u*z)^2-d)/u^3) := (m.sum_comp _).symm
      _ = _ := sum_congr rfl (fun z _ => ident z)
  have h0 : r (((c+u^2)^2-d)/u^3) = r (u+(e-c)/u) := by simpa using ident 0
  have h := local_mass ((c+u^2)^2) (fun b:F => r ((b-d)/u^3)) (fun _ => dich _) hz
  simpa only [hsum,h0] using h
end
end Char3Slices


namespace Char3Slices
open Finset
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 3]

private theorem slice_sum (r : F → ℤ) (hr : ∑ x, r x = 0) (v t : F) :
    (∑ u ∈ (univ : Finset F).erase 0, r (t + (v-t^2)/u)) =
      (if t^2 = v then (Fintype.card F : ℤ)*r t else 0) - r t := by
  classical
  by_cases ha : t^2 = v
  · subst v
    simp only [sub_self, zero_div, add_zero, sum_const, nsmul_eq_mul, if_true]
    rw [card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub (Fintype.card_pos (α := F))]
    push_cast
    ring
  · have hA : v-t^2 ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
    let shift : F ≃ F := {
      toFun := fun u => t + (v-t^2)/u
      invFun := fun z => (v-t^2)/(z-t)
      left_inv := by intro u; simp [div_div_eq_mul_div, hA]
      right_inv := by intro z; simp [div_div_eq_mul_div,hA] }
    have hall := (Equiv.sum_comp shift r).trans hr
    change ∑ u, r (t + (v-t^2)/u) = 0 at hall
    have e := sum_erase_add (univ : Finset F) (fun u => r (t + (v-t^2)/u)) (mem_univ 0)
    rw [hall] at e
    simp only [div_zero, add_zero] at e
    rw [if_neg ha]
    omega

theorem double_sum (r : F → ℤ) (hr : ∑ x, r x = 0) (v : F) :
    (∑ u ∈ (univ : Finset F).erase 0, ∑ z : F, r (u+(v-z^2)/u)) =
      (Fintype.card F : ℤ) * ∑ y ∈ (univ : Finset F).filter (fun y => y^2=v), r y := by
  classical
  have h3 : (3:F)=0 := CharP.cast_eq_zero F 3
  have move (u : F) (hu : u ≠ 0) :
      (∑ z : F, r (u+(v-z^2)/u)) = ∑ t : F, r (t + (v-t^2)/u) := by
    rw [← Equiv.sum_comp (Equiv.addRight u) (fun z : F => r (u+(v-z^2)/u))]
    apply sum_congr rfl
    intro t _
    change r (u+(v-(t+u)^2)/u) = _
    congr 1
    field_simp [hu]
    linear_combination -(t*u)*h3
  calc
    _ = ∑ u ∈ (univ : Finset F).erase 0, ∑ t : F, r (t + (v-t^2)/u) :=
      sum_congr rfl (fun u hu => move u (ne_of_mem_erase hu))
    _ = ∑ t : F, ((if t^2 = v then (Fintype.card F : ℤ)*r t else 0) - r t) := by
      rw [sum_comm]
      exact sum_congr rfl (fun t _ => slice_sum r hr v t)
    _ = _ := by rw [sum_sub_distrib, hr, sub_zero, mul_sum, sum_filter]
end Char3Slices

open Polynomial Finset
namespace Char3Count
variable {F : Type*} [Field F] [Fintype F] [CharP F 3] [DecidableEq F]

def lin (u x:F) := x^3-u^2*x
noncomputable def cub (a b c d:F) : F[X] := X^3+Polynomial.C (c-a)*X+Polynomial.C (d-b)
noncomputable def quad (a b:F) : F[X] := X^2+Polynomial.C a*X+Polynomial.C b
noncomputable def total (a b c d:F) : F[X] := X^3+X^2+Polynomial.C c*X+Polynomial.C d-quad a b

lemma total_eq (a b c d:F) : total a b c d = cub a b c d := by
  simp [total,quad,cub];ring

lemma irred_no_root (a b c d:F) : Irreducible (cub a b c d) ↔
    ∀ x:F, x^3+(c-a)*x ≠ b-d := by
  classical
  have hd : (cub a b c d).natDegree=3 := by unfold cub;compute_degree!
  have hn : cub a b c d ≠ 0 := fun h => by simp [h] at hd
  rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
  have hroot (x:F) : x ∈ (cub a b c d).roots ↔ x^3+(c-a)*x=b-d := by
    rw [Polynomial.mem_roots hn]
    simp only [Polynomial.IsRoot,cub,eval_add,eval_pow,eval_X,eval_mul,eval_C]
    constructor <;> intro h <;> linear_combination h
  constructor
  · intro hz x hx
    have := (hroot x).mpr hx
    simpa [hz] using this
  · intro h
    apply Multiset.eq_zero_of_forall_notMem
    exact fun x hx => h x ((hroot x).mp hx)

lemma square_slice (a b c d:F) (hir:Irreducible (cub a b c d)) :
    ∃ u:F, u≠0 ∧ a=c+u^2 := by
  classical
  let f := fun x:F => x^3+(c-a)*x
  have hsur : ¬Function.Surjective f := fun h =>
    let ⟨x,hx⟩ := h (b-d)
    (irred_no_root a b c d).mp hir x hx
  have hnot := mt (Finite.injective_iff_surjective (f:=f)).mp hsur
  obtain ⟨x,y,hxy,hne⟩ : ∃ x y:F, f x=f y ∧ x≠y := by
    simpa only [Function.Injective,not_forall,Classical.not_imp,exists_prop] using hnot
  have hh : (x-y)^3+(c-a)*(x-y) = 0 := by
    rw [sub_pow_char]
    dsimp [f] at hxy
    linear_combination hxy
  refine ⟨x-y,sub_ne_zero.mpr hne,?_⟩
  have hprod : (x-y)*((x-y)^2+c-a)=0 := by linear_combination hh
  have := (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hne)
  linear_combination -this

lemma irred_on_slice (c d u b:F) : Irreducible (cub (c+u^2) b c d) ↔
    ∀ x:F, lin u x ≠ b-d := by
  rw [irred_no_root]
  simp [lin,sub_eq_add_neg]

end Char3Count
namespace Char3Count
open Polynomial Finset
open scoped Classical
variable {F : Type*} [Field F] [Fintype F] [CharP F 3] [DecidableEq F]

lemma two_nz : (2:F)≠0 := by
  intro h
  have h3 : (3:F)=0 := by exact_mod_cast CharP.cast_eq_zero F 3
  apply one_ne_zero (α:=F)
  linear_combination h3-h

lemma fiber_card (a c:F) {u:F} (hu:u≠0) (ha:a=c+u^2) :
    (((univ.erase (0:F)).filter (fun t:F => c+t^2=a)).card)=2 := by
  classical
  have hne : u ≠ -u := by
    intro h
    have hg : (2:F)*u=0 := by linear_combination sub_eq_zero.mpr h
    exact hu ((mul_eq_zero.mp hg).resolve_left two_nz)
  have hset : (univ.erase (0:F)).filter (fun t:F => c+t^2=a) = {u,-u} := by
    ext t
    simp only [ha,mem_filter,mem_erase,mem_univ,and_true,add_right_inj,mem_insert,mem_singleton]
    constructor
    · rintro ⟨_, ht⟩
      exact (Commute.all t u).sq_eq_sq_iff_eq_or_eq_neg.mp ht
    · rintro (rfl|rfl) <;> simp [hu]
  rw [hset,card_pair hne]

noncomputable def good (a b c d:F) : Prop :=
  Irreducible (quad a b) ∧ Irreducible (cub a b c d)

noncomputable def sliceSize (c d a:F) : ℤ :=
  ((univ.filter (fun b:F => good a b c d)).card:ℤ)

lemma sliceSize_zero {c d a:F} (h:¬ ∃ u:F,u≠0 ∧ a=c+u^2) : sliceSize c d a=0 := by
  classical
  unfold sliceSize
  have he : (univ.filter (fun b:F => good a b c d)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro b hb
    exact h (square_slice a b c d (mem_filter.mp hb).2.2)
  simp [he]

lemma double_slices (c d:F) :
    (∑ u ∈ univ.erase (0:F), sliceSize c d (c+u^2)) =
      2*∑ a:F,sliceSize c d a := by
  classical
  let s := univ.erase (0:F)
  let f := fun u:F => c+u^2
  change (∑ u ∈ s, sliceSize c d (f u)) = _
  calc
    _ = ∑ a:F, ∑ u ∈ s.filter (fun u => f u=a), sliceSize c d (f u) := by
      symm
      apply sum_fiberwise_of_maps_to
      simp
    _ = ∑ a:F, 2*sliceSize c d a := by
      apply sum_congr rfl
      intro a _
      calc
        _ = ∑ _u ∈ s.filter (fun u => f u=a), sliceSize c d a := by
          apply sum_congr rfl
          intro u hu
          rw [(mem_filter.mp hu).2]
        _ = _ := by
          rw [sum_const,nsmul_eq_mul]
          by_cases ha:∃ u:F,u≠0 ∧ a=c+u^2
          · obtain ⟨u,hu,hua⟩ := ha
            rw [show (s.filter (fun u => f u=a)).card = 2 from fiber_card a c hu hua]
            norm_num
          · simp [sliceSize_zero ha]
    _ = _ := by rw [mul_sum]

noncomputable def R (c d:F) : ℕ :=
  ((univ : Finset (F×F)).filter (fun z => Irreducible (quad z.1 z.2) ∧
       Irreducible (total z.1 z.2 c d))).card

lemma R_sliced (c d:F) : (R c d : ℤ) = ∑ a:F,sliceSize c d a := by
  classical
  unfold R sliceSize
  simp_rw [total_eq]
  unfold good
  simp only [card_filter]
  push_cast
  rw [Fintype.sum_prod_type]

theorem twice_count (c d:F) :
    2*(R c d : ℤ) =
      ∑ u ∈ univ.erase (0:F),
        (((univ:Finset F).filter (fun b:F => ¬IsSquare ((c+u^2)^2-4*b) ∧
          ∀ x:F, lin u x ≠ b-d)).card:ℤ) := by
  classical
  rw [R_sliced,← double_slices]
  apply sum_congr rfl
  intro u hu
  unfold sliceSize
  congr 2
  ext b
  simp only [mem_filter, mem_univ,true_and,good,quad,irred_on_slice]
  rw [CubicSlices.quad_irred_iff _ _ two_nz]

end Char3Count


namespace Char3Slices
open scoped Classical
open Finset
noncomputable section
variable {F : Type*} [Field F] [Fintype F] [CharP F 3]

def r (z : F) : ℤ :=
  if ∑ j ∈ range (Nat.log 3 (Fintype.card F)), z ^ ((3 : ℕ)^j) = 0 then 2 else -1

local instance : Algebra (ZMod 3) F := ZMod.algebra _ _
private abbrev tr := (Algebra.trace (ZMod 3) F).toAddMonoidHom

private theorem r_eq (z : F) : r z = if tr z = 0 then 2 else -1 := by
  have hd : Fintype.card F = 3 ^ Module.finrank (ZMod 3) F := by
    simpa using (Module.card_eq_pow_finrank (K := ZMod 3) (V := F))
  have hh := FiniteField.algebraMap_trace_eq_sum_pow (ZMod 3) F z
  simp only [Nat.card_eq_fintype_card, ZMod.card] at hh
  rw [r, hd, Nat.log_pow (by decide), ← hh]
  simp [tr]
  split_ifs <;> simp_all

private theorem tr_cube (z : F) : tr (z^3) = tr z := by
  have h := Algebra.trace_eq_of_algEquiv (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 3) F) z
  simpa [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, tr] using h

theorem r_add_cube (x y : F) : r (x^3+y) = r (x+y) := by
  simp only [r_eq, map_add, tr_cube]

private def AS : F →+ F := (frobenius F 3).toAddMonoidHom - AddMonoidHom.id F

private theorem AS_apply (z : F) : AS z = z^3-z := rfl

private theorem ker_size :
    Nat.card (tr (F := F)).ker * 3 = Nat.card F := by
  have h := AddSubgroup.card_ker_mul_card_of_surjective
    (f := tr (F := F)) (Algebra.trace_surjective (K := ZMod 3) (L := F))
  simpa [Nat.card_eq_fintype_card, ZMod.card] using h

theorem sum_r : ∑ z : F, r z = 0 := by
  have hs : #{z : F | tr z = 0} * 3 = Fintype.card F := by
    let S := Finset.univ.filter (fun z : F => tr z = 0)
    have e : (tr (F := F)).ker ≃ S := Equiv.subtypeEquivRight (fun z => by
      change tr z = 0 ↔ z ∈ Finset.univ.filter (fun x : F => tr x = 0)
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and])
    have he := Fintype.card_congr e
    rw [Fintype.card_coe] at he
    change S.card * 3 = _
    rw [← he, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact ker_size
  have hr (z : F) : r z = 3 * (if tr z = 0 then 1 else 0) - 1 := by
    rw [r_eq]; split <;> norm_num
  simp only [hr, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ, nsmul_eq_mul,
    mul_one]
  apply sub_eq_zero.mpr
  exact_mod_cast (by omega : 3 * #{z : F | tr z = 0} = Fintype.card F)

private theorem AS_ker_le : Nat.card (AS (F := F)).ker ≤ 3 := by
  let f : Polynomial F := Polynomial.X^3 - Polynomial.X
  have hd : f.natDegree = 3 := Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simp) |>.trans (by simp)
  have hn : f ≠ 0 := by intro h; simp [h] at hd
  have h (z : (AS (F := F)).ker) : z.val ∈ f.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hn]
    simpa [f, Polynomial.IsRoot, AS_apply] using (show AS z.val = 0 from z.property)
  have hh := Fintype.card_le_of_injective
    (fun z : (AS (F := F)).ker => (⟨z.val, h z⟩ : f.roots.toFinset))
    (by intro a b he; exact Subtype.ext (congrArg (fun t : f.roots.toFinset => (t.val : F)) he))
  rw [Nat.card_eq_fintype_card]
  exact hh.trans ((Fintype.card_coe _).le.trans
    (f.roots.toFinset_card_le.trans (f.card_roots'.trans_eq hd)))

private theorem AS_range : (AS (F := F)).range = (tr (F := F)).ker := by
  apply AddSubgroup.eq_of_le_of_card_ge
  · rintro t ⟨z,rfl⟩
    change tr (AS z) = 0
    rw [AS_apply, map_sub, tr_cube, sub_self]
  · have h := AddSubgroup.card_ker_mul_card_range (AS (F := F))
    have hb := Nat.mul_le_mul_right (Nat.card (AS (F := F)).range) (AS_ker_le (F := F))
    have ht := ker_size (F := F)
    omega

theorem not_image_iff (z : F) : (∀ y : F, y^3-y ≠ z) ↔ r z = -1 := by
  have h : (∃ y : F, y^3-y=z) ↔ tr z = 0 := by
    change z ∈ (AS (F := F)).range ↔ _
    rw [AS_range]; rfl
  rw [← not_exists, h, r_eq]
  split <;> simp_all

end
end Char3Slices


namespace Char3Slices
open Finset
open scoped Classical
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 3]

theorem shift_scale (u t : F) (hu : u ≠ 0) :
    (∀ x:F, Char3Count.lin u x ≠ t) ↔ ∀ y:F, y^3-y ≠ t/u^3 := by
  constructor
  · intro h y hy
    apply h (u*y)
    rw [eq_div_iff (pow_ne_zero 3 hu)] at hy
    unfold Char3Count.lin
    linear_combination hy
  · intro h x hx
    apply h (x/u)
    unfold Char3Count.lin at hx
    field_simp [hu]
    linear_combination hx

theorem complete_count (r : F → ℤ) (cube : ∀ x y, r (x^3+y) = r (x+y))
    (dich : ∀ x, r x=2 ∨ r x= -1) (hz : ∑ x, r x=0)
    (im : ∀ z, (∀ y:F,y^3-y≠z) ↔ r z = -1)
    (c d e : F) (he : e^3=c^2-d) :
    12*(Char3Count.R c d : ℤ) = 2*((Fintype.card F : ℤ)-1)^2 +
      (∑ u ∈ univ.erase (0:F), r (u+(e-c)/u)) + (Fintype.card F : ℤ)*
      ∑ y ∈ univ.filter (fun y:F => y^2=e-c),r y := by
  classical
  have h4 : (4:F)=1 := by linear_combination (CharP.cast_eq_zero F 3)
  let S := fun u:F => ((univ.filter (fun b:F => ¬IsSquare ((c+u^2)^2-4*b) ∧
      ∀ x:F, Char3Count.lin u x ≠ b-d)).card : ℤ)
  have hsize : 2*(Char3Count.R c d : ℤ) = ∑ u ∈ univ.erase 0, S u :=
    Char3Count.twice_count c d
  have hp (u:F) (hu : u ∈ univ.erase (0:F)) : 6*S u =
      2*((Fintype.card F:ℤ)-1) + (∑ z:F,r (u+(e-c-z^2)/u)) + r (u+(e-c)/u) := by
    have hn := (mem_erase.mp hu).1
    unfold S
    simpa only [h4, one_mul,shift_scale u _ hn,im] using
      (traced_slice r cube dich hz c d e u he hn)
  have h := sum_congr rfl hp
  have hq : ((univ.erase (0:F)).card : ℤ) = (Fintype.card F : ℤ)-1 := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Nat.cast_sub (Fintype.card_pos : 0 < Fintype.card F)]
    simp
  simp only [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, hq,
    double_sum r hz (e-c), ← hsize] at h
  linear_combination h
end Char3Slices

theorem Conjectures.Goldbach.BlueChar3CubicGoldbachSecondaryTerm : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F] [CharP F 3], ∀ c d e : F, e^3 = c^2-d →
    let q := Fintype.card F
    let r := fun z : F =>
      if (∑ j ∈ Finset.range (Nat.log 3 q), z^((3:ℕ)^j)) = 0 then (2 : ℤ) else -1
    let v := e-c
    let X : Polynomial F := Polynomial.X
    let H := X^3+X^2+Polynomial.C c*X+Polynomial.C d
    let g := fun z : F × F => X^2+Polynomial.C z.1*X+Polynomial.C z.2
    let R := ((Finset.univ : Finset (F × F)).filter (fun z =>
      Irreducible (g z) ∧ Irreducible (H-g z))).card
    let K := ∑ u ∈ (Finset.univ : Finset F).erase 0, r (u+v/u)
    let J := ∑ y ∈ (Finset.univ : Finset F).filter (fun y => y^2=v), r y
    (12 : ℤ)*(R:ℤ) = 2*((q:ℤ)-1)^2 + K + (q:ℤ)*J) := by
  classical
  intro F _ _ _ c d e he
  have hh := Char3Slices.complete_count (Char3Slices.r (F:=F)) Char3Slices.r_add_cube
    (fun z => by unfold Char3Slices.r; split <;> simp) Char3Slices.sum_r
    Char3Slices.not_image_iff c d e he
  simp only [Char3Count.R, Char3Count.total, Char3Count.quad, Char3Slices.r] at hh ⊢
  convert hh using 1 <;> congr! 10
