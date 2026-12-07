import Mathlib
import Main
import Conjectures.Goldbach.GmUnsmoothPsiAp
import Conjectures.Goldbach.FiniteFixedNonunitMangoldt

noncomputable section
namespace Ap105Edges
open Finset

abbrev scale : ℕ := 5192296858534827628530496329220096
abbrev unitLo : ℕ := 5192336472767200872459022959186194
def one : ℕ × ℕ := (scale, scale)
def unit : ℕ × ℕ := (unitLo, unitLo+1)
def mul (p r : ℕ × ℕ) : ℕ × ℕ :=
  (p.1*r.1/scale, (p.2*r.2+scale-1)/scale)

def Covers (j : ℕ) (p : ℕ × ℕ) : Prop :=
  (p.1:ℝ) ≤ scale * Real.exp ((j:ℝ)/131072) ∧ scale * Real.exp ((j:ℝ)/131072) ≤ p.2

theorem one_covers : Covers 0 one := by norm_num [Covers,one]

theorem unit_covers : Covers 1 unit := by
  have lo := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 1 / 131072 by norm_num) 8
  have hi := Real.exp_bound' (n:=8) (show (0:ℝ) ≤ 1 / 131072 by norm_num)
    (show (1:ℝ)/131072 ≤ 1 by norm_num) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at lo hi
  norm_num only [Covers,unit,Nat.cast_one,Nat.cast_ofNat,Nat.cast_add,Prod.fst,Prod.snd]
  constructor <;> linarith only [lo,hi]

theorem mul_covers {a b : ℕ} {p r : ℕ × ℕ} (hp : Covers a p) (hr : Covers b r) :
    Covers (a+b) (mul p r) := by
  have hs : (0:ℝ) < scale := by norm_num
  have low := mul_le_mul hp.1 hr.1 (Nat.cast_nonneg r.1) (mul_nonneg hs.le (Real.exp_pos _).le)
  have high := mul_le_mul hp.2 hr.2 (mul_nonneg hs.le (Real.exp_pos _).le) (Nat.cast_nonneg p.2)
  have l : ((mul p r).1:ℝ) * scale ≤ (p.1:ℝ)*r.1 := by
    exact_mod_cast Nat.div_mul_le_self (p.1*r.1) scale
  have u : (p.2:ℝ)*r.2 ≤ ((mul p r).2:ℝ)*scale := by
    have h : p.2*r.2 ≤ ((p.2*r.2+scale-1)/scale)*scale := by dsimp only [scale]; omega
    exact_mod_cast h
  unfold Covers
  rw [Nat.cast_add,add_div,Real.exp_add]
  constructor
  · apply (le_of_mul_le_mul_right · hs)
    exact (l.trans low).trans_eq (by ring)
  · apply (le_of_mul_le_mul_right · hs)
    exact le_trans (le_of_eq (by ring)) (high.trans u)

def atIndex (j : ℕ) : ℕ × ℕ :=
  if j = 0 then one else
    let t := atIndex (j/2)
    let s := mul t t
    if j % 2 = 0 then s else mul s unit
termination_by j
decreasing_by omega

theorem atIndex_covers (j : ℕ) : Covers j (atIndex j) := by
  induction j using Nat.strong_induction_on with
  | ind j prev =>
    rw [atIndex]
    split_ifs with hz hpar
    · subst j; exact one_covers
    · have h := prev (j/2) (by omega)
      have h2 := mul_covers h h
      rwa [show j/2+j/2 = j by omega] at h2
    · have h := prev (j/2) (by omega)
      have h2 := mul_covers (mul_covers h h) unit_covers
      rwa [show j/2+j/2+1 = j by omega] at h2

def up (v : ℕ) := (v + scale-1)/scale
def exactEdge (p : ℕ × ℕ) : Bool := up p.1 == up p.2

theorem up_le (v n : ℕ) : up v ≤ n ↔ v ≤ n*scale := by
  dsimp only [up,scale]
  omega

theorem boundary {j : ℕ} {p : ℕ × ℕ} (h : Covers j p) (eq : exactEdge p = true) (n : ℕ) :
    up p.1 ≤ n ↔ Real.exp ((j:ℝ)/131072) ≤ n := by
  have hs : (0:ℝ) < scale := by norm_num
  have e : up p.1 = up p.2 := beq_iff_eq.mp eq
  constructor
  · intro le
    have hn : p.2 ≤ n*scale := (up_le _ _).mp (e ▸ le)
    have hu : (p.2:ℝ) ≤ (n:ℝ)*scale := by exact_mod_cast hn
    apply (le_of_mul_le_mul_left · hs)
    simpa only [mul_comm (scale:ℝ) (n:ℝ)] using h.2.trans hu
  · intro le
    apply (up_le _ _).mpr
    have hl := h.1.trans (mul_le_mul_of_nonneg_left le hs.le)
    exact_mod_cast (by simpa only [mul_comm (scale:ℝ) (n:ℝ)] using hl : (p.1:ℝ) ≤ (n:ℝ)*scale)

noncomputable def logBin (n : ℕ) : ℕ := ⌊131072 * Real.log (n:ℝ)⌋₊

theorem bin_le_log {n : ℕ} (hn : 0 < n) :
    (logBin n:ℝ)/131072 ≤ Real.log (n:ℝ) ∧ Real.log (n:ℝ) < ((logBin n:ℝ)+1)/131072 := by
  have nonneg : 0 ≤ 131072 * Real.log (n:ℝ) :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hn))
  have h := Nat.floor_le nonneg
  have hi := Nat.lt_floor_add_one (131072 * Real.log (n:ℝ))
  unfold logBin
  constructor <;> linarith only [h,hi]

theorem index_le {j n : ℕ} {p : ℕ × ℕ} (hp : Covers j p) (ep : exactEdge p = true) (hn : 0 < n) :
    j ≤ logBin n ↔ up p.1 ≤ n := by
  have npos : (0:ℝ) < n := by exact_mod_cast hn
  have nonneg : 0 ≤ 131072 * Real.log (n:ℝ) :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hn))
  rw [boundary hp ep, ← Real.le_log_iff_exp_le npos, div_le_iff₀ (by norm_num : (0:ℝ) < 131072), mul_comm (Real.log _)]
  exact Nat.le_floor_iff nonneg

end Ap105Edges
end


section
namespace Ap105Boxes
open Ap105Edges

structure Box where
  lo : ℤ
  hi : ℤ

def Contains (b : Box) (x : ℝ) : Prop := (b.lo:ℝ) ≤ x ∧ x ≤ (b.hi:ℝ)
def point (z : ℤ) : Box := ⟨z,z⟩
def add (b c : Box) : Box := ⟨b.lo+c.lo,b.hi+c.hi⟩
def neg (b : Box) : Box := ⟨-b.hi,-b.lo⟩
def sub (b c : Box) := add b (neg c)
def times (z : ℤ) (b : Box) : Box := if 0 ≤ z then ⟨z*b.lo,z*b.hi⟩ else ⟨z*b.hi,z*b.lo⟩
def posProd (b c : Box) : Box := ⟨(times c.lo b).lo,(times c.hi b).hi⟩
def reciprocal (z : ℤ) (d : ℕ) : Box := ⟨z/(d:ℤ),-((-z)/(d:ℤ))⟩
noncomputable def logarithm (n : ℕ) : Box := ⟨logBin n,(logBin n:ℤ)+1⟩

theorem point_ok (z : ℤ) : Contains (point z) (z:ℝ) := ⟨le_rfl,le_rfl⟩

theorem add_ok {b c : Box} {x y : ℝ} (h : Contains b x) (k : Contains c y) :
    Contains (add b c) (x+y) := by
  simpa only [Contains,add,Int.cast_add] using And.intro (add_le_add h.1 k.1) (add_le_add h.2 k.2)

theorem neg_ok {b : Box} {x : ℝ} (h : Contains b x) : Contains (neg b) (-x) := by
  simpa only [neg,Contains,Int.cast_neg] using And.intro (neg_le_neg h.2) (neg_le_neg h.1)

theorem sub_ok {b c : Box} {x y : ℝ} (h : Contains b x) (k : Contains c y) :
    Contains (sub b c) (x-y) := by simpa only [sub,sub_eq_add_neg] using add_ok h (neg_ok k)

theorem times_ok (z : ℤ) {b : Box} {x : ℝ} (h : Contains b x) : Contains (times z b) ((z:ℝ)*x) := by
  by_cases pos : 0 ≤ z
  · have hz : 0 ≤ (z:ℝ) := by exact_mod_cast pos
    simpa only [times,ite_eq_left pos,Contains,Int.cast_mul] using
      And.intro (mul_le_mul_of_nonneg_left h.1 hz) (mul_le_mul_of_nonneg_left h.2 hz)
  · have hz : (z:ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge pos)
    simpa only [times,ite_eq_right pos,Contains,Int.cast_mul] using
      And.intro (mul_le_mul_of_nonpos_left h.2 hz) (mul_le_mul_of_nonpos_left h.1 hz)

theorem mul_ok {b c : Box} {x y : ℝ} (hx : 0 ≤ x) (h : Contains b x) (k : Contains c y) :
    Contains (posProd b c) (x*y) := by
  have low := (times_ok c.lo h).1.trans (mul_le_mul_of_nonneg_right k.1 hx)
  have high := (mul_le_mul_of_nonneg_right k.2 hx).trans (times_ok c.hi h).2
  exact ⟨by simpa only [posProd,mul_comm y x] using low,by simpa only [posProd,mul_comm y x] using high⟩

private theorem div_lower (z : ℤ) {d : ℕ} (hd : 0 < d) : ((z/(d:ℤ):ℤ):ℝ) ≤ (z:ℝ)/d := by
  have dr : (0:ℝ) < d := by exact_mod_cast hd
  have dn : (d:ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  apply (le_div_iff₀ dr).mpr
  exact_mod_cast (Int.ediv_mul_le z dn)

theorem reciprocal_ok (z : ℤ) {d : ℕ} (hd : 0 < d) : Contains (reciprocal z d) ((z:ℝ)/d) := by
  refine ⟨div_lower z hd,?_⟩
  have h := neg_le_neg (div_lower (-z) hd)
  simpa only [reciprocal,Int.cast_neg,neg_div,neg_neg] using h

theorem log_ok {n : ℕ} (hn : 0 < n) : Contains (logarithm n) (131072 * Real.log (n:ℝ)) := by
  have h := bin_le_log hn
  simp only [Contains,logarithm,Int.cast_natCast,Int.cast_add,Int.cast_one]
  constructor <;> linarith only [h.1,h.2]

def sum {ι : Type} (s : Finset ι) (b : ι → Box) : Box :=
  ⟨∑ i ∈ s, (b i).lo, ∑ i ∈ s, (b i).hi⟩

theorem sum_ok {ι : Type} (s : Finset ι) {b : ι → Box} {f : ι → ℝ} (h : ∀ i ∈ s, Contains (b i) (f i)) :
    Contains (sum s b) (∑ i ∈ s, f i) := by
  simp only [sum,Contains,Int.cast_sum]
  exact ⟨Finset.sum_le_sum (fun i hi => (h i hi).1),Finset.sum_le_sum (fun i hi => (h i hi).2)⟩

end Ap105Boxes
end


section
-- Adapted from lzauony, verified module Taskc76ab08e32ccf356d2990596.
noncomputable section
namespace Ap105LogSplit
open Finset
abbrev AF := ArithmeticFunction ℝ
noncomputable section

def D (f : AF) : AF := f.pmul ArithmeticFunction.log

theorem deriv_sub (f g : AF) : D (f-g) = D f - D g := by
  ext n
  simp [D,ArithmeticFunction.pmul_apply,sub_mul]

theorem deriv_one : D 1 = 0 := by
  ext n
  by_cases hn : n=1 <;> simp [D,ArithmeticFunction.pmul_apply,ArithmeticFunction.one_apply,hn]

theorem deriv_mul (f g : AF) : D (f*g) = D f*g + f*D g := by
  ext n
  simp only [D,ArithmeticFunction.pmul_apply,ArithmeticFunction.add_apply,
    ArithmeticFunction.log_apply,ArithmeticFunction.mul_apply,Finset.sum_mul,← Finset.sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨a,b⟩ hab
  have ha := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hab
  have hb := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hab
  have eq := (Nat.mem_divisorsAntidiagonal.mp hab).1
  dsimp at ha hb eq ⊢
  rw [← eq,Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr ha) (Nat.cast_ne_zero.mpr hb)]
  ring

def above (f : AF) (cut : ℕ) : Prop := ∀ n < cut, f n = 0

theorem above_mul {f g : AF} {a b : ℕ} (hf : above f a) (hg : above g b) :
    above (f*g) (a*b) := by
  intro n hn
  rw [ArithmeticFunction.mul_apply]
  apply sum_eq_zero
  rintro ⟨i,j⟩ h
  have eq := (Nat.mem_divisorsAntidiagonal.mp h).1
  dsimp at eq ⊢
  by_cases hi : i< a
  · rw [hf i hi,zero_mul]
  · have hj : j< b := by
      by_contra! hj
      exact (not_le.mpr hn) (eq ▸ Nat.mul_le_mul (Nat.le_of_not_gt hi) hj)
    rw [hg j hj,mul_zero]

theorem above_one (f : AF) : above f 1 := by
  intro n hn
  have : n = 0 := by omega
  simp [this]

theorem above_D {f : AF} {a : ℕ} (h : above f a) : above (D f) a := by
  intro n hn
  simp [D,ArithmeticFunction.pmul_apply,h _ hn]

def shortFactors (f : AF) (B : ℕ) : AF :=
  ⟨fun n => if n ≤ B then f n else 0,by simp⟩

def largeFactors (f : AF) (B : ℕ) : AF := f-shortFactors f B

private theorem above_large (f : AF) (B : ℕ) : above (largeFactors f B) (B+1) := by
  intro n hn
  have h : n ≤ B := by omega
  change f n - (if n ≤ B then f n else 0) = 0
  simp [h]

theorem logarithm_split {F U V : AF} {B : ℕ}
    (hF : F*U=1) (hS : shortFactors F B * V = 1) {n : ℕ} (hn : n < (B+1)*(B+1)) :
    (D F*U) n = (D (shortFactors F B)*V) n + D (U*largeFactors F B) n := by
  let S := shortFactors F B
  let T := largeFactors F B
  let Q := U*T
  have hs : S=F-T := by dsimp [S,T,largeFactors]; abel
  have diff := deriv_mul F U
  rw [hF,deriv_one] at diff
  have cancel : D U * F = -(D F*U) := by linear_combination -diff
  have dQ : D Q*F = D T - (D F*U)*T := by
    calc
      _ = (D U*F)*T+(F*U)*D T := by dsimp [Q]; rw [deriv_mul]; ring
      _ = _ := by rw [cancel,hF]; ring
  have fact : (D F*U-D Q)*S-D S = D Q*T := by
    rw [hs,deriv_sub]
    calc
      _ = (D F)*(F*U) - (D F*U)*T - D Q*F + D Q*T - D F + D T := by ring
      _ = _ := by rw [hF,dQ]; ring
  have identity : D F*U - D Q - D S*V = D Q*T*V := by
    calc
      _ = (D F*U-D Q)*(S*V) - D S*V := by change _ = _ * (shortFactors F B*V) - _; rw [hS]; ring
      _ = ((D F*U-D Q)*S-D S)*V := by ring
      _ = _ := by rw [fact]
  have hT : above T (B+1) := above_large F B
  have hQ : above Q (B+1) := by simpa using above_mul (above_one U) hT
  have hzero : above (D Q*T*V) ((B+1)*(B+1)) := by
    simpa using above_mul (above_mul (above_D hQ) hT) (above_one V)
  have e := congrArg (fun g : AF => g n) identity
  change (D F*U) n - D Q n - (D S*V) n = (D Q*T*V) n at e
  rw [hzero n hn] at e
  change (D F*U) n = (D S*V) n + D Q n
  linarith only [e]

def rough (W : ℕ) (f : AF) : AF :=
  ⟨fun n => if n.Coprime W then f n else 0, by simp⟩

private theorem rough_mul (W : ℕ) (f g : AF) : rough W (f*g) = rough W f * rough W g := by
  ext n
  change (if n.Coprime W then (f*g) n else 0) = _
  rw [ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply]
  by_cases hn : n.Coprime W
  · rw [if_pos hn]
    apply sum_congr rfl
    rintro ⟨a,b⟩ hab
    have e := (Nat.mem_divisorsAntidiagonal.mp hab).1
    dsimp at e ⊢
    obtain ⟨ha,hb⟩ := Nat.coprime_mul_iff_left.mp (e.symm ▸ hn : (a*b).Coprime W)
    change f a * g b = (if a.Coprime W then f a else 0) * (if b.Coprime W then g b else 0)
    rw [if_pos ha,if_pos hb]
  · rw [if_neg hn]
    symm
    apply sum_eq_zero
    rintro ⟨a,b⟩ hab
    have e := (Nat.mem_divisorsAntidiagonal.mp hab).1
    dsimp at e ⊢
    by_cases ha : a.Coprime W
    · have hb : ¬ b.Coprime W := fun hb => hn (e ▸ Nat.coprime_mul_iff_left.mpr ⟨ha,hb⟩)
      simp [rough,hb]
    · simp [rough,ha]

private theorem rough_one (W : ℕ) : rough W 1 = 1 := by
  ext n
  by_cases hn : n=1 <;> simp [rough,ArithmeticFunction.one_apply,hn]

open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

private theorem rough_zeta_derivative (W : ℕ) : D (rough W ζ) = rough W ArithmeticFunction.log := by
  ext n
  change (if n.Coprime W then ((ζ n : ℕ) : ℝ) else 0) * Real.log n = (if n.Coprime W then Real.log n else 0)
  rw [ArithmeticFunction.zeta_apply]
  by_cases h : n.Coprime W <;> by_cases hn : n=0 <;> simp [h,hn]

theorem rough_vonMangoldt_split (W B : ℕ) (hB : 1 ≤ B) :
    ∃ V : AF, shortFactors (rough W ζ) B * V = 1 ∧
      ∀ n < (B+1)*(B+1), rough W ArithmeticFunction.vonMangoldt n =
        (D (shortFactors (rough W ζ) B)*V) n + D (rough W μ * largeFactors (rough W ζ) B) n := by
  have hF : rough W ζ * rough W μ = 1 := by
    rw [← rough_mul, ArithmeticFunction.coe_zeta_mul_coe_moebius, rough_one]
  have at_one : shortFactors (rough W ζ) B 1 = 1 := by
    simp [shortFactors,rough,hB,ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply]
  have unit : IsUnit (shortFactors (rough W ζ) B) := by
    apply ArithmeticFunction.isUnit_iff_isUnit_apply_one.mpr
    rw [at_one]
    exact isUnit_one
  obtain ⟨u,hu⟩ := unit
  have inv : shortFactors (rough W ζ) B * (↑u⁻¹ : AF) = 1 := by rw [← hu,Units.mul_inv]
  refine ⟨_,inv,?_⟩
  intro n hn
  have eq := logarithm_split hF inv hn
  rwa [rough_zeta_derivative,← rough_mul,ArithmeticFunction.log_mul_moebius_eq_vonMangoldt] at eq

end
end Ap105LogSplit
end

noncomputable section
namespace Ap105LogShort
open Ap105LogSplit Finset
open scoped ArithmeticFunction.zeta
noncomputable section

def wheel : ℕ := 200560490130
def atoms (B : ℕ) : AF := shortFactors (rough wheel ζ) B - 1

theorem atoms_above (B : ℕ) (hB : 1 ≤ B) : above (atoms B) 37 := by
  have small : ∀ k : Fin 37, k.val.Coprime wheel → k.val = 1 := by decide +kernel
  intro n hn
  change (if n ≤ B then (if n.Coprime wheel then (ζ : AF) n else 0) else 0) - (1:AF) n = 0
  by_cases hc : n.Coprime wheel
  · have eq : n=1 := small ⟨n,hn⟩ hc
    simp [eq, hB, ArithmeticFunction.one_apply,
      ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply]
  · have hn1 : n ≠ 1 := by intro e; simp [e] at hc
    by_cases h : n ≤ B <;> simp [hc, hn1, h, ArithmeticFunction.one_apply]

private theorem above_pow {A : AF} (ha : above A 37) (k : ℕ) :
    above (A^k) (37^k) := by
  induction k with
  | zero => simpa only [pow_zero] using above_one (1:AF)
  | succ k ih => simpa only [pow_succ] using above_mul ih ha

private theorem power_rule (A : AF) (k : ℕ) :
    D (A^(k+1)) = (k+1 : ℕ) • (D A * A^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ A (k+1), deriv_mul, ih, pow_succ A k]
    simp only [nsmul_eq_mul, Nat.cast_succ]
    ring

private theorem coefficient (A : AF) (n k : ℕ) :
    (D A * A^k) n = 1 / ((k:ℝ)+1) * Real.log n * (A^(k+1)) n := by
  have h := congrArg (fun f : AF => f n) (power_rule A k)
  have eval_smul (j : ℕ) (f : AF) : (j • f) n = (j:ℝ) * f n := by
    induction j with
    | zero => simp
    | succ j ih => rw [succ_nsmul, ArithmeticFunction.add_apply, ih, Nat.cast_succ]; ring
  rw [eval_smul] at h
  change (A^(k+1)) n * Real.log n = ((k+1:ℕ):ℝ) * (D A * A^k) n at h
  push_cast at h
  field_simp
  linarith only [h]

theorem remainder_identity (A V : AF) (hAV : (1 + A)*V = 1) (K n : ℕ) :
    (D A * V) n = (∑ k ∈ range K, (-1:ℝ)^k * (D A * A^k) n) +
      (-1:ℝ)^K * (D A * A^K * V) n := by
  induction K with
  | zero =>
    simp only [range_zero, sum_empty, pow_zero, one_mul, mul_one, zero_add]
  | succ K ih =>
    have hV : V = 1 - A*V := by
      have h : V + A*V = 1 := by rw [← hAV]; ring
      linear_combination h
    have split : D A * A^K * V = D A * A^K - D A * A^(K+1) * V := by
      calc
        _ = D A * A^K * (1 - A*V) := by rw [← hV]
        _ = _ := by ring
    have e := congrArg (fun f : AF => f n) split
    change (D A * A^K * V) n = (D A * A^K - D A * A^(K+1) * V) n at e
    rw [sub_apply] at e
    rw [ih, Finset.sum_range_succ, e, pow_succ]
    ring

theorem short_expansion (K B : ℕ) (hB : 1 ≤ B) (V : AF)
    (hV : shortFactors (rough wheel ζ) B * V = 1) (n : ℕ) (hn : n < 37^(K+1)) :
    (D (shortFactors (rough wheel ζ) B) * V) n =
      ∑ k ∈ range K, (-1:ℝ)^k / ((k:ℝ)+1) * Real.log n * (atoms B^(k+1)) n := by
  let A := atoms B
  have ha : above A 37 := atoms_above B hB
  have hD : D A = D (shortFactors (rough wheel ζ) B) := by
    dsimp [A,atoms]; rw [deriv_sub,deriv_one,sub_zero]
  have hAV : (1 + A)*V = 1 := by simpa [A,atoms] using hV
  have hz : above (D A * A^K * V) (37^(K+1)) := by
    have h := above_mul (above_mul (above_D ha) (above_pow ha K)) (above_one V)
    rwa [Nat.mul_one, ← pow_succ'] at h
  have point := remainder_identity A V hAV K n
  rw [hz n hn, mul_zero, add_zero] at point
  rw [← hD,point]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coefficient]
  dsimp [A]
  ring

/-- the number of short terms used for x below 37^9 -/
abbrev terms : ℕ := 8

end
end Ap105LogShort
end

namespace Ap105WheelCertificate
open Ap105LogSplit Ap105LogShort Finset
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
noncomputable section

def short (B n : ℕ) : ℝ :=
  ∑ k ∈ range terms, (-1:ℝ)^k / ((k:ℝ)+1) * Real.log n * (atoms B^(k+1)) n

def long (B : ℕ) : AF := D (rough wheel μ * largeFactors (rough wheel ζ) B)

def mass (B q a x : ℕ) :=
  ∑ n ∈ (range (x+1)).filter (fun n => n % q = a % q), (short B n + long B n)

theorem mass_eq (B q a x : ℕ) (hB : 1 ≤ B) (ht : x < (B+1)*(B+1)) (hx : x < 37^(terms+1)) :
    mass B q a x = ∑ n ∈ (range (x+1)).filter (fun n => n % q = a % q),
      if n.Coprime wheel then ArithmeticFunction.vonMangoldt n else 0 := by
  obtain ⟨V,hV,hs⟩ := rough_vonMangoldt_split wheel B hB
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' : n ≤ x := by have := mem_range.mp (mem_filter.mp hn).1; omega
  have h := hs n (lt_of_le_of_lt hn' ht)
  rw [short_expansion terms B hB V hV n (hn'.trans_lt hx)] at h
  exact h.symm

theorem wheel_prime_factors : wheel.primeFactors.card = 11 := by decide +kernel

theorem full_mass_bounds (B q a x : ℕ) (hB : 1 ≤ B) (h1 : 1 ≤ x)
    (ht : x < (B+1)*(B+1)) (hx : x < 37^(terms+1)) :
    let ψ := ∑ n ∈ (range (x+1)).filter (fun n => n % q = a % q), ArithmeticFunction.vonMangoldt n
    mass B q a x ≤ ψ ∧ ψ ≤ mass B q a x + 11 * Real.log x := by
  intro ψ
  let F := (range (x+1)).filter (fun n => n % q = a % q)
  let bad := F.filter (fun n => ¬n.Coprime wheel)
  have split : ψ = mass B q a x + ∑ n ∈ bad, ArithmeticFunction.vonMangoldt n := by
    have hbad : (∑ n ∈ bad, ArithmeticFunction.vonMangoldt n) =
        ∑ n ∈ F, if ¬n.Coprime wheel then ArithmeticFunction.vonMangoldt n else 0 := by
      exact Finset.sum_filter _ _
    rw [mass_eq B q a x hB ht hx,hbad]
    change _ = (∑ n ∈ F, if n.Coprime wheel then _ else _) + ∑ n ∈ F, _
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun n _ => by by_cases h : n.Coprime wheel <;> simp [h])
  have nonneg : 0 ≤ ∑ n ∈ bad, ArithmeticFunction.vonMangoldt n :=
    Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have sub : bad ⊆ (range (x+1)).filter (fun n => ¬n.Coprime wheel) := by
    intro n hn
    obtain ⟨hf,hc⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1,hc⟩
  have sup := Finset.sum_le_sum_of_subset_of_nonneg (f:=ArithmeticFunction.vonMangoldt) sub
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have h := Conjectures.Goldbach.FiniteFixedNonunitMangoldt wheel x (by decide) h1
  rw [wheel_prime_factors] at h
  push_cast at h
  exact ⟨by linarith only [split,nonneg],by linarith only [split,sup,h]⟩

end
end Ap105WheelCertificate
end


section
-- Product tuple and polynomial identities adapted from lzauony, Taskc76ab08e32ccf356d2990596.
noncomputable section
namespace Ap105AtomTuples
open Finset Ap105LogSplit Ap105LogShort
open scoped ArithmeticFunction.zeta
noncomputable section

abbrev Atom (B : ℕ) := {a : Fin (B+1) // 1 < a.val ∧ a.val.Coprime wheel}
def value {B : ℕ} (a : Atom B) : ℕ := a.val.val
theorem value_pos {B : ℕ} (a : Atom B) : 0 < value a := Nat.zero_lt_one.trans a.prop.1
abbrev Tuple (B k : ℕ) := Fin k → Atom B
def product {B k : ℕ} (t : Tuple B k) : ℕ := ∏ i, value (t i)
def index {B k : ℕ} (bin : ℕ → ℕ) (t : Tuple B k) : ℕ := ∑ i, bin (value (t i))

def point (m : ℕ+) : AF :=
  ⟨fun n ↦ if (m:ℕ)=n then 1 else 0, by simp [m.property.ne']⟩

private theorem point_mul (m n : ℕ+) : point (m*n) = point m * point n := by
  ext x
  rw [ArithmeticFunction.mul_apply]
  change (if (m:ℕ)*n=x then (1:ℝ) else 0) =
    ∑ p ∈ x.divisorsAntidiagonal, (if (m:ℕ)=p.1 then 1 else 0)*(if (n:ℕ)=p.2 then 1 else 0)
  by_cases h : (m:ℕ)*n=x
  · subst x
    have hm : ((m:ℕ),(n:ℕ)) ∈ ((m:ℕ)*n).divisorsAntidiagonal :=
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,Nat.mul_ne_zero m.property.ne' n.property.ne'⟩
    rw [Finset.sum_eq_single_of_mem _ hm]
    · simp
    · rintro ⟨u,v⟩ _ hne
      by_cases hu : (m:ℕ)=u
      · have hv : (n:ℕ) ≠ v := by rintro rfl; exact hne (by simp [hu])
        simp [hv]
      · simp [hu]
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    rintro ⟨u,v⟩ huv
    have hprod : u*v=x := (Nat.mem_divisorsAntidiagonal.mp huv).1
    by_cases hu : (m:ℕ)=u
    · have hv : (n:ℕ) ≠ v := fun hv ↦ h (by simpa [hu,hv] using hprod)
      simp [hv]
    · simp [hu]

private def pointHom : ℕ+ →* AF where
  toFun := point
  map_one' := by ext n; simp [point, ArithmeticFunction.one_apply, eq_comm]
  map_mul' := point_mul

private def atomPos {B : ℕ} (a : Atom B) : ℕ+ := ⟨value a, value_pos a⟩

private theorem sum_at {ι : Type*} (S : Finset ι) (f : ι → AF) (n : ℕ) :
    (∑ i ∈ S, f i) n = ∑ i ∈ S, (f i) n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => simp [hi,ArithmeticFunction.add_apply,ih]

private theorem atoms_eq (B : ℕ) (hB : 1 ≤ B) :
    atoms B = ∑ a : Atom B, pointHom (atomPos a) := by
  classical
  ext n
  rw [sum_at]
  change (if n ≤ B then if n.Coprime wheel then (ζ:AF) n else 0 else 0) - (1:AF) n =
    ∑ a : Atom B, if value a=n then (1:ℝ) else 0
  by_cases hn : 1 < n ∧ n ≤ B ∧ n.Coprime wheel
  · let a : Atom B := ⟨⟨n,by omega⟩,hn.1,hn.2.2⟩
    rw [Finset.sum_eq_single a]
    · simp [a,value,hn.2.1,hn.2.2,ArithmeticFunction.one_apply,ArithmeticFunction.natCoe_apply,
        ArithmeticFunction.zeta_apply,show n ≠ 1 by omega, show n ≠ 0 by omega]
    · intro b _ hb
      apply if_neg
      intro he
      exact hb (Subtype.ext (Fin.ext he))
    · simp
  · rw [Finset.sum_eq_zero]
    · by_cases h0 : n=0
      · simp [h0]
      by_cases h1 : n=1
      · simp [h1,hB,ArithmeticFunction.one_apply,ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply]
      split_ifs <;> simp_all [ArithmeticFunction.one_apply] <;> omega
    · intro a _
      apply if_neg
      rintro rfl
      exact hn ⟨a.prop.1, by have h := a.val.isLt; unfold value; omega, a.prop.2⟩

theorem power_as_tuples (B k n : ℕ) (hB : 1 ≤ B) :
    (atoms B ^ k) n = ∑ t : Tuple B k, if product t = n then (1:ℝ) else 0 := by
  rw [atoms_eq B hB, Fintype.sum_pow, sum_at]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← map_prod]
  change (if ((∏ i, atomPos (t i) : ℕ+):ℕ) = n then (1:ℝ) else 0) = _
  change (if PNat.coeMonoidHom (∏ i, atomPos (t i)) = n then (1:ℝ) else 0) = _
  rw [map_prod]
  rfl

theorem weighted_power_as_tuples (q B k x c : ℕ) (hB : 1 ≤ B) :
    (∑ n ∈ (Finset.range (x+1)).filter (fun n ↦ n % q=c % q),
      Real.log n * (atoms B^k) n) =
    ∑ t : Tuple B k, if product t ≤ x ∧ product t % q=c % q then Real.log (product t) else 0 := by
  classical
  simp_rw [power_as_tuples _ _ _ hB, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]

end
end Ap105AtomTuples
end

noncomputable section
namespace Ap105BinTransfer
open Finset Ap105AtomTuples
open scoped Polynomial
noncomputable section

abbrev Lanes (q : ℕ) := MonoidAlgebra ℕ (ZMod q)

def binPoly (q B : ℕ) (bin : ℕ → ℕ) : (Lanes q)[X] :=
  ∑ a : Atom B, Polynomial.C (MonoidAlgebra.of ℕ (ZMod q) (value a)) *
    Polynomial.X ^ bin (value a)

def count (q B : ℕ) (bin : ℕ → ℕ) (k c i : ℕ) : ℕ :=
  (((binPoly q B bin ^ k).coeff i).coeff) c

theorem count_tuples (q B : ℕ) (bin : ℕ → ℕ) (k c i : ℕ) :
    count q B bin k c i = ∑ t : Tuple B k,
      if index bin t=i ∧ product t % q = c % q then 1 else 0 := by
  classical
  unfold count binPoly
  have expand := Fintype.sum_pow (fun a : Atom B ↦
    (Polynomial.C (MonoidAlgebra.of ℕ (ZMod q) (value a)) * Polynomial.X ^ bin (value a)
      : (Lanes q)[X])) k
  rw [expand, Polynomial.finsetSum_coeff, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum,
    Polynomial.coeff_C_mul_X_pow, ← map_prod]
  have heq : (∏ j, (value (t j) : ZMod q)) = (product t : ZMod q) := by
    simp [product]
  rw [heq]
  by_cases hi : i=index bin t
  · simp only [show i = ∑ j, bin (value (t j)) from hi, if_pos rfl, index, true_and]
    simp [MonoidAlgebra.of_apply, Finsupp.single_apply, ZMod.natCast_eq_natCast_iff,
      Nat.ModEq,eq_comm]
  · have hn : i ≠ ∑ j, bin (value (t j)) := hi
    simp [hn, Ne.symm hn, index]

theorem weighted_counts (q B : ℕ) (bin : ℕ → ℕ) (k c : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) :
    ∑ i ∈ S, w i * (count q B bin k c i : ℝ) =
      ∑ t : Tuple B k,
        if index bin t ∈ S ∧ product t % q=c % q then w (index bin t) else 0 := by
  classical
  simp_rw [count_tuples, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases hc : product t % q = c % q
  · simp [hc, Finset.sum_ite_eq]
  · simp [hc]

def binGood (B : ℕ) (bin : ℕ → ℕ) : Prop :=
  ∀ a : Atom B, ((bin (value a):ℝ))/131072 ≤ Real.log (value a) ∧
    Real.log (value a) ≤ ((bin (value a):ℝ)+1)/131072

def lowWeight (_k i : ℕ) : ℝ := (i:ℝ)/131072
def highWeight (k i : ℕ) : ℝ := ((i:ℝ)+k)/131072

theorem log_bounds {B : ℕ} {bin : ℕ → ℕ} (good : binGood B bin) {k : ℕ} (t : Tuple B k) :
    lowWeight k (index bin t) ≤ Real.log (product t) ∧
      Real.log (product t) ≤ highWeight k (index bin t) := by
  have hlog : Real.log (product t) = ∑ i, Real.log (value (t i)) := by
    simp only [product, Nat.cast_prod]
    rw [Real.log_prod (fun j _ ↦ Nat.cast_ne_zero.mpr (value_pos (t j)).ne')]
  have lo := Finset.sum_le_sum (s:=univ) (fun i _ ↦ (good (t i)).1)
  have hi := Finset.sum_le_sum (s:=univ) (fun i _ ↦ (good (t i)).2)
  simp only [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at lo hi
  rw [hlog]
  simp only [lowWeight,highWeight,index,Nat.cast_sum]
  constructor <;> linarith

private theorem product_pos {B k : ℕ} (t : Tuple B k) : 0 < product t :=
  Finset.prod_pos fun i _ ↦ value_pos (t i)

theorem weighted_power_bounds {q B k c x j : ℕ} (hB : 1 ≤ B) (hx : 0 < x)
    {bin : ℕ → ℕ} (good : binGood B bin)
    (lo : (j:ℝ)/131072 ≤ Real.log x) (hi : Real.log x < ((j:ℝ)+1)/131072) :
    let mass := ∑ n ∈ (range (x+1)).filter (fun n ↦ n % q=c % q),
      Real.log n * (Ap105LogShort.atoms B^k) n
    (∑ i ∈ (range (j+1)).filter (fun i ↦ i+k≤ j), lowWeight k i * (count q B bin k c i : ℝ)) ≤ mass ∧
    mass ≤ ∑ i ∈ range (j+1), highWeight k i * (count q B bin k c i : ℝ) := by
  classical
  dsimp only
  rw [weighted_power_as_tuples q B k x c hB, weighted_counts, weighted_counts]
  have transfer (t : Tuple B k) : (index bin t+k≤ j → product t≤ x) ∧
      (product t≤ x → index bin t≤ j) := by
    have hh := log_bounds good t
    have hp : (0:ℝ) < product t := by exact_mod_cast product_pos t
    have hx' : (0:ℝ)< x := by exact_mod_cast hx
    constructor
    · intro H
      have hr : (index bin t:ℝ)+k ≤ j := by exact_mod_cast H
      have HL : Real.log (product t) ≤ Real.log x := by
        dsimp [highWeight] at hh; linarith [hh.2]
      exact_mod_cast (Real.log_le_log_iff hp hx').1 HL
    · intro H
      have HL := Real.log_le_log hp (show (product t:ℝ) ≤ x by exact_mod_cast H)
      by_contra! HH
      have hr : (j:ℝ)+1 ≤ index bin t := by exact_mod_cast (show j+1 ≤ index bin t by omega)
      dsimp [lowWeight] at hh
      linarith [hh.1]
  constructor <;> apply Finset.sum_le_sum <;> intro t _
  · simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    by_cases H : index bin t+k≤ j ∧ product t % q=c % q
    · simp [H.1,H.2, show index bin t ≤ j by omega, (transfer t).1 H.1, (log_bounds good t).1]
    · split_ifs <;> first | omega | exact Real.log_nonneg (by exact_mod_cast product_pos t) | simp_all
  · simp only [Finset.mem_range,Nat.lt_succ_iff]
    split_ifs with h h' h'
    · exact (log_bounds good t).2
    · exact (h' ⟨(transfer t).2 h.1,h.2⟩).elim
    · unfold highWeight; positivity
    · rfl

end
end Ap105BinTransfer
end
end


section
-- General form of the periodic wheel-count argument of haor, Taskd62a771143b1a1050296f08b.
namespace Ap105Density
open Finset

noncomputable def points (q w a : ℕ) (t : ℝ) : Finset ℕ :=
  (Icc 1 ⌊t⌋₊).filter (fun n => n.Coprime w ∧ n % q = a)

noncomputable def count (q w a : ℕ) (t : ℝ) := (points q w a t).card

private theorem mem_points {q w a n : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    n ∈ points q w a t ↔ 0 < n ∧ (n : ℝ) ≤ t ∧ n.Coprime w ∧ n % q = a := by
  simp only [points,mem_filter,mem_Icc,Nat.le_floor_iff ht]
  tauto

private theorem split {q w p a b : ℕ} (hp : p.Prime) (hw : p.Coprime w) (hq : p.Coprime q)
    (hb : b < q) (hab : (p*b) % q = a) {t : ℝ} (ht : 0 ≤ t) :
    count q w a t = count q (w*p) a t + count q w b (t/p) := by
  classical
  have pp : (0:ℝ) < p := by exact_mod_cast hp.pos
  have ht' : 0 ≤ t/p := div_nonneg ht pp.le
  have kept : (points q w a t).filter (fun n => ¬p ∣ n) = points q (w*p) a t := by
    ext n
    simp only [mem_filter,mem_points ht,Nat.coprime_mul_iff_right]
    have e : n.Coprime p ↔ ¬p ∣ n := Nat.coprime_comm.trans hp.coprime_iff_not_dvd
    tauto
  have product (m : ℕ) : p*m ∈ points q w a t ↔ m ∈ points q w b (t/p) := by
    have e : (p*m) % q = a ↔ m % q = b := by
      have h : (p*m ≡ p*b [MOD q]) ↔ (m ≡ b [MOD q]) :=
        ⟨Nat.ModEq.cancel_left_of_coprime hq.symm, fun z => z.mul_left p⟩
      change (p*m) % q = (p*b) % q ↔ m % q = b % q at h
      simpa only [hab,Nat.mod_eq_of_lt hb] using h
    rw [mem_points ht,mem_points ht',Nat.cast_mul,Nat.coprime_mul_iff_left,
      le_div_iff₀ pp,mul_comm (m:ℝ) (p:ℝ),e]
    simp [hp.pos]
    exact fun _ _ _ _ => hw
  have removed : (points q w b (t/p)).card = ((points q w a t).filter (fun n => p ∣ n)).card := by
    apply card_bij (fun m _ => p*m)
    · intro m hm; exact mem_filter.mpr ⟨(product m).mpr hm,dvd_mul_right _ _⟩
    · intro m _ n _ e; exact Nat.eq_of_mul_eq_mul_left hp.pos e
    · intro n hn
      obtain ⟨hh,m,rfl⟩ := mem_filter.mp hn
      exact ⟨m,(product m).mp hh,rfl⟩
  unfold count
  rw [← kept,removed,add_comm]
  exact (card_filter_add_card_filter_not (fun n => p ∣ n)).symm

def ErrorBound (q w : ℕ) (ρ E : ℝ) : Prop := ∀ a < q, a.Coprime q → ∀ t : ℝ, 0 ≤ t →
  |(count q w a t:ℝ) - ρ*t| ≤ E

def Invertible (q p : ℕ) : Prop := ∀ a : Fin q, a.val.Coprime q →
  ∃ b : Fin q, b.val.Coprime q ∧ (p*b.val) % q = a.val

instance (q p : ℕ) : Decidable (Invertible q p) := by unfold Invertible; infer_instance

theorem lift {q w p : ℕ} {ρ E : ℝ} (hp : p.Prime) (hw : p.Coprime w) (hq : p.Coprime q)
    (hi : Invertible q p) (prev : ErrorBound q w ρ E) :
    ErrorBound q (w*p) (ρ*(1-1/(p:ℝ))) (2*E) := by
  intro a ha hc t ht
  obtain ⟨b,hb,hab⟩ := hi ⟨a,ha⟩ hc
  have lhs := abs_le.mp (prev a ha hc t ht)
  have rhs := abs_le.mp (prev b.val b.isLt hb (t/p) (div_nonneg ht (Nat.cast_nonneg _)))
  have eq : (count q w a t:ℝ) = (count q (w*p) a t:ℝ) + (count q w b.val (t/p):ℝ) := by
    exact_mod_cast split hp hw hq b.isLt hab ht
  rw [show ρ*(1-1/(p:ℝ))*t = ρ*t-ρ*(t/p) by ring]
  exact abs_le.mpr ⟨by linarith only [eq,lhs.1,rhs.2],by linarith only [eq,lhs.2,rhs.1]⟩

private def hit (q P a n : ℕ) : ℕ := if n % q = a ∧ n.Coprime P then 1 else 0
private def before (q P a n : ℕ) := ∑ i ∈ range n, hit q P a i

private theorem periodic (q P a n : ℕ) (hd : q ∣ P) :
    before q P a (P+n) = before q P a P + before q P a n := by
  have eq (j : ℕ) : hit q P a (P+j) = hit q P a j := by
    have e : (P+j) % q = j % q := by rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,zero_add,Nat.mod_mod]
    have c : (P+j).Coprime P ↔ j.Coprime P := by
      simp [Nat.coprime_iff_gcd_eq_one, Nat.add_comm P j,Nat.gcd_add_self_left]
    simp only [hit,e,c]
  simp only [before,sum_range_add,eq]

private theorem cycles (q P a k r : ℕ) (hd : q ∣ P) :
    before q P a (k*P+r) = k*before q P a P + before q P a r := by
  induction k with
  | zero => simp
  | succ k ih => rw [show (k+1)*P+r = P+(k*P+r) by ring,periodic q P a _ hd,ih]; ring

private theorem count_eq (q P a : ℕ) (hP : 1 < P) (t : ℝ) :
    count q P a t = before q P a (⌊t⌋₊+1) := by
  have eq : (Icc 1 ⌊t⌋₊).filter (fun n => n.Coprime P ∧ n % q = a) =
      (range (⌊t⌋₊+1)).filter (fun n => n % q = a ∧ n.Coprime P) := by
    ext n
    simp only [mem_filter,mem_Icc,mem_range]
    by_cases h0 : n = 0
    · subst n; simp [Nat.ne_of_gt hP]
    · constructor
      · rintro ⟨⟨_,h⟩,c,r⟩; exact ⟨by omega,r,c⟩
      · rintro ⟨h,r,c⟩; exact ⟨⟨by omega,by omega⟩,c,r⟩
  simp only [count,points,eq,card_filter,before,hit]

private def bounds (P T E n v : ℕ) : Prop := P*v ≤ T*n+E ∧ T*(n+1) ≤ P*v+E
private instance (P T E n v : ℕ) : Decidable (bounds P T E n v) := by unfold bounds; infer_instance

private def walk (q P a T E : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, v => decide (v = T)
  | k+1, i, v =>
    let v' := v + hit q P a i
    decide (bounds P T E i v') && walk q P a T E k (i+1) v'

private theorem walk_sound (q P a T E k i : ℕ) (h : walk q P a T E k i (before q P a i)) :
    before q P a (i+k) = T ∧ ∀ j, i ≤ j → j < i+k → bounds P T E j (before q P a (j+1)) := by
  induction k generalizing i with
  | zero => exact ⟨by simpa [walk] using h,by intro j hl hu; omega⟩
  | succ k ih =>
    have step : before q P a (i+1) = before q P a i + hit q P a i := by simp [before,sum_range_succ]
    simp only [walk, Bool.and_eq_true_iff, decide_eq_true_eq, ← step] at h
    obtain ⟨last,all⟩ := ih (i+1) h.2
    refine ⟨by simpa [Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using last,?_⟩
    intro j hl hu
    by_cases e : j=i
    · simpa [e] using h.1
    · exact all j (by omega) (by omega)

def baseCheck (q P T E : ℕ) : Bool := (List.range q).all (fun a =>
  !decide (a.Coprime q) || walk q P a T E P 0 0)

theorem base_sound {q P T E : ℕ} (hP : 1 < P) (hd : q ∣ P) (ok : baseCheck q P T E) :
    ErrorBound q P ((T:ℝ)/P) ((E:ℝ)/P) := by
  intro a ha hc t ht
  have chk := List.all_eq_true.mp ok a (List.mem_range.mpr ha)
  change (!decide (a.Coprime q) || _) = true at chk
  simp [hc] at chk
  have h := walk_sound q P a T E P 0 (by simpa [before] using chk)
  simp only [zero_add] at h
  let m := ⌊t⌋₊
  let k := m/P
  let r := m % P
  have hm : k*P+r=m := Nat.div_add_mod' m P
  have hr : r < P := Nat.mod_lt _ (by omega)
  have ff := h.2 r (Nat.zero_le _) hr
  have he : before q P a (m+1) = k*T+before q P a (r+1) := by
    rw [← hm,Nat.add_assoc,cycles _ _ _ _ _ hd,h.1]
  have bb : P*before q P a (m+1) ≤ T*m+E ∧ T*(m+1) ≤ P*before q P a (m+1)+E := by
    rw [he,← hm]
    obtain ⟨low,high⟩ := ff
    constructor <;> nlinarith only [low,high]
  have hp : (0:ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have b1 : (P:ℝ)*(before q P a (m+1):ℝ) ≤ (T:ℝ)*m+E := by exact_mod_cast bb.1
  have b2 : (T:ℝ)*((m:ℝ)+1) ≤ (P:ℝ)*(before q P a (m+1):ℝ)+E := by exact_mod_cast bb.2
  have tm : (m:ℝ) ≤ t := Nat.floor_le ht
  have mt : t ≤ (m:ℝ)+1 := (Nat.lt_floor_add_one _).le
  rw [count_eq _ _ _ hP]
  change |(before q P a (m+1):ℝ) - _*t| ≤ _
  rw [abs_le]
  constructor <;> (field_simp [hp.ne']; first | nlinarith only [b2,mul_le_mul_of_nonneg_left mt (Nat.cast_nonneg T)] | nlinarith only [b1,mul_le_mul_of_nonneg_left tm (Nat.cast_nonneg T)])

end Ap105Density
end




section
-- Abel summation and finite rearrangement follow lzauony, c76ab08e, and haor, d62a7711.
noncomputable section
namespace Ap105LogAbel
open MeasureTheory Finset intervalIntegral
open scoped Interval
noncomputable section

def count (c : ℕ → ℝ) (t : ℝ) := ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k

theorem weighted (c : ℕ → ℝ) {b u ρ E L : ℝ} (hb : 0 < b) (hu : b ≤ u)
    (hlog : 0 ≤ L+Real.log u)
    (h : ∀ t ∈ Set.Icc b u, |count c t - ρ*t| ≤ E) :
    |(∑ k ∈ Finset.Ioc ⌊b⌋₊ ⌊u⌋₊, (L+Real.log k)*c k) -
      ((L+Real.log u)*ρ*u - (L+Real.log b)*count c b - ρ*(u-b))| ≤
      E*(L+Real.log u+Real.log (u/b)) := by
  have hup : 0 < u := hb.trans_le hu
  have hc : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Icc b u) :=
    continuousOn_id.inv₀ fun t ht => (hb.trans_le ht.1).ne'
  have hi : IntegrableOn (fun t : ℝ => t⁻¹) (Set.Icc b u) volume := hc.integrableOn_Icc
  have hd : deriv (fun t : ℝ => L+Real.log t) = fun t => t⁻¹ := by
    ext t
    simp [Real.deriv_log]
  have abel := sum_mul_eq_sub_sub_integral_mul (f:=fun t : ℝ => L+Real.log t) c hb.le hu
    (fun t ht => ((Real.hasDerivAt_log (hb.trans_le ht.1).ne').const_add L).differentiableAt) (hd ▸ hi)
  rw [hd, ← intervalIntegral.integral_of_le hu] at abel
  change _ = (L+Real.log u)*count c u - (L+Real.log b)*count c b -
    ∫ t in b..u, t⁻¹ * count c t at abel
  have intR : IntervalIntegrable (fun t : ℝ => t⁻¹*count c t) volume b u :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hu).2 (integrableOn_mul_sum_Icc c hb.le hi)
  have intE : IntervalIntegrable (fun t : ℝ => E*t⁻¹) volume b u :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hu).2 hi).const_mul E
  have con : IntervalIntegrable (fun _ : ℝ => ρ) volume b u := intervalIntegrable_const
  have estimates (t : ℝ) (ht : t ∈ Set.Icc b u) :
      ρ-E*t⁻¹ ≤ t⁻¹*count c t ∧ t⁻¹*count c t ≤ ρ+E*t⁻¹ := by
    rcases abs_le.mp (h t ht) with ⟨low,high⟩
    have pos := hb.trans_le ht.1
    have hcanc : t*t⁻¹=1 := mul_inv_cancel₀ pos.ne'
    have hid : ρ*(t*t⁻¹)=ρ := by rw [hcanc,mul_one]
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_right low (inv_nonneg.mpr pos.le), hid]
    · nlinarith only [mul_le_mul_of_nonneg_right high (inv_nonneg.mpr pos.le), hid]
  have ilo := integral_mono_on hu (con.sub intE) intR (fun t ht => (estimates t ht).1)
  have ihi := integral_mono_on hu intR (con.add intE) (fun t ht => (estimates t ht).2)
  have eval : (∫ t in b..u, E*t⁻¹) = E*Real.log (u/b) := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hb hup]
  simp only [intervalIntegral.integral_sub con intE, intervalIntegral.integral_add con intE,
    intervalIntegral.integral_const, smul_eq_mul, eval] at ilo ihi
  rcases abs_le.mp (h u ⟨hu,le_rfl⟩) with ⟨low,high⟩
  rw [abel]
  exact abs_le.mpr ⟨by linarith only [mul_le_mul_of_nonneg_left low hlog, ihi],
    by linarith only [mul_le_mul_of_nonneg_left high hlog, ilo]⟩

end
end Ap105LogAbel
end

noncomputable section
namespace Ap105Long
open Finset Ap105WheelCertificate Ap105LogShort Ap105LogSplit Ap105Density
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

def divs (B x : ℕ) := (Icc 1 (x/B)).filter (fun d => d.Coprime wheel)
def factors (B n : ℕ) := n.divisorsAntidiagonal.filter (fun dm =>
  B < dm.2 ∧ dm.1.Coprime wheel ∧ dm.2.Coprime wheel)

theorem mass_eq (B n : ℕ) : long B n = ∑ dm ∈ factors B n,
    (μ dm.1 : ℝ) * Real.log (dm.1*dm.2 : ℕ) := by
  change ((rough wheel μ * largeFactors (rough wheel ζ) B) n) * Real.log n = _
  rw [ArithmeticFunction.mul_apply, Finset.sum_mul, factors, sum_filter]
  apply sum_congr rfl
  rintro ⟨d,m⟩ h
  obtain ⟨eq,hn⟩ := Nat.mem_divisorsAntidiagonal.mp h
  change d*m=n at eq
  have hm : m ≠ 0 := by intro z; simp [z] at eq; omega
  change (if d.Coprime wheel then (μ d : ℝ) else 0) *
      ((if m.Coprime wheel then ((ζ m : ℕ) : ℝ) else 0) -
       (if m ≤ B then (if m.Coprime wheel then ((ζ m : ℕ) : ℝ) else 0) else 0)) * Real.log n =
    (if B < m ∧ d.Coprime wheel ∧ m.Coprime wheel then (μ d : ℝ) * Real.log (d*m : ℕ) else 0)
  have hz : (ζ m : ℕ) = 1 := by simp [ArithmeticFunction.zeta_apply, hm]
  by_cases hB : m ≤ B
  · simp [hB, Nat.not_lt.mpr hB]
  · by_cases hd : d.Coprime wheel <;> by_cases hc : m.Coprime wheel <;>
      simp [hB, Nat.lt_of_not_ge hB, hd, hc, hz, eq]
    rw [ite_eq_left hc, ite_eq_left hd, ite_eq_left ⟨hd, hc⟩]

def mults (q B x d a : ℕ) := (Ioc B (x/d)).filter (fun m => m.Coprime wheel ∧ (d*m) % q=a)

theorem sum_eq (q B a x : ℕ) (hB : 0 < B) :
    (∑ n ∈ (range (x+1)).filter (fun n => n % q=a), long B n) =
      ∑ d ∈ divs B x, (μ d : ℝ) * ∑ m ∈ mults q B x d a, Real.log (d*m : ℕ) := by
  classical
  let rows := (range (x+1)).filter (fun n => n % q=a)
  let pairs := rows.biUnion (factors B)
  let weight := fun dm : ℕ × ℕ => (μ dm.1 : ℝ) * Real.log (dm.1*dm.2 : ℕ)
  have unique : (↑rows : Set ℕ).PairwiseDisjoint (factors B) := by
    intro n _ k _ hnk
    apply Finset.disjoint_left.mpr
    intro dm hn hk
    exact hnk ((Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp hn).1).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp hk).1).1)
  have fibers (dm : ℕ × ℕ) : dm ∈ pairs ↔ dm.1 ∈ divs B x ∧ dm.2 ∈ mults q B x dm.1 a := by
    obtain ⟨d,m⟩ := dm
    change (d,m) ∈ rows.biUnion (factors B) ↔ _
    simp only [mem_biUnion,rows,mem_filter,mem_range,factors,Nat.mem_divisorsAntidiagonal,
      divs,mults,mem_Icc,mem_Ioc]
    constructor
    · rintro ⟨n, ⟨hx,hr⟩, ⟨prod, hn⟩, hm, hd, hc⟩
      subst n
      have hdpos : 0 < d := Nat.pos_of_ne_zero (fun z => hn (by simp [z]))
      have hdx : d*B ≤ x := (Nat.mul_le_mul_left d hm.le).trans (by omega)
      have hmx : m*d ≤ x := by rw [Nat.mul_comm]; omega
      exact ⟨⟨⟨hdpos,(Nat.le_div_iff_mul_le hB).mpr hdx⟩,hd⟩,
        ⟨⟨hm,(Nat.le_div_iff_mul_le hdpos).mpr hmx⟩,hc,hr⟩⟩
    · rintro ⟨⟨⟨hdp,hdx⟩,hd⟩,⟨⟨hm,hmx⟩,hc,hr⟩⟩
      have pos : 0 < d*m := Nat.mul_pos hdp (by omega)
      have lim := (Nat.le_div_iff_mul_le (show 0< d from hdp)).mp hmx
      rw [Nat.mul_comm] at lim
      exact ⟨d*m, ⟨by omega,hr⟩,⟨rfl,pos.ne'⟩,hm,hd,hc⟩
  calc
    _ = ∑ n ∈ rows, ∑ dm ∈ factors B n, weight dm := by simp_rw [mass_eq]; rfl
    _ = ∑ dm ∈ pairs, weight dm := (sum_biUnion unique).symm
    _ = ∑ d ∈ divs B x, ∑ m ∈ mults q B x d a, weight (d,m) :=
      sum_finset_product pairs (divs B x) (fun d => mults q B x d a) fibers
    _ = _ := by simp only [mul_sum]; rfl


private theorem inverse (q d : ℕ) (hq : 0 < q) (hc : d.Coprime q) : Invertible q d := by
  letI : NeZero q := ⟨hq.ne'⟩
  intro a ha
  let u := (ZMod.unitOfCoprime d hc)⁻¹ * ZMod.unitOfCoprime a.val ha
  refine ⟨⟨(u:ZMod q).val, ZMod.val_lt _⟩,ZMod.val_coe_unit_coprime u,?_⟩
  change (d*(u:ZMod q).val) % q = a.val
  rw [← ZMod.val_natCast, Nat.cast_mul,ZMod.natCast_zmod_val]
  have eu : (d:ZMod q)*(u:ZMod q) = (a.val:ZMod q) := by
    rw [← ZMod.coe_unitOfCoprime d hc,← ZMod.coe_unitOfCoprime a.val ha,← Units.val_mul]
    simp [u]
  rw [eu,ZMod.val_natCast_of_lt a.isLt]

private def indicator (q w a m : ℕ) : ℝ := if m.Coprime w ∧ m % q = a then 1 else 0

private theorem count_indicator {q w a : ℕ} (hw : 1 < w) (t : ℝ) :
    Ap105LogAbel.count (indicator q w a) t = (count q w a t:ℝ) := by
  have sets : ((Finset.Icc 0 ⌊t⌋₊).filter (fun n => n.Coprime w ∧ n % q = a)) =
      (Finset.Icc 1 ⌊t⌋₊).filter (fun n => n.Coprime w ∧ n % q = a) := by
    ext n
    simp only [Finset.mem_filter,Finset.mem_Icc]
    by_cases z : n=0
    · subst n; simp [Nat.ne_of_gt hw]
    · omega
  unfold Ap105LogAbel.count indicator count points
  rw [Finset.sum_boole,sets]

theorem weight_bound {q w a : ℕ} {ρ E b u L : ℝ} (hw : 1 < w) (ha : a < q)
    (hc : a.Coprime q) (den : ErrorBound q w ρ E) (hb : 0 < b) (hu : b ≤ u)
    (hL : 0 ≤ L + Real.log b) :
    |(∑ k ∈ Finset.Ioc ⌊b⌋₊ ⌊u⌋₊,(L+Real.log k)*indicator q w a k) -
        ρ*(u*(L+Real.log u-1)-b*(L+Real.log b-1))| ≤ 2*E*(L+Real.log u) := by
  have up : 0 < u := hb.trans_le hu
  have hmu := Real.log_le_log hb hu
  have estimate := Ap105LogAbel.weighted (indicator q w a) hb hu
    (show 0 ≤ L+Real.log u by linarith only [hL,hmu]) (ρ:=ρ) (E:=E) (fun t ht => by
      rw [count_indicator hw]; exact den a ha hc t (hb.le.trans ht.1))
  rw [count_indicator hw,Real.log_div up.ne' hb.ne'] at estimate
  have eh := abs_le.mp (den a ha hc b hb.le)
  obtain ⟨el,er⟩ := abs_le.mp estimate
  exact abs_le.mpr ⟨by linarith only [el,mul_le_mul_of_nonneg_left eh.2 hL],
    by linarith only [er,mul_le_mul_of_nonneg_left eh.1 hL]⟩

def mainTerm (B x d : ℕ) : ℝ := (x:ℝ)/d*(Real.log x-1) - B*(Real.log ((d:ℝ)*B)-1)

theorem row_bound {q B x d a : ℕ} {ρ E : ℝ} (hq : 0 < q) (hdiv : q ∣ wheel)
    (ha : a < q) (hc : a.Coprime q) (den : ErrorBound q wheel ρ E) (hB : 0 < B)
    (hd : d ∈ divs B x) :
    |(∑ m ∈ mults q B x d a, Real.log (d*m:ℕ)) - ρ*mainTerm B x d| ≤ 2*E*Real.log x := by
  obtain ⟨hI,hcW⟩ := mem_filter.mp hd
  obtain ⟨hdp,hdX⟩ := mem_Icc.mp hI
  have dp : (0:ℝ) < d := by exact_mod_cast hdp
  have bp : (0:ℝ) < B := by exact_mod_cast hB
  have bound : (B:ℝ) ≤ (x:ℝ)/d := by
    apply (le_div_iff₀ dp).mpr
    exact_mod_cast (by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hB).mp hdX : B*d ≤ x)
  have dc := Nat.Coprime.of_dvd_right hdiv hcW
  obtain ⟨r,hr,hmod⟩ := inverse q d hq dc ⟨a,ha⟩ hc
  have congruence (m : ℕ) : (d*m) % q = a ↔ m % q = r.val := by
    have h : (d*m ≡ d*r.val [MOD q]) ↔ (m ≡ r.val [MOD q]) :=
      ⟨Nat.ModEq.cancel_left_of_coprime dc.symm,fun h => h.mul_left d⟩
    change (d*m) % q = (d*r.val) % q ↔ m % q = r.val % q at h
    simpa only [hmod,Nat.mod_eq_of_lt r.isLt] using h
  have logd : 0 ≤ Real.log (d:ℝ) := Real.log_nonneg (by exact_mod_cast hdp)
  have logB : 0 ≤ Real.log (B:ℝ) := Real.log_nonneg (by exact_mod_cast hB)
  have h := weight_bound (w:=wheel) (by decide) r.isLt hr den bp bound (add_nonneg logd logB)
  have hx : (0:ℝ) < x := by
    have := bp.trans_le bound
    exact (div_pos_iff_of_pos_right dp).mp this
  have logX : Real.log (d:ℝ)+Real.log ((x:ℝ)/d) = Real.log (x:ℝ) := by
    rw [Real.log_div hx.ne' dp.ne']; ring
  rw [logX, ← Real.log_mul dp.ne' bp.ne'] at h
  have floorEq : ⌊(x:ℝ)/d⌋₊ = x/d := by rw [Nat.floor_div_natCast,Nat.floor_natCast]
  rw [Nat.floor_natCast,floorEq] at h
  convert h using 2
  apply congrArg (fun z : ℝ => z-ρ*mainTerm B x d)
  unfold mults
  rw [Finset.sum_filter]
  apply sum_congr rfl
  intro m hm
  have hmp : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
  have mp : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmp
  rw [Nat.cast_mul,Real.log_mul dp.ne' mp.ne']
  by_cases hgood : m.Coprime wheel ∧ m % q = r.val <;> simp [indicator,congruence m,hgood]


def nonzeroDivs (B x : ℕ) := (divs B x).filter fun d => μ d ≠ 0

theorem long_estimate {q B x a : ℕ} {ρ E : ℝ} (hq : 0 < q) (hdiv : q ∣ wheel)
    (ha : a < q) (hc : a.Coprime q) (den : ErrorBound q wheel ρ E) (hB : 0 < B)
    (hx : 1 ≤ x) (hE : 0 ≤ E) :
    |(∑ n ∈ (range (x+1)).filter (fun n => n % q = a), long B n) -
      ρ * ∑ d ∈ divs B x, (μ d:ℝ) * mainTerm B x d| ≤
      ((nonzeroDivs B x).card:ℝ) * (2*E*Real.log x) := by
  rw [sum_eq q B a x hB, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have pos : 0 ≤ 2*E*Real.log x := mul_nonneg (mul_nonneg (by norm_num) hE)
    (Real.log_nonneg (by exact_mod_cast hx))
  calc
    _ ≤ ∑ d ∈ divs B x, |(μ d:ℝ) * (∑ m ∈ mults q B x d a,Real.log (d*m:ℕ)) -
        ρ*((μ d:ℝ)*mainTerm B x d)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ divs B x, (if μ d ≠ 0 then (2*E*Real.log x) else 0) := by
      apply sum_le_sum
      intro d hd
      by_cases hz : μ d = 0
      · simp [hz]
      · have hr := row_bound hq hdiv ha hc den hB hd
        rw [if_pos hz,show (μ d:ℝ) * (∑ m ∈ mults q B x d a, Real.log (d*m:ℕ)) -
              ρ*((μ d:ℝ)*mainTerm B x d) = (μ d:ℝ)*((∑ m ∈ mults q B x d a,Real.log (d*m:ℕ)) -
                ρ*mainTerm B x d) by ring, abs_mul]
        have one : |(μ d:ℝ)| ≤ 1 := by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d))
        exact (mul_le_of_le_one_left (abs_nonneg _) one).trans hr
    _ = _ := by rw [← sum_filter,Finset.sum_const,nsmul_eq_mul]; rfl

end Ap105Long
end
end


section
-- Alternating bounds adapted from lzauony, verified module c76ab08e.
noncomputable section
namespace Ap105ShortMass
open Ap105BinTransfer Finset
noncomputable section

def lo (q B : ℕ) (bin : ℕ → ℕ) (k c j : ℕ) : ℝ :=
  ∑ i ∈ (range (j+1)).filter (fun i ↦ i+k ≤ j),
    lowWeight k i * (count q B bin k c i : ℝ)

def hi (q B : ℕ) (bin : ℕ → ℕ) (k c j : ℕ) : ℝ :=
  ∑ i ∈ range (j+1), highWeight k i * (count q B bin k c i : ℝ)

def shortWeight (m : ℕ) : ℝ := (-1:ℝ)^m / (m+1:ℝ)

def bound (upper : Bool) (q B : ℕ) (bin : ℕ → ℕ) (c j : ℕ) : ℝ :=
  ∑ m ∈ range Ap105LogShort.terms, shortWeight m *
    (if upper = decide (0 ≤ shortWeight m) then hi q B bin (m+1) c j else lo q B bin (m+1) c j)

theorem short_mass_bounds {q B c x j : ℕ} (hB : 1 ≤ B) (hx : 0 < x) {bin : ℕ → ℕ}
    (good : binGood B bin)
    (jl : (j:ℝ)/131072 ≤ Real.log x) (jh : Real.log x < ((j:ℝ)+1)/131072) :
    let mass := ∑ n ∈ (range (x+1)).filter (fun n ↦ n % q=c % q), ∑ m ∈ range Ap105LogShort.terms,
      (-1:ℝ)^m/((m:ℝ)+1) * Real.log n * (Ap105LogShort.atoms B^(m+1)) n
    bound false q B bin c j ≤ mass ∧ mass ≤ bound true q B bin c j := by
  dsimp only
  let f := (range (x+1)).filter (fun n ↦ n % q=c % q)
  let v := fun m ↦ ∑ n ∈ f, Real.log n * (Ap105LogShort.atoms B^(m+1)) n
  let sm := fun n : ℕ ↦ ∑ m ∈ range Ap105LogShort.terms,
    (-1:ℝ)^m/((m:ℝ)+1) * Real.log n * (Ap105LogShort.atoms B^(m+1)) n
  have eq : (∑ n ∈ f, sm n) = ∑ m ∈ range Ap105LogShort.terms, shortWeight m * v m := by
    simp only [sm, shortWeight, v, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  change bound false q B bin c j ≤ (∑ n ∈ f, sm n) ∧
    (∑ n ∈ f, sm n) ≤ bound true q B bin c j
  rw [eq]
  have H (m : ℕ) (_hm : m ∈ range Ap105LogShort.terms) :
      lo q B bin (m+1) c j ≤ v m ∧ v m ≤ hi q B bin (m+1) c j :=
    weighted_power_bounds (q:=q) (c:=c) hB hx good jl jh
  constructor <;> apply Finset.sum_le_sum <;> intro m hm
  · by_cases h : 0 ≤ shortWeight m
    · simpa [h] using mul_le_mul_of_nonneg_left (H m hm).1 h
    · simpa [h] using mul_le_mul_of_nonpos_left (H m hm).2 (le_of_not_ge h)
  · by_cases h : 0 ≤ shortWeight m
    · simpa [h] using mul_le_mul_of_nonneg_left (H m hm).2 h
    · simpa [h] using mul_le_mul_of_nonpos_left (H m hm).1 (le_of_not_ge h)

end
end Ap105ShortMass
end

namespace Ap105Node
open Ap105LogShort Ap105WheelCertificate Ap105Long Ap105Density
open Ap105BinTransfer (binGood)
open Finset
open scoped ArithmeticFunction.Moebius

noncomputable def psi (q a x : ℕ) : ℝ :=
  ∑ n ∈ (range (x+1)).filter (fun n => n % q = a % q), ArithmeticFunction.vonMangoldt n

theorem bounds {q B x a j : ℕ} {ρ E : ℝ} (hq : 0 < q) (hdiv : q ∣ wheel)
    (ha : a < q) (hc : a.Coprime q) (den : ErrorBound q wheel ρ E) (hB : 0 < B)
    (hx : 1 ≤ x) (hE : 0 ≤ E) (hprod : x < (B+1)*(B+1)) (hcap : x < 37^(terms+1))
    {bin : ℕ → ℕ} (good : binGood B bin)
    (jl : (j:ℝ)/131072 ≤ Real.log x) (jh : Real.log x < ((j:ℝ)+1)/131072) :
    let center := ρ * ∑ d ∈ divs B x, (μ d:ℝ)*mainTerm B x d
    let err := ((nonzeroDivs B x).card:ℝ)*(2*E*Real.log x)
    Ap105ShortMass.bound false q B bin a j + center - err ≤ psi q a x ∧
      psi q a x ≤ Ap105ShortMass.bound true q B bin a j + center + err + 11*Real.log x := by
  intro center err
  have hb := Ap105ShortMass.short_mass_bounds (q:=q) (c:=a) hB hx good jl jh
  let f := (range (x+1)).filter (fun n => n % q = a)
  have hm := full_mass_bounds B q a x hB hx hprod hcap
  have hmu := long_estimate hq hdiv ha hc den hB hx hE
  have heq : mass B q a x = (∑ n ∈ f,short B n)+(∑ n ∈ f,long B n) := by
    unfold mass f
    rw [Nat.mod_eq_of_lt ha,Finset.sum_add_distrib]
  change mass B q a x ≤ psi q a x ∧ psi q a x ≤ mass B q a x + _ at hm
  rw [heq] at hm
  rw [Nat.mod_eq_of_lt ha] at hb
  change Ap105ShortMass.bound false q B bin a j ≤ ∑ n ∈ f, short B n ∧
    (∑ n ∈ f, short B n) ≤ Ap105ShortMass.bound true q B bin a j at hb
  change |(∑ n ∈ f,long B n)-center| ≤ err at hmu
  obtain ⟨le1,le2⟩ := abs_le.mp hmu
  exact ⟨by linarith only [hm.1,hb.1,le1],by linarith only [hm.2,hb.2,le2]⟩

end Ap105Node
end


section
namespace Ap105ShortInt
open Finset Ap105Boxes Ap105BinTransfer Ap105ShortMass Ap105Edges
noncomputable section

def row (q B k a j : ℕ) : Box :=
  ⟨((∑ i ∈ (range (j+1)).filter (fun i => i+k ≤ j), i*count q B logBin k a i : ℕ):ℤ),
    ((∑ i ∈ range (j+1), (i+k)*count q B logBin k a i : ℕ):ℤ)⟩

private theorem row_endpoints (q B k a j : ℕ) :
    ((row q B k a j).lo:ℝ) = 131072 * lo q B logBin k a j ∧
    ((row q B k a j).hi:ℝ) = 131072 * hi q B logBin k a j := by
  constructor <;> simp only [row,lo,hi,lowWeight,highWeight,Int.cast_natCast,Nat.cast_sum,
    Nat.cast_mul,Nat.cast_add,Int.cast_sum,Int.cast_mul,Int.cast_add,Finset.mul_sum] <;> apply Finset.sum_congr rfl <;> intro i h <;> ring

def coeff (m : ℕ) : ℤ :=
  match m with
  | 0 => 840 | 1 => -420 | 2 => 280 | 3 => -210 | 4 => 168 | 5 => -140 | 6 => 120 | 7 => -105 | _ => 0

def shortBox (q B a j : ℕ) := sum (range Ap105LogShort.terms) (fun m => times (coeff m) (row q B (m+1) a j))

private theorem signed_endpoints {b : Box} {l u : ℝ} (hl : (b.lo:ℝ) = 131072 * l)
    (hu : (b.hi:ℝ) = 131072 * u) {m : ℕ} (hm : m < Ap105LogShort.terms) :
    ((times (coeff m) b).lo:ℝ) = (840*131072)*(shortWeight m *
      (if false = decide (0 ≤ shortWeight m) then u else l)) ∧
    ((times (coeff m) b).hi:ℝ) = (840*131072)*(shortWeight m *
      (if true = decide (0 ≤ shortWeight m) then u else l)) := by
  change m < 8 at hm
  interval_cases m <;> norm_num [coeff,shortWeight,times,hl,hu] <;> constructor <;> ring

theorem endpoints (q B a j : ℕ) :
    ((shortBox q B a j).lo:ℝ) = (840*131072)*bound false q B logBin a j ∧
    ((shortBox q B a j).hi:ℝ) = (840*131072)*bound true q B logBin a j := by
  have pt (m : ℕ) (hm : m ∈ range Ap105LogShort.terms) :=
    signed_endpoints (row_endpoints q B (m+1) a j).1 (row_endpoints q B (m+1) a j).2 (mem_range.mp hm)
  simp only [shortBox,sum,Int.cast_sum,bound,Finset.mul_sum]
  exact ⟨sum_congr rfl (fun m hm => (pt m hm).1),sum_congr rfl (fun m hm => (pt m hm).2)⟩

end
end Ap105ShortInt
end


section
namespace Ap105Coarse
open Finset Ap105AtomTuples Ap105BinTransfer Ap105Edges Ap105ShortInt Ap105Boxes
noncomputable section

def scaleBin (s : ℕ) (b : ℕ → ℕ) (x : ℕ) := b x / s

private theorem span {B k s : ℕ} (hs : 0 < s) (b : ℕ → ℕ) (t : Tuple B k) :
    s*index (scaleBin s b) t ≤ index b t ∧
      index b t + k ≤ s*(index (scaleBin s b) t+k) := by
  have l (i : Fin k) := Nat.mul_div_le (b (value (t i))) s
  have u (i : Fin k) : b (value (t i))+1 ≤ s*(b (value (t i))/s + 1) := by
    rw [Nat.mul_add,Nat.mul_one]
    have z := Nat.div_add_mod (b (value (t i))) s
    have h := Nat.mod_lt (b (value (t i))) hs
    omega
  constructor
  · simpa only [index,scaleBin,Finset.mul_sum] using sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin k))) => l i)
  · simpa only [index,scaleBin,Finset.sum_add_distrib,Finset.card_univ,Fintype.card_fin,
      Finset.sum_const,nsmul_one,Nat.cast_id,← Finset.mul_sum] using
      sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin k))) => u i)

private theorem weights (q B : ℕ) (bin : ℕ → ℕ) (k a : ℕ) (S : Finset ℕ) (w : ℕ → ℕ) :
    ∑ i ∈ S, w i * count q B bin k a i =
      ∑ t : Tuple B k, if index bin t ∈ S ∧ product t % q = a % q then w (index bin t) else 0 := by
  classical
  simp_rw [count_tuples,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases hc : product t % q = a % q
  · simp [hc,Finset.sum_ite_eq]
  · simp [hc]

def lower (q B : ℕ) (bin : ℕ → ℕ) (k a j : ℕ) :=
  ∑ i ∈ (range (j+1)).filter (fun i => i+k ≤ j), i * count q B bin k a i
def upper (q B : ℕ) (bin : ℕ → ℕ) (k a j : ℕ) :=
  ∑ i ∈ range (j+1), (i+k) * count q B bin k a i

theorem lower_bound {s : ℕ} (hs : 0 < s) (q B : ℕ) (b : ℕ → ℕ) (k a j : ℕ) :
    s * lower q B (scaleBin s b) k a (j/s) ≤ lower q B b k a j := by
  classical
  simp only [lower,weights,Finset.mul_sum]
  apply sum_le_sum
  intro t _
  obtain ⟨l,u⟩ := span hs b t
  simp only [mem_filter,mem_range]
  split <;> rename_i h
  · have z : index b t + k ≤ j := u.trans ((Nat.mul_le_mul_left _ h.1.2).trans (Nat.mul_div_le _ _))
    rw [ite_eq_left (show (index b t < j+1 ∧ index b t + k ≤ j) ∧ product t % q = a % q from ⟨⟨by omega,z⟩,h.2⟩)]
    exact l
  · simp

theorem upper_bound {s : ℕ} (hs : 0 < s) (q B : ℕ) (b : ℕ → ℕ) (k a j : ℕ) :
    upper q B b k a j ≤ s * upper q B (scaleBin s b) k a (j/s) := by
  classical
  simp only [upper,weights,Finset.mul_sum]
  apply sum_le_sum
  intro t _
  obtain ⟨l,u⟩ := span hs b t
  simp only [mem_range]
  split <;> rename_i h
  · have z : index (scaleBin s b) t ≤ j/s :=
      (Nat.le_div_iff_mul_le hs).2 ((Nat.mul_comm _ s) ▸ l.trans (Nat.le_of_lt_succ h.1))
    rw [ite_eq_left (show index (scaleBin s b) t < j/s+1 ∧ product t % q=a % q from ⟨by omega,h.2⟩)]
    exact u
  · exact Nat.zero_le _

def row (s q B k a j : ℕ) : Box :=
  ⟨(s*lower q B (scaleBin s logBin) k a (j/s):ℕ),(s*upper q B (scaleBin s logBin) k a (j/s):ℕ)⟩

theorem enclosed {s : ℕ} (hs : 0 < s) (q B k a j : ℕ) :
    (row s q B k a j).lo ≤ (Ap105ShortInt.row q B k a j).lo ∧
    (Ap105ShortInt.row q B k a j).hi ≤ (row s q B k a j).hi := by
  constructor
  · exact Int.ofNat_le.mpr (lower_bound hs q B logBin k a j)
  · exact Int.ofNat_le.mpr (upper_bound hs q B logBin k a j)
end
end Ap105Coarse
end
section
namespace Ap105Center
open Finset Ap105Edges Ap105Boxes Ap105Long
open scoped ArithmeticFunction.Moebius
noncomputable section

abbrev F : ℕ := 281474976710656
abbrev R : ℕ := 131072

def invBox (D : Finset ℕ) := sum D (fun d => reciprocal ((F:ℤ) * μ d) d)
def logBox (D : Finset ℕ) := sum D (fun d => times (μ d) (logarithm d))
def total (D : Finset ℕ) : ℤ := ∑ d ∈ D, μ d

def center (B x : ℕ) : Box :=
  let D := divs B x
  let lx := sub (logarithm x) (point R)
  let lb := sub (logarithm B) (point R)
  sub (times x (posProd lx (invBox D)))
    (times ((B:ℤ)*F) (add (times (total D) lb) (logBox D)))

theorem regroup (B x : ℕ) (bp : 0 < B) :
    ∑ d ∈ divs B x, (μ d : ℝ) * mainTerm B x d =
      (x:ℝ)*(Real.log x-1)*(∑ d ∈ divs B x, (μ d : ℝ)/d) -
      B*((∑ d ∈ divs B x, (μ d : ℝ))*(Real.log B-1) +
        ∑ d ∈ divs B x, (μ d : ℝ)*Real.log d) := by
  let D := divs B x
  change ∑ d ∈ D, _ = _
  calc
    _ = ∑ d ∈ D, ((x:ℝ)*(Real.log x-1)*((μ d:ℝ)/d) -
        B*((μ d:ℝ)*(Real.log B-1)+(μ d:ℝ)*Real.log d)) := by
      apply sum_congr rfl
      intro d hd
      have hp : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
      rw [mainTerm,Real.log_mul (Nat.cast_ne_zero.mpr hp.ne') (Nat.cast_ne_zero.mpr bp.ne')]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]

theorem center_ok {B x : ℕ} (bp : 0 < B) (xp : 3 ≤ x) :
    Contains (center B x) ((F:ℝ)*R*∑ d ∈ divs B x, (μ d : ℝ)*mainTerm B x d) := by
  let D := divs B x
  have positive (d : ℕ) (hd : d ∈ D) : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
  have invH : Contains (invBox D) ((F:ℝ)*∑ d ∈ D, (μ d : ℝ)/d) := by
    have z := sum_ok D (fun d hd => reciprocal_ok ((F:ℤ)*μ d) (positive d hd))
    rw [Finset.mul_sum]
    simpa only [invBox,Int.cast_mul,Int.cast_natCast,mul_div_assoc] using z
  have logH : Contains (logBox D) ((R:ℝ)*∑ d ∈ D, (μ d : ℝ)*Real.log d) := by
    have z := sum_ok D (fun d hd => times_ok (μ d) (log_ok (positive d hd)))
    change Contains (logBox D) _ at z
    rw [Finset.mul_sum]
    convert z using 1
    apply sum_congr rfl
    intro d _
    ring
  have x0 : 0 < x := by omega
  have lx := sub_ok (log_ok x0) (point_ok (R:ℤ))
  have lb := sub_ok (log_ok bp) (point_ok (R:ℤ))
  have ge : 1 ≤ Real.log (x:ℝ) := (Real.le_log_iff_exp_le (Nat.cast_pos.mpr x0)).mpr
    (Real.exp_one_lt_three.le.trans (by exact_mod_cast xp))
  have xx := mul_ok (show 0 ≤ 131072*Real.log (x:ℝ)-((R:ℤ):ℝ) by norm_num; linarith only [ge]) lx invH
  have z := sub_ok (times_ok (x:ℤ) xx)
    (times_ok ((B:ℤ)*F) (add_ok (times_ok (total D) lb) logH))
  change Contains (center B x) _ at z
  rw [regroup B x bp]
  convert z using 1
  unfold total D
  push_cast
  try dsimp only [R]
  ring

end
end Ap105Center
end

section
-- The rank recurrence follows laoshucike, Task9c0912d479414b73ff762172.
namespace Ap105EndpointRank
open Finset Ap105Density
private theorem member {q w a n : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    n ∈ points q w a t ↔ 0 < n ∧ (n : ℝ) ≤ t ∧ n.Coprime w ∧ n % q = a := by
  simp only [points,mem_filter,mem_Icc,Nat.le_floor_iff ht]
  tauto

private theorem splitCount {q w p a b : ℕ} (hp : p.Prime) (hw : p.Coprime w) (hq : p.Coprime q)
    (hb : b < q) (hab : (p*b) % q = a) {t : ℝ} (ht : 0 ≤ t) :
    count q w a t = count q (w*p) a t + count q w b (t/p) := by
  classical
  have pp : (0:ℝ) < p := by exact_mod_cast hp.pos
  have ht' : 0 ≤ t/p := div_nonneg ht pp.le
  have kept : (points q w a t).filter (fun n => ¬p ∣ n) = points q (w*p) a t := by
    ext n
    simp only [mem_filter,member ht,Nat.coprime_mul_iff_right]
    have e : n.Coprime p ↔ ¬p ∣ n := Nat.coprime_comm.trans hp.coprime_iff_not_dvd
    tauto
  have product (m : ℕ) : p*m ∈ points q w a t ↔ m ∈ points q w b (t/p) := by
    have e : (p*m) % q = a ↔ m % q = b := by
      have h : (p*m ≡ p*b [MOD q]) ↔ (m ≡ b [MOD q]) :=
        ⟨Nat.ModEq.cancel_left_of_coprime hq.symm, fun z => z.mul_left p⟩
      change (p*m) % q = (p*b) % q ↔ m % q = b % q at h
      simpa only [hab,Nat.mod_eq_of_lt hb] using h
    rw [member ht,member ht',Nat.cast_mul,Nat.coprime_mul_iff_left,
      le_div_iff₀ pp,mul_comm (m:ℝ) (p:ℝ),e]
    simp [hp.pos]
    exact fun _ _ _ _ => hw
  have removed : (points q w b (t/p)).card = ((points q w a t).filter (fun n => p ∣ n)).card := by
    apply card_bij (fun m _ => p*m)
    · intro m hm; exact mem_filter.mpr ⟨(product m).mpr hm,dvd_mul_right _ _⟩
    · intro m _ n _ e; exact Nat.eq_of_mul_eq_mul_left hp.pos e
    · intro n hn
      obtain ⟨hh,m,rfl⟩ := mem_filter.mp hn
      exact ⟨m,(product m).mp hh,rfl⟩
  unfold count
  rw [← kept,removed,add_comm]
  exact (card_filter_add_card_filter_not (fun n => p ∣ n)).symm


def rank0 (q a n : ℕ) := (n+q-a)/q

def RankCorrect (q w : ℕ) (f : ℕ → ℕ → ℕ) :=
  ∀ a < q, a.Coprime q → ∀ n : ℕ, count q w a n = f a n

theorem initial {q : ℕ} (hq : 1 < q) : RankCorrect q q (rank0 q) := by
  intro a ha hc n
  change ((Icc 1 ⌊(n:ℝ)⌋₊).filter _).card = _
  rw [Nat.floor_natCast]
  have ap : 0 < a := by
    by_contra! h
    have e := Nat.eq_zero_of_le_zero h
    subst a
    have : q = 1 := by simpa using hc
    omega
  unfold rank0
  symm
  calc
    _ = (range ((n+q-a)/q)).card := (card_range _).symm
    _ = _ := by
      apply card_bij (fun j _ => q*j+a)
      · intro j hj
        have jm := mem_range.mp hj
        have le := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mp (show j+1 ≤ (n+q-a)/q by omega)
        have sum : q*j+a ≤ n := by rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm j q] at le; omega
        have rem : (q*j+a) % q = a := by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt ha]
        have cop : (q*j+a).Coprime q := by simpa [Nat.Coprime,Nat.gcd_comm,Nat.gcd_rec (q*j+a) q,rem] using hc
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,sum⟩,cop,rem⟩
      · intro i hi j hj eq
        have h : q*i=q*j := by omega
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) h
      · intro m hm
        obtain ⟨⟨_,h⟩,_,r⟩ := (by simpa only [mem_filter,mem_Icc] using hm : (1 ≤ m ∧ m ≤ n) ∧ m.Coprime q ∧ m % q = a)
        have e := Nat.div_add_mod m q
        rw [r] at e
        refine ⟨m/q,mem_range.mpr ?_,e⟩
        apply Nat.lt_of_succ_le
        apply (Nat.le_div_iff_mul_le (by omega : 0 < q)).2
        rw [Nat.succ_mul,Nat.mul_comm (m/q) q]
        omega

def step (q p z : ℕ) (f : ℕ → ℕ → ℕ) (a n : ℕ) := f a n - f ((a*z) % q) (n/p)

def UnitInv (q p z : ℕ) := ∀ a : Fin q, a.val.Coprime q →
    ((a.val*z) % q).Coprime q ∧ (p*((a.val*z) % q)) % q = a.val

instance (q p z : ℕ) : Decidable (UnitInv q p z) := by unfold UnitInv; infer_instance

theorem extend {q w p z : ℕ} {f : ℕ → ℕ → ℕ} (hq : 0 < q) (hp : p.Prime) (cw : p.Coprime w)
    (cq : p.Coprime q) (hz : UnitInv q p z) (hf : RankCorrect q w f) :
    RankCorrect q (w*p) (step q p z f) := by
  intro a ha hc n
  obtain ⟨c,r⟩ := hz ⟨a,ha⟩ hc
  change ((a*z) % q).Coprime q at c
  change (p*((a*z) % q)) % q = a at r
  have b := Nat.mod_lt (a*z) hq
  have eq := splitCount hp cw cq b r (t:=(n:ℝ)) (by positivity)
  have floors : count q w ((a*z) % q) ((n:ℝ)/p) = count q w ((a*z) % q) ((n/p : ℕ):ℝ) := by
    unfold count points
    rw [Nat.floor_div_natCast,Nat.floor_natCast,Nat.floor_natCast]
  rw [floors,hf a ha hc n,hf _ b c] at eq
  unfold step
  omega

def endpointOK (q n D : ℕ) (f : ℕ → ℕ → ℕ) :=
   (List.range q).all fun a => !decide (a.Coprime q) ||
     decide (200560490130*q.totient*(f a n) ≤ 30656102400*n + 200560490130*q.totient*D ∧
        30656102400*n ≤ 200560490130*q.totient*(f a n) + 200560490130*q.totient*D)

theorem cutoff {q n D : ℕ} {f : ℕ → ℕ → ℕ} (hq : 0 < q)
    (hf : RankCorrect q 200560490130 f) (ok : endpointOK q n D f = true) {a : ℕ} (ha : a < q) (hc : a.Coprime q) :
    |(count q 200560490130 a n : ℝ) - ((30656102400:ℝ)/(200560490130*q.totient))*n| ≤ D := by
  have prop := List.all_eq_true.mp ok a (List.mem_range.mpr ha)
  change (!decide (a.Coprime q) || decide (_ ∧ _)) = true at prop
  have decided := Bool.or_eq_true_iff.mp prop
  have rest := decided.resolve_left (by simp [hc])
  have prop := of_decide_eq_true rest
  let h : ℝ := 200560490130*q.totient
  have z : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hp : 0 < h := by dsimp [h]; positivity
  have l : h*(f a n) ≤ 30656102400*(n:ℝ)+h*D := by dsimp only [h]; exact_mod_cast prop.1
  have u : 30656102400*(n:ℝ) ≤ h*(f a n)+h*D := by dsimp only [h]; exact_mod_cast prop.2
  rw [hf a ha hc n,abs_le]
  change -(D:ℝ) ≤ _ - (30656102400 / h)*n ∧ _ - (30656102400 / h)*n ≤ _
  constructor <;> (field_simp [hp.ne']; first | linarith only [l] | linarith only [u])


end Ap105EndpointRank
end
section
noncomputable section
namespace Ap105SharpLong
open Finset Ap105WheelCertificate Ap105LogShort Ap105LogSplit
open Ap105Density Ap105Long
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

def AtEndpoint (q w : ℕ) (ρ b e : ℝ) := ∀ a < q, a.Coprime q → |(count q w a b:ℝ) - ρ*b| ≤ e
private theorem inverse (q d : ℕ) (hq : 0 < q) (hc : d.Coprime q) : Invertible q d := by
  letI : NeZero q := ⟨hq.ne'⟩
  intro a ha
  let u := (ZMod.unitOfCoprime d hc)⁻¹ * ZMod.unitOfCoprime a.val ha
  refine ⟨⟨(u:ZMod q).val, ZMod.val_lt _⟩,ZMod.val_coe_unit_coprime u,?_⟩
  change (d*(u:ZMod q).val) % q = a.val
  rw [← ZMod.val_natCast, Nat.cast_mul,ZMod.natCast_zmod_val]
  have eu : (d:ZMod q)*(u:ZMod q) = (a.val:ZMod q) := by
    rw [← ZMod.coe_unitOfCoprime d hc,← ZMod.coe_unitOfCoprime a.val ha,← Units.val_mul]
    simp [u]
  rw [eu,ZMod.val_natCast_of_lt a.isLt]

private def indicator (q w a m : ℕ) : ℝ := if m.Coprime w ∧ m % q = a then 1 else 0

private theorem count_indicator {q w a : ℕ} (hw : 1 < w) (t : ℝ) :
    Ap105LogAbel.count (indicator q w a) t = (count q w a t:ℝ) := by
  have sets : ((Finset.Icc 0 ⌊t⌋₊).filter (fun n => n.Coprime w ∧ n % q = a)) =
      (Finset.Icc 1 ⌊t⌋₊).filter (fun n => n.Coprime w ∧ n % q = a) := by
    ext n
    simp only [Finset.mem_filter,Finset.mem_Icc]
    by_cases z : n=0
    · subst n; simp [Nat.ne_of_gt hw]
    · omega
  unfold Ap105LogAbel.count indicator count points
  rw [Finset.sum_boole,sets]


theorem weight {q w a : ℕ} {ρ E b u L E₀ D : ℝ} (hw : 1 < w) (ha : a < q)
    (hc : a.Coprime q) (den : ErrorBound q w ρ E) (ep : AtEndpoint q w ρ b E₀)
    (hE : 0 ≤ E) (he : 0 ≤ E₀) (hD : 4*E+3*E₀ ≤ 3*D)
    (hb : 0 < b) (hu : b ≤ u) (hL : 0 ≤ L + Real.log b) (ratio : 3*Real.log (u/b) ≤ L+Real.log u) :
    |(∑ k ∈ Finset.Ioc ⌊b⌋₊ ⌊u⌋₊,(L+Real.log k)*indicator q w a k) -
        ρ*(u*(L+Real.log u-1)-b*(L+Real.log b-1))| ≤ D*(L+Real.log u) := by
  have hmu := Real.log_le_log hb hu
  have lu : 0 ≤ L+Real.log u := by linarith only [hmu,hL]
  have h := Ap105LogAbel.weighted (indicator q w a) hb hu lu (ρ:=ρ) (E:=E) (fun t ht => by
    rw [count_indicator hw]; exact den a ha hc t (hb.le.trans ht.1))
  rw [count_indicator hw] at h
  obtain ⟨el,er⟩ := abs_le.mp h
  obtain ⟨bl,br⟩ := abs_le.mp (ep a ha hc)
  have budget : E*(L+Real.log u+Real.log (u/b))+E₀*(L+Real.log b) ≤ D*(L+Real.log u) := by
    nlinarith only [mul_le_mul_of_nonneg_left ratio hE,mul_le_mul_of_nonneg_left hmu he,
      mul_le_mul_of_nonneg_right hD lu]
  exact abs_le.mpr ⟨by linarith only [el,mul_le_mul_of_nonneg_left br hL,budget],
    by linarith only [er,mul_le_mul_of_nonneg_left bl hL,budget]⟩

theorem ratio_small {B x d : ℕ} (bp : 0 < B) (dp : 0 < d) (xp : 0 < x) (power : x^2 ≤ B^3) :
    3*Real.log (((x:ℝ)/d)/B) ≤ Real.log d+Real.log ((x:ℝ)/d) := by
  have hpow : (x:ℝ)^2 ≤ (B:ℝ)^3 := by exact_mod_cast power
  have xr := (Nat.cast_pos.mpr xp : (0:ℝ) < x)
  have dr := (Nat.cast_pos.mpr dp : (0:ℝ) < d)
  have br := (Nat.cast_pos.mpr bp : (0:ℝ) < B)
  have logPow := Real.log_le_log (pow_pos xr 2) hpow
  have ld : 0 ≤ Real.log (d:ℝ) := Real.log_nonneg (by exact_mod_cast dp)
  rw [Real.log_pow,Real.log_pow] at logPow
  rw [Real.log_div (div_pos xr dr).ne' br.ne',Real.log_div xr.ne' dr.ne']
  norm_num at logPow
  linarith only [ld,logPow]

theorem row {q B x d a : ℕ} {ρ E E₀ D : ℝ} (hq : 0 < q) (hdiv : q ∣ wheel)
    (ha : a < q) (hc : a.Coprime q) (den : ErrorBound q wheel ρ E) (hB : 0 < B)
    (ep : AtEndpoint q wheel ρ B E₀) (hE : 0 ≤ E) (he : 0 ≤ E₀) (hD : 4*E+3*E₀ ≤ 3*D)
    (xp : 0 < x) (power : x^2 ≤ B^3) (hd : d ∈ divs B x) :
    |(∑ m ∈ mults q B x d a, Real.log (d*m:ℕ)) - ρ*mainTerm B x d| ≤ D*Real.log x := by
  obtain ⟨hI,hcW⟩ := mem_filter.mp hd
  obtain ⟨hdp,hdX⟩ := mem_Icc.mp hI
  have dp : (0:ℝ) < d := by exact_mod_cast hdp
  have bp : (0:ℝ) < B := by exact_mod_cast hB
  have bound : (B:ℝ) ≤ (x:ℝ)/d := by
    apply (le_div_iff₀ dp).mpr
    exact_mod_cast (by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hB).mp hdX : B*d ≤ x)
  have dc := Nat.Coprime.of_dvd_right hdiv hcW
  obtain ⟨r,hr,hmod⟩ := inverse q d hq dc ⟨a,ha⟩ hc
  have congruence (m : ℕ) : (d*m) % q = a ↔ m % q = r.val := by
    have h : (d*m ≡ d*r.val [MOD q]) ↔ (m ≡ r.val [MOD q]) :=
      ⟨Nat.ModEq.cancel_left_of_coprime dc.symm,fun h => h.mul_left d⟩
    change (d*m) % q = (d*r.val) % q ↔ m % q = r.val % q at h
    simpa only [hmod,Nat.mod_eq_of_lt r.isLt] using h
  have logd : 0 ≤ Real.log (d:ℝ) := Real.log_nonneg (by exact_mod_cast hdp)
  have logB : 0 ≤ Real.log (B:ℝ) := Real.log_nonneg (by exact_mod_cast hB)
  have h := weight (w:=wheel) (by decide) r.isLt hr den ep hE he hD bp bound (add_nonneg logd logB) (ratio_small hB hdp xp power)
  have hx : (0:ℝ) < x := by
    have := bp.trans_le bound
    exact (div_pos_iff_of_pos_right dp).mp this
  have logX : Real.log (d:ℝ)+Real.log ((x:ℝ)/d) = Real.log (x:ℝ) := by
    rw [Real.log_div hx.ne' dp.ne']; ring
  rw [logX, ← Real.log_mul dp.ne' bp.ne'] at h
  have floorEq : ⌊(x:ℝ)/d⌋₊ = x/d := by rw [Nat.floor_div_natCast,Nat.floor_natCast]
  rw [Nat.floor_natCast,floorEq] at h
  convert h using 2
  apply congrArg (fun z : ℝ => z-ρ*mainTerm B x d)
  unfold mults
  rw [Finset.sum_filter]
  apply sum_congr rfl
  intro m hm
  have hmp : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
  have mp : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmp
  rw [Nat.cast_mul,Real.log_mul dp.ne' mp.ne']
  by_cases hgood : m.Coprime wheel ∧ m % q = r.val <;> simp [indicator,congruence m,hgood]


theorem total {q B x a : ℕ} {ρ E E₀ D : ℝ} (hq : 0 < q) (hdiv : q ∣ wheel)
    (ha : a < q) (hc : a.Coprime q) (den : ErrorBound q wheel ρ E) (hB : 0 < B)
    (hx : 1 ≤ x) (hE : 0 ≤ E) (ep : AtEndpoint q wheel ρ B E₀) (he : 0 ≤ E₀)
    (hD : 4*E+3*E₀ ≤ 3*D) (power : x^2 ≤ B^3) :
    |(∑ n ∈ (range (x+1)).filter (fun n => n % q = a), long B n) -
      ρ * ∑ d ∈ divs B x, (μ d:ℝ) * mainTerm B x d| ≤
      ((nonzeroDivs B x).card:ℝ) * (D*Real.log x) := by
  rw [sum_eq q B a x hB, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have pos : 0 ≤ D*Real.log x := mul_nonneg (by linarith only [he,hE,hD])
    (Real.log_nonneg (by exact_mod_cast hx))
  calc
    _ ≤ ∑ d ∈ divs B x, |(μ d:ℝ) * (∑ m ∈ mults q B x d a,Real.log (d*m:ℕ)) -
        ρ*((μ d:ℝ)*mainTerm B x d)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ divs B x, (if μ d ≠ 0 then (D*Real.log x) else 0) := by
      apply sum_le_sum
      intro d hd
      by_cases hz : μ d = 0
      · simp [hz]
      · have hr := row hq hdiv ha hc den hB ep hE he hD hx power hd
        rw [if_pos hz,show (μ d:ℝ) * (∑ m ∈ mults q B x d a, Real.log (d*m:ℕ)) -
              ρ*((μ d:ℝ)*mainTerm B x d) = (μ d:ℝ)*((∑ m ∈ mults q B x d a,Real.log (d*m:ℕ)) -
                ρ*mainTerm B x d) by ring, abs_mul]
        have one : |(μ d:ℝ)| ≤ 1 := by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d))
        exact (mul_le_of_le_one_left (abs_nonneg _) one).trans hr
    _ = _ := by rw [← sum_filter,Finset.sum_const,nsmul_eq_mul]; rfl

end Ap105SharpLong
end
end


section
namespace Ap105SparsePeriod
open Finset Ap105EndpointRank Ap105Density

private def hit (q P a n : ℕ) : ℕ := if n % q = a ∧ n.Coprime P then 1 else 0
private def before (q P a n : ℕ) := ∑ i ∈ range n, hit q P a i

private theorem periodic (q P a n : ℕ) (hd : q ∣ P) :
    before q P a (P+n) = before q P a P + before q P a n := by
  have eq (j : ℕ) : hit q P a (P+j) = hit q P a j := by
    have e : (P+j) % q = j % q := by rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,zero_add,Nat.mod_mod]
    have c : (P+j).Coprime P ↔ j.Coprime P := by
      simp [Nat.coprime_iff_gcd_eq_one, Nat.add_comm P j,Nat.gcd_add_self_left]
    simp only [hit,e,c]
  simp only [before,sum_range_add,eq]

private theorem cycles (q P a k r : ℕ) (hd : q ∣ P) :
    before q P a (k*P+r) = k*before q P a P + before q P a r := by
  induction k with
  | zero => simp
  | succ k ih => rw [show (k+1)*P+r = P+(k*P+r) by ring,periodic q P a _ hd,ih]; ring

private theorem count_eq (q P a : ℕ) (hP : 1 < P) (t : ℝ) :
    count q P a t = before q P a (⌊t⌋₊+1) := by
  have eq : (Icc 1 ⌊t⌋₊).filter (fun n => n.Coprime P ∧ n % q = a) =
      (range (⌊t⌋₊+1)).filter (fun n => n % q = a ∧ n.Coprime P) := by
    ext n
    simp only [mem_filter,mem_Icc,mem_range]
    by_cases h0 : n = 0
    · subst n; simp [Nat.ne_of_gt hP]
    · constructor
      · rintro ⟨⟨_,h⟩,c,r⟩; exact ⟨by omega,r,c⟩
      · rintro ⟨h,r,c⟩; exact ⟨⟨by omega,by omega⟩,c,r⟩
  simp only [count,points,eq,card_filter,before,hit]


def pairOK (P T E lo hi v w : ℕ) :=
  decide (P*w ≤ T*lo+E ∧ T*(hi+1) ≤ P*v+E)

def rowOK (q P a T E j : ℕ) (f : ℕ → ℕ → ℕ) :=
  let l := q*j
  let m := l+a
  let h := l+q-1
  pairOK P T E l (m-1) (f a l) (f a (m-1)) &&
    pairOK P T E m h (f a m) (f a h)

def test (q P T E : ℕ) (f : ℕ → ℕ → ℕ) :=
  (List.range q).all fun a => !decide (a.Coprime q) ||
    (decide (f a (P-1) = T) && (List.range (P/q)).all (fun j => rowOK q P a T E j f))

private theorem mono {q P : ℕ} {f : ℕ → ℕ → ℕ} (hf : RankCorrect q P f)
    {a : ℕ} (ha : a < q) (hc : a.Coprime q) : Monotone (f a) := by
  intro i j hij
  rw [← hf a ha hc i,← hf a ha hc j]
  apply card_le_card
  apply filter_subset_filter
  simp only [Nat.floor_natCast]
  exact Icc_subset_Icc_right hij

private theorem pair_sound {P T E l h n : ℕ} {f : ℕ → ℕ} (mon : Monotone f)
    (le : l ≤ n) (ge : n ≤ h) (ok : pairOK P T E l h (f l) (f h) = true) :
    P*f n ≤ T*n+E ∧ T*(n+1) ≤ P*f n+E := by
  have p := of_decide_eq_true ok
  exact ⟨(Nat.mul_le_mul_left _ (mon ge)).trans <| p.1.trans (by gcongr),
    (Nat.mul_le_mul_left T (Nat.succ_le_succ ge)).trans <| p.2.trans (by gcongr; exact mon le)⟩

theorem sound {q P T E : ℕ} {f : ℕ → ℕ → ℕ} (hq : 1 < q) (hP : 1 < P) (hd : q ∣ P)
    (hf : RankCorrect q P f) (ok : test q P T E f = true) :
    ErrorBound q P ((T:ℝ)/P) ((E:ℝ)/P) := by
  intro a ha hc t ht
  have z := List.all_eq_true.mp ok a (List.mem_range.mpr ha)
  change (!decide (a.Coprime q) || (_ && _)) = true at z
  have z' := Bool.and_eq_true_iff.mp <| (Bool.or_eq_true_iff.mp z).resolve_left (by simp [hc])
  have last := of_decide_eq_true z'.1
  have pos : 0 < a := by
    by_contra! g
    have eq := Nat.eq_zero_of_le_zero g
    subst a
    have : q = 1 := by simpa using hc
    omega
  have nr (n : ℕ) : before q P a (n+1) = f a n := by
    simpa only [count_eq q P a hP,Nat.floor_natCast] using hf a ha hc n
  have period : before q P a P = T := by
    have en := nr (P-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ P)] at en
    exact en.trans last
  let m := ⌊t⌋₊
  let k := m/P
  let r := m % P
  have hm : k*P+r=m := Nat.div_add_mod' m P
  have hr : r < P := Nat.mod_lt _ (by omega)
  have he : before q P a (m+1) = k*T + f a r := by
    rw [← hm,Nat.add_assoc,cycles _ _ _ _ _ hd,period,nr]
  have hmid := Nat.div_add_mod r q
  have hrem := Nat.mod_lt r (by omega : 0 < q)
  have jlim : r/q < P/q := (Nat.div_lt_iff_lt_mul (by omega : 0 < q)).2 (by
    simpa only [Nat.div_mul_cancel hd] using hr)
  have two := Bool.and_eq_true_iff.mp (List.all_eq_true.mp z'.2 (r/q) (List.mem_range.mpr jlim))
  have edges : P*f a r ≤ T*r+E ∧ T*(r+1) ≤ P*f a r+E := by
    by_cases h : r % q < a
    · exact pair_sound (mono hf ha hc) (by omega) (by omega) two.1
    · exact pair_sound (mono hf ha hc) (by omega) (by omega) two.2
  have bb : P*before q P a (m+1) ≤ T*m+E ∧ T*(m+1) ≤ P*before q P a (m+1)+E := by
    rw [he,← hm]
    obtain ⟨low,high⟩ := edges
    constructor <;> nlinarith only [low,high]
  have hp : (0:ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have b1 : (P:ℝ)*(before q P a (m+1):ℝ) ≤ (T:ℝ)*m+E := by exact_mod_cast bb.1
  have b2 : (T:ℝ)*((m:ℝ)+1) ≤ (P:ℝ)*(before q P a (m+1):ℝ)+E := by exact_mod_cast bb.2
  have tm : (m:ℝ) ≤ t := Nat.floor_le ht
  have mt : t ≤ (m:ℝ)+1 := (Nat.lt_floor_add_one _).le
  rw [count_eq _ _ _ hP]
  change |(before q P a (m+1):ℝ) - _*t| ≤ _
  rw [abs_le]
  constructor <;> (field_simp [hp.ne']; first | nlinarith only [b2,mul_le_mul_of_nonneg_left mt (Nat.cast_nonneg T)] | nlinarith only [b1,mul_le_mul_of_nonneg_left tm (Nat.cast_nonneg T)])


end Ap105SparsePeriod
end


section
namespace Ap105SparseScan
open Finset Ap105EndpointRank Ap105Density Ap105SparsePeriod

def apCount (q P a j : ℕ) := ((range j).filter fun i => (q*i+a).Coprime P).card

theorem ap_correct {q P : ℕ} (hq : 1 < q) :
    RankCorrect q P (fun a n => apCount q P a (rank0 q a n)) := by
  intro a ha hc n
  have hq0 : 0 < q := by omega
  have ap : 0 < a := by
    by_contra! h
    have e := Nat.eq_zero_of_le_zero h
    subst a
    have : q = 1 := by simpa using hc
    omega
  change ((Icc 1 ⌊(n:ℝ)⌋₊).filter _).card = _
  rw [Nat.floor_natCast]
  unfold apCount rank0
  symm
  apply card_bij (fun j _ => q*j+a)
  · intro j hj
    obtain ⟨hh,cp⟩ := mem_filter.mp hj
    have jm := mem_range.mp hh
    have le := (Nat.le_div_iff_mul_le hq0).mp (show j+1 ≤ (n+q-a)/q by omega)
    have sum : q*j+a ≤ n := by rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm j q] at le; omega
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,sum⟩,cp,by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt ha]⟩
  · intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_left hq0 (show q*i=q*j by omega)
  · intro m hm
    obtain ⟨⟨_,h⟩,cp,r⟩ := (by simpa only [mem_filter,mem_Icc] using hm : (1 ≤ m ∧ m ≤ n) ∧ m.Coprime P ∧ m % q = a)
    have e := Nat.div_add_mod m q
    rw [r] at e
    refine ⟨m/q,mem_filter.mpr ⟨mem_range.mpr ?_, e.symm ▸ cp⟩,e⟩
    apply Nat.lt_of_succ_le
    apply (Nat.le_div_iff_mul_le hq0).2
    rw [Nat.succ_mul,Nat.mul_comm (m/q) q]
    omega

private theorem indices {q a : ℕ} (ap : 0 < a) (ha : a < q) (j : ℕ) :
    rank0 q a (q*j) = j ∧ rank0 q a (q*j+a-1) = j ∧
    rank0 q a (q*j+a) = j+1 ∧ rank0 q a (q*j+q-1) = j+1 := by
  have qp : 0 < q := by omega
  have md (u : ℕ) (hu : u < q) : (q*j+u)/q = j := by
    rw [Nat.mul_add_div qp,Nat.div_eq_of_lt hu,Nat.add_zero]
  have nx (u : ℕ) (hu : u < q) : (q*j+q+u)/q = j+1 := by
    rw [show q*j+q+u = q*(j+1)+u by ring,Nat.mul_add_div qp,Nat.div_eq_of_lt hu,Nat.add_zero]
  unfold rank0
  exact ⟨by rw [show q*j+q-a = q*j+(q-a) by omega]; exact md _ (by omega),
    by rw [show q*j+a-1+q-a = q*j+(q-1) by omega]; exact md _ (by omega),
    by rw [show q*j+a+q-a = q*j+q+0 by omega]; exact nx _ qp,
    by rw [show q*j+q-1+q-a = q*j+q+(q-1-a) by omega]; exact nx _ (by omega)⟩

def delta (q P a j : ℕ) := if (q*j+a).Coprime P then 1 else 0

theorem step_ap (q P a j : ℕ) : apCount q P a (j+1) = apCount q P a j + delta q P a j := by
  simp only [apCount,delta,Finset.range_add_one,Finset.filter_insert]
  split_ifs
  · apply Finset.card_insert_of_notMem
    exact fun h => Finset.notMem_range_self (Finset.mem_filter.mp h).1
  · rfl

def row (q P a T E j v w : ℕ) :=
  let l := q*j
  let m := l+a
  pairOK P T E l (m-1) v v && pairOK P T E m (l+q-1) w w

private theorem fast_eq {q P a : ℕ} {f : ℕ → ℕ → ℕ} (hq : 1 < q) (ha : a < q)
    (ap : 0 < a) (hc : a.Coprime q) (hf : RankCorrect q P f) (T E j : ℕ) :
    row q P a T E j (apCount q P a j) (apCount q P a (j+1)) = rowOK q P a T E j f := by
  have repr (n : ℕ) : f a n = apCount q P a (rank0 q a n) :=
    (hf a ha hc n).symm.trans (ap_correct hq _ ha hc n)
  rcases indices ap ha j with ⟨h1,h2,h3,h4⟩
  simp only [row,rowOK,repr,h1,h2,h3,h4]

def scan (q P a T E : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,_,_ => true
  | k+1,j,v =>
    let w := v + delta q P a j
    row q P a T E j v w && scan q P a T E k (j+1) w

theorem scan_ok {q P a T E : ℕ} {f : ℕ → ℕ → ℕ} (hq : 1 < q)
    (ha : a < q) (ap : 0 < a) (hc : a.Coprime q) (hf : RankCorrect q P f) (k j : ℕ)
    (ok : scan q P a T E k j (apCount q P a j) = true) :
    ∀ i < k, rowOK q P a T E (j+i) f = true := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rw [scan,← step_ap] at ok
    obtain ⟨now,later⟩ := Bool.and_eq_true_iff.mp ok
    intro i hi
    cases i with
    | zero => simpa only [Nat.add_zero,← fast_eq hq ha ap hc hf] using now
    | succ n =>
      simpa only [Nat.add_assoc,Nat.add_comm 1 n] using ih (j+1) later n (by omega)

def run (q P T E : ℕ) (f : ℕ → ℕ → ℕ) :=
  (List.range q).all fun a => !decide (a.Coprime q) ||
    (decide (f a (P-1) = T) &&
      (List.range (P/q/32+1)).all (fun b =>
        scan q P a T E (min 32 (P/q-32*b)) (32*b) (f a (q*(32*b)))))

theorem run_ok {q P T E : ℕ} {f : ℕ → ℕ → ℕ} (hq : 1 < q) (hf : RankCorrect q P f)
    (ok : run q P T E f = true) : test q P T E f = true := by
  apply List.all_eq_true.mpr
  intro a ia
  have ha := List.mem_range.mp ia
  have h := List.all_eq_true.mp ok a ia
  change (!decide (a.Coprime q) || (_ && _)) = true at h ⊢
  by_cases hc : a.Coprime q
  · have p := Bool.and_eq_true_iff.mp ((Bool.or_eq_true_iff.mp h).resolve_left (by simp [hc]))
    apply Bool.or_eq_true_iff.mpr ∘ Or.inr ∘ Bool.and_eq_true_iff.mpr
    refine ⟨p.1,List.all_eq_true.mpr ?_⟩
    intro j hj
    have hlim := List.mem_range.mp hj
    let b := j/32
    have jp := Nat.div_add_mod j 32
    have jr := Nat.mod_lt j (by decide : 0 < 32)
    have ib : b < P/q/32+1 := by dsimp [b]; omega
    have sa := List.all_eq_true.mp p.2 b (List.mem_range.mpr ib)
    have ap : 0 < a := by
      by_contra! hh
      have e := Nat.eq_zero_of_le_zero hh
      subst a
      have : q = 1 := by simpa using hc
      omega
    have init := (hf a ha hc (q*(32*b))).symm.trans (ap_correct hq _ ha hc _)
    change f a (q*(32*b)) = apCount q P a (rank0 q a (q*(32*b))) at init
    rw [(indices ap ha (32*b)).1] at init
    rw [init] at sa
    have ans := scan_ok hq ha ap hc hf _ _ sa (j % 32) (by dsimp [b]; omega)
    simpa only [b,Nat.div_add_mod] using ans
  · exact Bool.or_eq_true_iff.mpr (Or.inl (by simp [hc]))
end Ap105SparseScan
end


section
namespace Ap105Registers
open Finset Ap105Edges Ap105Boxes Ap105Center
open Ap105Long Ap105LogShort
open scoped ArithmeticFunction.Moebius

structure Reg where
  il : ℤ
  iu : ℤ
  mass : ℤ
  ll : ℤ
  lu : ℤ
  nz : ℕ
deriving DecidableEq

def empty : Reg := ⟨0,0,0,0,0,0⟩
def moeb (d : ℕ) : ℤ := if d.Coprime wheel then μ d else 0
def update (s : Reg) (m : ℤ) (j d : ℕ) : Reg :=
  let inv := reciprocal ((F:ℤ)*m) d
  let b := times m ⟨j,(j:ℤ)+1⟩
  ⟨s.il+inv.lo,s.iu+inv.hi,s.mass+m,s.ll+b.lo,s.lu+b.hi,s.nz+(if m=0 then 0 else 1)⟩

theorem no_change (s : Reg) (j d : ℕ) : update s 0 j d=s := by
  cases s
  simp [update,reciprocal,times]

noncomputable def record : ℕ → Reg
  | 0 => empty
  | n+1 => update (record n) (moeb (n+1)) (logBin (n+1)) (n+1)

def dividers (n : ℕ) := (Icc 1 n).filter (fun d => d.Coprime wheel)

noncomputable def refState (D : Finset ℕ) : Reg :=
  ⟨(invBox D).lo,(invBox D).hi,total D,(logBox D).lo,(logBox D).hi,(D.filter fun d=>μ d≠0).card⟩

private theorem addTerm {d : ℕ} {D : Finset ℕ} (fresh : d∉D) :
    refState (insert d D) = update (refState D) (μ d) (logBin d) d := by
  have nz : d ∉ D.filter (fun e => μ e≠0) := by simp [fresh]
  by_cases active : μ d=0
  · simp [refState,update,logarithm,invBox,logBox,total,sum,fresh,filter_insert,active,
      reciprocal,times,add_comm]
  · simp [refState,update,logarithm,invBox,logBox,total,sum,fresh,filter_insert,active,nz,add_comm]

theorem record_eq (n : ℕ) : record n=refState (dividers n) := by
  induction n with
  | zero => simp [record,empty,refState,dividers,invBox,logBox,total,sum]
  | succ n ih =>
    have upto : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext d; simp only [mem_Icc,mem_insert]; omega
    have fresh : n+1∉dividers n := by simp [dividers]
    rw [record,ih]
    by_cases cop : (n+1).Coprime wheel
    · have changeD : dividers (n+1)=insert (n+1) (dividers n) := by
        simp [dividers,upto,filter_insert,cop]
      rw [changeD,addTerm fresh,moeb,ite_eq_left cop]
    · have changeD : dividers (n+1)=dividers n := by simp [dividers,upto,filter_insert,cop]
      rw [changeD,moeb,ite_eq_right cop,no_change]

def centerUse (B x j jb : ℕ) (s : Reg) : Box :=
  let lx := sub ⟨j,(j:ℤ)+1⟩ (point R)
  let lb := sub ⟨jb,(jb:ℤ)+1⟩ (point R)
  sub (times x (posProd lx ⟨s.il,s.iu⟩))
    (times ((B:ℤ)*F) (add (times s.mass lb) ⟨s.ll,s.lu⟩))

theorem center_use (B x : ℕ) : centerUse B x (logBin x) (logBin B) (record (x/B)) = center B x := by
  rw [record_eq]
  rfl

theorem nz_use (B x : ℕ) : (record (x/B)).nz = (nonzeroDivs B x).card := by
  rw [record_eq]; rfl

/-- certified edge of bin j, computed from the interval enclosure of exp(j/131072) -/
def edgeAt (j : ℕ) : ℕ := up (atIndex j).1

def binOK (j d : ℕ) : Bool :=
  exactEdge (atIndex j) && exactEdge (atIndex (j+1)) && decide (edgeAt j ≤ d ∧ d < edgeAt (j+1))

theorem bin_of_ok {j d : ℕ} (ok : binOK j d = true) (hd : 0 < d) : logBin d = j := by
  simp only [binOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨e1,e2⟩,lo,hi⟩ := ok
  have a := (index_le (atIndex_covers j) e1 hd).mpr lo
  have b : ¬ j+1 ≤ logBin d := fun h => (Nat.not_le_of_lt hi) ((index_le (atIndex_covers (j+1)) e2 hd).mp h)
  omega

def stepOK (data : ℕ → Reg) (logs : ℕ → ℕ) (d : ℕ) : Bool :=
  let m := moeb d
  if m=0 then decide (data d=data (d-1))
  else binOK (logs d) d && decide (data d = update (data (d-1)) m (logs d) d)

theorem step_ok {data : ℕ→Reg} {logs : ℕ→ℕ} {n : ℕ} (ok : stepOK data logs (n+1)=true)
    (prev : data n=record n) : data (n+1)=record (n+1) := by
  let d := n+1
  by_cases hz : moeb d=0
  · have eq : data d=data n := by simpa only [stepOK,hz,ite_true,Nat.add_sub_cancel,decide_eq_true_eq,d] using ok
    rw [record,show moeb (n+1)=0 from hz,no_change,← prev]; exact eq
  · change stepOK data logs d=true at ok
    simp only [stepOK,hz,ite_false,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨bin,eq⟩ := ok
    have j : logBin d = logs d := bin_of_ok bin (Nat.succ_pos _)
    change data d = update (record n) (moeb d) (logBin d) d
    simpa only [d,Nat.add_sub_cancel,prev,j] using eq

def Valid (data : ℕ → Reg) (logs : ℕ → ℕ) (f len : ℕ) : Prop :=
  ∀ (i : ℕ), (f ≤ i) → (i < f + len) → stepOK data logs (i+1) = true

def batch (data : ℕ → Reg) (logs : ℕ → ℕ) (f len : ℕ) :=
  (List.range len).all fun i => stepOK data logs (f+i+1)

theorem checked {data : ℕ → Reg} {logs : ℕ → ℕ} {f len : ℕ} (h : batch data logs f len = true) :
    Valid data logs f len := by
  intro i lo hi
  have found : i - f ∈ List.range len := List.mem_range.mpr (by omega)
  have v := List.all_eq_true.mp h (i-f) found
  simpa only [Nat.add_sub_of_le lo] using v

theorem join {data : ℕ → Reg} {logs : ℕ → ℕ} {s l r : ℕ} (a : Valid data logs s l)
    (b : Valid data logs (s+l) r) : Valid data logs s (l+r) := by
  intro i lo hi
  by_cases h : i < s+l
  · exact a i lo h
  · exact b i (by omega) (by omega)

theorem read_correct {data : ℕ → Reg} {logs : ℕ → ℕ} {N : ℕ} (zero : data 0 = empty)
    (every : Valid data logs 0 N) {n : ℕ} (hn : n ≤ N) : data n = record n := by
  induction n with
  | zero => exact zero
  | succ n ih => exact step_ok (every n (Nat.zero_le _) (by omega)) (ih (by omega))

/-- the register fold driven by a supplied bin table; logs d only matters when moeb d ≠ 0 -/
def recordFrom (logs : ℕ → ℕ) : ℕ → Reg
  | 0 => empty
  | n+1 => update (recordFrom logs n) (moeb (n+1)) (logs (n+1)) (n+1)

def logsOK (logs : ℕ → ℕ) (N : ℕ) : Bool :=
  (List.range N).all fun i => decide (moeb (i+1) = 0) || binOK (logs (i+1)) (i+1)

/-- chunked form: checks d = f+1 .. f+len, so each kernel decide stays small -/
def logsChunk (logs : ℕ → ℕ) (f len : ℕ) : Bool :=
  (List.range len).all fun i => decide (moeb (f+i+1) = 0) || binOK (logs (f+i+1)) (f+i+1)

def LogsValid (logs : ℕ → ℕ) (f len : ℕ) : Prop :=
  ∀ i, f ≤ i → i < f+len → (decide (moeb (i+1) = 0) || binOK (logs (i+1)) (i+1)) = true

theorem chunk_valid {logs : ℕ → ℕ} {f len : ℕ} (h : logsChunk logs f len = true) :
    LogsValid logs f len := by
  intro i lo hi
  have v := List.all_eq_true.mp h (i-f) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le lo] using v

theorem valid_join {logs : ℕ → ℕ} {s l r : ℕ} (a : LogsValid logs s l)
    (b : LogsValid logs (s+l) r) : LogsValid logs s (l+r) := by
  intro i lo hi
  by_cases h : i < s+l
  · exact a i lo h
  · exact b i (by omega) (by omega)

theorem recordFrom_eq_of_valid {logs : ℕ → ℕ} {N : ℕ} (ok : LogsValid logs 0 N) {n : ℕ}
    (hn : n ≤ N) : recordFrom logs n = record n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := ok n (Nat.zero_le _) (by omega)
    rw [recordFrom, record, ih (by omega)]
    by_cases hz : moeb (n+1) = 0
    · rw [hz, no_change, no_change]
    · have b : binOK (logs (n+1)) (n+1) = true := by simpa [hz] using h
      rw [bin_of_ok b (Nat.succ_pos _)]

theorem recordFrom_eq {logs : ℕ → ℕ} {N : ℕ} (ok : logsOK logs N = true) {n : ℕ} (hn : n ≤ N) :
    recordFrom logs n = record n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := List.all_eq_true.mp ok n (List.mem_range.mpr (by omega))
    rw [recordFrom, record, ih (by omega)]
    by_cases hz : moeb (n+1) = 0
    · rw [hz, no_change, no_change]
    · have b : binOK (logs (n+1)) (n+1) = true := by simpa [hz] using h
      rw [bin_of_ok b (Nat.succ_pos _)]

/-- variant driven by any certified edge function (e.g. the mesh tile edges) -/
def binOKWith (edge : ℕ → ℕ) (J j d : ℕ) : Bool := decide (j+1 ≤ J ∧ edge j ≤ d ∧ d < edge (j+1))

theorem bin_of_okWith {edge : ℕ → ℕ} {J : ℕ}
    (cut : ∀ {j m : ℕ}, j ≤ J → 0 < m → (edge j ≤ m ↔ j ≤ logBin m))
    {j d : ℕ} (ok : binOKWith edge J j d = true) (hd : 0 < d) : logBin d = j := by
  simp only [binOKWith, decide_eq_true_eq] at ok
  obtain ⟨cap,lo,hi⟩ := ok
  have a := (cut (by omega) hd).mp lo
  have b : ¬ j+1 ≤ logBin d := fun h => (Nat.not_le_of_lt hi) ((cut cap hd).mpr h)
  omega

def logsOKWith (edge : ℕ → ℕ) (J : ℕ) (logs : ℕ → ℕ) (N : ℕ) : Bool :=
  (List.range N).all fun i => decide (moeb (i+1) = 0) || binOKWith edge J (logs (i+1)) (i+1)

theorem recordFrom_eqWith {edge : ℕ → ℕ} {J : ℕ}
    (cut : ∀ {j m : ℕ}, j ≤ J → 0 < m → (edge j ≤ m ↔ j ≤ logBin m))
    {logs : ℕ → ℕ} {N : ℕ} (ok : logsOKWith edge J logs N = true) {n : ℕ} (hn : n ≤ N) :
    recordFrom logs n = record n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := List.all_eq_true.mp ok n (List.mem_range.mpr (by omega))
    rw [recordFrom, record, ih (by omega)]
    by_cases hz : moeb (n+1) = 0
    · rw [hz, no_change, no_change]
    · have b : binOKWith edge J (logs (n+1)) (n+1) = true := by simpa [hz] using h
      rw [bin_of_okWith cut b (Nat.succ_pos _)]

/-- resumable sweep: continue the register fold from a known state -/
def sweep (logs : ℕ → ℕ) (s : Reg) (d : ℕ) : ℕ → Reg
  | 0 => s
  | k+1 => sweep logs (update s (moeb (d+1)) (logs (d+1)) (d+1)) (d+1) k

theorem sweep_eq (logs : ℕ → ℕ) (d k : ℕ) :
    sweep logs (recordFrom logs d) d k = recordFrom logs (d+k) := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    rw [sweep, show update (recordFrom logs d) (moeb (d+1)) (logs (d+1)) (d+1) =
      recordFrom logs (d+1) from rfl, ih, Nat.add_assoc, Nat.add_comm 1 k]

end Ap105Registers
end

section
namespace Ap105BinRows
open Finset Ap105Edges Ap105AtomTuples Ap105BinTransfer Ap105LogShort

/-- one-atom counts are plain counts of rough integers in the bin, given certified bin edges -/
theorem row_count_of_edges (q B c j lo hi : ℕ)
    (left : ∀ m, 0 < m → (lo ≤ m ↔ j ≤ logBin m))
    (right : ∀ m, 0 < m → (hi ≤ m ↔ j+1 ≤ logBin m)) :
    count q B logBin 1 c j =
      ((Ico lo hi).filter (fun m => 1 < m ∧ m ≤ B ∧ m.Coprime wheel ∧ m % q = c % q)).card := by
  classical
  have edges : ∀ m, 0 < m → (logBin m = j ↔ m ∈ Ico lo hi) := by
    intro m hm
    rw [mem_Ico, left m hm, ← not_le, right m hm]
    omega
  rw [count_tuples]
  simp only [index,product,Fin.sum_univ_one,Fin.prod_univ_one]
  rw [← Finset.card_filter]
  apply Finset.card_bij (fun t _ => value (t 0))
  · intro t ht
    obtain ⟨hj,hc⟩ := (mem_filter.mp ht).2
    have mx : value (t 0) ≤ B := Nat.lt_succ_iff.mp (t 0).val.isLt
    exact mem_filter.mpr ⟨(edges _ (value_pos (t 0))).mp hj,(t 0).prop.1,mx,(t 0).prop.2,hc⟩
  · intro t ht u hu he
    funext i
    have ez : i = 0 := Subsingleton.elim _ _
    subst i
    exact Subtype.ext (Fin.ext he)
  · intro m hm
    obtain ⟨inCell,hm1,hmB,hmw,hmc⟩ := mem_filter.mp hm
    let a : Atom B := ⟨⟨m,by omega⟩,hm1,hmw⟩
    exact ⟨fun _ => a, mem_filter.mpr ⟨mem_univ _,(edges m (by omega)).mpr inCell,hmc⟩,rfl⟩

end Ap105BinRows
end


section
namespace Ap105Scalar
open Finset Ap105AtomTuples Ap105BinTransfer Ap105Coarse Ap105Boxes Ap105ShortInt
noncomputable section

/-- residue-free (scalar) count: q = 1 -/
theorem count_le_scalar (q B : ℕ) (bin : ℕ → ℕ) (k c i : ℕ) :
    count q B bin k c i ≤ count 1 B bin k 0 i := by
  classical
  rw [count_tuples, count_tuples]
  apply Finset.sum_le_sum
  intro t _
  by_cases h : index bin t = i
  · simp [h, Nat.mod_one]
    split_ifs <;> omega
  · simp [h]

theorem upper_le_scalar (q B : ℕ) (b : ℕ → ℕ) (k a j : ℕ) :
    upper q B b k a j ≤ upper 1 B b k 0 j := by
  unfold upper
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (count_le_scalar q B b k a i)

/-- a row enclosure using only the scalar upper moment (lower end 0) -/
def scalarRow (s B k j : ℕ) : Box :=
  ⟨0, (s*upper 1 B (scaleBin s Ap105Edges.logBin) k 0 (j/s):ℕ)⟩

theorem scalar_enclosed {s : ℕ} (hs : 0 < s) (q B k a j : ℕ) :
    (scalarRow s B k j).lo ≤ (Ap105ShortInt.row q B k a j).lo ∧
    (Ap105ShortInt.row q B k a j).hi ≤ (scalarRow s B k j).hi := by
  constructor
  · exact Int.natCast_nonneg _
  · have h1 := (Ap105Coarse.enclosed hs q B k a j).2
    have h2 : (s*upper q B (scaleBin s Ap105Edges.logBin) k a (j/s) : ℕ) ≤
        s*upper 1 B (scaleBin s Ap105Edges.logBin) k 0 (j/s) :=
      Nat.mul_le_mul_left _ (upper_le_scalar q B _ k a (j/s))
    exact h1.trans (by unfold scalarRow Ap105Coarse.row; dsimp only; exact_mod_cast h2)

end
end Ap105Scalar
end

section
namespace Ap105EndpointData
open Ap105Density Ap105EndpointRank

/-- Legendre rank recursion mod 105: start at w = 105, then the primes 2, 11, ..., 31 with
    z the inverse of p modulo 105 -/
def rank105 := step 105 31 61 (step 105 29 29 (step 105 23 32 (step 105 19 94
  (step 105 17 68 (step 105 13 97 (step 105 11 86 (step 105 2 53 (rank0 105))))))))

theorem correct105 : RankCorrect 105 200560490130 rank105 := by
  have r0 := initial (q:=105) (by decide)
  have r1 := extend (p:=2) (z:=53) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2 := extend (p:=11) (z:=86) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3 := extend (p:=13) (z:=97) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4 := extend (p:=17) (z:=68) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5 := extend (p:=19) (z:=94) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6 := extend (p:=23) (z:=32) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7 := extend (p:=29) (z:=29) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8 := extend (p:=31) (z:=61) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  exact r8

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem test105 : endpointOK 105 1000000000 11 rank105 = true := by decide +kernel

end Ap105EndpointData
end


section
namespace Ap105ScanData
open Ap105Density Ap105EndpointRank Ap105SparsePeriod Ap105SparseScan

def rank105 := step 105 13 97 (step 105 11 86 (step 105 2 53 (rank0 105)))

theorem correct105 : RankCorrect 105 30030 rank105 := by
  have r0 := initial (q:=105) (by decide)
  have r1 := extend (p:=2) (z:=53) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2 := extend (p:=11) (z:=86) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3 := extend (p:=13) (z:=97) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  exact r3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem test105 : test 105 30030 120 86910 rank105 = true :=
  run_ok (by decide) correct105 (by decide +kernel)

set_option maxRecDepth 10000 in
theorem wheel105 : ErrorBound 105 200560490130 ((30656102400:ℝ)/(200560490130*48)) 93 := by
  have h0 := sound (by decide) (by decide) (by decide) correct105 test105
  have h1 := lift (p:=17) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h4
  intro a ha hc t ht
  have h := h5 a ha hc t ht
  norm_num at h ⊢
  linarith only [h]

end Ap105ScanData
end


section
namespace Ap105BinGood
open Ap105Edges Ap105AtomTuples Ap105BinTransfer

theorem bin_good (B : ℕ) : binGood B logBin := by
  intro a
  obtain ⟨lo,hi⟩ := bin_le_log (value_pos a)
  exact ⟨lo,hi.le⟩

end Ap105BinGood
end


section
namespace Ap105Grid

noncomputable def psi (q a n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1) with k % q = a % q, ArithmeticFunction.vonMangoldt k

theorem psi_mono (q a : ℕ) : Monotone (psi q a) := by
  intro l n hln
  unfold psi
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.filter_subset_filter _ (Finset.range_mono (Nat.succ_le_succ hln))
  · intro k _ _
    exact ArithmeticFunction.vonMangoldt_nonneg

/-- interpolation between two mesh nodes, for an arbitrary constant C in the target bound -/
theorem interpolate (C : ℝ) (hC : 0 < C) (q a l n u : ℕ) (hl : 2 ≤ l) (hln : l ≤ n) (hnu : n ≤ u)
    (lower : (u : ℝ) / q.totient - (l : ℝ) / (C * Real.log (u : ℝ)) ≤ psi q a l)
    (upper : psi q a u ≤ (l : ℝ) / q.totient + (l : ℝ) / (C * Real.log (u : ℝ))) :
    |psi q a n - (n : ℝ) / q.totient| ≤ (n : ℝ) / (C * Real.log (n : ℝ)) := by
  have hn : 1 < n := by omega
  have hnR : 1 < (n : ℝ) := by exact_mod_cast hn
  have hlnR : (l : ℝ) ≤ n := by exact_mod_cast hln
  have hnuR : (n : ℝ) ≤ u := by exact_mod_cast hnu
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hnR
  have hden : 0 < C * Real.log (n : ℝ) := by positivity
  have hden' : C * Real.log (n : ℝ) ≤ C * Real.log (u : ℝ) := by
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith only [hnR]) hnuR) hC.le
  have budget : (l : ℝ) / (C * Real.log (u : ℝ)) ≤ (n : ℝ) / (C * Real.log (n : ℝ)) :=
    (div_le_div_of_nonneg_left (Nat.cast_nonneg l) hden hden').trans
      (div_le_div_of_nonneg_right hlnR hden.le)
  have lowMain := div_le_div_of_nonneg_right hlnR (Nat.cast_nonneg q.totient : (0 : ℝ) ≤ _)
  have highMain := div_le_div_of_nonneg_right hnuR (Nat.cast_nonneg q.totient : (0 : ℝ) ≤ _)
  apply abs_le.mpr
  constructor
  · linarith only [lower, psi_mono q a hln, highMain, budget]
  · linarith only [upper, psi_mono q a hnu, lowMain, budget]

theorem psi_eq_node (q a n : ℕ) : psi q a n = Ap105Node.psi q a n := rfl

end Ap105Grid
end


section
namespace Ap105ResolvedCoarse
open Ap105LogShort Ap105WheelCertificate Ap105Long Ap105Density
open Ap105BinTransfer (binGood)
open Ap105SharpLong (AtEndpoint)
open Ap105Node (psi)
open Ap105Boxes Ap105Edges Ap105ShortInt Ap105Center
open Finset
open scoped ArithmeticFunction.Moebius
noncomputable section

theorem sharp_bounds {q B x a j : ℕ} {ρ E E₀ D : ℝ} (hq : 0 < q) (hdiv : q ∣ wheel)
    (ha : a < q) (hc : a.Coprime q) (den : ErrorBound q wheel ρ E) (hB : 0 < B)
    (hx : 1 ≤ x) (hE : 0 ≤ E) (ep : AtEndpoint q wheel ρ B E₀) (he : 0 ≤ E₀)
    (hD : 4*E+3*E₀ ≤ 3*D) (power : x^2 ≤ B^3) (hprod : x < (B+1)*(B+1)) (hcap : x < 37^(terms+1))
    {bin : ℕ → ℕ} (good : binGood B bin)
    (jl : (j:ℝ)/131072 ≤ Real.log x) (jh : Real.log x < ((j:ℝ)+1)/131072) :
    let center := ρ * ∑ d ∈ divs B x, (μ d:ℝ)*mainTerm B x d
    let err := ((nonzeroDivs B x).card:ℝ)*(D*Real.log x)
    Ap105ShortMass.bound false q B bin a j + center - err ≤ psi q a x ∧
      psi q a x ≤ Ap105ShortMass.bound true q B bin a j + center + err + 11*Real.log x := by
  intro center err
  have hb := Ap105ShortMass.short_mass_bounds (q:=q) (c:=a) hB hx good jl jh
  let f := (range (x+1)).filter (fun n => n % q = a)
  have hm := full_mass_bounds B q a x hB hx hprod hcap
  have hmu := Ap105SharpLong.total hq hdiv ha hc den hB hx hE ep he hD power
  have heq : mass B q a x = (∑ n ∈ f,short B n)+(∑ n ∈ f,long B n) := by
    unfold mass f
    rw [Nat.mod_eq_of_lt ha,Finset.sum_add_distrib]
  change mass B q a x ≤ psi q a x ∧ psi q a x ≤ mass B q a x + _ at hm
  rw [heq] at hm
  rw [Nat.mod_eq_of_lt ha] at hb
  change Ap105ShortMass.bound false q B bin a j ≤ ∑ n ∈ f, short B n ∧
    (∑ n ∈ f, short B n) ≤ Ap105ShortMass.bound true q B bin a j at hb
  change |(∑ n ∈ f,long B n)-center| ≤ err at hmu
  obtain ⟨le1,le2⟩ := abs_le.mp hmu
  exact ⟨by linarith only [hm.1,hb.1,le1],by linarith only [hm.2,hb.2,le2]⟩

private theorem clear_den {f rd R₀ F₀ H ρ z d J L m l u sl su cl cu v : ℝ}
    (hR : 0 < R₀) (hf : 0 ≤ f) (hH : 0 ≤ H) (hz : 0 ≤ z) (hd : 0 ≤ d)
    (rden : rd = 840*R₀*f) (rcenter : rd*ρ = 840*H*(F₀*R₀))
    (hlog : R₀*L ≤ J) (slo : sl = (840*R₀)*l) (shi : su = (840*R₀)*u)
    (clo : cl ≤ F₀*R₀*m) (chi : F₀*R₀*m ≤ cu)
    (vl : l + ρ*m - z*(d*L) ≤ v) (vu : v ≤ u + ρ*m + z*(d*L) + 11*L) :
    f*sl+840*H*cl-840*f*z*d*J ≤ rd*v ∧ rd*v ≤ f*su+840*H*cu+840*f*(z*d+11)*J := by
  have rd0 : 0 ≤ rd := by rw [rden]; positivity
  have cL := mul_le_mul_of_nonneg_left clo (show 0 ≤ 840*H by positivity)
  have cU := mul_le_mul_of_nonneg_left chi (show 0 ≤ 840*H by positivity)
  have cE : rd*(ρ*m) = 840*H*(F₀*R₀*m) := by rw [← mul_assoc,rcenter]; ring
  have eL := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 840*f*z*d by positivity)
  have eU := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 840*f*(z*d+11) by positivity)
  have lv := mul_le_mul_of_nonneg_left vl rd0
  have uv := mul_le_mul_of_nonneg_left vu rd0
  simp only [mul_add,mul_sub,cE] at lv uv
  rw [slo,shi]
  rw [rden] at lv uv ⊢
  constructor <;> linarith only [cL,cU,eL,eU,lv,uv]

/-- the short-sum box with bins coarsened by s (s = 1 is the fine-bin variant) -/
def short (s q B a j : ℕ) : Box :=
  sum (range terms) (fun m => times (coeff m) (Ap105Coarse.row s q B (m+1) a j))

private theorem times_encloses (c : ℤ) {b z : Box} (h : b.lo ≤ z.lo ∧ z.hi ≤ b.hi) :
    (times c b).lo ≤ (times c z).lo ∧ (times c z).hi ≤ (times c b).hi := by
  unfold times
  split <;> rename_i hc
  · exact ⟨mul_le_mul_of_nonneg_left h.1 hc,mul_le_mul_of_nonneg_left h.2 hc⟩
  · exact ⟨mul_le_mul_of_nonpos_left h.2 (le_of_not_ge hc),
      mul_le_mul_of_nonpos_left h.1 (le_of_not_ge hc)⟩

theorem enclosed {s : ℕ} (hs : 0 < s) (q B a j : ℕ) :
    (short s q B a j).lo ≤ (shortBox q B a j).lo ∧
      (shortBox q B a j).hi ≤ (short s q B a j).hi := by
  have rel (m : ℕ) := times_encloses (coeff m) (Ap105Coarse.enclosed hs q B (m+1) a j)
  unfold short shortBox Ap105Boxes.sum
  exact ⟨Finset.sum_le_sum (s:=range terms) (fun m _ => (rel m).1),
    Finset.sum_le_sum (s:=range terms) (fun m _ => (rel m).2)⟩

abbrev phiWheel : ℕ := 30656102400
/-- E (uniform rough-count discrepancy), E0 (at t = B) and the per-row allowance D -/
abbrev outside : ℕ := 93
abbrev atCut : ℕ := 11
abbrev allowance : ℕ := 135
abbrev capB : ℕ := 1000000000
def fac (q : ℕ) := F*wheel*q.totient
def den (q : ℕ) := 840*R*fac q

theorem wheel_data :
    let ρ := (phiWheel:ℝ)/((wheel:ℝ)*(Nat.totient 105))
    ErrorBound 105 wheel ρ outside ∧ AtEndpoint 105 wheel ρ capB atCut ∧
      4*(outside:ℝ)+3*(atCut:ℝ) ≤ 3*(allowance:ℝ) := by
  have phi : Nat.totient 105 = 48 := by decide
  refine ⟨?_,?_,by norm_num [outside,atCut,allowance]⟩
  · convert Ap105ScanData.wheel105 using 1 <;> norm_num [phi,phiWheel,wheel,outside]
  · intro a ha hc
    have h := Ap105EndpointRank.cutoff (by decide) Ap105EndpointData.correct105
      Ap105EndpointData.test105 ha hc
    have e : ((30656102400:ℝ)/(200560490130*(Nat.totient 105))) =
        (phiWheel:ℝ)/((wheel:ℝ)*(Nat.totient 105)) := by norm_num [phiWheel,wheel]
    rw [e] at h
    simpa [atCut,capB,wheel] using h

/-- the node box for an arbitrary integer enclosure w of the scaled short sum -/
def boxWith (w : Box) (q x : ℕ) :=
  let f := fac q
  let j := logBin x
  let nz := (nonzeroDivs capB x).card
  let d := allowance
  let c := center capB x
  Box.mk ((f:ℤ)*w.lo + 840*phiWheel*c.lo - 840*(f:ℤ)*nz*d*(j+1))
    ((f:ℤ)*w.hi + 840*phiWheel*c.hi + 840*(f:ℤ)*(nz*d+11)*(j+1))

def box (s q a x : ℕ) := boxWith (short s q capB a (logBin x)) q x

/-- upper end of the identity range used here: x^2 ≤ capB^3 needs x ≤ 3.16e13 -/
abbrev xMax : ℕ := 31000000000000

theorem box_sound_of {a x : ℕ} {w : Box} (ha : a < 105) (hc : a.Coprime 105)
    (hw : w.lo ≤ (shortBox 105 capB a (logBin x)).lo ∧ (shortBox 105 capB a (logBin x)).hi ≤ w.hi)
    (xlow : 3 ≤ x) (xhigh : x ≤ xMax) :
    Contains (boxWith w 105 x) ((den 105:ℝ)*psi 105 a x) := by
  have hq : 0 < 105 := by decide
  have hd : 105 ∣ wheel := by decide
  obtain ⟨rho,ec,hdc⟩ := wheel_data
  have binH := bin_le_log (n:=x) (by omega)
  have power : x^2 ≤ capB^3 := (Nat.pow_le_pow_left xhigh 2).trans (by decide)
  have th := sharp_bounds (q:=105) (a:=a) (B:=capB) (x:=x) (j:=logBin x) hq hd ha hc rho (by decide)
    (by omega) (Nat.cast_nonneg _) ec (Nat.cast_nonneg _) hdc power
    (xhigh.trans_lt (by decide)) (xhigh.trans_lt (by decide)) (Ap105BinGood.bin_good capB) binH.1 binH.2
  have cc := center_ok (by decide : 0 < capB) (show 3 ≤ x by omega)
  have ss := endpoints 105 capB a (logBin x)
  have rden : (den 105:ℝ) = 840*R*(fac 105:ℝ) := by unfold den; push_cast; ring
  have hp : (0:ℝ) < Nat.totient 105 := by exact_mod_cast Nat.totient_pos.mpr hq
  have wpos : (0:ℝ) < wheel := by norm_num [wheel]
  have rc : (den 105:ℝ)*((phiWheel:ℝ)/((wheel:ℝ)*(Nat.totient 105))) = 840*phiWheel*((F:ℝ)*R) := by
    rw [rden]; unfold fac; push_cast; field_simp
  have H := @clear_den (fac 105:ℝ) (den 105:ℝ) R F phiWheel
    ((phiWheel:ℝ)/((wheel:ℝ)*(Nat.totient 105))) ((nonzeroDivs capB x).card:ℝ) (allowance:ℝ)
    ((logBin x:ℝ)+1) (Real.log (x:ℝ)) (∑ d ∈ divs capB x, (μ d:ℝ)*mainTerm capB x d)
    _ _ _ _ _ _ (psi 105 a x) (by norm_num) (Nat.cast_nonneg _) (by norm_num)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) rden rc
    (by change 131072*Real.log (x:ℝ) ≤ (logBin x:ℝ)+1; linarith only [binH.2]) ss.1 ss.2 cc.1 cc.2 th.1 th.2
  obtain ⟨lower,upper⟩ := hw
  have hl := mul_le_mul_of_nonneg_left (Int.cast_le.mpr lower : ((_ : ℤ):ℝ) ≤ _)
    (Nat.cast_nonneg (fac 105) : (0:ℝ) ≤ _)
  have hu := mul_le_mul_of_nonneg_left (Int.cast_le.mpr upper : ((_ : ℤ):ℝ) ≤ _)
    (Nat.cast_nonneg (fac 105) : (0:ℝ) ≤ _)
  simp only [boxWith,Contains,Int.cast_sub,Int.cast_mul,Int.cast_add,Int.cast_natCast,Int.cast_ofNat,
    Int.cast_one] at *
  exact ⟨by linarith only [H.1,hl],by linarith only [H.2,hu]⟩

theorem box_sound {a x s : ℕ} (ha : a < 105) (hc : a.Coprime 105)
    (hs : 0 < s) (xlow : 3 ≤ x) (xhigh : x ≤ xMax) :
    Contains (box s 105 a x) ((den 105:ℝ)*psi 105 a x) :=
  box_sound_of ha hc (enclosed hs 105 capB a (logBin x)) xlow xhigh

/-- short box whose last (k = 8, negative coefficient) term uses only the scalar upper moment -/
def shortMixed (s q B a j : ℕ) : Box :=
  add (sum (range 7) (fun m => times (coeff m) (Ap105Coarse.row s q B (m+1) a j)))
    (times (coeff 7) (Ap105Scalar.scalarRow s B 8 j))

theorem mixed_enclosed {s : ℕ} (hs : 0 < s) (q B a j : ℕ) :
    (shortMixed s q B a j).lo ≤ (shortBox q B a j).lo ∧
      (shortBox q B a j).hi ≤ (shortMixed s q B a j).hi := by
  have rel (m : ℕ) := times_encloses (coeff m) (Ap105Coarse.enclosed hs q B (m+1) a j)
  have last := times_encloses (coeff 7) (Ap105Scalar.scalar_enclosed hs q B 8 a j)
  have split : shortBox q B a j = add (sum (range 7) (fun m => times (coeff m) (row q B (m+1) a j)))
      (times (coeff 7) (row q B 8 a j)) := by
    simp only [shortBox, Ap105Boxes.sum, add, terms, Finset.sum_range_succ]
  rw [split]
  unfold shortMixed Ap105Boxes.sum add
  exact ⟨add_le_add (Finset.sum_le_sum (s:=range 7) (fun m _ => (rel m).1)) last.1, add_le_add (Finset.sum_le_sum (s:=range 7) (fun m _ => (rel m).2)) last.2⟩

def boxMixed (s q a x : ℕ) := boxWith (shortMixed s q capB a (logBin x)) q x

theorem boxMixed_sound {a x s : ℕ} (ha : a < 105) (hc : a.Coprime 105)
    (hs : 0 < s) (xlow : 3 ≤ x) (xhigh : x ≤ xMax) :
    Contains (boxMixed s 105 a x) ((den 105:ℝ)*psi 105 a x) :=
  box_sound_of ha hc (mixed_enclosed hs 105 capB a (logBin x)) xlow xhigh

set_option maxRecDepth 10000 in
theorem logBin_capB : logBin capB = 2716239 :=
  Ap105Registers.bin_of_ok (by decide +kernel) (by decide)

set_option maxRecDepth 10000 in
theorem logBin_low : logBin 1000000000000 = 3621653 :=
  Ap105Registers.bin_of_ok (by decide +kernel) (by decide)

set_option maxRecDepth 10000 in
theorem logBin_top : logBin 29000000000000 = 4063011 :=
  Ap105Registers.bin_of_ok (by decide +kernel) (by decide)

end
end Ap105ResolvedCoarse
end


section
namespace Ap105BudgetMesh
open Ap105Grid Ap105Boxes Ap105ResolvedCoarse Ap105Edges
noncomputable section

/-- node budget: at every mesh node |psi - x/48| ≤ x/budget -/
abbrev budget : ℕ := 122000
/-- mesh gap: consecutive nodes satisfy u ≤ l + l/gapDen -/
abbrev gapDen : ℕ := 16380

/-- the integer node test for an arbitrary short-sum enclosure w -/
def passesWith (w : Box) (q x : ℕ) :=
  let b := boxWith w q x
  let X : ℤ := (x:ℤ)*(den q:ℤ)
  let m : ℤ := budget
  m*X ≤ (q.totient:ℤ)*(m*b.lo+X) ∧ m*(q.totient:ℤ)*b.hi ≤ X*(m+q.totient)

def passesCoarse (s q a x : ℕ) := passesWith (short s q capB a (logBin x)) q x

private theorem box_test {m h d x v : ℝ} (hm : 0 < m) (hh : 0 < h) (hd : 0 < d) {b : Box}
    (cert : Contains b (d*v))
    (lo : m*(x*d) ≤ h*(m*(b.lo:ℝ)+x*d))
    (hi : m*h*(b.hi:ℝ) ≤ (x*d)*(m+h)) : |v-x/h| ≤ x/m := by
  have w : 0 < m*h*d := by positivity
  have lower := mul_le_mul_of_nonneg_left cert.1 (show 0 ≤ m*h by positivity)
  have upper := mul_le_mul_of_nonneg_left cert.2 (show 0 ≤ m*h by positivity)
  have l : (x/h-x/m)*(m*h*d) ≤ v*(m*h*d) := by
    rw [show (x/h-x/m)*(m*h*d) = m*x*d-x*h*d by field_simp]
    linarith only [lo,lower]
  have u : v*(m*h*d) ≤ (x/h+x/m)*(m*h*d) := by
    rw [show (x/h+x/m)*(m*h*d) = m*x*d+x*h*d by field_simp]
    linarith only [hi,upper]
  have a := le_of_mul_le_mul_right l w
  have bnd := le_of_mul_le_mul_right u w
  exact abs_le.mpr ⟨by linarith only [a],by linarith only [bnd]⟩

theorem nodeWith {w : Box} {a x : ℕ} (ha : a < 105) (hc : a.Coprime 105)
    (hw : w.lo ≤ (Ap105ShortInt.shortBox 105 capB a (logBin x)).lo ∧
      (Ap105ShortInt.shortBox 105 capB a (logBin x)).hi ≤ w.hi)
    (xl : 3 ≤ x) (xu : x ≤ xMax) (test : passesWith w 105 x) :
    |psi 105 a x-(x:ℝ)/(Nat.totient 105)| ≤ (x:ℝ)/budget := by
  have qp : 0 < 105 := by decide
  have dp : 0 < den 105 := by
    unfold den fac; exact Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (Nat.totient_pos.mpr qp))
  apply box_test (b:=boxWith w 105 x) (d:=den 105) (by norm_num)
    (by exact_mod_cast Nat.totient_pos.mpr qp) (by exact_mod_cast dp)
    (box_sound_of ha hc hw xl xu)
  · exact_mod_cast test.1
  · exact_mod_cast test.2

theorem node {s a x : ℕ} (hs : 0 < s) (ha : a < 105) (hc : a.Coprime 105)
    (xl : 3 ≤ x) (xu : x ≤ xMax) (test : passesCoarse s 105 a x) :
    |psi 105 a x-(x:ℝ)/(Nat.totient 105)| ≤ (x:ℝ)/budget :=
  nodeWith ha hc (enclosed hs 105 capB a (logBin x)) xl xu test

theorem nodeMixed {s a x : ℕ} (hs : 0 < s) (ha : a < 105) (hc : a.Coprime 105)
    (xl : 3 ≤ x) (xu : x ≤ xMax) (test : passesWith (shortMixed s 105 capB a (logBin x)) 105 x) :
    |psi 105 a x-(x:ℝ)/(Nat.totient 105)| ≤ (x:ℝ)/budget :=
  nodeWith ha hc (mixed_enclosed hs 105 capB a (logBin x)) xl xu test

/-- threshold form of the node test (template HalfThreshold.limits / to_test) -/
def limits (m X h f cl cu : ℤ) : Box :=
  let s := h*m*f
  let l := m*X-h*(m*cl+X)
  let u := X*(m+h)-m*h*cu
  ⟨-((-l)/s), u/s⟩

theorem to_test (m X h f cl cu l u : ℤ) (hm : 0 < m) (hh : 0 < h) (hf : 0 < f) :
    ((limits m X h f cl cu).lo ≤ l ∧ u ≤ (limits m X h f cl cu).hi) ↔
    (m*X ≤ h*(m*(f*l+cl)+X) ∧ m*h*(f*u+cu) ≤ X*(m+h)) := by
  dsimp only [limits]
  have sp : 0 < h*m*f := by positivity
  have left (v : ℤ) :
      -((-v)/(h*m*f)) ≤ l ↔ v ≤ l*(h*m*f) := by
    calc
      _ ↔ -l ≤ (-v)/(h*m*f) := by omega
      _ ↔ (-l)*(h*m*f) ≤ -v := Int.le_ediv_iff_mul_le sp
      _ ↔ _ := by rw [neg_mul]; omega
  rw [left,Int.le_ediv_iff_mul_le sp]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith only [a,b]

/-- per-node reference thresholds from the center box c, the count nz and the bin j of x -/
def reference (x j : ℕ) (c : Box) (nz : ℕ) : Box :=
  let f := fac 105
  let cl := 840*phiWheel*c.lo-840*(f:ℤ)*nz*allowance*(j+1)
  let cu := 840*phiWheel*c.hi+840*(f:ℤ)*(nz*allowance+11)*(j+1)
  limits budget ((x:ℤ)*(den 105:ℤ)) 48 f cl cu

theorem passes_iff (w : Box) (x : ℕ) :
    passesWith w 105 x ↔
      (reference x (logBin x) (Ap105Center.center capB x) (Ap105Long.nonzeroDivs capB x).card).lo ≤ w.lo ∧
      w.hi ≤ (reference x (logBin x) (Ap105Center.center capB x) (Ap105Long.nonzeroDivs capB x).card).hi := by
  have phi : Nat.totient 105 = 48 := by decide
  have hf : (0:ℤ) < fac 105 := by unfold fac; rw [phi]; decide
  unfold reference
  rw [to_test _ _ _ _ _ _ _ _ (by decide) (by decide) hf]
  unfold passesWith boxWith
  simp only [phi, Nat.cast_ofNat]
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith only [h1,h2]

theorem exp_one_ge : (2718281828/1000000000 : ℝ) ≤ Real.exp 1 := by
  have h := Real.exp_one_gt_d9
  norm_num at h ⊢
  linarith only [h]

/-- uniform log bound on the mesh range -/
theorem log_le_K {n : ℕ} (np : 0 < n) (bn : n ≤ xMax) : Real.log (n:ℝ) ≤ 311/10 := by
  apply (Real.log_le_iff_le_exp (Nat.cast_pos.mpr np)).mpr
  have e31 : (2718281828/1000000000 : ℝ)^31 ≤ Real.exp 31 := by
    have e : Real.exp 31 = Real.exp 1 ^ 31 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    exact pow_le_pow_left₀ (by norm_num) exp_one_ge _
  have e01 : (11/10 : ℝ) ≤ Real.exp (1/10) := by
    linarith only [Real.add_one_le_exp (1/10 : ℝ)]
  have split : Real.exp (311/10) = Real.exp 31 * Real.exp (1/10) := by
    rw [← Real.exp_add]; norm_num
  rw [split]
  calc (n:ℝ) ≤ 31000000000000 := by exact_mod_cast bn
    _ ≤ (2718281828/1000000000 : ℝ)^31 * (11/10) := by norm_num
    _ ≤ _ := mul_le_mul e31 e01 (by norm_num) (Real.exp_pos _).le

/-- closing inequality: two neighbouring nodes within the budget give the 3360 bound between them -/
theorem between {a l n u : ℕ} (hl : 2 ≤ l) (hln : l ≤ n) (hnu : n ≤ u) (cap : u ≤ xMax)
    (gap : gapDen*u ≤ (gapDen+1)*l)
    (left : |psi 105 a l - (l:ℝ)/(Nat.totient 105)| ≤ (l:ℝ)/budget)
    (right : |psi 105 a u - (u:ℝ)/(Nat.totient 105)| ≤ (u:ℝ)/budget) :
    |psi 105 a n-(n:ℝ)/(Nat.totient 105)| ≤ (n:ℝ)/(3360*Real.log (n:ℝ)) := by
  have phi : Nat.totient 105 = 48 := by decide
  have hlog : 0 < Real.log (u:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < u))
  have hb : Real.log (u:ℝ) ≤ 311/10 := log_le_K (by omega) cap
  have scaled : (l:ℝ)/(3360*(311/10)) ≤ (l:ℝ)/(3360*Real.log (u:ℝ)) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith only [hb])
  have hn := Nat.cast_nonneg l (α:=ℝ)
  have bl := (abs_le.mp left).1
  have bu := (abs_le.mp right).2
  have gr : (16380:ℝ)*u ≤ 16381*l := by exact_mod_cast gap
  rw [phi] at bl bu ⊢
  apply interpolate 3360 (by norm_num) _ _ _ _ _ hl hln hnu <;> rw [phi] <;>
    (norm_num [budget] at scaled bl bu ⊢ <;> linarith only [bl,bu,scaled,hn,gr])

private theorem cross (f : ℕ → ℕ) {k n : ℕ} (kp : 0 < k) (lo : f 0 ≤ n) (hi : n ≤ f k) :
    ∃ i < k, f i ≤ n ∧ n ≤ f (i+1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases mid : f k ≤ n
    · exact ⟨k,Nat.lt_succ_self k,mid,hi⟩
    · have pos : 0 < k := by
        cases k with
        | zero => exact False.elim (mid lo)
        | succ k => omega
      obtain ⟨i,h,li,ui⟩ := ih pos (Nat.le_of_not_ge mid)
      exact ⟨i,h.trans (Nat.lt_succ_self k),li,ui⟩

/-- generic mesh: any node sequence with gaps at most 1/16380 and passing nodes -/
theorem band {s a k n : ℕ} (xAt : ℕ → ℕ) (hs : 0 < s) (ha : a < 105) (hc : a.Coprime 105)
    (kp : 0 < k) (bottom : ∀ i ≤ k, 3 ≤ xAt i) (top : ∀ i ≤ k, xAt i ≤ xMax)
    (near : ∀ i < k, gapDen*xAt (i+1) ≤ (gapDen+1)*xAt i)
    (checks : ∀ i ≤ k, passesCoarse s 105 a (xAt i))
    (low : xAt 0 ≤ n) (high : n ≤ xAt k) :
    |psi 105 a n-(n:ℝ)/(Nat.totient 105)| ≤ (n:ℝ)/(3360*Real.log (n:ℝ)) := by
  obtain ⟨i,hi,li,ui⟩ := cross xAt kp low high
  have lpos := bottom i hi.le
  exact between (by omega) li ui (top _ (by omega)) (near i hi)
    (node hs ha hc lpos (top _ hi.le) (checks i hi.le))
    (node hs ha hc (bottom _ (by omega)) (top _ (by omega)) (checks (i+1) (by omega)))

/-- the same with arbitrary node certificates (any enclosure, mixed boxes, etc.) -/
theorem band_of_nodes {a k n : ℕ} (xAt : ℕ → ℕ)
    (kp : 0 < k) (bottom : ∀ i ≤ k, 2 ≤ xAt i) (top : ∀ i ≤ k, xAt i ≤ xMax)
    (near : ∀ i < k, gapDen*xAt (i+1) ≤ (gapDen+1)*xAt i)
    (nodes : ∀ i ≤ k, |psi 105 a (xAt i)-(xAt i:ℝ)/(Nat.totient 105)| ≤ (xAt i:ℝ)/budget)
    (low : xAt 0 ≤ n) (high : n ≤ xAt k) :
    |psi 105 a n-(n:ℝ)/(Nat.totient 105)| ≤ (n:ℝ)/(3360*Real.log (n:ℝ)) := by
  obtain ⟨i,hi,li,ui⟩ := cross xAt kp low high
  exact between (bottom i hi.le) li ui (top _ (by omega)) (near i hi)
    (nodes i hi.le) (nodes (i+1) (by omega))

/-- node spacing from log bins: eight fine bins grow x by at most a factor 1 + 1/16380 -/
theorem eight_step (x : ℕ) (big : 100000000 ≤ x) : logBin x+8 ≤ logBin (x+x/16380) := by
  have expUpper : Real.exp (8/131072) ≤ 1+1/16383 := by
    have h := Real.exp_bound' (n:=3) (show (0:ℝ) ≤ 8/131072 by norm_num)
      (show (8:ℝ)/131072 ≤ 1 by norm_num) (by decide)
    norm_num [Finset.sum_range_succ,Nat.factorial] at h ⊢
    linarith only [h]
  have net : x ≤ 16383*(x/16380) := by
    have z := Nat.div_add_mod x 16380
    have r := Nat.mod_lt x (by decide : 0 < 16380)
    omega
  have netR : (x:ℝ) ≤ 16383*(x/16380:ℕ) := by exact_mod_cast net
  have xp : (0:ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have xr : (x:ℝ)*Real.exp (8/131072) ≤ x+(x/16380:ℕ) :=
    (mul_le_mul_of_nonneg_left expUpper xp.le).trans (by linarith only [netR])
  have lg := Real.log_le_log (mul_pos xp (Real.exp_pos _)) xr
  rw [Real.log_mul xp.ne' (Real.exp_pos _).ne',Real.log_exp] at lg
  have nn : 0 ≤ (131072:ℝ)*Real.log x :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x)))
  have floor := Nat.floor_le nn
  unfold logBin
  apply Nat.le_floor
  push_cast
  linarith only [lg,floor]

/-- mesh gap from any certified edge function: nodes edge j, edge (j+8) are within 1/16380 -/
theorem near_of_edges {edge : ℕ → ℕ} {J : ℕ}
    (cut : ∀ {j m : ℕ}, j ≤ J → 0 < m → (edge j ≤ m ↔ j ≤ logBin m))
    {j : ℕ} (hj : j+8 ≤ J) (big : 100000000 ≤ edge j) :
    gapDen*edge (j+8) ≤ (gapDen+1)*edge j := by
  have pos : 0 < edge j := by omega
  have h1 : j ≤ logBin (edge j) := (cut (by omega) pos).mp le_rfl
  have h2 := eight_step (edge j) big
  have h3 : edge (j+8) ≤ edge j + edge j/16380 := (cut hj (by omega)).mpr (by omega)
  have h4 := Nat.div_mul_le_self (edge j) 16380
  change 16380*edge (j+8) ≤ (16380+1)*edge j
  omega

end
end Ap105BudgetMesh
end


section
-- Word digits and masks follow lzauony, Taskc76ab08e32ccf356d2990596.
namespace Ap105Words
open Finset

def word (b n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, f i*b^i

theorem split (b l h : ℕ) (f : ℕ → ℕ) : word b (l+h) f =
    word b l f+b^l*word b h (fun j=> f (l+j)) := by
  simp only [word,Finset.sum_range_add,Finset.mul_sum,pow_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem word_bound (b n : ℕ) (f : ℕ → ℕ) (hb : 0< b) (val : ∀ i< n,f i< b) :
    word b n f < b^n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    have lo:=ih (fun i h=> val i (by omega))
    have up:=Nat.mul_le_mul_right (b^n) (Nat.succ_le_of_lt (val n (by omega)))
    simp only [word,Finset.sum_range_succ,pow_succ] at *
    rw [Nat.succ_mul] at up
    rw [Nat.mul_comm (b^n) b]
    omega

private theorem digit_word (b n : ℕ) (f : ℕ → ℕ) (hb : 0< b) (val : ∀ i< n,f i< b) {i : ℕ} (hi : i< n) :
    (word b n f/b^i) % b=f i := by
  let k:=n-(i+1)
  have eq : n=i+(1+k) := by dsimp [k]; omega
  have low:=word_bound b i f hb (fun j hj=> val j (by omega))
  have v:=val i hi
  have bp : 0 < b^i := Nat.pow_pos hb
  rw [eq,split,Nat.add_mul_div_left _ _ bp,Nat.div_eq_of_lt low,zero_add,split]
  simp only [word,Finset.range_one,Finset.sum_singleton,Nat.add_zero,pow_zero,Nat.mul_one,pow_one,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt v]

def lane (w i x : ℕ) := (x >>> (w*i)) % (2^w)

theorem lane_word (w n : ℕ) (f : ℕ → ℕ) (val : ∀ i< n,f i < 2^w) {i : ℕ} (hi : i< n) :
    lane w i (word (2^w) n f) = f i := by
  rw [lane,Nat.shiftRight_eq_div_pow,pow_mul]
  exact digit_word _ _ _ (Nat.two_pow_pos _) val hi

theorem lane_shift_mask {w k s i x mask : ℕ} (hs : k+s≤ w)
    (hm : lane w i mask=2^k-1) :
    lane w i ((x>>> s) &&& mask) = ((lane w i x)>>> s) % (2^k) := by
  apply Nat.eq_of_testBit_eq
  intro j
  have bit := congrArg (fun z : ℕ => z.testBit j) hm
  simp only [lane,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one] at bit
  simp only [lane,Nat.testBit_mod_two_pow,Nat.testBit_and,Nat.testBit_shiftRight]
  by_cases hj : j< k
  · have jw : j< w := by omega
    have jsw : s+j< w := by omega
    simp [hj,jw,jsw] at bit ⊢
    rw [bit]
    simp [Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]
  · by_cases jw : j< w
    · simp [hj,jw] at bit ⊢
      simp [bit]
    · simp [hj,jw]


theorem affine (w n x s : ℕ) (f : ℕ → ℕ) :
    word (2^w) n f * x + word (2^w) n (fun _ => s) =
      word (2^w) n (fun i => x*f i+s) := by
  simp only [word,Finset.sum_mul,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  ring

theorem rounded_digit {w n k shift x i : ℕ} (f : ℕ → ℕ) (hi : i < n) (layout : k+shift ≤ w)
    (cap : ∀ r < n, x*f r + (2^shift-1) < 2^w)
    (small : (x*f i+(2^shift-1))/2^shift < 2^k) (hk : 0 < k) :
    lane w i (((word (2^w) n f*x + word (2^w) n (fun _ => 2^shift-1)) >>> shift) &&&
      word (2^w) n (fun _ => 2^k-1)) = (x*f i+(2^shift-1))/2^shift := by
  have lm : ∀ r < n,2^k-1 < 2^w := by
    intro r hr
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k ≤ w)
    have pos := Nat.two_pow_pos k
    omega
  rw [lane_shift_mask layout (lane_word _ _ _ lm hi),affine,lane_word _ _ _ cap hi,
    Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt small]

end Ap105Words
end




section
namespace Ap105EdgeScan
open Ap105Edges

abbrev blockSize : ℕ := 4096
def walk {α : Type} (step : α → α) : ℕ → α → α
  | 0 => id
  | k+1 => fun p => walk step k (step p)

def inspectAll {α : Type} (step : α → α) (test : α → Bool) : ℕ → α → Bool
  | 0 => fun _ => true
  | k+1 => fun p => test p && inspectAll step test k (step p)

private theorem reorder (j i : ℕ) : j+(i+1)=(j+1)+i := by omega

theorem walk_ok {α : Type} (step : α → α) (P : ℕ → α → Prop)
    (next : ∀ j p, P j p → P (j+1) (step p)) (i j : ℕ) (p : α) (h : P j p) :
    P (j+i) (walk step i p) := by
  induction i generalizing j p with
  | zero => exact h
  | succ i ih =>
    rw [reorder j i,walk]
    exact ih (j+1) (step p) (next j p h)

theorem inspect_ok {α : Type} (step : α → α) (test : α → Bool) (k i : ℕ) (p : α)
    (h : inspectAll step test k p = true) (hi : i < k) : test (walk step i p) = true := by
  induction k generalizing i p with
  | zero => omega
  | succ k ih =>
    change (test p && inspectAll step test k (step p)) = true at h
    obtain ⟨hc,ht⟩ := Bool.and_eq_true_iff.mp h
    cases i with
    | zero => exact hc
    | succ i => exact ih i (step p) ht (by omega)

def step (p : ℕ × ℕ) : ℕ × ℕ := mul p unit
def advance := walk step
def check := inspectAll step exactEdge

theorem advance_covers {j : ℕ} {p : ℕ × ℕ} (h : Covers j p) (i : ℕ) :
    Covers (j+i) (advance i p) := walk_ok step Covers
      (fun idx row ok => @mul_covers idx 1 row unit ok unit_covers) i j p h

theorem check_point {k i : ℕ} {p : ℕ × ℕ} (h : check k p = true) (hi : i < k) :
    exactEdge (advance i p) = true := inspect_ok step exactEdge k i p h hi

def seed (b : ℕ) := atIndex (blockSize*b)
def block (b : ℕ) := check blockSize (seed b)
def point (j : ℕ) := advance (j % blockSize) (seed (j/blockSize))
def edge (j : ℕ) := up (point j).1

theorem point_covers (j : ℕ) : Covers j (point j) := by
  have h := advance_covers (atIndex_covers (blockSize*(j/blockSize))) (j % blockSize)
  simpa only [point,seed,Nat.div_add_mod] using h

theorem usable {j : ℕ} (h : block (j/blockSize) = true) : exactEdge (point j) = true :=
  @check_point blockSize (j % blockSize) (seed (j/blockSize)) h (Nat.mod_lt _ (by decide))

theorem edge_le_iff {j n : ℕ} (h : block (j/blockSize) = true) (hn : 0 < n) :
    edge j ≤ n ↔ j ≤ logBin n := (index_le (point_covers j) (usable h) hn).symm

def batch (first n : ℕ) : Bool := (List.range n).all (fun k => block (first+k))

theorem batch_block {first n b : ℕ} (h : batch first n = true) (hf : first ≤ b) (hd : b < first+n) :
    block b = true := by
  change (List.range n).all (fun k => block (first+k)) = true at h
  have p := List.all_eq_true.mp h (b-first) (List.mem_range.mpr (by omega))
  simpa only [show first+(b-first)=b by omega] using p

end Ap105EdgeScan
end


section
namespace Ap105Seeds
open Ap105Edges

-- generated by edges_gen.py (packed seed tables, shift lookups)
def midPacked : ℕ := 0x14811b1e1ea587be124ad91854a9500014811b1e1ea587be124ad9184050b0001476dd2045ac678d2bef4d46343f60001476dd2045ac678d2bef4d46201a8000146ca4402416a1ee6f5ef01572d7b000146ca4402416a1ee6f5ef0155ef0c0001462707b2bac20db403d8c766bf5d0001462707b2bac20db403d8c76583d6000145841cecf7b989ea2336e416e42a000145841cecf7b989ea2336e415abf0000144e183883d9e498e2998c09f16e5000144e183883d9e498e2998c09de15f0001443f3b5be616454cbecb63cc15660001443f3b5be616454cbecb63cae3be0001439d443f5f158ee3a4d178cb152d0001439d443f5f158ee3a4d178c9e68b000142fb9e0a2ad42c9e863aaf4ea674000142fb9e0a2ad42c9e863aaf4d7aa00001425a4893dfc3f9e4c1b99b1d35310001425a4893dfc3f9e4c1b99b1c0c2c000141b943b428868cd5ab1b786f41ce000141b943b428868cd5ab1b786e1a3d000141188f42c3e320f0bb08d7e2ca93000141188f42c3e320f0bb08d7e1a6d5000140782b1784bc86c72839308246ca000140782b1784bc86c72839308126be00013fd8170a520718b46605b0c0f82900013fd8170a520718b46605b0bfdbc400013f3852f326beb49b058960acfdc500013f3852f326beb49b058960abe43700013e98deaa11dcbaa377bdc0416d3300013e98deaa11dcbaa377bdc040570f00013df9ba07364e10fa30438508a14800013df9ba07364e10fa304385078dce00013d5ae4e2cae92c8aa9c6f2708d3b00013d5ae4e2cae92c8aa9c6f26f7cc800013cbc5f151a641eb4ce2e80a0938200013cbc5f151a641eb4ce2e809f866b00013c1e2876834aa7fa46011e99538200013c1e2876834aa7fa46011e98492600013b8040df77f44fa133af563babe500013b8040df77f44fa133af563aa4db00013ae2a8287e7a8049e0a7f3d3722900013ae2a8287e7a8049e0a7f3d26dc300013a455e2a30aea974e35d8f3b9b5000013a455e2a30aea974e35d8f3a99e7000139a862bd3c1065f7469e72f4de0c000139a862bd3c1065f7469e72f3df7e0001390bb5ba61c3a75a3bdbdde28d6b0001390bb5ba61c3a75a3bdbdde192070001386f56fa7686e623e3387f23e53d0001386f56fa7686e623e3387f22ecb4000137d3465662a95706b57050f8cc54000137d3465662a95706b57050f7d6710001373783a7220124f51ce5a01d1f150001373783a7220124f51ce5a01c2c6c0001369c0ec5c3e1b016cc5818d63edd0001369c0ec5c3e1b016cc5818d54ddf00013600e78b6b11d19d6303225f1c8600013600e78b6b11d19d6303225e2e5c000135660dd14dc22475ef18a4bf6b1f000135660dd14dc22475ef18a4be7fc5000134cb8170b58352d4e0c48cb85bdc000134cb8170b58352d4e0c48cb772c5000134314242ff3c689a011bfd99929d000134314242ff3c689a011bfd98ae4e0001339750219b212a8a019121d3bb480001339750219b212a8a019121d2d92d000132fdaae60ca8725b39b9f1420a07000132fdaae60ca8725b39b9f1412b56000132645269ea828f932a6d0fc53ca5000132645269ea828f932a6d0fc45ffd000131cb4686de8fad325e6c1820817a000131cb4686de8fad325e6c181fa7be000131328716a5d63c2c42063e763037000131328716a5d63c2c42063e7559ec0001309a13f3107962a88c51338553aa0001309a13f3107962a88c5133847ee500013001ecf601af700bd5c896355c6e00013001ecf601af700bd5c896348a6e00012f6a11f96fb855c4f9560c5d22aa00012f6a11f96fb855c4f9560c5c54ed00012ed282d763d424dcddf54e53069c00012ed282d763d424dcddf54e523abf00012e3b3f69fa39904648580b01452900012e3b3f69fa39904648580b007c9200012da4478b620c73eb551d8c3fdf5400012da4478b620c73eb551d8c3f18ed00012d0d9b15dd5460763d616d60c25800012d0d9b15dd5460763d616d5fff3d00012c7739e3c0f32bd308938876d80300012c7739e3c0f32bd30893887617ab00012be123cf749b8667cfb97a3972e500012be123cf749b8667cfb97a38b55500012b4b58b372c795013767c0c5f3a500012b4b58b372c795013767c0c5392400012ab5d86a48af8f70c6ed8735e99300012ab5d86a48af8f70c6ed8735316500012a20a2ce964063dac45aa752c1d200012a20a2ce964063dac45aa7520c960001298bb7bb0e125eb13e334becf93e0001298bb7bb0e125eb13e334bec4687000128f7170a755fd759eccfe9ce5156000128f7170a755fd759eccfe9cda0fc00012862c097a3fbe17c9692fb2fdad100012862c097a3fbe17c9692fb2f2ccc000127ceb43d844902f7a3480a5872b5000127ceb43d844902f7a3480a57c7260001273af1d7132fee788c2923d8a8e10001273af1d7132fee788c2923d800a7000126a7793f601642b5d730c008e4cc000126a7793f601642b5d730c0083efb000126144a518cd54e484d869647ddac000126144a518cd54e484d8696473aac0001258164e8cdb0d8211dfd9b44736d0001258164e8cdb0d8211dfd9b43d312000124eec8e0694dec9a9dc0a6a864f7000124eec8e0694dec9a9dc0a6a7c7060001245c7613b8a9af215a71e40b02da0001245c7613b8a9af215a71e40a67e2000123ca6c5e27103073322747760605000123ca6c5e27103073322747756d5900012338ab9b3213497226d3bf43fe1500012338ab9b3213497226d3bf436829000122a733a669817a88a3d1cc010dd1000122a733a669817a88a3d1cc007a4900012216045b6f5ccf9ced68838522d500012216045b6f5ccf9ced6883849139000121851d95f7d1c8917347cf03828a000121851d95f7d1c8917347cf02f40c000120f47f31c92e464fc01bec8f1a75000120f47f31c92e464fc01bec8e8eb000012064290abbd87c5bc17ae3e0325400012064290abbd87c5bc17ae3dfa8f300011fd41afcba45e6ed2490b4421eb900011fd41afcba45e6ed2490b441982400011f4454e3c0f2458c851086c7ff9000011f4454e3c0f2458c851086c77b3800011eb4d69bde569a322d12247d209e00011eb4d69bde569a322d12247c9e5f00011e25a00132e02ce425a35487535e00011e25a00132e02ce425a35486d42700011d96b0eff0e793d158f49a645b0200011d96b0eff0e793d158f49a63de5900011d0809445ca7bfe7882810d879e800011d0809445ca7bfe7882810d7ff8f00011c79a8dacc350de1d7e7d31288e800011c79a8dacc350de1d7e7d312110f00011beb8f8fa7745bcdb8078b420c6900011beb8f8fa7745bcdb8078b41970400011b5dbd3f68122303eb9254a449b200011b5dbd3f68122303eb9254a3d6b600011ad031c69979969377c3272e6f8f00011ad031c69979969377c3272dff1300011a42ed01d8cbc61c41827cbb8f4f00011a42ed01d8cbc61c41827cbb2145000119b5eecdd4d6c517221fcb4c4684000119b5eecdd4d6c517221fcb4bda4e0001192937074e0cd6893d18cdbac4f60001192937074e0cd6893d18cdba5ad90001189cc58b167b9d2061db648f3b1f0001189cc58b167b9d2061db648ed3fc000118109a3611c34fb645891ba5d3b1000118109a3611c34fb645891ba56ed800011784b4e5350df23861dd175be0a300011784b4e5350df23861dd175b7e82000116f91575870692f2476e554b3003000116f91575870692f2476e554acfa90001166dbbc41fd08c3832a0c9749e920001166dbbc41fd08c3832a0c97440da000115e2a7ae28feca6fb3aff16e3a86000115e2a7ae28feca6fb3aff16ddf2300011557d910dd8b16743b54fbf4ec3200011557d910dd8b16743b54fbf4936d000114cd4fc989cd64555ea19c6e4f73000114cd4fc989cd64555ea19c6df935000114430bb58b73266ca5bf0fba8717000114430bb58b73266ca5bf0fba331f000113b90cb25176a4c8ba56ba747808000113b90cb25176a4c8ba56ba74262a0001132f529d5c1658ebcb7f20af41130001132f529d5c1658ebcb7f20aef147000112a5dd543ccc4ddafe1cc4a65f5a000112a5dd543ccc4ddafe1cc4a612130001121cacb49645847cc1babcf8ee0f0001121cacb49645847cc1babcf8a32e00011193c09c1c595c43e2f28c2bd51f00011193c09c1c595c43e2f28c2b8c9e0001110b18e894010025358df29896080001110b18e894010025358df2984fc000011082b577d34ed7d5b1a019e244fb00011082b577d34ed7d5b1a019e2009700010ffa9627c165fd4edfe595ce279800010ffa9627c165fd4edfe595cde5d100010f72bad65671b69772cc4a3453ec00010f72bad65671b69772cc4a34147600010eeb23619b9cf3cdea9550ed4d0300010eeb23619b9cf3cdea9550ed0f7a00010e63cfa7ab09d17324137d6c58ca00010e63cfa7ab09d17324137d6c1dc700010ddcbf86afc91ef2b2991664812b00010ddcbf86afc91ef2b2991664485300010d55f2dce5d1e966e6b6d0a6cb0500010d55f2dce5d1e966e6b6d0a6946000010ccf698899f90a96647d01a2809700010ccf698899f90a96647d01a24c3200010c49236829e8bc292cfe63d66ba000010c49236829e8bc292cfe63d6390000010bc3205a04182f12ffe1a4580e2f00010bc3205a04182f12ffe1a457ddfa00010b3d603ca7c32730fadc469f35b200010b3d603ca7c32730fadc469f078c00010ab7e2eea4e19b185dfe3b43acd800010ab7e2eea4e19b185dfe3b4380fd00010a32a84e9c1f58145cc1cf95ae4300010a32a84e9c1f58145cc1cf9584cb000109adb03b3ed3aa50e4df5f2f3e39000109adb03b3ed3aa50e4df5f2f16c800010928fa934ef9093044ef6e13bec800010928fa934ef9093044ef6e13997b000108a487359f24c7c99df089ec044a000108a487359f24c7c99df089ebe139000108205601127ec98e0bd083abb72a000108205601127ec98e0bd083ab96060001079c66d49cb93b12722240b337650001079c66d49cb93b12722240b3189500010718b98f42084efbdb328b91b04100010718b98f42084efbdb328b91938c000106954e101719ff0c58b6f128c7f3000106954e101719ff0c58b6f128ad50000106122436410dd14e5659d75ea592000106122436410dd14e5659d75e8cd90001058f3be0f56ca15c4f6e970877650001058f3be0f56ca15c4f6e970860d00001050c94ef7a206dc2da1f7b86e7a40001050c94ef7a206dc2da1f7b86d34f0001048a2f41256c297afb6e1ff188a50001048a2f41256c297afb6e1ff17652000104080ab55de3917ab864b3e90bbf000104080ab55de3917ab864b3e8fb6f00010386272b9a630659d9dc4178fff000010386272b9a630659d9dc4178f1c800010304848362076a08d9411a1cf64c00010304848362076a08d9411a1cea1500010283229c4c260197edc31b41d9c400010283229c4c260197edc31b41cfb300010202015600445b0c326382bc771900010202015600445b0c326382bc6f0200010181209036103740de5591eb1d4500010181209036103740de5591eb173300010100802ab55777d28a2a42d26c8000010100802ab55777d28a2a42d26879000100802005560011127d41d5bd73df000100802005560011127d41d5bd71dd0001000000000000000000000000000000010000000000000000000000000000
def largePacked : ℕ := 0x149363c905ba3641d016406175debec7aa2d9830149363c905ba3641d016405797b00cbb270d4b9c10063f4e687ba1a43a35b9ef37c742d4f066022610063f4e687ba1a43a35b9e7959a6e4bf2b5a9490c7ad559d438e7c270c309dc5a681bb4aa007eca0c7ad559d438e7c270c309d67891f6284c1fa42e09b823857614764f43e201fa02dd847561f499a109b823857614764f43e201f57772f101ee54f6070791c3b06f8bea2dec48cc0d944c47c075c3050f0791c3b06f8bea2dec48cc0a10de30df92a1144805e521e7a16e51f9cd3c2ffcce9704c0b66241d605e521e7a16e51f9cd3c2ffa1751a5324d1ba108049750434675301b8d0e7cd03950d35af6b311dd049750434675301b8d0e7cce1d6e90e55ab4dfcc039355c8c6380ac5631b1fe61658137ff19dd315039355c8c6380ac5631b1fe476834d84565846f802c8dd1ab28b404414be72c1953a08cef4870cf002c8dd1ab28b404414be72c054dab6d3d44544ee022b2dc5c41dad89559eb9ee4894b6fc4bfb1da3022b2dc5c41dad89559eb9ed51c1c59fbd8a3d5101b05fa9b62e737d935b8c20a7db80beac226bc801b05fa9b62e737d935b8c1fe92d66adb7eb9b100150bba3796379a4fb6ad6b8853ba4cb9180e5350150bba3796379a4fb6ad6b7f23eaff6cbd3776301063f7612b0c0831ca6c3a124c4f0fffbc7619201063f7612b0c0831ca6c3a0b32b97f734645cbf00cc3d265776c3d25779eaed44582129af4f464300cc3d265776c3d25779eaececac91c0db6e221f009f0fb7309cb446d39190b93bb127c34f1cd65a009f0fb7309cb446d39190b8f81fd23210662e92007be08bdfd9cc72249abc11f21e1f8b4b71f1ea007be08bdfd9cc72249abc11bded943aa0138247006079c1866c71a93951d0a12b5a384f28488421006079c1866c71a93951d0a10322a25dbfc897e4004b22a1b5c327a2fd85a4a06821846b591e8ec8004b22a1b5c327a2fd85a4a04910419d595c372c003a83f23b18fe5bd524a5230bbf487cc0c4511b003a83f23b18fe5bd524a522f3c8684324e27a38002d9264d2d4d6b94153be3206088da6c1e4b658002d9264d2d4d6b94153be31f38a7abb9e73068c00237dcbf1e5709a9f9c19c1a1d256a4bbc8519b00237dcbf1e5709a9f9c19c19392202d2595a24f001ba4068aac2b6e3ee345f24cad81c2fb5927f0001ba4068aac2b6e3ee345f241af111c526cd736001586d0722b3eeb273019e82229b8846df29e64001586d0722b3eeb273019e819acf575c159b0a60010c3d3920962c88aafb2ae7714e2ae599b62400010c3d3920962c88aafb2ae708bab881c4c304b000d0e7a50f4ef0d7447f22b1fe7cd36430c248d000d0e7a50f4ef0d7447f22b1ad7208b5154d92e000a2b1fd3d9a57b6c33cdc406b5c2db8431ccef000a2b1fd3d9a57b6c33cdc402cdd009951c5e8b0007eb50b52076f91d6e88e86b84b3a4709871da0007eb50b52076f91d6e88e86881a1584a97205200062adfed51d7edccde68e842970b3533cefeac00062adfed51d7edccde68e8404323e7213a185d0004cda0fd41989f004e72bd63f8686b0bce29e00004cda0fd41989f004e72bd6230f2e9417516300003bda2cbd09f5ac214617da0dacda3c7f022810003bda2cbd09f5ac214617d9f7ad3f617468ccb0002e9cebf499c21839c79e0577008d3cba9ae970002e9cebf499c21839c79e0566186b5ef377eaf000244d5e6763fb814af09c1f63235fa65e4fb55000244d5e6763fb814af09c1f5610e4c580a9dfd0001c45aed0ad0c934cdc49d161cc819025059d80001c45aed0ad0c934cdc49d157bbbfacbf759300001604b68cf05f65faa9a6a96c6782b0d6cf0920001604b68cf05f65faa9a6a964ac98b52121c810001125e066b0b19418cc30a8412f73f120bd3d60001125e066b0b19418cc30a83b323bbc6ef6cb00000d5ad6dce21affc0dd9a3594afbc755854a700000d5ad6dce21affc0dd9a359012e72d958e8af0000a6698403cf5d9e663e22c1321b36f821a8160000a6698403cf5d9e663e22c0f9af98db5406070000819a18019394c0d960c5a444017deeddf01d0000819a18019394c0d960c5a4186181e4df0bbc000064ef201b01109a4a5dfda01a1a0df69cfc1e000064ef201b01109a4a5dfd9ff89b5011899c7d00004e9b87f67bb3f55976a72076086d2be70bc500004e9b87f67bb3f55976a7205c2e4dadbbe02700003d3838c6be0f13f06f356e50317b1daf55aa00003d3838c6be0f13f06f356e3c5afba095308300002fad89e179bab8eade0ff79c55c61ce2534500002fad89e179bab8eade0ff78d13095ba2d84100002521aeda32cd52be55232586be6dd283601d00002521aeda32cd52be5523257b01f85ad5e68400001ceb088b68e80402189797fd832071386b5000001ceb088b68e80402189797f480854fca353c000016857cfa1aa8a5555c5fc577a86dfd91774c000016857cfa1aa8a5555c5fc570b6f462c0ad430000118a2aae0aa05236b32b9a6a4f7da5ae7b8d0000118a2aae0aa05236b32b9a64faa941a5ad1800000da8f202dd9ace6612009a0f02e190daff0b00000da8f202dd9ace6612009a0ae8ad21abfcaa00000aa36c7cf69370b940b198f8e3a49ddfca4800000aa36c7cf69370b940b198f5bafb82cd750600000849012bc127fc962939e34f7ecdac0c141700000849012bc127fc962939e34d1021ba065abe00000673d70bc00f1f76d6312bc1731f07b0b1f900000673d70bc00f1f76d6312bbf941b2b61554600000506744d3b342fc9471e514e7e010ab292ce00000506744d3b342fc9471e514d0f7a9693fa14000003e9e441232817a615846a5801e92e01a70b000003e9e441232817a615846a56e80016f25c3c0000030c4623616ed2be2bc588ce8901c0088e1b0000030c4623616ed2be2bc588cdb0c2e735dcc40000025fad9065c78e3422d593ef94be13136da60000025fad9065c78e3422d593eeeebcb2c0089a000001d94295464477acc1b342a0631872a386cb000001d94295464477acc1b3429fe382119679a4000001709348c0ea4f8ce7e990cabe2a69f282a0000001709348c0ea4f8ce7e990ca5c7ae7f595450000011f0bf81e99fdeb6f20f7a58138e773cc0a0000011f0bf81e99fdeb6f20f7a536205ea8776d000000df8d5f6dcfe5cea20fb90ed7c54f33d565000000df8d5f6dcfe5cea20fb90e9e3a0949d237000000ae1a47c38a42cd0391f6e02324224afd76000000ae1a47c38a42cd0391f6dff6f4443e934400000087975e854001024911f8b8539b1ffba86700000087975e854001024911f8b831934e84ad3100000069993dd4f2d9524769d88f1cb94583f92300000069993dd4f2d9524769d88f02bcad687b2d000000523d8279edaef9c297debcc8b072ec5c3f000000523d8279edaef9c297debcb4cc82be55d2000000400c7d64d3386cbe779afc361947e5e6c0000000400c7d64d3386cbe779afc26d7e862747500000031e1995f5a550dde2e5fe379f1bab5f04600000031e1995f5a550dde2e5fe36e484aff6fed00000026d8f94a204bea5e1cc367a9dfacc458f500000026d8f94a204bea5e1cc367a0ecce1b544d0000001e4127437732b71f4a21b9a8efcb0e1bfb0000001e4127437732b71f4a21b9a21081571801000000178fee7792e44b31d15f1a3b40518dec45000000178fee7792e44b31d15f1a36037763ae550000001259ac48bf05d6ef81ba34439b796c0ef30000001259ac48bf05d6ef81ba343f9a2d9621550000000e4a8d2881edbe8d104a0b8cc6047e22e30000000e4a8d2881edbe8d104a0b89b4cb9d5c390000000b21485eae56c5b89b41198f81aba7a6620000000b21485eae56c5b89b41198d29778a346600000008ab060a3ee9fb197f2c4120085d12a7b100000008ab060a3ee9fb197f2c411e3d986b998e00000006c02d645ab2554d531d363389be32d3bb00000006c02d645ab2554d531d36322b1b5758df0000000541e7e56949d58110703259d4c82b0d4f0000000541e7e56949d58110703258c91e9b121c00000004183149596e9969f89de08835ab6f207000000004183149596e9969f89de087695852a0a700000003305549f35d91f97f63619f3157e3cce300000003305549f35d91f97f63619e948d7b7f0a000000027bc2ca9a6f9345d400b88cfb30f2b9ea000000027bc2ca9a6f9345d400b88c83374096e200000001ef218f1b001a42ce0a6504ec90f39c1400000001ef218f1b001a42ce0a6504919310f53000000001819bc560f6113356bf97e591acfb2d9800000001819bc560f6113356bf97e54c3f8951da000000012c4feb75b2ab028dc3ef45f9beb3fe0a000000012c4feb75b2ab028dc3ef45c5075c44cf00000000e9e22447727bf9f7b8937dbe40eb9dcb00000000e9e22447727bf9f7b8937d95dcf41cf600000000b6260748baec732d6a8cddc217feecf900000000b6260748baec732d6a8cdda36ffea182000000008ddb80af4269d9bc1c4193c76744a203000000008ddb80af4269d9bc1c4193b013a3fd05000000006e7a8abb4a83c5c639d5d11b3d8ceb48000000006e7a8abb4a83c5c639d5d1098f39ca7700000000560a773e54157e7c1faa301be56e1c3900000000560a773e54157e7c1faa300e7df92eb30000000043023a933ee5cd3d447c15c02b8f7a840000000043023a933ee5cd3d447c15b5fc76a73d00000000342fba11823b8110d5aee040827dcb8100000000342fba11823b8110d5aee038c30dac580000000028a490d2ccef1cb3d6d4f6a6e98fe2220000000028a490d2ccef1cb3d6d4f6a104f55732000000001fa7157c470f81c3655e1bc34c52e8d8000000001fa7157c470f81c3655e1bbed84edecd0000000018a6b027da0a789b8ca3d9c27906084b0000000018a6b027da0a789b8ca3d9bf1b0c1381000000001332c4d2b7c4a1061deff227ced62e02000000001332c4d2b7c4a1061deff225438ad5ee000000000ef3a035d579886a88bff5ca5aca9d03000000000ef3a035d579886a88bff5c86e295b59000000000ba4f53ea38636f85f007042fea8b427000000000ba4f53ea38636f85f007041889491e70000000009119289c3923dc4e45fbb1a37f33c4f0000000009119289c3923dc4e45fbb191f34b59b0000000007100adbac7dab4a4e2fea02826969de0000000007100adbac7dab4a4e2fea01af0ef3720000000005801ad754fa363912642e46342ee92f0000000005801ad754fa363912642e45944287ea000000000448a216abb76a9bc7e802a2984dea55000000000448a216abb76a9bc7e802a220a180760000000003560f0b0f980d1fa20f84dfd4c350ac0000000003560f0b0f980d1fa20f84df7acf13100000000002992442102d91286adc35d94e54cb8b0000000002992442102d91286adc35d90adacfb600000000020603487a3b1c6da37fe883483e6b4500000000020603487a3b1c6da37fe88315c16dfe0000000001936dc5690c08f37a9ae51faf9bedbf0000000001936dc5690c08f37a9ae51f898b142700000000013a30cf1ccbb3dd712d7e9f0ed5d13100000000013a30cf1ccbb3dd712d7e9ef28cfce60000000000f4b122790ddfb1298c83401a015d2d0000000000f4b122790ddfb1298c834004e075250000000000be90f6f83e92793e9812dea27d01090000000000be90f6f83e92793e9812de92d1f79b00000000009469c4cb819c78fb37d56c97047a4100000000009469c4cb819c78fb37d56c8b74fe300000000000739593abb7d46eb9bdc798c058ab2b0000000000739593abb7d46eb9bdc798b7c42cfc00000000005a0462b7877aa8b7cec5d7d8aee59d00000000005a0462b7877aa8b7cec5d7d259d9870000000000461afc4db59e7474902055e1503ca30000000000461afc4db59e7474902055dcab16e400000000003699205c4e74b0cf1ada77fd0279bf00000000003699205c4e74b0cf1ada77f9957c2400000000002a8565a144cdcde8ac7a4d364130fc00000000002a8565a144cdcde8ac7a4d33c4f5d80000000000211d8e4272d7b6a1aa6135955a70ca0000000000211d8e4272d7b6a1aa6135938bdeee000000000019ca53b781114af16de4a35b0fadee000000000019ca53b781114af16de4a359c0c97200000000001415e5bf6fb105f2d4bdfc540fda3300000000001415e5bf6fb105f2d4bdfc531d44c200000000000fa48385edf47e967751198aa748b300000000000fa48385edf47e9677511989fa64e200000000000c2eb7ec98f05d8ea6f61a6f7a6bce00000000000c2eb7ec98f05d8ea6f61a6f00f4db0000000000097cdc417a3f405a65732b33b1d2ba0000000000097cdc417a3f405a65732b335c650400000000000763992e35376b730ce8ee8835eb3800000000000763992e35376b730ce8ee87fa932f000000000005c12da416eb2fab7e8026f77ba39f000000000005c12da416eb2fab7e8026f75372a70000000000047b4ff993f15055f6e4658d55449c0000000000047b4ff993f15055f6e4658d3a34420000000000037d871db61f5dfcaea9e08a31a6790000000000037d871db61f5dfcaea9e08a20400c000000000002b7e151628aed2a6abf715885977c000000000002b7e151628aed2a6abf71587aad110000000000021df3b68cfb9ef7a986addc81e82f0000000000021df3b68cfb9ef7a986addc7b83d3000000000001a61298e1e069bc972dfefab861b9000000000001a61298e1e069bc972dfefab5124600000000000148b5e3c3e81866767bc3b69c414100000000000148b5e3c3e81866767bc3b69af74200000000000100000000000000000000000000000000000000010000000000000000000000000000
def mid (i : ℕ) : ℕ × ℕ := ((midPacked >>> (256*i)) % (1 <<< 128), (midPacked >>> (256*i+128)) % (1 <<< 128))
def large (i : ℕ) : ℕ × ℕ := ((largePacked >>> (320*i)) % (1 <<< 160), (largePacked >>> (320*i+160)) % (1 <<< 160))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem midTest : (List.range 128).all (fun i => mid i == atIndex (256*i)) = true := by decide +kernel

theorem mid_covers {i : ℕ} (hi : i < 128) : Covers (256*i) (mid i) := by
  have eq := beq_iff_eq.mp (List.all_eq_true.mp midTest i (List.mem_range.mpr hi))
  rw [show mid i = atIndex (256*i) from eq]
  exact atIndex_covers _


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem largeTest : (List.range 124).all (fun i => large i == atIndex (32768*i)) = true := by decide +kernel

theorem large_covers {i : ℕ} (hi : i < 124) : Covers (32768*i) (large i) := by
  have eq := beq_iff_eq.mp (List.all_eq_true.mp largeTest i (List.mem_range.mpr hi))
  rw [show large i = atIndex (32768*i) from eq]
  exact atIndex_covers _

def seed (b : ℕ) : ℕ × ℕ := bif Nat.blt b 15872 then mul (large (b/128)) (mid (b % 128)) else atIndex (256*b)

theorem seed_covers (b : ℕ) : Covers (256*b) (seed b) := by
  rw [seed]
  cases hb : Nat.blt b 15872
  · exact atIndex_covers _
  · have h : b < 15872 := Nat.blt_eq.mp hb
    have l := large_covers (i:=b/128) (by omega)
    have r := mid_covers (i:=b % 128) (Nat.mod_lt _ (by decide))
    have e := mul_covers l r
    rwa [show 32768*(b/128)+256*(b % 128)=256*b by omega] at e

end Ap105Seeds
end


section
namespace Ap105Tiles
open Ap105Words Ap105Edges Ap105EdgeScan Finset

abbrev tileSize : ℕ := 256
def rep : ℕ := (2^(288*tileSize)-1)/(2^288-1)
def roundInput := (2^224-1)*rep
def outputMask := (2^48-1)*rep
def packed (w x : ℕ) := (((w*x+roundInput) >>> 224) &&& outputMask)

def lower : ℕ := 0x1007f9fc5660d64bb1f78d22315e100000000000000000000000000000000000000000001007f1f85b63aa0551c892737335900000000000000000000000000000000000000000001007e9f464687a3d0887e23354a3e00000000000000000000000000000000000000000001007e1f0716f44f1d876b0651364e00000000000000000000000000000000000000000001007d9ec82780822c4d6afab3385b00000000000000000000000000000000000000000001007d1e89782c1ced1ea10c74034f00000000000000000000000000000000000000000001007c9e4b08f6ff504f382198cd3a00000000000000000000000000000000000000000001007c1e0cd9e109464362f20f645600000000000000000000000000000000000000000001007b9dceeaea1abf6f5bffaa481d00000000000000000000000000000000000000000001007b1d913c1213ac57658e1cc64a00000000000000000000000000000000000000000001007a9d53cd58d3fd8fc99af71bf800000000000000000000000000000000000000000001007a1d169ebe3ba3bcd9d5a29aae0000000000000000000000000000000000000000000100799cd9b0422a8f92ef975dd1700000000000000000000000000000000000000000000100791c9d01e480b1d66bdb38b9dd0000000000000000000000000000000000000000000100789c6093a51dfb5bb73610e9410000000000000000000000000000000000000000000100781c246583e25d0741ce8dc5ae0000000000000000000000000000000000000000000100779be87780adc7cd83551cbf210000000000000000000000000000000000000000000100771bacc99b602cb2fafbed8c970000000000000000000000000000000000000000000100769b715bd3d97ccc2f6eee6d310000000000000000000000000000000000000000000100761b362e29f9a93daecbc86d530000000000000000000000000000000000000000000100759afb409da0a33c0e99dbafcb0000000000000000000000000000000000000000000100751ac0932eae5c0bebc23bbaf60000000000000000000000000000000000000000000100749a8625dd02c501ea87abc9e40000000000000000000000000000000000000000000100741a4bf8a87dcf82b67e9b21810000000000000000000000000000000000000000000100739a120b90ff6d0302852169c700000000000000000000000000000000000000000001007319d85e96678f0788bafb0ade000000000000000000000000000000000000000000010072999ef1b89627250a79858e580000000000000000000000000000000000000000000100721965c4f76b2700504bbc045a000000000000000000000000000000000000000000010071992cd852c6804e29e6336ccd00000000000000000000000000000000000000000001007118f42bca8824d36e1f17249a00000000000000000000000000000000000000000001007098bbbf5e900664fae62556d40000000000000000000000000000000000000000000100701883930ebe16e7b53cab71fb00000000000000000000000000000000000000000001006f984ba6daf24850892d82a12d00000000000000000000000000000000000000000001006f1813fac30c8ca469c50c496100000000000000000000000000000000000000000001006e97dc8ec6ecd5f851092e8aab00000000000000000000000000000000000000000001006e17a562e67316713ff150c57500000000000000000000000000000000000000000001006d976e77217f40443e5e5823c100000000000000000000000000000000000000000001006d1737cb77f145b65b12a4266800000000000000000000000000000000000000000001006c97015fe9a9191cabaa0b366200000000000000000000000000000000000000000001006c16cb347686acdc4c91d73a0b00000000000000000000000000000000000000000001006b9695491e69f36a6100c22e5f00000000000000000000000000000000000000000001006b165f9de132df4c12eef2c46000000000000000000000000000000000000000000001006a962a32bec16316930df9023c00000000000000000000000000000000000000000001006a15f507b6f5716f18c0cae8ad00000000000000000000000000000000000000000001006995c01cc9aefd0ae213c11c48000000000000000000000000000000000000000000010069158b71f6cdf8af33b49392c40000000000000000000000000000000000000000000100689557073e32573158ea5644530000000000000000000000000000000000000000000100681522dc9fbc0b76a38d75e0ee00000000000000000000000000000000000000000001006794eef21b4b08746bffb489b900000000000000000000000000000000000000000001006714bb47b0bf41301124268e320000000000000000000000000000000000000000000100669487dd5ff8a8bef8572f2dbb0000000000000000000000000000000000000000000100661454b328d732468d667d5cd80000000000000000000000000000000000000000000100659421c90b3ad0fc4289088e8a00000000000000000000000000000000000000000001006513ef1f0703782590570d81b100000000000000000000000000000000000000000001006493bcb51c111b17f5c20b1268000000000000000000000000000000000000000000010064138a8b4a43ad38f80cbf0f660000000000000000000000000000000000000000000100639358a1917b21fe22c323135a0000000000000000000000000000000000000000000100631326f7f1976ced07b269626000000000000000000000000000000000000000000001006292f58e6a78819b3ee0f9cb4a00000000000000000000000000000000000000000001006212c464fbfe53ae66866e8d1b00000000000000000000000000000000000000000001006192937ba608d6dc23039140640000000000000000000000000000000000000000000100611262d26877feea1eda57c4b3000000000000000000000000000000000000000000010060923269432bbfae0aa5e131fb00000000000000000000000000000000000000000001006012024036040d0d9d1272cdff00000000000000000000000000000000000000000001005f91d25740e0dafe92d575057d00000000000000000000000000000000000000000001005f11a2ae63a21d86aea5706ab200000000000000000000000000000000000000000001005e9173459e27c8bbb9320ab52800000000000000000000000000000000000000000001005e11441cf051d0c3811c03c84200000000000000000000000000000000000000000001005d9115345a0029d3daed32bc6600000000000000000000000000000000000000000001005d10e68bdb12c832a11082ec7400000000000000000000000000000000000000000001005c90b8237369a035b3c9f1073c00000000000000000000000000000000000000000001005c1089fb22e4a642f92e8824f900000000000000000000000000000000000000000001005b905c12e963ced05d1c5ee0c400000000000000000000000000000000000000000001005b102e6ac6c70e63d13294761a00000000000000000000000000000000000000000001005a900102baee59934cc94de24b00000000000000000000000000000000000000000001005a0fd3dac5b9a504cce9b30a000000000000000000000000000000000000000000000100598fa6f2e708e56e5445ebe2b70000000000000000000000000000000000000000000100590f7a4b1ebc0f95eb311da04c0000000000000000000000000000000000000000000100588f4de36cb318519f9767e66e0000000000000000000000000000000000000000000100580f21bbd0cdf48784f5e1fe2a0000000000000000000000000000000000000000000100578ef5d44aec992db452980f730000000000000000000000000000000000000000000100570eca2cdaeefb4a4c34885e980000000000000000000000000000000000000000000100568e9ec580b50ff3709ba08de40000000000000000000000000000000000000000000100560e739e3c1ecc4f4af8bae3170000000000000000000000000000000000000000000100558e48b70d0c25940a259b90f40000000000000000000000000000000000000000000100550e1e0ff35d1107e25cee04c90000000000000000000000000000000000000000000100548df3a8eef184010d324238030000000000000000000000000000000000000000000100540dc981ffa973e5c98a0a05ba0000000000000000000000000000000000000000000100538d9f9b2564d62c5b919684430000000000000000000000000000000000000000000100530d75f46003a05b0cb71562b00000000000000000000000000000000000000000000100528d4c8daf65c8082ba18e4a7f0000000000000000000000000000000000000000000100520d2367136b42da0c28e045180000000000000000000000000000000000000000000100518cfa808bf40687074dbf256b0000000000000000000000000000000000000000000100510cd1da18e008d57b31b0f5830000000000000000000000000000000000000000000100508ca973ba0f3f9bcb0f0b68200000000000000000000000000000000000000000000100500c814d6f61a0c05f30f14e4d00000000000000000000000000000000000000000001004f8c596738b72239a4eb5010fe00000000000000000000000000000000000000000001004f0c31c115efba0e0e92dd2ea200000000000000000000000000000000000000000001004e8c0a5b06eb5e54137513bcce00000000000000000000000000000000000000000001004e0be3350b8a05322fd031edd100000000000000000000000000000000000000000001004d8bbc4f23aba4dee4cb369a5000000000000000000000000000000000000000000001004d0b95a94f3033a0b86ddecef900000000000000000000000000000000000000000001004c8b6f438df7a7ce3598a35e0900000000000000000000000000000000000000000001004c0b491ddfe1f7cdebfcb6750400000000000000000000000000000000000000000001004b8b233844cf1a16701401365100000000000000000000000000000000000000000001004b0afd92bc9f052e5b192156db00000000000000000000000000000000000000000001004a8ad82d4731afac4aff66bfc200000000000000000000000000000000000000000001004a0ab307e4671036e26ad133fc0000000000000000000000000000000000000000000100498a8e22941f1d84c8a80df9fa0000000000000000000000000000000000000000000100490a697d5639ce5ca9a475895d0000000000000000000000000000000000000000000100488a45182a97199535e6093c950000000000000000000000000000000000000000000100480a20f31116f615228371069200000000000000000000000000000000000000000001004789fd0e09995ad3291bf92c7900000000000000000000000000000000000000000001004709d96913fe3ed607cf90033b00000000000000000000000000000000000000000001004689b604302599348136c3b1630000000000000000000000000000000000000000000100460992df5def61155c5abff4b4000000000000000000000000000000000000000000010045896ffa9d3b8daf64ad4bebdc000000000000000000000000000000000000000000010045094d55edea16496a00c7e430000000000000000000000000000000000000000000010044892af14fdaf23a40802b2b550000000000000000000000000000000000000000000100440908ccc2ee18e8c0a701e4f800000000000000000000000000000000000000000001004388e6e8470381cbc7396ae48b00000000000000000000000000000000000000000001004308c543dbfb246a353c158af200000000000000000000000000000000000000000001004288a3df81b4f85aefec3fa8440000000000000000000000000000000000000000000100420882bb3810f544e0b7b3617e0000000000000000000000000000000000000000000100418861d6feef12def534c51a3f000000000000000000000000000000000000000000010041084132d62f48f01f1a51628d0000000000000000000000000000000000000000000100408820cebdb18f4f5437bae87f0000000000000000000000000000000000000000000100400800aab555dde38e6ce86e0700000000000000000000000000000000000000000001003f87e0c6bcfc2ca3cba242c2d400000000000000000000000000000000000000000001003f07c122d48473970dc0b2c17a00000000000000000000000000000000000000000001003e87a1befbceaad45aa99f521500000000000000000000000000000000000000000001003e07829b32baca82bc2eeb6f7300000000000000000000000000000000000000000001003d8763b77928cad9400af430fd00000000000000000000000000000000000000000001003d074513cef8a41ef7d88ed87800000000000000000000000000000000000000000001003c8726b0340a4eaaf90b06e3ce00000000000000000000000000000000000000000001003c07088ca83dc2e45ce61c22d100000000000000000000000000000000000000000001003b86eaa92b72f942407600d0ff00000000000000000000000000000000000000000001003b06cd05bd89ea4bc48757b34c00000000000000000000000000000000000000000001003a86afa25e628e980d9f3239e900000000000000000000000000000000000000000001003a06927f0ddcdece43f30ea61000000000000000000000000000000000000000000001003986759bcbd8d3a59360d633cb0000000000000000000000000000000000000000000100390658f8983665e52b66db47bc000000000000000000000000000000000000000000010038863c9572d58e643f1bd7a0f00000000000000000000000000000000000000000000100380620725b96460a0526ea8ea900000000000000000000000000000000000000000001003786048f525885cdb7b7972a2b00000000000000000000000000000000000000000001003705e8ec56fc46b6947dc2948600000000000000000000000000000000000000000001003685cd89696181dbdca1b2386f00000000000000000000000000000000000000000001003605b26689683064d4bc0a1009000000000000000000000000000000000000000000010035859783b6f04b88c4cdcaeeb6000000000000000000000000000000000000000000010035057ce0f1d9cc8ef83850cef500000000000000000000000000000000000000000001003485627e3a04accebdb551242100000000000000000000000000000000000000000001003405485b8f50e5af674ed93052000000000000000000000000000000000000000000010033852e78f19e70a84a574c5e330000000000000000000000000000000000000000000100330514d660cd4740bf61629ec600000000000000000000000000000000000000000001003284fb73dcbd6310223826cb5500000000000000000000000000000000000000000001003204e251654ebdbdd1d6f50b3400000000000000000000000000000000000000000001003184c96efa6151013061793d9f00000000000000000000000000000000000000000001003104b0cc9bd516a1a31bad679a00000000000000000000000000000000000000000001003084986a498a08769261d825bc0000000000000000000000000000000000000000000100300480480360206769a08b221400000000000000000000000000000000000000000001002f846865c937586b974ca18ddb00000000000000000000000000000000000000000001002f0450c39aefaa8a8cdb3e9fe000000000000000000000000000000000000000000001002e843961786910dbbeb9cc159000000000000000000000000000000000000000000001002e04223f61838586a445f8b95f00000000000000000000000000000000000000000001002d840b5d561f02c2b7c5b6ec8300000000000000000000000000000000000000000001002d03f4bb561b82d7765f3b34d500000000000000000000000000000000000000000001002c83de596159001c6010faceab00000000000000000000000000000000000000000001002c03c83777b774f8f7a9aa42bf00000000000000000000000000000000000000000001002b83b2559916dbe4c2c03c000a00000000000000000000000000000000000000000001002b039cb3c5572f6749abdef9a400000000000000000000000000000000000000000001002a838751fc586a18177bfd48ae00000000000000000000000000000000000000000001002a0372303dfa869eb9f03ad22d000000000000000000000000000000000000000000010029835d4e8a1d7fb2c17073f0f50000000000000000000000000000000000000000000100290348ace0a1501bc104bc238200000000000000000000000000000000000000000001002883344b4165f2b14e4d5cbde8000000000000000000000000000000000000000000010028032029ac4b625b017ad39fb4000000000000000000000000000000000000000000010027830c4821319a107545d1edd100000000000000000000000000000000000000000001002702f8a69ff894d946e73ad06d00000000000000000000000000000000000000000001002682e54528804dcd16102234e500000000000000000000000000000000000000000001002602d223baa8c01384e1cb93ae00000000000000000000000000000000000000000001002582bf425651e6e437e5a8ba3600000000000000000000000000000000000000000001002502aca0fb5bbd86d6055898d1000000000000000000000000000000000000000000010024829a3fa9a63f530882a614a500000000000000000000000000000000000000000001002402881e611167b07aef86dd9400000000000000000000000000000000000000000001002382763d217d3216db261a482500000000000000000000000000000000000000000001002302649beac99a0dd940a82b6900000000000000000000000000000000000000000001002282533abcd69b2d27919fc2f50000000000000000000000000000000000000000000100220242199784311c7a9b9694c80000000000000000000000000000000000000000000100218231387ab257938909475b3400000000000000000000000000000000000000000001002102209766410a5a0ba590f2d00000000000000000000000000000000000000000000100208210365a104547bd53754c65000000000000000000000000000000000000000000010020020015560004445b061862e100000000000000000000000000000000000000000001001f81f03459f04347a3b8bf355000000000000000000000000000000000000000000001001f01e09365c0fe595866cec48900000000000000000000000000000000000000000001001e81d132795231913c03cb158a00000000000000000000000000000000000000000001001e01c2119483d917137356372000000000000000000000000000000000000000000001001d81b330b735f122a5812f4beb00000000000000000000000000000000000000000001001d01a48fe14875fbbad931984d00000000000000000000000000000000000000000001001c81962f129b63fa1dff53946100000000000000000000000000000000000000000001001c01880e4b0eb7859b47a601e800000000000000000000000000000000000000000001001b817a2d8a826d1600ce53064200000000000000000000000000000000000000000001001b016c8cd0d681331e6f9d485b00000000000000000000000000000000000000000001001a815f2c1deaf074c5bfdf12a400000000000000000000000000000000000000000001001a01520b719fb782ca0389790800000000000000000000000000000000000000000001001981452acbd4d31500272382dd00000000000000000000000000000000000000000001001901388a2c6a3ff33eb74958d7000000000000000000000000000000000000000000010018812c29933ffaf55dd8ab77050000000000000000000000000000000000000000000100180120090036010337400de2c6000000000000000000000000000000000000000000010017811428732c4f14a62a4764a7000000000000000000000000000000000000000000010017010887ec02e231875440c6a700000000000000000000000000000000000000000001001680fd276a99b771b8f2f415c000000000000000000000000000000000000000000001001600f206eed0cbfd1aab6be82a00000000000000000000000000000000000000000001001580e72678881d0b8d8ac2a73d00000000000000000000000000000000000000000001001500dc86079fa7e4f3fe21dd6900000000000000000000000000000000000000000001001480d2259bf769e131cac1883300000000000000000000000000000000000000000001001400c805356f60682c05e76e2800000000000000000000000000000000000000000001001380be24d3e788f1c90ce678dd00000000000000000000000000000000000000000001001300b484773fe105f07d1e12e200000000000000000000000000000000000000000001001280ab241f58663c8b2bf989c200000000000000000000000000000000000000000001001200a203cc11163d831eef73f70000000000000000000000000000000000000000000100118099237d49eec0c383811aec00000000000000000000000000000000000000000001001100908332e2ed8e38a739e8ed000000000000000000000000000000000000000000010010808822ecbc107dcfefaedb2e000000000000000000000000000000000000000000010010008002aab5557777d27df7bf00000000000000000000000000000000000000000001000f8078226caeba731fcd4dc79300000000000000000000000000000000000000000001000f00708232883d78b85dccd45700000000000000000000000000000000000000000001000e806921fc21dca032f9b12aa400000000000000000000000000000000000000000001000e006201c95b96118206b7dfd800000000000000000000000000000000000000000001000d805b219a15680498d2a49c1d00000000000000000000000000000000000000000001000d0054816e2f50c16b8b41286200000000000000000000000000000000000000000001000c804e2145894e9fef365d005d00000000000000000000000000000000000000000001000c0048012003600819a9cce88200000000000000000000000000000000000000000001000b804220fd7d8371e1836a87fe00000000000000000000000000000000000000000001000b003c80ddd7b7653e211406d500000000000000000000000000000000000000000001000a803720c0f1fa7a2798abafab00000000000000000000000000000000000000000001000a003200a6ac4b5896b01795e4000000000000000000000000000000000000000000010009802d208ee6a8b884d5413f9b00000000000000000000000000000000000000000001000900288079811161ec161553a2000000000000000000000000000000000000000000010008802420665b842cc718834b7d0000000000000000000000000000000000000000000100080020005556000111127d2962000000000000000000000000000000000000000000010007801c20465083d6c5c1f7323e000000000000000000000000000000000000000000010007001880392b0eb5e164e7ab9f0000000000000000000000000000000000000000000100068015202dc59fb660b1469dd10000000000000000000000000000000000000000000100060012002400360040cd0d99c9000000000000000000000000000000000000000000010005800f201bbad0cb7f46378325000000000000000000000000000000000000000000010005000c8014d56f601a0ac05e3e000000000000000000000000000000000000000000010004800a200f3011160f60a5220b0000000000000000000000000000000000000000000100040008000aaab5555ddde38e3400000000000000000000000000000000000000000001000380062007255b9604607a050f000000000000000000000000000000000000000000010003000480048003600206676996000000000000000000000000000000000000000000010002800320029aac4b5625ab0174000000000000000000000000000000000000000000010002000200015556000044445b0200000000000000000000000000000000000000000001000180012000900036001033373e000000000000000000000000000000000000000000010001000080002aaab555577777d1000000000000000000000000000000000000000000010000800020000555560000111112000000000000000000000000000000000000000000010000000000000000000000000000

def upper : ℕ := 0x1007f9fc5660d64bb1f78d22317df00000000000000000000000000000000000000000001007f1f85b63aa0551c892737355500000000000000000000000000000000000000000001007e9f464687a3d0887e23354c3800000000000000000000000000000000000000000001007e1f0716f44f1d876b0651384600000000000000000000000000000000000000000001007d9ec82780822c4d6afab33a5000000000000000000000000000000000000000000001007d1e89782c1ced1ea10c74054200000000000000000000000000000000000000000001007c9e4b08f6ff504f382198cf2b00000000000000000000000000000000000000000001007c1e0cd9e109464362f20f664500000000000000000000000000000000000000000001007b9dceeaea1abf6f5bffaa4a0a00000000000000000000000000000000000000000001007b1d913c1213ac57658e1cc83500000000000000000000000000000000000000000001007a9d53cd58d3fd8fc99af71de200000000000000000000000000000000000000000001007a1d169ebe3ba3bcd9d5a29c960000000000000000000000000000000000000000000100799cd9b0422a8f92ef975dd3550000000000000000000000000000000000000000000100791c9d01e480b1d66bdb38bbc00000000000000000000000000000000000000000000100789c6093a51dfb5bb73610eb220000000000000000000000000000000000000000000100781c246583e25d0741ce8dc78d0000000000000000000000000000000000000000000100779be87780adc7cd83551cc0fe0000000000000000000000000000000000000000000100771bacc99b602cb2fafbed8e720000000000000000000000000000000000000000000100769b715bd3d97ccc2f6eee6f0b0000000000000000000000000000000000000000000100761b362e29f9a93daecbc86f2b0000000000000000000000000000000000000000000100759afb409da0a33c0e99dbb1a30000000000000000000000000000000000000000000100751ac0932eae5c0bebc23bbccc0000000000000000000000000000000000000000000100749a8625dd02c501ea87abcbb70000000000000000000000000000000000000000000100741a4bf8a87dcf82b67e9b23520000000000000000000000000000000000000000000100739a120b90ff6d030285216b9500000000000000000000000000000000000000000001007319d85e96678f0788bafb0caa000000000000000000000000000000000000000000010072999ef1b89627250a798590210000000000000000000000000000000000000000000100721965c4f76b2700504bbc0621000000000000000000000000000000000000000000010071992cd852c6804e29e6336e9200000000000000000000000000000000000000000001007118f42bca8824d36e1f17265d00000000000000000000000000000000000000000001007098bbbf5e900664fae62558960000000000000000000000000000000000000000000100701883930ebe16e7b53cab73ba00000000000000000000000000000000000000000001006f984ba6daf24850892d82a2ea00000000000000000000000000000000000000000001006f1813fac30c8ca469c50c4b1c00000000000000000000000000000000000000000001006e97dc8ec6ecd5f851092e8c6400000000000000000000000000000000000000000001006e17a562e67316713ff150c72c00000000000000000000000000000000000000000001006d976e77217f40443e5e58257600000000000000000000000000000000000000000001006d1737cb77f145b65b12a4281b00000000000000000000000000000000000000000001006c97015fe9a9191cabaa0b381300000000000000000000000000000000000000000001006c16cb347686acdc4c91d73bba00000000000000000000000000000000000000000001006b9695491e69f36a6100c2300c00000000000000000000000000000000000000000001006b165f9de132df4c12eef2c60b00000000000000000000000000000000000000000001006a962a32bec16316930df903e500000000000000000000000000000000000000000001006a15f507b6f5716f18c0caea5400000000000000000000000000000000000000000001006995c01cc9aefd0ae213c11ded000000000000000000000000000000000000000000010069158b71f6cdf8af33b49394670000000000000000000000000000000000000000000100689557073e32573158ea5645f40000000000000000000000000000000000000000000100681522dc9fbc0b76a38d75e28d00000000000000000000000000000000000000000001006794eef21b4b08746bffb48b5600000000000000000000000000000000000000000001006714bb47b0bf41301124268fcd0000000000000000000000000000000000000000000100669487dd5ff8a8bef8572f2f540000000000000000000000000000000000000000000100661454b328d732468d667d5e6f0000000000000000000000000000000000000000000100659421c90b3ad0fc428908901f00000000000000000000000000000000000000000001006513ef1f0703782590570d834400000000000000000000000000000000000000000001006493bcb51c111b17f5c20b13f9000000000000000000000000000000000000000000010064138a8b4a43ad38f80cbf10f50000000000000000000000000000000000000000000100639358a1917b21fe22c32314e90000000000000000000000000000000000000000000100631326f7f1976ced07b26963ed00000000000000000000000000000000000000000001006292f58e6a78819b3ee0f9ccd500000000000000000000000000000000000000000001006212c464fbfe53ae66866e8ea400000000000000000000000000000000000000000001006192937ba608d6dc23039141eb0000000000000000000000000000000000000000000100611262d26877feea1eda57c638000000000000000000000000000000000000000000010060923269432bbfae0aa5e1337f00000000000000000000000000000000000000000001006012024036040d0d9d1272cf8100000000000000000000000000000000000000000001005f91d25740e0dafe92d57506fa00000000000000000000000000000000000000000001005f11a2ae63a21d86aea5706c2d00000000000000000000000000000000000000000001005e9173459e27c8bbb9320ab6a200000000000000000000000000000000000000000001005e11441cf051d0c3811c03c9ba00000000000000000000000000000000000000000001005d9115345a0029d3daed32bddb00000000000000000000000000000000000000000001005d10e68bdb12c832a11082ede700000000000000000000000000000000000000000001005c90b8237369a035b3c9f108ae00000000000000000000000000000000000000000001005c1089fb22e4a642f92e88266900000000000000000000000000000000000000000001005b905c12e963ced05d1c5ee23200000000000000000000000000000000000000000001005b102e6ac6c70e63d13294778600000000000000000000000000000000000000000001005a900102baee59934cc94de3b400000000000000000000000000000000000000000001005a0fd3dac5b9a504cce9b30b670000000000000000000000000000000000000000000100598fa6f2e708e56e5445ebe41e0000000000000000000000000000000000000000000100590f7a4b1ebc0f95eb311da1b10000000000000000000000000000000000000000000100588f4de36cb318519f9767e7d10000000000000000000000000000000000000000000100580f21bbd0cdf48784f5e1ff8b0000000000000000000000000000000000000000000100578ef5d44aec992db4529810d00000000000000000000000000000000000000000000100570eca2cdaeefb4a4c34885ff30000000000000000000000000000000000000000000100568e9ec580b50ff3709ba08f3e0000000000000000000000000000000000000000000100560e739e3c1ecc4f4af8bae46f0000000000000000000000000000000000000000000100558e48b70d0c25940a259b92490000000000000000000000000000000000000000000100550e1e0ff35d1107e25cee061c0000000000000000000000000000000000000000000100548df3a8eef184010d324239550000000000000000000000000000000000000000000100540dc981ffa973e5c98a0a070a0000000000000000000000000000000000000000000100538d9f9b2564d62c5b919685900000000000000000000000000000000000000000000100530d75f46003a05b0cb71563fb0000000000000000000000000000000000000000000100528d4c8daf65c8082ba18e4bc80000000000000000000000000000000000000000000100520d2367136b42da0c28e0465f0000000000000000000000000000000000000000000100518cfa808bf40687074dbf26b00000000000000000000000000000000000000000000100510cd1da18e008d57b31b0f6c60000000000000000000000000000000000000000000100508ca973ba0f3f9bcb0f0b69610000000000000000000000000000000000000000000100500c814d6f61a0c05f30f14f8c00000000000000000000000000000000000000000001004f8c596738b72239a4eb50123b00000000000000000000000000000000000000000001004f0c31c115efba0e0e92dd2fdd00000000000000000000000000000000000000000001004e8c0a5b06eb5e54137513be0700000000000000000000000000000000000000000001004e0be3350b8a05322fd031ef0800000000000000000000000000000000000000000001004d8bbc4f23aba4dee4cb369b8500000000000000000000000000000000000000000001004d0b95a94f3033a0b86dded02c00000000000000000000000000000000000000000001004c8b6f438df7a7ce3598a35f3b00000000000000000000000000000000000000000001004c0b491ddfe1f7cdebfcb6763400000000000000000000000000000000000000000001004b8b233844cf1a16701401377f00000000000000000000000000000000000000000001004b0afd92bc9f052e5b1921580700000000000000000000000000000000000000000001004a8ad82d4731afac4aff66c0ec00000000000000000000000000000000000000000001004a0ab307e4671036e26ad135240000000000000000000000000000000000000000000100498a8e22941f1d84c8a80dfb1f0000000000000000000000000000000000000000000100490a697d5639ce5ca9a4758a800000000000000000000000000000000000000000000100488a45182a97199535e6093db60000000000000000000000000000000000000000000100480a20f31116f61522837107b100000000000000000000000000000000000000000001004789fd0e09995ad3291bf92d9600000000000000000000000000000000000000000001004709d96913fe3ed607cf90045600000000000000000000000000000000000000000001004689b604302599348136c3b27c0000000000000000000000000000000000000000000100460992df5def61155c5abff5cb000000000000000000000000000000000000000000010045896ffa9d3b8daf64ad4becf1000000000000000000000000000000000000000000010045094d55edea16496a00c7e543000000000000000000000000000000000000000000010044892af14fdaf23a40802b2c660000000000000000000000000000000000000000000100440908ccc2ee18e8c0a701e60700000000000000000000000000000000000000000001004388e6e8470381cbc7396ae59800000000000000000000000000000000000000000001004308c543dbfb246a353c158bfd00000000000000000000000000000000000000000001004288a3df81b4f85aefec3fa94d0000000000000000000000000000000000000000000100420882bb3810f544e0b7b362850000000000000000000000000000000000000000000100418861d6feef12def534c51b44000000000000000000000000000000000000000000010041084132d62f48f01f1a5163900000000000000000000000000000000000000000000100408820cebdb18f4f5437bae9810000000000000000000000000000000000000000000100400800aab555dde38e6ce86f0700000000000000000000000000000000000000000001003f87e0c6bcfc2ca3cba242c3d100000000000000000000000000000000000000000001003f07c122d48473970dc0b2c27500000000000000000000000000000000000000000001003e87a1befbceaad45aa99f530e00000000000000000000000000000000000000000001003e07829b32baca82bc2eeb706a00000000000000000000000000000000000000000001003d8763b77928cad9400af431f200000000000000000000000000000000000000000001003d074513cef8a41ef7d88ed96b00000000000000000000000000000000000000000001003c8726b0340a4eaaf90b06e4bf00000000000000000000000000000000000000000001003c07088ca83dc2e45ce61c23c000000000000000000000000000000000000000000001003b86eaa92b72f942407600d1ec00000000000000000000000000000000000000000001003b06cd05bd89ea4bc48757b43700000000000000000000000000000000000000000001003a86afa25e628e980d9f323ad300000000000000000000000000000000000000000001003a06927f0ddcdece43f30ea6f800000000000000000000000000000000000000000001003986759bcbd8d3a59360d634b00000000000000000000000000000000000000000000100390658f8983665e52b66db489f000000000000000000000000000000000000000000010038863c9572d58e643f1bd7a1d10000000000000000000000000000000000000000000100380620725b96460a0526ea8f8800000000000000000000000000000000000000000001003786048f525885cdb7b7972b0800000000000000000000000000000000000000000001003705e8ec56fc46b6947dc2956100000000000000000000000000000000000000000001003685cd89696181dbdca1b2394800000000000000000000000000000000000000000001003605b26689683064d4bc0a10e0000000000000000000000000000000000000000000010035859783b6f04b88c4cdcaef8b000000000000000000000000000000000000000000010035057ce0f1d9cc8ef83850cfc800000000000000000000000000000000000000000001003485627e3a04accebdb55124f200000000000000000000000000000000000000000001003405485b8f50e5af674ed93121000000000000000000000000000000000000000000010033852e78f19e70a84a574c5f000000000000000000000000000000000000000000000100330514d660cd4740bf61629f9100000000000000000000000000000000000000000001003284fb73dcbd6310223826cc1e00000000000000000000000000000000000000000001003204e251654ebdbdd1d6f50bfb00000000000000000000000000000000000000000001003184c96efa6151013061793e6500000000000000000000000000000000000000000001003104b0cc9bd516a1a31bad685e00000000000000000000000000000000000000000001003084986a498a08769261d8267e0000000000000000000000000000000000000000000100300480480360206769a08b22d400000000000000000000000000000000000000000001002f846865c937586b974ca18e9800000000000000000000000000000000000000000001002f0450c39aefaa8a8cdb3ea09b00000000000000000000000000000000000000000001002e843961786910dbbeb9cc164900000000000000000000000000000000000000000001002e04223f61838586a445f8ba1600000000000000000000000000000000000000000001002d840b5d561f02c2b7c5b6ed3800000000000000000000000000000000000000000001002d03f4bb561b82d7765f3b358800000000000000000000000000000000000000000001002c83de596159001c6010facf5d00000000000000000000000000000000000000000001002c03c83777b774f8f7a9aa436f00000000000000000000000000000000000000000001002b83b2559916dbe4c2c03c00b700000000000000000000000000000000000000000001002b039cb3c5572f6749abdefa4f00000000000000000000000000000000000000000001002a838751fc586a18177bfd495700000000000000000000000000000000000000000001002a0372303dfa869eb9f03ad2d4000000000000000000000000000000000000000000010029835d4e8a1d7fb2c17073f19a0000000000000000000000000000000000000000000100290348ace0a1501bc104bc242500000000000000000000000000000000000000000001002883344b4165f2b14e4d5cbe89000000000000000000000000000000000000000000010028032029ac4b625b017ad3a053000000000000000000000000000000000000000000010027830c4821319a107545d1ee6e00000000000000000000000000000000000000000001002702f8a69ff894d946e73ad10800000000000000000000000000000000000000000001002682e54528804dcd161022357e00000000000000000000000000000000000000000001002602d223baa8c01384e1cb944500000000000000000000000000000000000000000001002582bf425651e6e437e5a8bacb00000000000000000000000000000000000000000001002502aca0fb5bbd86d605589964000000000000000000000000000000000000000000010024829a3fa9a63f530882a6153600000000000000000000000000000000000000000001002402881e611167b07aef86de2300000000000000000000000000000000000000000001002382763d217d3216db261a48b200000000000000000000000000000000000000000001002302649beac99a0dd940a82bf400000000000000000000000000000000000000000001002282533abcd69b2d27919fc37e0000000000000000000000000000000000000000000100220242199784311c7a9b96954f0000000000000000000000000000000000000000000100218231387ab257938909475bb900000000000000000000000000000000000000000001002102209766410a5a0ba590f3530000000000000000000000000000000000000000000100208210365a104547bd53754ce6000000000000000000000000000000000000000000010020020015560004445b0618636000000000000000000000000000000000000000000001001f81f03459f04347a3b8bf35cd00000000000000000000000000000000000000000001001f01e09365c0fe595866cec50400000000000000000000000000000000000000000001001e81d132795231913c03cb160300000000000000000000000000000000000000000001001e01c2119483d917137356379700000000000000000000000000000000000000000001001d81b330b735f122a5812f4c6000000000000000000000000000000000000000000001001d01a48fe14875fbbad93198c000000000000000000000000000000000000000000001001c81962f129b63fa1dff5394d200000000000000000000000000000000000000000001001c01880e4b0eb7859b47a6025700000000000000000000000000000000000000000001001b817a2d8a826d1600ce5306af00000000000000000000000000000000000000000001001b016c8cd0d681331e6f9d48c600000000000000000000000000000000000000000001001a815f2c1deaf074c5bfdf130d00000000000000000000000000000000000000000001001a01520b719fb782ca0389796f00000000000000000000000000000000000000000001001981452acbd4d315002723834200000000000000000000000000000000000000000001001901388a2c6a3ff33eb749593a000000000000000000000000000000000000000000010018812c29933ffaf55dd8ab77660000000000000000000000000000000000000000000100180120090036010337400de325000000000000000000000000000000000000000000010017811428732c4f14a62a476504000000000000000000000000000000000000000000010017010887ec02e231875440c70200000000000000000000000000000000000000000001001680fd276a99b771b8f2f4161900000000000000000000000000000000000000000001001600f206eed0cbfd1aab6be88100000000000000000000000000000000000000000001001580e72678881d0b8d8ac2a79200000000000000000000000000000000000000000001001500dc86079fa7e4f3fe21ddbc00000000000000000000000000000000000000000001001480d2259bf769e131cac1888400000000000000000000000000000000000000000001001400c805356f60682c05e76e7700000000000000000000000000000000000000000001001380be24d3e788f1c90ce6792a00000000000000000000000000000000000000000001001300b484773fe105f07d1e132d00000000000000000000000000000000000000000001001280ab241f58663c8b2bf98a0b00000000000000000000000000000000000000000001001200a203cc11163d831eef743e0000000000000000000000000000000000000000000100118099237d49eec0c383811b3100000000000000000000000000000000000000000001001100908332e2ed8e38a739e930000000000000000000000000000000000000000000010010808822ecbc107dcfefaedb6f000000000000000000000000000000000000000000010010008002aab5557777d27df7fe00000000000000000000000000000000000000000001000f8078226caeba731fcd4dc7d000000000000000000000000000000000000000000001000f00708232883d78b85dccd49200000000000000000000000000000000000000000001000e806921fc21dca032f9b12add00000000000000000000000000000000000000000001000e006201c95b96118206b7e00f00000000000000000000000000000000000000000001000d805b219a15680498d2a49c5200000000000000000000000000000000000000000001000d0054816e2f50c16b8b41289500000000000000000000000000000000000000000001000c804e2145894e9fef365d008e00000000000000000000000000000000000000000001000c0048012003600819a9cce8b100000000000000000000000000000000000000000001000b804220fd7d8371e1836a882b00000000000000000000000000000000000000000001000b003c80ddd7b7653e2114070000000000000000000000000000000000000000000001000a803720c0f1fa7a2798abafd400000000000000000000000000000000000000000001000a003200a6ac4b5896b017960b000000000000000000000000000000000000000000010009802d208ee6a8b884d5413fc000000000000000000000000000000000000000000001000900288079811161ec161553c5000000000000000000000000000000000000000000010008802420665b842cc718834b9e0000000000000000000000000000000000000000000100080020005556000111127d2981000000000000000000000000000000000000000000010007801c20465083d6c5c1f7325b000000000000000000000000000000000000000000010007001880392b0eb5e164e7abba0000000000000000000000000000000000000000000100068015202dc59fb660b1469dea0000000000000000000000000000000000000000000100060012002400360040cd0d99e0000000000000000000000000000000000000000000010005800f201bbad0cb7f4637833a000000000000000000000000000000000000000000010005000c8014d56f601a0ac05e51000000000000000000000000000000000000000000010004800a200f3011160f60a5221c0000000000000000000000000000000000000000000100040008000aaab5555ddde38e4300000000000000000000000000000000000000000001000380062007255b9604607a051c0000000000000000000000000000000000000000000100030004800480036002066769a1000000000000000000000000000000000000000000010002800320029aac4b5625ab017d000000000000000000000000000000000000000000010002000200015556000044445b09000000000000000000000000000000000000000000010001800120009000360010333743000000000000000000000000000000000000000000010001000080002aaab555577777d4000000000000000000000000000000000000000000010000800020000555560000111113000000000000000000000000000000000000000000010000000000000000000000000000

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower_spec : lower = word (2^288) tileSize (fun i => (atIndex i).1) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem upper_spec : upper = word (2^288) tileSize (fun i => (atIndex i).2) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bias_spec : roundInput = word (2^288) tileSize (fun _ => 2^224-1) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem mask_spec : outputMask = word (2^288) tileSize (fun _ => 2^48-1) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem small_checked : (List.range tileSize).all (fun i => decide ((atIndex i).2 ≤ 2^113)) =
    true := by decide +kernel

theorem micro_upper {i : ℕ} (hi : i < tileSize) : (atIndex i).2 ≤ 2^113 :=
  of_decide_eq_true (List.all_eq_true.mp small_checked i (List.mem_range.mpr hi))

theorem ordered {j : ℕ} {p : ℕ × ℕ} (h : Covers j p) : p.1 ≤ p.2 := by
  exact_mod_cast h.1.trans h.2

def ceilProd (x y : ℕ) := (x*y+(2^224-1))/2^224

theorem packed_at {i x w : ℕ} (f : ℕ → ℕ) (hw : w = word (2^288) tileSize f)
    (hx : x ≤ 2^158) (hf : ∀ i < tileSize, f i ≤ 2^113) (hi : i < tileSize) :
    lane 288 i (packed w x) = ceilProd x (f i) := by
  have limit (k : ℕ) (hk : k < tileSize) : x*f k + (2^224-1) ≤ (2^158)*(2^113)+(2^224-1) :=
    Nat.add_le_add_right (Nat.mul_le_mul hx (hf k hk)) _
  rw [packed,hw,bias_spec,mask_spec]
  apply rounded_digit _ hi (by decide)
  · intro k hk
    exact (limit k hk).trans_lt (by decide)
  · exact (Nat.div_le_div_right (limit i hi)).trans_lt (by decide)
  · decide

def seedAt (b : ℕ) := Ap105Seeds.seed b
def passes (b : ℕ) : Bool :=
  let p := seedAt b
  decide (p.2 ≤ 2^158) && (packed lower p.1 == packed upper p.2)

def edge (j : ℕ) := ceilProd (seedAt (j/tileSize)).1 (atIndex (j % tileSize)).1

private theorem match_at {b i : ℕ} (h : passes b = true) (hi : i < tileSize) :
    ceilProd (seedAt b).1 (atIndex i).1 = ceilProd (seedAt b).2 (atIndex i).2 := by
  change (decide ((seedAt b).2 ≤ 2^158) && (packed lower (seedAt b).1 == packed upper (seedAt b).2)) = true at h
  obtain ⟨hcap,hval⟩ := Bool.and_eq_true_iff.mp h
  have cap := of_decide_eq_true hcap
  have low := packed_at (fun k => (atIndex k).1) lower_spec ((ordered (Ap105Seeds.seed_covers b)).trans cap)
    (fun k hk => (ordered (atIndex_covers k)).trans (micro_upper hk)) hi
  have high := packed_at (fun k => (atIndex k).2) upper_spec cap (fun k hk => micro_upper hk) hi
  exact low.symm.trans ((congrArg (lane 288 i) (beq_iff_eq.mp hval)).trans high)

private theorem ceilProd_le (x y n : ℕ) : ceilProd x y ≤ n ↔ x*y ≤ n*2^224 := by
  dsimp only [ceilProd]
  norm_num1
  omega

theorem le_index {n j : ℕ} (h : passes (j/tileSize) = true) (hn : 0 < n) :
    edge j ≤ n ↔ j ≤ logBin n := by
  let b := j/tileSize
  let i := j % tileSize
  let p := seedAt b
  let r := atIndex i
  have close : ceilProd p.1 r.1 = ceilProd p.2 r.2 := match_at h (Nat.mod_lt _ (by decide))
  have left := Ap105Seeds.seed_covers b
  have right := atIndex_covers i
  have hl : (p.1:ℝ)*r.1 ≤ (scale*Real.exp (((tileSize*b:ℕ):ℝ)/131072))*
      (scale*Real.exp ((i:ℝ)/131072)) :=
    mul_le_mul left.1 right.1 (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Real.exp_pos _).le)
  have hu : (scale*Real.exp (((tileSize*b:ℕ):ℝ)/131072))*(scale*Real.exp ((i:ℝ)/131072)) ≤ (p.2:ℝ)*r.2 :=
    mul_le_mul left.2 right.2 (mul_nonneg (by norm_num) (Real.exp_pos _).le) (Nat.cast_nonneg _)
  have step : (scale*Real.exp (((tileSize*b:ℕ):ℝ)/131072))*(scale*Real.exp ((i:ℝ)/131072)) =
      (2:ℝ)^224 * Real.exp ((j:ℝ)/131072) := by
    have eq : tileSize*b+i=j := Nat.div_add_mod j tileSize
    have es : (((tileSize*b:ℕ):ℝ)/131072)+(i:ℝ)/131072 = (j:ℝ)/131072 := by
      rw [← add_div,← Nat.cast_add,eq]
    rw [show (scale*Real.exp (((tileSize*b:ℕ):ℝ)/131072))*(scale*Real.exp ((i:ℝ)/131072)) =
      ((scale:ℝ)*scale)*(Real.exp (((tileSize*b:ℕ):ℝ)/131072)*Real.exp ((i:ℝ)/131072)) by ring,
      ← Real.exp_add,es]
    norm_num
  rw [step] at hl hu
  have hpos : (0:ℝ) < n := by exact_mod_cast hn
  have nn : 0 ≤ 131072 * Real.log (n:ℝ) := mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hn))
  rw [logBin,Nat.le_floor_iff nn,mul_comm (131072:ℝ),← div_le_iff₀ (by norm_num : (0:ℝ) < 131072),
    Real.le_log_iff_exp_le hpos]
  change ceilProd p.1 r.1 ≤ n ↔ Real.exp ((j:ℝ)/131072) ≤ n
  constructor
  · intro a
    have v := (ceilProd_le _ _ _).mp (close ▸ a)
    have z : (p.2:ℝ)*r.2 ≤ (n:ℝ)*2^224 := by exact_mod_cast v
    apply (le_of_mul_le_mul_left · (by norm_num : (0:ℝ) < 2^224))
    simpa only [mul_comm ((2:ℝ)^224) (n:ℝ)] using hu.trans z
  · intro a
    apply (ceilProd_le _ _ _).mpr
    have z := hl.trans (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 2^224))
    exact_mod_cast (by simpa only [mul_comm ((2:ℝ)^224) (n:ℝ)] using z : (p.1:ℝ)*r.1 ≤ (n:ℝ)*2^224)

end Ap105Tiles
end


section
namespace Ap105TilesChecked
open Ap105Tiles Ap105Edges

def Valid (first size : ℕ) : Prop := ∀ b, first ≤ b → b < first+size → passes b = true

private theorem joined {f i j : ℕ} (l : Valid f i) (r : Valid (f+i) j) : Valid f (i+j) := by
  intro b lo hi
  by_cases h : b < f+i
  · exact l b lo h
  · exact r b (by omega) (by omega)

def batch (f k : ℕ) : Bool := (List.range k).all (fun i => passes (f+i))

private theorem ofBatch {f k : ℕ} (h : batch f k = true) : Valid f k := by
  intro b lo hi
  change (List.range k).all (fun i => passes (f+i)) = true at h
  have pt := List.all_eq_true.mp h (b-f) (List.mem_range.mpr (by omega))
  exact (show f+(b-f)=b by omega) ▸ pt

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile0Checked : PLift (Valid 0 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile0 : Valid 0 128 := tile0Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile1Checked : PLift (Valid 128 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile1 : Valid 128 128 := tile1Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile2Checked : PLift (Valid 256 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile2 : Valid 256 128 := tile2Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile3Checked : PLift (Valid 384 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile3 : Valid 384 128 := tile3Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile4Checked : PLift (Valid 512 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile4 : Valid 512 128 := tile4Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile5Checked : PLift (Valid 640 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile5 : Valid 640 128 := tile5Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile6Checked : PLift (Valid 768 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile6 : Valid 768 128 := tile6Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile7Checked : PLift (Valid 896 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile7 : Valid 896 128 := tile7Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile8Checked : PLift (Valid 1024 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile8 : Valid 1024 128 := tile8Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile9Checked : PLift (Valid 1152 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile9 : Valid 1152 128 := tile9Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile10Checked : PLift (Valid 1280 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile10 : Valid 1280 128 := tile10Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile11Checked : PLift (Valid 1408 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile11 : Valid 1408 128 := tile11Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile12Checked : PLift (Valid 1536 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile12 : Valid 1536 128 := tile12Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile13Checked : PLift (Valid 1664 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile13 : Valid 1664 128 := tile13Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile14Checked : PLift (Valid 1792 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile14 : Valid 1792 128 := tile14Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile15Checked : PLift (Valid 1920 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile15 : Valid 1920 128 := tile15Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile16Checked : PLift (Valid 2048 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile16 : Valid 2048 128 := tile16Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile17Checked : PLift (Valid 2176 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile17 : Valid 2176 128 := tile17Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile18Checked : PLift (Valid 2304 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile18 : Valid 2304 128 := tile18Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile19Checked : PLift (Valid 2432 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile19 : Valid 2432 128 := tile19Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile20Checked : PLift (Valid 2560 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile20 : Valid 2560 128 := tile20Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile21Checked : PLift (Valid 2688 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile21 : Valid 2688 128 := tile21Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile22Checked : PLift (Valid 2816 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile22 : Valid 2816 128 := tile22Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile23Checked : PLift (Valid 2944 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile23 : Valid 2944 128 := tile23Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile24Checked : PLift (Valid 3072 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile24 : Valid 3072 128 := tile24Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile25Checked : PLift (Valid 3200 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile25 : Valid 3200 128 := tile25Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile26Checked : PLift (Valid 3328 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile26 : Valid 3328 128 := tile26Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile27Checked : PLift (Valid 3456 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile27 : Valid 3456 128 := tile27Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile28Checked : PLift (Valid 3584 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile28 : Valid 3584 128 := tile28Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile29Checked : PLift (Valid 3712 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile29 : Valid 3712 128 := tile29Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile30Checked : PLift (Valid 3840 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile30 : Valid 3840 128 := tile30Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile31Checked : PLift (Valid 3968 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile31 : Valid 3968 128 := tile31Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile32Checked : PLift (Valid 4096 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile32 : Valid 4096 128 := tile32Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile33Checked : PLift (Valid 4224 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile33 : Valid 4224 128 := tile33Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile34Checked : PLift (Valid 4352 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile34 : Valid 4352 128 := tile34Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile35Checked : PLift (Valid 4480 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile35 : Valid 4480 128 := tile35Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile36Checked : PLift (Valid 4608 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile36 : Valid 4608 128 := tile36Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile37Checked : PLift (Valid 4736 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile37 : Valid 4736 128 := tile37Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile38Checked : PLift (Valid 4864 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile38 : Valid 4864 128 := tile38Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile39Checked : PLift (Valid 4992 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile39 : Valid 4992 128 := tile39Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile40Checked : PLift (Valid 5120 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile40 : Valid 5120 128 := tile40Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile41Checked : PLift (Valid 5248 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile41 : Valid 5248 128 := tile41Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile42Checked : PLift (Valid 5376 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile42 : Valid 5376 128 := tile42Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile43Checked : PLift (Valid 5504 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile43 : Valid 5504 128 := tile43Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile44Checked : PLift (Valid 5632 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile44 : Valid 5632 128 := tile44Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile45Checked : PLift (Valid 5760 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile45 : Valid 5760 128 := tile45Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile46Checked : PLift (Valid 5888 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile46 : Valid 5888 128 := tile46Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile47Checked : PLift (Valid 6016 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile47 : Valid 6016 128 := tile47Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile48Checked : PLift (Valid 6144 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile48 : Valid 6144 128 := tile48Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile49Checked : PLift (Valid 6272 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile49 : Valid 6272 128 := tile49Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile50Checked : PLift (Valid 6400 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile50 : Valid 6400 128 := tile50Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile51Checked : PLift (Valid 6528 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile51 : Valid 6528 128 := tile51Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile52Checked : PLift (Valid 6656 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile52 : Valid 6656 128 := tile52Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile53Checked : PLift (Valid 6784 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile53 : Valid 6784 128 := tile53Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile54Checked : PLift (Valid 6912 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile54 : Valid 6912 128 := tile54Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile55Checked : PLift (Valid 7040 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile55 : Valid 7040 128 := tile55Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile56Checked : PLift (Valid 7168 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile56 : Valid 7168 128 := tile56Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile57Checked : PLift (Valid 7296 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile57 : Valid 7296 128 := tile57Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile58Checked : PLift (Valid 7424 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile58 : Valid 7424 128 := tile58Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile59Checked : PLift (Valid 7552 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile59 : Valid 7552 128 := tile59Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile60Checked : PLift (Valid 7680 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile60 : Valid 7680 128 := tile60Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile61Checked : PLift (Valid 7808 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile61 : Valid 7808 128 := tile61Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile62Checked : PLift (Valid 7936 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile62 : Valid 7936 128 := tile62Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile63Checked : PLift (Valid 8064 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile63 : Valid 8064 128 := tile63Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile64Checked : PLift (Valid 8192 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile64 : Valid 8192 128 := tile64Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile65Checked : PLift (Valid 8320 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile65 : Valid 8320 128 := tile65Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile66Checked : PLift (Valid 8448 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile66 : Valid 8448 128 := tile66Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile67Checked : PLift (Valid 8576 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile67 : Valid 8576 128 := tile67Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile68Checked : PLift (Valid 8704 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile68 : Valid 8704 128 := tile68Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile69Checked : PLift (Valid 8832 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile69 : Valid 8832 128 := tile69Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile70Checked : PLift (Valid 8960 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile70 : Valid 8960 128 := tile70Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile71Checked : PLift (Valid 9088 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile71 : Valid 9088 128 := tile71Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile72Checked : PLift (Valid 9216 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile72 : Valid 9216 128 := tile72Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile73Checked : PLift (Valid 9344 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile73 : Valid 9344 128 := tile73Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile74Checked : PLift (Valid 9472 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile74 : Valid 9472 128 := tile74Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile75Checked : PLift (Valid 9600 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile75 : Valid 9600 128 := tile75Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile76Checked : PLift (Valid 9728 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile76 : Valid 9728 128 := tile76Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile77Checked : PLift (Valid 9856 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile77 : Valid 9856 128 := tile77Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile78Checked : PLift (Valid 9984 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile78 : Valid 9984 128 := tile78Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile79Checked : PLift (Valid 10112 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile79 : Valid 10112 128 := tile79Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile80Checked : PLift (Valid 10240 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile80 : Valid 10240 128 := tile80Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile81Checked : PLift (Valid 10368 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile81 : Valid 10368 128 := tile81Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile82Checked : PLift (Valid 10496 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile82 : Valid 10496 128 := tile82Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile83Checked : PLift (Valid 10624 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile83 : Valid 10624 128 := tile83Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile84Checked : PLift (Valid 10752 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile84 : Valid 10752 128 := tile84Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile85Checked : PLift (Valid 10880 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile85 : Valid 10880 128 := tile85Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile86Checked : PLift (Valid 11008 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile86 : Valid 11008 128 := tile86Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile87Checked : PLift (Valid 11136 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile87 : Valid 11136 128 := tile87Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile88Checked : PLift (Valid 11264 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile88 : Valid 11264 128 := tile88Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile89Checked : PLift (Valid 11392 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile89 : Valid 11392 128 := tile89Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile90Checked : PLift (Valid 11520 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile90 : Valid 11520 128 := tile90Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile91Checked : PLift (Valid 11648 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile91 : Valid 11648 128 := tile91Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile92Checked : PLift (Valid 11776 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile92 : Valid 11776 128 := tile92Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile93Checked : PLift (Valid 11904 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile93 : Valid 11904 128 := tile93Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile94Checked : PLift (Valid 12032 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile94 : Valid 12032 128 := tile94Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile95Checked : PLift (Valid 12160 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile95 : Valid 12160 128 := tile95Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile96Checked : PLift (Valid 12288 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile96 : Valid 12288 128 := tile96Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile97Checked : PLift (Valid 12416 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile97 : Valid 12416 128 := tile97Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile98Checked : PLift (Valid 12544 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile98 : Valid 12544 128 := tile98Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile99Checked : PLift (Valid 12672 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile99 : Valid 12672 128 := tile99Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile100Checked : PLift (Valid 12800 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile100 : Valid 12800 128 := tile100Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile101Checked : PLift (Valid 12928 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile101 : Valid 12928 128 := tile101Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile102Checked : PLift (Valid 13056 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile102 : Valid 13056 128 := tile102Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile103Checked : PLift (Valid 13184 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile103 : Valid 13184 128 := tile103Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile104Checked : PLift (Valid 13312 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile104 : Valid 13312 128 := tile104Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile105Checked : PLift (Valid 13440 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile105 : Valid 13440 128 := tile105Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile106Checked : PLift (Valid 13568 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile106 : Valid 13568 128 := tile106Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile107Checked : PLift (Valid 13696 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile107 : Valid 13696 128 := tile107Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile108Checked : PLift (Valid 13824 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile108 : Valid 13824 128 := tile108Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile109Checked : PLift (Valid 13952 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile109 : Valid 13952 128 := tile109Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile110Checked : PLift (Valid 14080 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile110 : Valid 14080 128 := tile110Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile111Checked : PLift (Valid 14208 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile111 : Valid 14208 128 := tile111Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile112Checked : PLift (Valid 14336 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile112 : Valid 14336 128 := tile112Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile113Checked : PLift (Valid 14464 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile113 : Valid 14464 128 := tile113Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile114Checked : PLift (Valid 14592 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile114 : Valid 14592 128 := tile114Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile115Checked : PLift (Valid 14720 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile115 : Valid 14720 128 := tile115Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile116Checked : PLift (Valid 14848 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile116 : Valid 14848 128 := tile116Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile117Checked : PLift (Valid 14976 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile117 : Valid 14976 128 := tile117Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile118Checked : PLift (Valid 15104 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile118 : Valid 15104 128 := tile118Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile119Checked : PLift (Valid 15232 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile119 : Valid 15232 128 := tile119Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile120Checked : PLift (Valid 15360 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile120 : Valid 15360 128 := tile120Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile121Checked : PLift (Valid 15488 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile121 : Valid 15488 128 := tile121Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile122Checked : PLift (Valid 15616 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile122 : Valid 15616 128 := tile122Checked.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def tile123Checked : PLift (Valid 15744 128) := ⟨ofBatch (by decide +kernel)⟩
private theorem tile123 : Valid 15744 128 := tile123Checked.down

private theorem cover1_0 : Valid 0 256 :=
  @joined 0 128 128 tile0 tile1

private theorem cover1_1 : Valid 256 256 :=
  @joined 256 128 128 tile2 tile3

private theorem cover1_2 : Valid 512 256 :=
  @joined 512 128 128 tile4 tile5

private theorem cover1_3 : Valid 768 256 :=
  @joined 768 128 128 tile6 tile7

private theorem cover1_4 : Valid 1024 256 :=
  @joined 1024 128 128 tile8 tile9

private theorem cover1_5 : Valid 1280 256 :=
  @joined 1280 128 128 tile10 tile11

private theorem cover1_6 : Valid 1536 256 :=
  @joined 1536 128 128 tile12 tile13

private theorem cover1_7 : Valid 1792 256 :=
  @joined 1792 128 128 tile14 tile15

private theorem cover1_8 : Valid 2048 256 :=
  @joined 2048 128 128 tile16 tile17

private theorem cover1_9 : Valid 2304 256 :=
  @joined 2304 128 128 tile18 tile19

private theorem cover1_10 : Valid 2560 256 :=
  @joined 2560 128 128 tile20 tile21

private theorem cover1_11 : Valid 2816 256 :=
  @joined 2816 128 128 tile22 tile23

private theorem cover1_12 : Valid 3072 256 :=
  @joined 3072 128 128 tile24 tile25

private theorem cover1_13 : Valid 3328 256 :=
  @joined 3328 128 128 tile26 tile27

private theorem cover1_14 : Valid 3584 256 :=
  @joined 3584 128 128 tile28 tile29

private theorem cover1_15 : Valid 3840 256 :=
  @joined 3840 128 128 tile30 tile31

private theorem cover1_16 : Valid 4096 256 :=
  @joined 4096 128 128 tile32 tile33

private theorem cover1_17 : Valid 4352 256 :=
  @joined 4352 128 128 tile34 tile35

private theorem cover1_18 : Valid 4608 256 :=
  @joined 4608 128 128 tile36 tile37

private theorem cover1_19 : Valid 4864 256 :=
  @joined 4864 128 128 tile38 tile39

private theorem cover1_20 : Valid 5120 256 :=
  @joined 5120 128 128 tile40 tile41

private theorem cover1_21 : Valid 5376 256 :=
  @joined 5376 128 128 tile42 tile43

private theorem cover1_22 : Valid 5632 256 :=
  @joined 5632 128 128 tile44 tile45

private theorem cover1_23 : Valid 5888 256 :=
  @joined 5888 128 128 tile46 tile47

private theorem cover1_24 : Valid 6144 256 :=
  @joined 6144 128 128 tile48 tile49

private theorem cover1_25 : Valid 6400 256 :=
  @joined 6400 128 128 tile50 tile51

private theorem cover1_26 : Valid 6656 256 :=
  @joined 6656 128 128 tile52 tile53

private theorem cover1_27 : Valid 6912 256 :=
  @joined 6912 128 128 tile54 tile55

private theorem cover1_28 : Valid 7168 256 :=
  @joined 7168 128 128 tile56 tile57

private theorem cover1_29 : Valid 7424 256 :=
  @joined 7424 128 128 tile58 tile59

private theorem cover1_30 : Valid 7680 256 :=
  @joined 7680 128 128 tile60 tile61

private theorem cover1_31 : Valid 7936 256 :=
  @joined 7936 128 128 tile62 tile63

private theorem cover1_32 : Valid 8192 256 :=
  @joined 8192 128 128 tile64 tile65

private theorem cover1_33 : Valid 8448 256 :=
  @joined 8448 128 128 tile66 tile67

private theorem cover1_34 : Valid 8704 256 :=
  @joined 8704 128 128 tile68 tile69

private theorem cover1_35 : Valid 8960 256 :=
  @joined 8960 128 128 tile70 tile71

private theorem cover1_36 : Valid 9216 256 :=
  @joined 9216 128 128 tile72 tile73

private theorem cover1_37 : Valid 9472 256 :=
  @joined 9472 128 128 tile74 tile75

private theorem cover1_38 : Valid 9728 256 :=
  @joined 9728 128 128 tile76 tile77

private theorem cover1_39 : Valid 9984 256 :=
  @joined 9984 128 128 tile78 tile79

private theorem cover1_40 : Valid 10240 256 :=
  @joined 10240 128 128 tile80 tile81

private theorem cover1_41 : Valid 10496 256 :=
  @joined 10496 128 128 tile82 tile83

private theorem cover1_42 : Valid 10752 256 :=
  @joined 10752 128 128 tile84 tile85

private theorem cover1_43 : Valid 11008 256 :=
  @joined 11008 128 128 tile86 tile87

private theorem cover1_44 : Valid 11264 256 :=
  @joined 11264 128 128 tile88 tile89

private theorem cover1_45 : Valid 11520 256 :=
  @joined 11520 128 128 tile90 tile91

private theorem cover1_46 : Valid 11776 256 :=
  @joined 11776 128 128 tile92 tile93

private theorem cover1_47 : Valid 12032 256 :=
  @joined 12032 128 128 tile94 tile95

private theorem cover1_48 : Valid 12288 256 :=
  @joined 12288 128 128 tile96 tile97

private theorem cover1_49 : Valid 12544 256 :=
  @joined 12544 128 128 tile98 tile99

private theorem cover1_50 : Valid 12800 256 :=
  @joined 12800 128 128 tile100 tile101

private theorem cover1_51 : Valid 13056 256 :=
  @joined 13056 128 128 tile102 tile103

private theorem cover1_52 : Valid 13312 256 :=
  @joined 13312 128 128 tile104 tile105

private theorem cover1_53 : Valid 13568 256 :=
  @joined 13568 128 128 tile106 tile107

private theorem cover1_54 : Valid 13824 256 :=
  @joined 13824 128 128 tile108 tile109

private theorem cover1_55 : Valid 14080 256 :=
  @joined 14080 128 128 tile110 tile111

private theorem cover1_56 : Valid 14336 256 :=
  @joined 14336 128 128 tile112 tile113

private theorem cover1_57 : Valid 14592 256 :=
  @joined 14592 128 128 tile114 tile115

private theorem cover1_58 : Valid 14848 256 :=
  @joined 14848 128 128 tile116 tile117

private theorem cover1_59 : Valid 15104 256 :=
  @joined 15104 128 128 tile118 tile119

private theorem cover1_60 : Valid 15360 256 :=
  @joined 15360 128 128 tile120 tile121

private theorem cover1_61 : Valid 15616 256 :=
  @joined 15616 128 128 tile122 tile123

private theorem cover2_0 : Valid 0 512 :=
  @joined 0 256 256 cover1_0 cover1_1

private theorem cover2_1 : Valid 512 512 :=
  @joined 512 256 256 cover1_2 cover1_3

private theorem cover2_2 : Valid 1024 512 :=
  @joined 1024 256 256 cover1_4 cover1_5

private theorem cover2_3 : Valid 1536 512 :=
  @joined 1536 256 256 cover1_6 cover1_7

private theorem cover2_4 : Valid 2048 512 :=
  @joined 2048 256 256 cover1_8 cover1_9

private theorem cover2_5 : Valid 2560 512 :=
  @joined 2560 256 256 cover1_10 cover1_11

private theorem cover2_6 : Valid 3072 512 :=
  @joined 3072 256 256 cover1_12 cover1_13

private theorem cover2_7 : Valid 3584 512 :=
  @joined 3584 256 256 cover1_14 cover1_15

private theorem cover2_8 : Valid 4096 512 :=
  @joined 4096 256 256 cover1_16 cover1_17

private theorem cover2_9 : Valid 4608 512 :=
  @joined 4608 256 256 cover1_18 cover1_19

private theorem cover2_10 : Valid 5120 512 :=
  @joined 5120 256 256 cover1_20 cover1_21

private theorem cover2_11 : Valid 5632 512 :=
  @joined 5632 256 256 cover1_22 cover1_23

private theorem cover2_12 : Valid 6144 512 :=
  @joined 6144 256 256 cover1_24 cover1_25

private theorem cover2_13 : Valid 6656 512 :=
  @joined 6656 256 256 cover1_26 cover1_27

private theorem cover2_14 : Valid 7168 512 :=
  @joined 7168 256 256 cover1_28 cover1_29

private theorem cover2_15 : Valid 7680 512 :=
  @joined 7680 256 256 cover1_30 cover1_31

private theorem cover2_16 : Valid 8192 512 :=
  @joined 8192 256 256 cover1_32 cover1_33

private theorem cover2_17 : Valid 8704 512 :=
  @joined 8704 256 256 cover1_34 cover1_35

private theorem cover2_18 : Valid 9216 512 :=
  @joined 9216 256 256 cover1_36 cover1_37

private theorem cover2_19 : Valid 9728 512 :=
  @joined 9728 256 256 cover1_38 cover1_39

private theorem cover2_20 : Valid 10240 512 :=
  @joined 10240 256 256 cover1_40 cover1_41

private theorem cover2_21 : Valid 10752 512 :=
  @joined 10752 256 256 cover1_42 cover1_43

private theorem cover2_22 : Valid 11264 512 :=
  @joined 11264 256 256 cover1_44 cover1_45

private theorem cover2_23 : Valid 11776 512 :=
  @joined 11776 256 256 cover1_46 cover1_47

private theorem cover2_24 : Valid 12288 512 :=
  @joined 12288 256 256 cover1_48 cover1_49

private theorem cover2_25 : Valid 12800 512 :=
  @joined 12800 256 256 cover1_50 cover1_51

private theorem cover2_26 : Valid 13312 512 :=
  @joined 13312 256 256 cover1_52 cover1_53

private theorem cover2_27 : Valid 13824 512 :=
  @joined 13824 256 256 cover1_54 cover1_55

private theorem cover2_28 : Valid 14336 512 :=
  @joined 14336 256 256 cover1_56 cover1_57

private theorem cover2_29 : Valid 14848 512 :=
  @joined 14848 256 256 cover1_58 cover1_59

private theorem cover2_30 : Valid 15360 512 :=
  @joined 15360 256 256 cover1_60 cover1_61

private theorem cover3_0 : Valid 0 1024 :=
  @joined 0 512 512 cover2_0 cover2_1

private theorem cover3_1 : Valid 1024 1024 :=
  @joined 1024 512 512 cover2_2 cover2_3

private theorem cover3_2 : Valid 2048 1024 :=
  @joined 2048 512 512 cover2_4 cover2_5

private theorem cover3_3 : Valid 3072 1024 :=
  @joined 3072 512 512 cover2_6 cover2_7

private theorem cover3_4 : Valid 4096 1024 :=
  @joined 4096 512 512 cover2_8 cover2_9

private theorem cover3_5 : Valid 5120 1024 :=
  @joined 5120 512 512 cover2_10 cover2_11

private theorem cover3_6 : Valid 6144 1024 :=
  @joined 6144 512 512 cover2_12 cover2_13

private theorem cover3_7 : Valid 7168 1024 :=
  @joined 7168 512 512 cover2_14 cover2_15

private theorem cover3_8 : Valid 8192 1024 :=
  @joined 8192 512 512 cover2_16 cover2_17

private theorem cover3_9 : Valid 9216 1024 :=
  @joined 9216 512 512 cover2_18 cover2_19

private theorem cover3_10 : Valid 10240 1024 :=
  @joined 10240 512 512 cover2_20 cover2_21

private theorem cover3_11 : Valid 11264 1024 :=
  @joined 11264 512 512 cover2_22 cover2_23

private theorem cover3_12 : Valid 12288 1024 :=
  @joined 12288 512 512 cover2_24 cover2_25

private theorem cover3_13 : Valid 13312 1024 :=
  @joined 13312 512 512 cover2_26 cover2_27

private theorem cover3_14 : Valid 14336 1024 :=
  @joined 14336 512 512 cover2_28 cover2_29

private theorem cover4_0 : Valid 0 2048 :=
  @joined 0 1024 1024 cover3_0 cover3_1

private theorem cover4_1 : Valid 2048 2048 :=
  @joined 2048 1024 1024 cover3_2 cover3_3

private theorem cover4_2 : Valid 4096 2048 :=
  @joined 4096 1024 1024 cover3_4 cover3_5

private theorem cover4_3 : Valid 6144 2048 :=
  @joined 6144 1024 1024 cover3_6 cover3_7

private theorem cover4_4 : Valid 8192 2048 :=
  @joined 8192 1024 1024 cover3_8 cover3_9

private theorem cover4_5 : Valid 10240 2048 :=
  @joined 10240 1024 1024 cover3_10 cover3_11

private theorem cover4_6 : Valid 12288 2048 :=
  @joined 12288 1024 1024 cover3_12 cover3_13

private theorem cover4_7 : Valid 14336 1536 :=
  @joined 14336 1024 512 cover3_14 cover2_30

private theorem cover5_0 : Valid 0 4096 :=
  @joined 0 2048 2048 cover4_0 cover4_1

private theorem cover5_1 : Valid 4096 4096 :=
  @joined 4096 2048 2048 cover4_2 cover4_3

private theorem cover5_2 : Valid 8192 4096 :=
  @joined 8192 2048 2048 cover4_4 cover4_5

private theorem cover5_3 : Valid 12288 3584 :=
  @joined 12288 2048 1536 cover4_6 cover4_7

private theorem cover6_0 : Valid 0 8192 :=
  @joined 0 4096 4096 cover5_0 cover5_1

private theorem cover6_1 : Valid 8192 7680 :=
  @joined 8192 4096 3584 cover5_2 cover5_3

private theorem cover7_0 : Valid 0 15872 :=
  @joined 0 8192 7680 cover6_0 cover6_1

theorem certified {j : ℕ} (hj : j ≤ 4063020) : passes (j/tileSize) = true :=
  cover7_0 (j/tileSize) (Nat.zero_le _) (by dsimp only [tileSize]; omega)

theorem cutoff {j m : ℕ} (hj : j ≤ 4063020) (hm : 0 < m) :
    edge j ≤ m ↔ j ≤ Ap105Edges.logBin m := le_index (certified hj) hm

end Ap105TilesChecked
end


section
namespace Ap105IntegerBin
open Ap105Edges Ap105Tiles

def search (test : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, l => l
  | k+1, l =>
    let m := l+2^k
    search test k (if test m then m else l)

theorem search_ok {f : ℕ → Bool} {g : ℕ} (eq : ∀ j, f j = true ↔ j ≤ g) (k l : ℕ)
    (hl : l ≤ g) (hu : g < l+2^k) : search f k l = g := by
  induction k generalizing l with
  | zero => simpa only [search] using (show l=g by simpa using (by omega : l=g))
  | succ k ih =>
    rw [search]
    rw [pow_succ] at hu
    split_ifs with h
    · exact ih _ ((eq _).mp h) (by omega)
    · exact ih _ hl (by have hn := mt (eq _).mpr h; omega)

def threshold (n j : ℕ) : Bool := decide (j ≤ 4063020) && decide (edge j ≤ n)
def bin (n : ℕ) := search (threshold n) 22 0

set_option maxHeartbeats 1000000 in
theorem last : 29001000000000 < edge 4063020 := by decide +kernel

theorem bin_eq {n : ℕ} (hn : 0 < n) (hu : n ≤ 29001000000000) : bin n = logBin n := by
  have hlast : ¬ edge 4063020 ≤ n := Nat.not_le.mpr (hu.trans_lt last)
  have cap : logBin n < 4063020 :=
    Nat.lt_of_not_ge (mt (Ap105TilesChecked.cutoff (j:=4063020) le_rfl hn).mpr hlast)
  have fit (j : ℕ) : threshold n j = true ↔ j ≤ logBin n := by
    simp only [threshold,Bool.and_eq_true_iff,decide_eq_true_eq]
    by_cases hj : j ≤ 4063020
    · simp only [hj,true_and,Ap105TilesChecked.cutoff hj hn]
    · constructor
      · rintro ⟨h,_⟩; exact False.elim (hj h)
      · intro h; exact False.elim (hj (h.trans cap.le))
  exact search_ok fit 22 0 (Nat.zero_le _) (cap.trans (by decide))

end Ap105IntegerBin
end



/-!
Group ring engine for the unit group of `ZMod 105`.

The unit group `(Z/105)^*` is `C2 x C2 x C4 x C3`, generated by `71` (the factor mod 3),
`76 = 31^3` (order two mod 7), `22` (order four mod 5) and `16 = 31^2` (order three mod 7).
Class `c = j1 + 2 * (j2 + 2 * (j3 + 4 * j4))` is the residue `71^j1 * 76^j2 * 22^j3 * 16^j4`.

Part A builds the 48-point transform over any commutative ring as a composite of one
dimensional stages (`C2`, `C2`, `C4`, `C3`), proving the convolution theorem and the inverse
(`48` times the class value) once, generically.  The transform lands in the ring
`T3 (T4 (T2 (T2 R)))`, built from products and `QuadraticAlgebra` (with `i^2 = -1` and
`w^2 = -1 - w`), so the 48 coordinates split as 8 rational, 4 Gaussian, 8 Eisenstein and
4 cyclotomic (twelfth roots) components.

Part B is the computation over natural numbers modulo `2^N` (masking, no division), with
Karatsuba products in the quadratic parts: 80 big products per general product and 56 per
square.  Every operation is shown to commute with the cast to `ZMod M` for any `M` dividing
`2^N`.

Part C reads the true class word back: the scaled inverse holds `48 * W = 16 * 3 * W`; four
guard bits and an exact division by `3` recover `W`.

Part D (numeric checks against the naive group ring product) lives in dev/tests/EngineTests.lean.
-/

namespace Ap105Fourier
open Finset

/-! ## Part A: the transform over a commutative ring -/

section Abstract

/-- Cyclic convolution of length `n`. -/
def cconv {S : Type} [CommRing S] (n : ℕ) (u v : ℕ → S) (j : ℕ) : S :=
  ∑ i ∈ range n, u i * v ((j + n - i) % n)

/-- Convolution over a finite abelian group with classes `0, ..., size - 1`, where
`cdiv c d` is the class of `c / d`. -/
def gconv {S : Type} [CommSemiring S] (size : ℕ) (cdiv : ℕ → ℕ → ℕ) (u v : ℕ → S) (c : ℕ) : S :=
  ∑ d ∈ range size, u d * v (cdiv c d)

/-- A transform of a group ring: forward map, scaled inverse, convolution theorem. -/
structure Tf (S O : Type) [CommRing S] [CommRing O] where
  size : ℕ
  cdiv : ℕ → ℕ → ℕ
  fwd : (ℕ → S) → O
  inv : O → ℕ → S
  congr : ∀ u v : ℕ → S, (∀ c < size, u c = v c) → fwd u = fwd v
  conv : ∀ u v : ℕ → S, fwd (gconv size cdiv u v) = fwd u * fwd v
  inv_fwd : ∀ (u : ℕ → S), ∀ c < size, inv (fwd u) c = (size : S) * u c

/-- One cyclic factor `C_n`: an additive map that turns cyclic convolution into products. -/
structure Stage (S O : Type) [CommRing S] [CommRing O] where
  n : ℕ
  npos : 0 < n
  fwd : (ℕ → S) → O
  inv : O → ℕ → S
  congr : ∀ u v : ℕ → S, (∀ j < n, u j = v j) → fwd u = fwd v
  add : ∀ u v : ℕ → S, fwd (fun j => u j + v j) = fwd u + fwd v
  zero : fwd (fun _ => 0) = 0
  conv : ∀ u v : ℕ → S, fwd (cconv n u v) = fwd u * fwd v
  inv_fwd : ∀ (u : ℕ → S), ∀ j < n, inv (fwd u) j = (n : S) * u j
  inv_nat : ∀ (k : ℕ) (x : O) (j : ℕ), inv ((k : O) * x) j = (k : S) * inv x j

/-- Class of a quotient in `C_n x H`, with classes `j + n * m`. -/
def cdivP (n : ℕ) (cd : ℕ → ℕ → ℕ) (c d : ℕ) : ℕ :=
  (c % n + n - d % n) % n + n * cd (c / n) (d / n)

theorem sum_range_mul {M : Type} [AddCommMonoid M] (n h : ℕ) (f : ℕ → M) :
    ∑ d ∈ range (n * h), f d = ∑ m ∈ range h, ∑ j ∈ range n, f (j + n * m) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]
    congr 1
    exact sum_congr rfl (fun j _ => by rw [add_comm])

variable {S T O : Type} [CommRing S] [CommRing T] [CommRing O]

theorem Stage.sum (st : Stage S T) {ι : Type} (s : Finset ι) (G : ι → ℕ → S) :
    st.fwd (fun j => ∑ m ∈ s, G m j) = ∑ m ∈ s, st.fwd (G m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using st.zero
  | insert a s ha ih =>
    rw [sum_insert ha, ← ih, ← st.add]
    exact congrArg st.fwd (funext (fun j => sum_insert ha))

theorem slice_conv (st : Stage S T) (h : ℕ) (cd : ℕ → ℕ → ℕ) (u v : ℕ → S) (m : ℕ) :
    st.fwd (fun j => gconv (st.n * h) (cdivP st.n cd) u v (j + st.n * m)) =
      gconv h cd (fun m => st.fwd (fun j => u (j + st.n * m)))
        (fun m => st.fwd (fun j => v (j + st.n * m))) m := by
  have hn := st.npos
  have e : ∀ j < st.n, gconv (st.n * h) (cdivP st.n cd) u v (j + st.n * m) =
      ∑ m' ∈ range h, cconv st.n (fun i => u (i + st.n * m'))
        (fun i => v (i + st.n * cd m m')) j := by
    intro j hj
    unfold gconv cconv
    rw [sum_range_mul]
    refine sum_congr rfl (fun m' _ => sum_congr rfl (fun i hi => ?_))
    have hi' : i < st.n := mem_range.mp hi
    congr 2
    unfold cdivP
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hn,
      Nat.add_mul_div_left _ _ hn, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hi',
      Nat.div_eq_of_lt hj, Nat.div_eq_of_lt hi', zero_add, zero_add]
  rw [st.congr _ _ e, st.sum]
  unfold gconv
  exact sum_congr rfl (fun m' _ => st.conv _ _)

/-- The composite transform of `C_n x H`. -/
def comp (st : Stage S T) (H : Tf T O) : Tf S O where
  size := st.n * H.size
  cdiv := cdivP st.n H.cdiv
  fwd u := H.fwd (fun m => st.fwd (fun j => u (j + st.n * m)))
  inv x c := st.inv (H.inv x (c / st.n)) (c % st.n)
  congr u v huv := by
    apply H.congr
    intro m hm
    apply st.congr
    intro j hj
    apply huv
    have : st.n * (m + 1) ≤ st.n * H.size := Nat.mul_le_mul_left _ hm
    rw [Nat.mul_succ] at this
    omega
  conv u v := by
    rw [← H.conv]
    exact congrArg H.fwd (funext (fun m => slice_conv st H.size H.cdiv u v m))
  inv_fwd u c hc := by
    have hn := st.npos
    have hm : c / st.n < H.size := by
      rw [Nat.div_lt_iff_lt_mul hn, mul_comm]; exact hc
    rw [H.inv_fwd _ _ hm, st.inv_nat, st.inv_fwd _ _ (Nat.mod_lt _ hn), Nat.mod_add_div]
    push_cast
    ring

/-- The trivial group. -/
def unitTf (S : Type) [CommRing S] : Tf S S where
  size := 1
  cdiv _ _ := 0
  fwd u := u 0
  inv x _ := x
  congr u v h := h 0 (by norm_num)
  conv u v := by simp [gconv]
  inv_fwd u c hc := by
    rw [Nat.lt_one_iff.mp hc]; simp

end Abstract

section Stages
variable (S : Type) [CommRing S]

abbrev T2 := S × S
abbrev T4 := S × S × QuadraticAlgebra S (-1) 0
abbrev T3 := S × QuadraticAlgebra S (-1) (-1)

/-- `C2`: sum and difference. -/
def stage2 : Stage S (T2 S) where
  n := 2
  npos := by norm_num
  fwd u := (u 0 + u 1, u 0 - u 1)
  inv x j := if j = 0 then x.1 + x.2 else x.1 - x.2
  congr u v h := by rw [h 0 (by norm_num), h 1 (by norm_num)]
  add u v := by ext <;> simp <;> ring
  zero := by ext <;> simp
  conv u v := by
    simp only [cconv, sum_range_succ, sum_range_zero]
    ext <;> simp <;> ring
  inv_fwd u j hj := by
    interval_cases j <;> simp <;> ring
  inv_nat k x j := by
    split_ifs <;> simp <;> ring

/-- `C4`: sum, the order two character, and the Gaussian component `(u0 - u2) + (u1 - u3) i`. -/
def stage4 : Stage S (T4 S) where
  n := 4
  npos := by norm_num
  fwd u := (u 0 + u 1 + u 2 + u 3, u 0 - u 1 + u 2 - u 3, ⟨u 0 - u 2, u 1 - u 3⟩)
  inv x j :=
    if j = 0 then x.1 + x.2.1 + 2 * x.2.2.re
    else if j = 1 then x.1 - x.2.1 + 2 * x.2.2.im
    else if j = 2 then x.1 + x.2.1 - 2 * x.2.2.re
    else x.1 - x.2.1 - 2 * x.2.2.im
  congr u v h := by rw [h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num)]
  add u v := by ext <;> simp <;> ring
  zero := by ext <;> simp
  conv u v := by
    simp only [cconv, sum_range_succ, sum_range_zero]
    ext <;> simp <;> ring
  inv_fwd u j hj := by
    interval_cases j <;> simp <;> ring
  inv_nat k x j := by
    split_ifs <;> simp <;> ring

/-- `C3`: sum and the Eisenstein component `(u0 - u2) + (u1 - u2) w`, `w^2 = -1 - w`. -/
def stage3 : Stage S (T3 S) where
  n := 3
  npos := by norm_num
  fwd u := (u 0 + u 1 + u 2, ⟨u 0 - u 2, u 1 - u 2⟩)
  inv x j :=
    if j = 0 then x.1 + 2 * x.2.re - x.2.im
    else if j = 1 then x.1 - x.2.re + 2 * x.2.im
    else x.1 - x.2.re - x.2.im
  congr u v h := by rw [h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num)]
  add u v := by ext <;> simp <;> ring
  zero := by ext <;> simp
  conv u v := by
    simp only [cconv, sum_range_succ, sum_range_zero]
    ext <;> simp <;> ring
  inv_fwd u j hj := by
    interval_cases j <;> simp <;> ring
  inv_nat k x j := by
    split_ifs <;> simp <;> ring

@[simp] theorem stage2_n : (stage2 S).n = 2 := rfl
@[simp] theorem stage4_n : (stage4 S).n = 4 := rfl
@[simp] theorem stage3_n : (stage3 S).n = 3 := rfl

/-- The ring holding the transform of `(Z/105)^*`. -/
abbrev Out := T3 (T4 (T2 (T2 S)))

/-- The 48-point transform: axes `C2` (generator 71), `C2` (76), `C4` (22), `C3` (16). -/
def tf48 : Tf S (Out S) :=
  comp (stage2 S) (comp (stage2 (T2 S)) (comp (stage4 (T2 (T2 S)))
    (comp (stage3 (T4 (T2 (T2 S)))) (unitTf _))))

/-- Class of `c / d` in the class numbering of `tf48`. -/
def cdiv48 (c d : ℕ) : ℕ := cdivP 2 (cdivP 2 (cdivP 4 (cdivP 3 (fun _ _ => 0)))) c d

theorem tf48_size : (tf48 S).size = 48 := rfl

theorem tf48_cdiv : (tf48 S).cdiv = cdiv48 := rfl

/-- Convolution theorem for the 48-point transform. -/
theorem fwd48_conv (f g : ℕ → S) :
    (tf48 S).fwd (gconv 48 cdiv48 f g) = (tf48 S).fwd f * (tf48 S).fwd g := by
  have h := (tf48 S).conv f g
  rwa [tf48_size, tf48_cdiv] at h

/-- Inversion: the scaled inverse returns `48 = 16 * 3` times each class value. -/
theorem inv48_fwd (f : ℕ → S) {c : ℕ} (hc : c < 48) :
    (tf48 S).inv ((tf48 S).fwd f) c = 48 * f c := by
  have h := (tf48 S).inv_fwd f c hc
  rw [tf48_size] at h
  rw [h]; norm_num

theorem tf48_inv (x : Out S) (c : ℕ) :
    (tf48 S).inv x c = (stage2 S).inv ((stage2 _).inv ((stage4 _).inv ((stage3 _).inv x
      (c / 2 / 2 / 4 % 3)) (c / 2 / 2 % 4)) (c / 2 % 2)) (c % 2) := by
  simp only [tf48, comp, unitTf, stage2_n, stage4_n, stage3_n]

theorem fwd48_congr {f g : ℕ → S} (h : ∀ c < 48, f c = g c) : (tf48 S).fwd f = (tf48 S).fwd g :=
  (tf48 S).congr f g (by rw [tf48_size]; exact h)

end Stages

/-! ### The class numbering is the unit group of `ZMod 105` -/

/-- Residue of class `c`. -/
def res (c : ℕ) : ℕ :=
  71 ^ (c % 2) * 76 ^ (c / 2 % 2) * 22 ^ (c / 4 % 4) * 16 ^ (c / 16) % 105

theorem res_div : ∀ c < 48, ∀ d < 48, res (cdiv48 c d) * res d % 105 = res c := by
  decide +kernel

theorem res_unit : ∀ c < 48, Nat.Coprime (res c) 105 := by decide +kernel

theorem res_inj : ∀ c < 48, ∀ d < 48, res c = res d → c = d := by decide +kernel

theorem cdiv48_lt : ∀ c < 48, ∀ d < 48, cdiv48 c d < 48 := by decide +kernel

/-- Class of a product. -/
def gop48 (a b : ℕ) : ℕ :=
  (a % 2 + b % 2) % 2 + 2 * ((a / 2 % 2 + b / 2 % 2) % 2) + 4 * ((a / 4 % 4 + b / 4 % 4) % 4) +
    16 * ((a / 16 + b / 16) % 3)

theorem res_gop : ∀ a < 48, ∀ b < 48, res (gop48 a b) = res a * res b % 105 := by decide +kernel

theorem cdiv_gop : ∀ a < 48, ∀ b < 48, cdiv48 (gop48 a b) a = b := by decide +kernel

theorem gop_cdiv : ∀ c < 48, ∀ a < 48, gop48 a (cdiv48 c a) = c := by decide +kernel

theorem gop48_eq_iff {a b c : ℕ} (ha : a < 48) (hb : b < 48) (hc : c < 48) :
    gop48 a b = c ↔ b = cdiv48 c a := by
  constructor
  · intro h; rw [← h, cdiv_gop a ha b hb]
  · intro h; rw [h, gop_cdiv c hc a ha]

/-- Class of a residue prime to 105 (discrete logarithm table). -/
def dl105 (r : ℕ) : ℕ := ((List.range 48).find? (fun c => res c == r % 105)).getD 0

theorem dl105_spec : ∀ r < 105, Nat.Coprime r 105 → dl105 r < 48 ∧ res (dl105 r) = r := by
  decide +kernel

/-! ## Part B: the computation modulo `2^N` -/

section NatEngine

/-- Reduction modulo `2^N` by masking. -/
def md (N x : ℕ) : ℕ := x &&& ((1 <<< N) - 1)

/-- A representative of `a - b` modulo `2^N`. -/
def sb (N a b : ℕ) : ℕ := a + ((1 <<< N) - md N b)

theorem md_eq (N x : ℕ) : md N x = x % 2 ^ N := by
  rw [md, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]

theorem md_lt (N x : ℕ) : md N x < 2 ^ N := by
  rw [md_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos N)

theorem pow_cast_zero {N M : ℕ} (hM : M ∣ 2 ^ N) : ((2 ^ N : ℕ) : ZMod M) = 0 :=
  (ZMod.natCast_eq_zero_iff _ _).mpr hM

theorem md_cast {N M : ℕ} (hM : M ∣ 2 ^ N) (x : ℕ) : ((md N x : ℕ) : ZMod M) = x := by
  conv_rhs => rw [← Nat.mod_add_div x (2 ^ N)]
  rw [md_eq, Nat.cast_add, Nat.cast_mul, pow_cast_zero hM, zero_mul, add_zero]

theorem sb_cast {N M : ℕ} (hM : M ∣ 2 ^ N) (a b : ℕ) : ((sb N a b : ℕ) : ZMod M) = a - b := by
  have hle : md N b ≤ 1 <<< N := by rw [Nat.one_shiftLeft]; exact (md_lt N b).le
  rw [sb, Nat.cast_add, Nat.cast_sub hle, md_cast hM, Nat.one_shiftLeft, pow_cast_zero hM]
  ring

/-- Operations of one coordinate model: values are natural numbers standing for classes modulo
`2^N`; `red` reduces every number below `2^N`. -/
structure Ops (X : Type) where
  add : X → X → X
  sub : X → X → X
  mul : X → X → X
  sq : X → X
  red : X → X

/-- The operations commute with a cast into a commutative ring. -/
structure Good {X Y : Type} [CommRing Y] (o : Ops X) (c : X → Y) : Prop where
  add : ∀ x y, c (o.add x y) = c x + c y
  sub : ∀ x y, c (o.sub x y) = c x - c y
  mul : ∀ x y, c (o.mul x y) = c x * c y
  sq : ∀ x, c (o.sq x) = c x * c x
  red : ∀ x, c (o.red x) = c x

/-- Natural numbers modulo `2^N`: one big product per product. -/
def natOps (N : ℕ) : Ops ℕ where
  add a b := a + b
  sub a b := sb N a b
  mul a b := md N (a * b)
  sq a := md N (a * a)
  red a := md N a

/-- Componentwise operations on a product. -/
def prodOps {X Y : Type} (o : Ops X) (p : Ops Y) : Ops (X × Y) where
  add x y := (o.add x.1 y.1, p.add x.2 y.2)
  sub x y := (o.sub x.1 y.1, p.sub x.2 y.2)
  mul x y := (o.mul x.1 y.1, p.mul x.2 y.2)
  sq x := (o.sq x.1, p.sq x.2)
  red x := (o.red x.1, p.red x.2)

/-- Gaussian model `re + im i`, `i^2 = -1`: three products per product, two per square. -/
def qiOps {X : Type} (o : Ops X) : Ops (X × X) where
  add x y := (o.add x.1 y.1, o.add x.2 y.2)
  sub x y := (o.sub x.1 y.1, o.sub x.2 y.2)
  mul x y :=
    let k1 := o.mul y.1 (o.add x.1 x.2)
    let k2 := o.mul x.1 (o.sub y.2 y.1)
    let k3 := o.mul x.2 (o.add y.1 y.2)
    (o.red (o.sub k1 k3), o.red (o.add k1 k2))
  sq x :=
    let b := o.mul x.1 x.2
    (o.mul (o.add x.1 x.2) (o.sub x.1 x.2), o.red (o.add b b))
  red x := (o.red x.1, o.red x.2)

/-- Eisenstein model `re + im w`, `w^2 = -1 - w`: three products per product, two per square. -/
def qwOps {X : Type} (o : Ops X) : Ops (X × X) where
  add x y := (o.add x.1 y.1, o.add x.2 y.2)
  sub x y := (o.sub x.1 y.1, o.sub x.2 y.2)
  mul x y :=
    let p := o.mul x.1 y.1
    let q := o.mul x.2 y.2
    let r := o.mul (o.add x.1 x.2) (o.add y.1 y.2)
    (o.red (o.sub p q), o.red (o.sub r (o.add p (o.add q q))))
  sq x :=
    (o.mul (o.sub x.1 x.2) (o.add x.1 x.2), o.mul x.2 (o.sub (o.add x.1 x.1) x.2))
  red x := (o.red x.1, o.red x.2)

def castP {X Y X' Y' : Type} (c : X → Y) (c' : X' → Y') (x : X × X') : Y × Y' := (c x.1, c' x.2)

def castI {X Y : Type} [CommRing Y] (c : X → Y) (x : X × X) : QuadraticAlgebra Y (-1) 0 :=
  ⟨c x.1, c x.2⟩

def castW {X Y : Type} [CommRing Y] (c : X → Y) (x : X × X) : QuadraticAlgebra Y (-1) (-1) :=
  ⟨c x.1, c x.2⟩

theorem natGood {N M : ℕ} (hM : M ∣ 2 ^ N) : Good (natOps N) (fun x : ℕ => (x : ZMod M)) where
  add x y := by simp [natOps]
  sub x y := by simp [natOps, sb_cast hM]
  mul x y := by simp [natOps, md_cast hM]
  sq x := by simp [natOps, md_cast hM]
  red x := by simp [natOps, md_cast hM]

theorem prodGood {X Y X' Y' : Type} [CommRing Y] [CommRing Y'] {o : Ops X} {o' : Ops X'}
    {c : X → Y} {c' : X' → Y'} (h : Good o c) (h' : Good o' c') :
    Good (prodOps o o') (castP c c') where
  add x y := by simp [prodOps, castP, h.add, h'.add]
  sub x y := by simp [prodOps, castP, h.sub, h'.sub]
  mul x y := by simp [prodOps, castP, h.mul, h'.mul]
  sq x := by simp [prodOps, castP, h.sq, h'.sq]
  red x := by simp [prodOps, castP, h.red, h'.red]

theorem qiGood {X Y : Type} [CommRing Y] {o : Ops X} {c : X → Y} (h : Good o c) :
    Good (qiOps o) (castI c) where
  add x y := by ext <;> simp [qiOps, castI, h.add]
  sub x y := by ext <;> simp [qiOps, castI, h.sub]
  mul x y := by ext <;> simp [qiOps, castI, h.add, h.sub, h.mul, h.red] <;> ring
  sq x := by ext <;> simp [qiOps, castI, h.add, h.sub, h.mul, h.red] <;> ring
  red x := by ext <;> simp [qiOps, castI, h.red]

theorem qwGood {X Y : Type} [CommRing Y] {o : Ops X} {c : X → Y} (h : Good o c) :
    Good (qwOps o) (castW c) where
  add x y := by ext <;> simp [qwOps, castW, h.add]
  sub x y := by ext <;> simp [qwOps, castW, h.sub]
  mul x y := by ext <;> simp [qwOps, castW, h.add, h.sub, h.mul, h.red] <;> ring
  sq x := by ext <;> simp [qwOps, castW, h.add, h.sub, h.mul] <;> ring
  red x := by ext <;> simp [qwOps, castW, h.red]

/-! ### Stage maps on the models -/

variable {X : Type}

def fwd2N (o : Ops X) (u : ℕ → X) : X × X :=
  (o.red (o.add (u 0) (u 1)), o.red (o.sub (u 0) (u 1)))

def fwd4N (o : Ops X) (u : ℕ → X) : X × X × (X × X) :=
  (o.red (o.add (o.add (u 0) (u 1)) (o.add (u 2) (u 3))),
   o.red (o.sub (o.add (u 0) (u 2)) (o.add (u 1) (u 3))),
   (o.red (o.sub (u 0) (u 2)), o.red (o.sub (u 1) (u 3))))

def fwd3N (o : Ops X) (u : ℕ → X) : X × (X × X) :=
  (o.red (o.add (o.add (u 0) (u 1)) (u 2)), (o.red (o.sub (u 0) (u 2)), o.red (o.sub (u 1) (u 2))))

def inv2N (o : Ops X) (x : X × X) (j : ℕ) : X :=
  if j = 0 then o.red (o.add x.1 x.2) else o.red (o.sub x.1 x.2)

def inv4N (o : Ops X) (x : X × X × (X × X)) (j : ℕ) : X :=
  if j = 0 then o.red (o.add (o.add x.1 x.2.1) (o.add x.2.2.1 x.2.2.1))
  else if j = 1 then o.red (o.add (o.sub x.1 x.2.1) (o.add x.2.2.2 x.2.2.2))
  else if j = 2 then o.red (o.sub (o.add x.1 x.2.1) (o.add x.2.2.1 x.2.2.1))
  else o.red (o.sub (o.sub x.1 x.2.1) (o.add x.2.2.2 x.2.2.2))

def inv3N (o : Ops X) (x : X × (X × X)) (j : ℕ) : X :=
  if j = 0 then o.red (o.sub (o.add x.1 (o.add x.2.1 x.2.1)) x.2.2)
  else if j = 1 then o.red (o.sub (o.add x.1 (o.add x.2.2 x.2.2)) x.2.1)
  else o.red (o.sub (o.sub x.1 x.2.1) x.2.2)

variable {Y : Type} [CommRing Y] {o : Ops X} {c : X → Y}

theorem fwd2N_cast (h : Good o c) (u : ℕ → X) :
    castP c c (fwd2N o u) = (stage2 Y).fwd (fun j => c (u j)) := by
  simp [fwd2N, castP, stage2, h.red, h.add, h.sub]

theorem fwd4N_cast (h : Good o c) (u : ℕ → X) :
    castP c (castP c (castI c)) (fwd4N o u) = (stage4 Y).fwd (fun j => c (u j)) := by
  simp only [fwd4N, castP, castI, stage4, h.red, h.add, h.sub, Prod.mk.injEq]
  exact ⟨by ring, by ring, trivial⟩

theorem fwd3N_cast (h : Good o c) (u : ℕ → X) :
    castP c (castW c) (fwd3N o u) = (stage3 Y).fwd (fun j => c (u j)) := by
  simp only [fwd3N, castP, castW, stage3, h.red, h.add, h.sub]

theorem inv2N_cast (h : Good o c) (x : X × X) (j : ℕ) :
    c (inv2N o x j) = (stage2 Y).inv (castP c c x) j := by
  simp only [inv2N, stage2, castP]
  split_ifs <;> simp [h.red, h.add, h.sub]

theorem inv4N_cast (h : Good o c) (x : X × X × (X × X)) (j : ℕ) :
    c (inv4N o x j) = (stage4 Y).inv (castP c (castP c (castI c)) x) j := by
  simp only [inv4N, stage4, castP, castI]
  split_ifs <;> simp [h.red, h.add, h.sub] <;> ring

theorem inv3N_cast (h : Good o c) (x : X × (X × X)) (j : ℕ) :
    c (inv3N o x j) = (stage3 Y).inv (castP c (castW c) x) j := by
  simp only [inv3N, stage3, castP, castW]
  split_ifs <;> simp [h.red, h.add, h.sub] <;> ring

/-! ### The 48 coordinate model -/

abbrev X2 := ℕ × ℕ
abbrev X3 := X2 × X2
abbrev X4 := X3 × X3 × (X3 × X3)
/-- 48 natural numbers: the transform of one class vector modulo `2^N`. -/
abbrev X5 := X4 × (X4 × X4)

def o1 (N : ℕ) : Ops ℕ := natOps N
def o2 (N : ℕ) : Ops X2 := prodOps (o1 N) (o1 N)
def o3 (N : ℕ) : Ops X3 := prodOps (o2 N) (o2 N)
def o4 (N : ℕ) : Ops X4 := prodOps (o3 N) (prodOps (o3 N) (qiOps (o3 N)))
def o5 (N : ℕ) : Ops X5 := prodOps (o4 N) (qwOps (o4 N))

abbrev c1 (M : ℕ) : ℕ → ZMod M := fun x => (x : ZMod M)
abbrev c2 (M : ℕ) : X2 → T2 (ZMod M) := castP (c1 M) (c1 M)
abbrev c3 (M : ℕ) : X3 → T2 (T2 (ZMod M)) := castP (c2 M) (c2 M)
abbrev c4 (M : ℕ) : X4 → T4 (T2 (T2 (ZMod M))) := castP (c3 M) (castP (c3 M) (castI (c3 M)))
/-- The cast of the 48 coordinates into the transform ring over `ZMod M`. -/
abbrev c5 (M : ℕ) : X5 → Out (ZMod M) := castP (c4 M) (castW (c4 M))

section
variable {N M : ℕ} (hM : M ∣ 2 ^ N)
include hM

theorem g1 : Good (o1 N) (c1 M) := natGood hM
theorem g2 : Good (o2 N) (c2 M) := prodGood (g1 hM) (g1 hM)
theorem g3 : Good (o3 N) (c3 M) := prodGood (g2 hM) (g2 hM)
theorem g4 : Good (o4 N) (c4 M) := prodGood (g3 hM) (prodGood (g3 hM) (qiGood (g3 hM)))
theorem g5 : Good (o5 N) (c5 M) := prodGood (g4 hM) (qwGood (g4 hM))
end

/-- Forward transform of the 48 class words modulo `2^N`. -/
def fwdN (N : ℕ) (P : ℕ → ℕ) : X5 :=
  fwd3N (o4 N) (fun j4 => fwd4N (o3 N) (fun j3 => fwd2N (o2 N) (fun j2 =>
    fwd2N (o1 N) (fun j1 => P (j1 + 2 * (j2 + 2 * (j3 + 4 * j4)))))))

/-- Product in the transform domain: 80 big products. -/
def mulN (N : ℕ) (x y : X5) : X5 := (o5 N).mul x y

/-- Square in the transform domain: 56 big products. -/
def sqN (N : ℕ) (x : X5) : X5 := (o5 N).sq x

/-- `48` times class word `c`, modulo `2^N`. -/
def invN (N : ℕ) (x : X5) (c : ℕ) : ℕ :=
  inv2N (o1 N) (inv2N (o2 N) (inv4N (o3 N) (inv3N (o4 N) x (c / 2 / 2 / 4 % 3))
    (c / 2 / 2 % 4)) (c / 2 % 2)) (c % 2)

theorem fwdN_cast {N M : ℕ} (hM : M ∣ 2 ^ N) (P : ℕ → ℕ) :
    c5 M (fwdN N P) = (tf48 (ZMod M)).fwd (fun c => (P c : ZMod M)) := by
  have e4 : ∀ u, c4 M (fwd4N (o3 N) u) = (stage4 _).fwd (fun j => c3 M (u j)) :=
    fun u => fwd4N_cast (g3 hM) u
  have e3 : ∀ u, c3 M (fwd2N (o2 N) u) = (stage2 _).fwd (fun j => c2 M (u j)) :=
    fun u => fwd2N_cast (g2 hM) u
  have e2 : ∀ u, c2 M (fwd2N (o1 N) u) = (stage2 _).fwd (fun j => c1 M (u j)) :=
    fun u => fwd2N_cast (g1 hM) u
  unfold fwdN
  refine (fwd3N_cast (g4 hM) _).trans ?_
  simp only [e4, e3, e2]
  simp [tf48, comp, unitTf, stage2_n, stage4_n, stage3_n]

theorem mulN_cast {N M : ℕ} (hM : M ∣ 2 ^ N) (x y : X5) :
    c5 M (mulN N x y) = c5 M x * c5 M y := (g5 hM).mul x y

theorem sqN_cast {N M : ℕ} (hM : M ∣ 2 ^ N) (x : X5) :
    c5 M (sqN N x) = c5 M x * c5 M x := (g5 hM).sq x

theorem invN_cast {N M : ℕ} (hM : M ∣ 2 ^ N) (x : X5) (c : ℕ) :
    ((invN N x c : ℕ) : ZMod M) = (tf48 (ZMod M)).inv (c5 M x) c := by
  have e : ((invN N x c : ℕ) : ZMod M) = c1 M (invN N x c) := rfl
  have e1 : ∀ x j, c1 M (inv2N (o1 N) x j) = (stage2 _).inv (c2 M x) j :=
    fun x j => inv2N_cast (g1 hM) x j
  have e2 : ∀ x j, c2 M (inv2N (o2 N) x j) = (stage2 _).inv (c3 M x) j :=
    fun x j => inv2N_cast (g2 hM) x j
  have e3 : ∀ x j, c3 M (inv4N (o3 N) x j) = (stage4 _).inv (c4 M x) j :=
    fun x j => inv4N_cast (g3 hM) x j
  have e4 : ∀ x j, c4 M (inv3N (o4 N) x j) = (stage3 _).inv (c5 M x) j :=
    fun x j => inv3N_cast (g4 hM) x j
  rw [e]
  unfold invN
  rw [e1, e2, e3, e4, tf48_inv]

/-- The engine computes `48` times the group ring product, modulo `2^N`. -/
theorem engine_mul {N M : ℕ} (hM : M ∣ 2 ^ N) (P Q : ℕ → ℕ) {c : ℕ} (hc : c < 48) :
    ((invN N (mulN N (fwdN N P) (fwdN N Q)) c : ℕ) : ZMod M) =
      ((48 * ∑ d ∈ range 48, P d * Q (cdiv48 c d) : ℕ) : ZMod M) := by
  rw [invN_cast hM, mulN_cast hM, fwdN_cast hM, fwdN_cast hM, ← fwd48_conv, inv48_fwd _ _ hc]
  unfold gconv
  push_cast
  rfl

theorem engine_sq {N M : ℕ} (hM : M ∣ 2 ^ N) (P : ℕ → ℕ) {c : ℕ} (hc : c < 48) :
    ((invN N (sqN N (fwdN N P)) c : ℕ) : ZMod M) =
      ((48 * ∑ d ∈ range 48, P d * P (cdiv48 c d) : ℕ) : ZMod M) := by
  rw [invN_cast hM, sqN_cast hM, fwdN_cast hM, ← fwd48_conv, inv48_fwd _ _ hc]
  unfold gconv
  push_cast
  rfl

end NatEngine

/-! ## Part C: powers, and reading the class words back (division by `48 = 16 * 3`) -/

section Read

/-- `k`-fold group ring power of a class vector (`k >= 1`). -/
def gpow {S : Type} [CommSemiring S] (f : ℕ → S) : ℕ → ℕ → S
  | 0 => f
  | k + 1 => gconv 48 cdiv48 f (gpow f k)

theorem fwd_gpow {S : Type} [CommRing S] (f : ℕ → S) (k : ℕ) :
    (tf48 S).fwd (gpow f k) = (tf48 S).fwd f ^ (k + 1) := by
  induction k with
  | zero => simp [gpow]
  | succ k ih => rw [gpow, fwd48_conv, ih]; ring

theorem gpow_cast {M : ℕ} (P : ℕ → ℕ) (k c : ℕ) :
    gpow (fun d => (P d : ZMod M)) k c = ((gpow P k c : ℕ) : ZMod M) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => simp only [gpow, gconv, ih]; push_cast; rfl

/-- Reduction of all 48 coordinates to `N` bits (lowers the precision of a cached value). -/
def redN (N : ℕ) (x : X5) : X5 := (o5 N).red x

theorem redN_cast {N M : ℕ} (hM : M ∣ 2 ^ N) (x : X5) : c5 M (redN N x) = c5 M x := (g5 hM).red x

/-- The power schedule `2 = 1 * 1`, `3 = 1 * 2`, `4 = 2 * 2`, `5 = 2 * 3`, `6 = 3 * 3`,
`7 = 3 * 4`.  The base transform is taken once at the precision `n 2` of level two; the operands
of level `k` are reduced to `n k` bits before its product. -/
def levels (n : ℕ → ℕ) (P : ℕ → ℕ) : ℕ → X5
  | 3 => mulN (n 3) (redN (n 3) (fwdN (n 2) P)) (redN (n 3) (levels n P 2))
  | 4 => sqN (n 4) (redN (n 4) (levels n P 2))
  | 5 => mulN (n 5) (redN (n 5) (levels n P 2)) (redN (n 5) (levels n P 3))
  | 6 => sqN (n 6) (redN (n 6) (levels n P 3))
  | 7 => mulN (n 7) (redN (n 7) (levels n P 3)) (redN (n 7) (levels n P 4))
  | _ => sqN (n 2) (fwdN (n 2) P)

/-- Precisions decrease with the level. -/
def Mono (n : ℕ → ℕ) : Prop := ∀ j k, 2 ≤ j → j ≤ k → k ≤ 7 → n k ≤ n j

theorem dvd_of_le {a b : ℕ} (h : a ≤ b) : 2 ^ a ∣ 2 ^ b := Nat.pow_dvd_pow 2 h

theorem levels_cast (n : ℕ → ℕ) (hn : Mono n) (P : ℕ → ℕ) (k : ℕ) (hk1 : 2 ≤ k) (hk : k ≤ 7)
    {M : ℕ} (hM : M ∣ 2 ^ n k) :
    c5 M (levels n P k) = (tf48 (ZMod M)).fwd (fun d => (P d : ZMod M)) ^ k := by
  have d : ∀ j, 2 ≤ j → j ≤ k → M ∣ 2 ^ n j := fun j h1 h2 =>
    hM.trans (dvd_of_le (hn j k h1 h2 hk))
  have d2 := d 2 le_rfl hk1
  have F := fwdN_cast d2 P
  have d3 := fun h => d 3 (by norm_num) h
  have d4 := fun h => d 4 (by norm_num) h
  interval_cases k <;> simp only [levels]
  · simp only [sqN_cast d2, F]; ring
  · simp only [mulN_cast (d3 le_rfl), redN_cast (d3 le_rfl), sqN_cast d2, F]; ring
  · simp only [sqN_cast (d4 le_rfl), redN_cast (d4 le_rfl), sqN_cast d2, F]; ring
  · have d5 := d 5 (by norm_num) le_rfl
    simp only [mulN_cast d5, redN_cast d5, mulN_cast (d3 (by norm_num)), redN_cast (d3 (by norm_num)),
      sqN_cast d2, F]; ring
  · have d6 := d 6 (by norm_num) le_rfl
    simp only [sqN_cast d6, redN_cast d6, mulN_cast (d3 (by norm_num)), redN_cast (d3 (by norm_num)),
      sqN_cast d2, F]; ring
  · have d7 := d 7 (by norm_num) le_rfl
    simp only [mulN_cast d7, redN_cast d7, mulN_cast (d3 (by norm_num)), redN_cast (d3 (by norm_num)),
      sqN_cast (d4 (by norm_num)), redN_cast (d4 (by norm_num)), sqN_cast d2, F]; ring

/-- Level `k` of the schedule is `48` times the `k`-fold group ring power, modulo `2^(n k)`. -/
theorem levels_inv (n : ℕ → ℕ) (hn : Mono n) (P : ℕ → ℕ) (k c : ℕ) (hk1 : 2 ≤ k) (hk : k ≤ 7)
    (hc : c < 48) :
    ((invN (n k) (levels n P k) c : ℕ) : ZMod (2 ^ n k)) =
      ((48 * gpow P (k - 1) c : ℕ) : ZMod (2 ^ n k)) := by
  rw [invN_cast dvd_rfl, levels_cast n hn P k hk1 hk dvd_rfl,
    show k = k - 1 + 1 by omega, ← fwd_gpow, Nat.add_sub_cancel, inv48_fwd _ _ hc, gpow_cast]
  push_cast; ring

/-- Exact quotient `W` from `z = (d * W) % 2^M` for `d = 1` or an odd prime `d`. -/
def divOdd (d M z : ℕ) : ℕ :=
  (z + ((((d - z % d) * ((1 <<< M) % d) ^ (d - 2)) % d) <<< M)) / d

theorem divOdd_eq (d M W : ℕ) (hd : d = 1 ∨ d.Prime) (hd2 : d ≠ 2) (hW : W < 2 ^ M) :
    divOdd d M (d * W % 2 ^ M) = W := by
  have hd0 : 0 < d := by rcases hd with h | h <;> [omega; exact h.pos]
  set z := d * W % 2 ^ M with hz
  set J := d * W / 2 ^ M with hJ
  have key : d * W = z + J * 2 ^ M := by rw [hz, hJ, mul_comm (d * W / 2 ^ M), Nat.mod_add_div]
  have hJd : J < d := by
    rw [hJ]; apply Nat.div_lt_of_lt_mul
    calc d * W < d * 2 ^ M := Nat.mul_lt_mul_of_pos_left hW hd0
      _ = 2 ^ M * d := mul_comm _ _
  have hj : ((d - z % d) * ((1 <<< M) % d) ^ (d - 2)) % d = J := by
    rcases hd with h1 | hp
    · subst h1; rw [Nat.mod_one]; exact (Nat.lt_one_iff.mp hJd).symm
    · have : Fact d.Prime := ⟨hp⟩
      have hodd : (2 : ZMod d) ≠ 0 := by
        intro h0
        have h2 : (d : ℕ) ∣ 2 := by
          rw [← ZMod.natCast_eq_zero_iff]; exact_mod_cast h0
        exact hd2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
      have e0 : ((z : ℕ) : ZMod d) + (J : ZMod d) * (2 : ZMod d) ^ M = 0 := by
        have h0 : ((d * W : ℕ) : ZMod d) = 0 := by
          rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
        rw [key] at h0
        push_cast at h0
        exact h0
      have fl : ((2 : ZMod d) ^ M) ^ (d - 2) * (2 : ZMod d) ^ M = 1 := by
        rw [← pow_succ, show d - 2 + 1 = d - 1 by have := hp.two_le; omega]
        exact ZMod.pow_card_sub_one_eq_one (pow_ne_zero _ hodd)
      have zd : z % d ≤ d := (Nat.mod_lt _ hd0).le
      have hz' : (z : ZMod d) = -((J : ZMod d) * (2 : ZMod d) ^ M) := eq_neg_of_add_eq_zero_left e0
      have c1 : (((d - z % d) * ((1 <<< M) % d) ^ (d - 2) : ℕ) : ZMod d) = J := by
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub zd, ZMod.natCast_self, ZMod.natCast_mod,
          Nat.shiftLeft_eq, one_mul, Nat.cast_ofNat, zero_sub, hz', neg_neg]
        rw [show (J : ZMod d) * 2 ^ M * ((2 : ZMod d) ^ M) ^ (d - 2) =
          J * (((2 : ZMod d) ^ M) ^ (d - 2) * 2 ^ M) by ring, fl, mul_one]
      rw [← Nat.mod_eq_of_lt hJd]
      exact (ZMod.natCast_eq_natCast_iff' _ _ d).mp c1
  unfold divOdd
  rw [hj, Nat.shiftLeft_eq, ← key, Nat.mul_div_cancel_left _ hd0]

/-- Reading: from `y = 48 * W` modulo `2^(L + 4)` with `W < 2^L`, four bits of shift and one
exact division by three give `W`. -/
theorem read48 (L W y : ℕ) (hy : y < 2 ^ (L + 4)) (hW : W < 2 ^ L)
    (h : (y : ZMod (2 ^ (L + 4))) = ((48 * W : ℕ) : ZMod (2 ^ (L + 4)))) :
    divOdd 3 L (y >>> 4) = W := by
  have e : y % 2 ^ (L + 4) = (48 * W) % 2 ^ (L + 4) :=
    (ZMod.natCast_eq_natCast_iff' y _ _).mp h
  rw [Nat.mod_eq_of_lt hy, show 48 * W = 2 ^ 4 * (3 * W) by ring, pow_add, mul_comm (2 ^ L),
    Nat.mul_mod_mul_left] at e
  have s : y >>> 4 = 3 * W % 2 ^ L := by
    rw [Nat.shiftRight_eq_div_pow, e, Nat.mul_div_cancel_left _ (by norm_num)]
  rw [s]
  exact divOdd_eq 3 L W (Or.inr Nat.prime_three) (by norm_num) hW

/-- The class word of level `k` read from the engine, on `L` bits. -/
def readN (L : ℕ) (x : X5) (c : ℕ) : ℕ := divOdd 3 L (md (L + 4) (invN (L + 4) x c) >>> 4)

/-- The read word is the true `k`-fold power word truncated to `L` bits. -/
theorem levels_read (n : ℕ → ℕ) (hn : Mono n) (P : ℕ → ℕ) (k c : ℕ) (hk1 : 2 ≤ k) (hk : k ≤ 7)
    (hc : c < 48) (L : ℕ) (hL : n k = L + 4) :
    readN L (levels n P k) c = gpow P (k - 1) c % 2 ^ L := by
  unfold readN
  apply read48 L _ _ (by rw [← hL]; exact md_lt _ _) (Nat.mod_lt _ (Nat.two_pow_pos L))
  rw [md_cast (by rw [← hL]), ← hL, levels_inv n hn P k c hk1 hk hc, hL]
  conv_lhs => rw [← Nat.mod_add_div (gpow P (k - 1) c) (2 ^ L)]
  rw [mul_add, Nat.cast_add, show 48 * (2 ^ L * (gpow P (k - 1) c / 2 ^ L)) =
    2 ^ (L + 4) * (3 * (gpow P (k - 1) c / 2 ^ L)) by ring, Nat.cast_mul (2 ^ (L + 4)),
    ZMod.natCast_self, zero_mul, add_zero]

end Read

end Ap105Fourier


/-!
Architect module (proved, no gaps): the mesh of the band 1e12 .. 2.9e13 and the
specification objects that the data workstreams are measured against.

* nodes: `J i = 3621653 + 8 i`, `xAt i = Ap105Tiles.edge (J i)` for `i ≤ lastNode = 55170`;
  all mesh facts needed by `Ap105BudgetMesh.band_of_nodes` are proved here from the
  certified tiles (`Ap105TilesChecked.cutoff`, j ≤ 4063020);
* `levelSpec k c`: the level-k class word (30-bit lanes, lane b is the absolute bin k*o + b);
* `refBox i`: the exact per-node threshold box of `Ap105BudgetMesh.reference`;
* `shortBox_lo` / `shortBox_hi`: the short box of Core written through the exact moments
  `Ap105Coarse.lower` / `Ap105Coarse.upper`;
* `node_ok`: a reference-form check at node i gives the node budget x/122000.
-/

section
namespace Ap105Spec
open Ap105Edges Ap105Boxes Ap105ResolvedCoarse Ap105BudgetMesh Ap105Words
open Ap105BinTransfer (count)
open Finset

/-- first fine bin of an atom: logBin 37 = 473290 -/
abbrev o : ℕ := 473290
/-- lanes of the base histogram: bins o .. logBin capB = 2716239 -/
abbrev n1 : ℕ := 2242950
/-- lane width (bits) of the class words -/
abbrev lw : ℕ := 30
/-- first node bin: logBin 1e12 -/
abbrev J0 : ℕ := 3621653
/-- index of the last node -/
abbrev lastNode : ℕ := 55170
/-- number of nodes -/
abbrev nodeCount : ℕ := 55171
/-- bin of the last node, J lastNode: the largest bin any check reads -/
abbrev topBin : ℕ := 4063013
/-- range of the certified tile edges -/
abbrev edgeCap : ℕ := 4063020

/-- bin of node i -/
def J (i : ℕ) : ℕ := J0 + 8*i
/-- node i: the certified edge ceil(exp(J i / 2^17)) -/
def xAt (i : ℕ) : ℕ := Ap105Tiles.edge (J i)

/-- lanes of the level-k class word: bins k*o .. topBin (level 1: the base histogram bins) -/
def len (k : ℕ) : ℕ := if k = 1 then n1 else topBin + 1 - k*o

/-- specification of the level-k word of class c: lane b (30 bits) holds the number of ordered
k-tuples of atoms with bin sum k*o + b and product congruent to res c modulo 105 -/
noncomputable def levelSpec (k c : ℕ) : ℕ :=
  word (2^lw) (len k) (fun b => count 105 capB logBin k (Ap105Fourier.res c) (k*o+b))

theorem levelSpec_one (c : ℕ) :
    levelSpec 1 c = word (2^30) n1 (fun b => count 105 capB logBin 1 (Ap105Fourier.res c) (o+b)) := by
  simp only [levelSpec, len, ite_true, one_mul]

/-- exact per-node reference thresholds (Core's `reference` at node i) -/
noncomputable def refBox (i : ℕ) : Box :=
  reference (xAt i) (J i) (Ap105Center.center capB (xAt i)) (Ap105Long.nonzeroDivs capB (xAt i)).card

/-! ### mesh facts -/

theorem le_logBin_iff {j m : ℕ} (hm : 0 < m) : j ≤ logBin m ↔ Real.exp ((j:ℝ)/131072) ≤ m := by
  have hpos : (0:ℝ) < m := by exact_mod_cast hm
  have nn : 0 ≤ 131072 * Real.log (m:ℝ) :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hm))
  rw [logBin, Nat.le_floor_iff nn, mul_comm (131072:ℝ), ← div_le_iff₀ (by norm_num : (0:ℝ) < 131072),
    Real.le_log_iff_exp_le hpos]

theorem cut {j m : ℕ} (hj : j ≤ 4063020) (hm : 0 < m) : Ap105Tiles.edge j ≤ m ↔ j ≤ logBin m :=
  Ap105TilesChecked.cutoff hj hm

theorem edge_big {j : ℕ} (lo : 2716240 ≤ j) (hj : j ≤ 4063020) : 1000000000 < Ap105Tiles.edge j := by
  by_contra h
  have h' := (cut hj (by decide : 0 < 1000000000)).mp (Nat.le_of_not_lt h)
  rw [show (1000000000:ℕ) = capB from rfl, logBin_capB] at h'
  omega

/-- the certified edge of a bin lies in that bin -/
theorem bin_edge {j : ℕ} (lo : 2716240 ≤ j) (hj : j + 1 ≤ 4063020) :
    logBin (Ap105Tiles.edge j) = j := by
  have big := edge_big lo (by omega)
  have pos : 0 < Ap105Tiles.edge j := by omega
  have h1 : j ≤ logBin (Ap105Tiles.edge j) := (cut (by omega) pos).mp le_rfl
  have h2 : ¬ (j + 1 ≤ logBin (Ap105Tiles.edge j)) := by
    intro h
    have e1 : Real.exp (((j+1:ℕ):ℝ)/131072) ≤ (Ap105Tiles.edge j:ℝ) := (le_logBin_iff pos).mp h
    have e3 : ¬ (j ≤ logBin (Ap105Tiles.edge j - 1)) := fun h' =>
      (show ¬ (Ap105Tiles.edge j ≤ Ap105Tiles.edge j - 1) by omega) ((cut (by omega) (by omega)).mpr h')
    rw [le_logBin_iff (by omega), not_le] at e3
    have e4 : Real.exp ((j:ℝ)/131072) * (1 + 1/131072) ≤ Real.exp (((j+1:ℕ):ℝ)/131072) := by
      rw [show ((j+1:ℕ):ℝ)/131072 = (j:ℝ)/131072 + 1/131072 by push_cast; ring, Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      linarith only [Real.add_one_le_exp (1/131072 : ℝ)]
    have cast : ((Ap105Tiles.edge j - 1 : ℕ) : ℝ) = (Ap105Tiles.edge j:ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have big' : (1000000000:ℝ) ≤ (Ap105Tiles.edge j:ℝ) - 1 := by
      rw [← cast]; exact_mod_cast (show 1000000000 ≤ Ap105Tiles.edge j - 1 by omega)
    rw [cast] at e3
    nlinarith only [e1, e3, e4, big', Real.exp_pos ((j:ℝ)/131072)]
  omega

theorem J_eq (i : ℕ) : J i = 3621653 + 8*i := rfl

theorem node_bin {i : ℕ} (hi : i ≤ 55170) : logBin (xAt i) = J i :=
  bin_edge (by rw [J_eq]; omega) (by rw [J_eq]; omega)

set_option maxHeartbeats 1000000 in
theorem edge_cap_le : Ap105Tiles.edge 4063020 ≤ 31000000000000 := by decide +kernel

theorem node_top {i : ℕ} (hi : i ≤ 55170) : xAt i ≤ xMax := by
  change xAt i ≤ 31000000000000
  have h1 : 4063020 ≤ logBin 31000000000000 := (cut le_rfl (by decide)).mp edge_cap_le
  exact (cut (by rw [J_eq]; omega) (by decide)).mpr (by rw [J_eq]; omega)

theorem node_big {i : ℕ} (hi : i ≤ 55170) : 1000000000 < xAt i :=
  edge_big (by rw [J_eq]; omega) (by rw [J_eq]; omega)

theorem node_bottom {i : ℕ} (hi : i ≤ 55170) : 2 ≤ xAt i := by
  have := node_big hi
  omega

theorem node_near {i : ℕ} (hi : i < 55170) : gapDen * xAt (i+1) ≤ (gapDen+1) * xAt i := by
  have e : J (i+1) = J i + 8 := by rw [J_eq, J_eq]; ring
  have big := node_big hi.le
  unfold xAt at big ⊢
  rw [e]
  exact near_of_edges Ap105TilesChecked.cutoff (by rw [J_eq]; omega) (by omega)

theorem node_low : xAt 0 ≤ 1000000000000 :=
  (cut (by decide) (by decide)).mpr (by rw [logBin_low]; decide)

theorem node_high : 29000000000000 < xAt 55170 := by
  by_contra h
  have h' := (cut (by decide) (by decide)).mp (Nat.le_of_not_lt h)
  rw [logBin_top] at h'
  exact absurd h' (by decide)

/-! ### the short box through the exact moments -/

theorem shortBox_lo (r j : ℕ) :
    (Ap105ShortInt.shortBox 105 capB r j).lo =
      840*(Ap105Coarse.lower 105 capB logBin 1 r j : ℤ) - 420*(Ap105Coarse.upper 105 capB logBin 2 r j : ℤ)
      + 280*(Ap105Coarse.lower 105 capB logBin 3 r j : ℤ) - 210*(Ap105Coarse.upper 105 capB logBin 4 r j : ℤ)
      + 168*(Ap105Coarse.lower 105 capB logBin 5 r j : ℤ) - 140*(Ap105Coarse.upper 105 capB logBin 6 r j : ℤ)
      + 120*(Ap105Coarse.lower 105 capB logBin 7 r j : ℤ) - 105*(Ap105Coarse.upper 105 capB logBin 8 r j : ℤ) := by
  simp only [Ap105ShortInt.shortBox, Ap105Boxes.sum, Ap105LogShort.terms, Finset.sum_range_succ,
    Finset.sum_range_zero, times, Ap105ShortInt.coeff, Ap105ShortInt.row, Ap105Coarse.lower,
    Ap105Coarse.upper]
  norm_num
  ring

theorem shortBox_hi (r j : ℕ) :
    (Ap105ShortInt.shortBox 105 capB r j).hi =
      840*(Ap105Coarse.upper 105 capB logBin 1 r j : ℤ) - 420*(Ap105Coarse.lower 105 capB logBin 2 r j : ℤ)
      + 280*(Ap105Coarse.upper 105 capB logBin 3 r j : ℤ) - 210*(Ap105Coarse.lower 105 capB logBin 4 r j : ℤ)
      + 168*(Ap105Coarse.upper 105 capB logBin 5 r j : ℤ) - 140*(Ap105Coarse.lower 105 capB logBin 6 r j : ℤ)
      + 120*(Ap105Coarse.upper 105 capB logBin 7 r j : ℤ) - 105*(Ap105Coarse.lower 105 capB logBin 8 r j : ℤ) := by
  simp only [Ap105ShortInt.shortBox, Ap105Boxes.sum, Ap105LogShort.terms, Finset.sum_range_succ,
    Finset.sum_range_zero, times, Ap105ShortInt.coeff, Ap105ShortInt.row, Ap105Coarse.lower,
    Ap105Coarse.upper]
  norm_num
  ring

/-! ### a passing reference check at a node gives the node budget -/

theorem node_ok {a i : ℕ} (ha : a < 105) (hc : a.Coprime 105) (hi : i ≤ 55170)
    (h : (refBox i).lo ≤ (Ap105ShortInt.shortBox 105 capB a (J i)).lo ∧
      (Ap105ShortInt.shortBox 105 capB a (J i)).hi ≤ (refBox i).hi) :
    |Ap105Grid.psi 105 a (xAt i) - (xAt i:ℝ)/(Nat.totient 105)| ≤ (xAt i:ℝ)/budget := by
  have hb := node_bin hi
  apply nodeWith (w := Ap105ShortInt.shortBox 105 capB a (logBin (xAt i))) ha hc ⟨le_rfl, le_rfl⟩
    (by have := node_big hi; omega) (node_top hi)
  rw [passes_iff, hb]
  exact h

end Ap105Spec
end


-- Lane toolkit for the q = 105 histogram (ported from the 063998 template: Lanes, Compact,
-- Spread, ShiftPacking, BaseBlocks.join, Sized.padded, ByteRows.bit_packed/bit_ones).

section
namespace Ap105HistLanes
open Finset Ap105Words

abbrev packed (w n : ℕ) (f : ℕ → ℕ) := word (2^w) n f
abbrev Fits (w n : ℕ) (f : ℕ → ℕ) := ∀ i < n, f i < 2^w
def ones (w n : ℕ) := ((1 <<< (w*n))-1)/((1 <<< w)-1)
def mask (w n k : ℕ) := ones w n*((1 <<< k)-1)
def slice (w n s k x : ℕ) := (x >>> s) &&& mask w n k

theorem pack_scale (w n : ℕ) (f : ℕ → ℕ) (a : ℕ) :
    packed w n f * a = packed w n (fun i => f i*a) := by
  simp only [packed,word,Finset.sum_mul,mul_right_comm (f _) _ a]

theorem pack_add (w n : ℕ) (f g : ℕ → ℕ) :
    packed w n f + packed w n g = packed w n (fun i => f i+g i) := by
  simp [packed,word,add_mul,Finset.sum_add_distrib]

theorem pack_sub (w n : ℕ) (f g : ℕ → ℕ) (le : ∀ i < n, g i ≤ f i) :
    packed w n f - packed w n g = packed w n (fun i => f i-g i) := by
  apply Nat.sub_eq_of_eq_add
  rw [pack_add]
  exact sum_congr rfl fun i hi => by simp only [Nat.sub_add_cancel (le i (mem_range.mp hi))]

theorem same_pack {w n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) :
    packed w n f = packed w n g := by
  apply sum_congr rfl; intro i hi; rw [h i (mem_range.mp hi)]

theorem ones_eq (w n : ℕ) (wp : 0 < w) : ones w n = packed w n (fun _ => 1) := by
  have pos : 0 < 2^w-1 := by have := Nat.one_lt_two_pow_iff.mpr wp.ne'; omega
  have step (j : ℕ) : packed w j (fun _ => 1)*(2^w-1)=(2^w)^j-1 := by
    induction j with
    | zero => simp [packed,word]
    | succ j ih =>
      change (∑ i ∈ range (j+1), 1*(2^w)^i)*(2^w-1) = _
      rw [sum_range_succ,Nat.add_mul,one_mul]
      change packed w j (fun _ => 1)*(2^w-1) + _ = _
      rw [ih,pow_succ,Nat.mul_sub,Nat.mul_one]
      have h : 0 < (2^w)^j := Nat.pow_pos (Nat.two_pow_pos w)
      have b := Nat.le_mul_of_pos_right ((2^w)^j) (Nat.two_pow_pos w)
      omega
  rw [ones,Nat.one_shiftLeft,Nat.one_shiftLeft,pow_mul,← step,Nat.mul_div_cancel _ pos]

theorem constant_eq (w n v : ℕ) (wp : 0 < w) : ones w n*v=packed w n (fun _=>v) := by
  rw [ones_eq w n wp,pack_scale]; simp only [one_mul]

theorem mask_eq (w n k : ℕ) (wp : 0 < w) : mask w n k=packed w n (fun _=>2^k-1) := by
  rw [mask,Nat.one_shiftLeft,constant_eq _ _ _ wp]

theorem extWord {w n x : ℕ} {f : ℕ → ℕ} (wp : 0 < w) (whole : x < (2^w)^n)
    (fit : Fits w n f) (he : ∀ i < n, lane w i x = f i) : x = packed w n f := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases live : j/w < n
  · have bit := congrArg (fun z : ℕ => z.testBit (j % w)) ((he _ live).trans (lane_word w n f fit live).symm)
    have hb : j % w < w := Nat.mod_lt _ wp
    simpa only [lane,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,hb,decide_true,Bool.true_and,
      Nat.div_add_mod] using bit
  · have jb : w*n ≤ j := Nat.mul_comm n w ▸ (Nat.le_div_iff_mul_le wp).mp (Nat.le_of_not_lt live)
    have cap : (2^w)^n ≤ 2^j := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) jb
    rw [Nat.testBit_lt_two_pow (whole.trans_le cap),Nat.testBit_lt_two_pow ((word_bound _ n f (Nat.two_pow_pos w) fit).trans_le cap)]

theorem slice_eq {w n : ℕ} (wp : 0 < w) (s k : ℕ) (f : ℕ → ℕ) (fit : Fits w n f) (hks : k+s ≤ w) :
    slice w n s k (packed w n f) = packed w n (fun i => ((f i) >>> s) % (2^k)) := by
  have subrad : 2^k ≤ 2^w := Nat.pow_le_pow_right (by decide) (by omega)
  have mf (i : ℕ) (_ : i < n) : 2^k-1 < 2^w := by have := Nat.two_pow_pos k; omega
  apply extWord wp
  · unfold slice
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by rw [mask_eq _ _ _ wp]; exact word_bound _ _ _ (Nat.two_pow_pos w) mf)
  · intro i _; exact (Nat.mod_lt _ (Nat.two_pow_pos k)).trans_le subrad
  · intro i hi
    rw [slice,lane_shift_mask hks (by rw [mask_eq _ _ _ wp]; exact lane_word w n _ mf hi),lane_word w n _ fit hi]

theorem bitwise_eq {w n : ℕ} (wp : 0 < w) (op : Bool → Bool → Bool) (zero : op false false=false)
    (f g : ℕ → ℕ) (hf : Fits w n f) (hg : Fits w n g) :
    Nat.bitwise op (packed w n f) (packed w n g) = packed w n (fun i => Nat.bitwise op (f i) (g i)) := by
  have bounded (r : ℕ → ℕ) (hr : Fits w n r) : packed w n r < 2^(w*n) := by
    rw [pow_mul]; exact word_bound _ _ _ (Nat.two_pow_pos w) hr
  apply extWord wp
  · rw [← pow_mul]; exact Nat.bitwise_lt_two_pow (bounded f hf) (bounded g hg)
  · intro i hi; exact Nat.bitwise_lt_two_pow (hf _ hi) (hg _ hi)
  · intro i hi
    have dist (x y : ℕ) : lane w i (Nat.bitwise op x y) = Nat.bitwise op (lane w i x) (lane w i y) := by
      simp only [lane,Nat.shiftRight_eq_div_pow,Nat.bitwise_mod_two_pow zero,Nat.bitwise_div_two_pow zero]
    rw [dist,lane_word w n f hf hi,lane_word w n g hg hi]

def select (w n x y selector : ℕ) :=
  x ^^^ ((x ^^^ y) &&& (selector*((1 <<< w)-1)))

theorem select_eq {w n : ℕ} (wp : 0 < w) (f g s : ℕ → ℕ) (hf : Fits w n f) (hg : Fits w n g)
    (hs : ∀ i < n, s i=0 ∨ s i=1) :
    select w n (packed w n f) (packed w n g) (packed w n s) =
      packed w n (fun i => if s i=0 then f i else g i) := by
  have hX (i : ℕ) (hi : i < n) : f i ^^^ g i < 2^w := Nat.bitwise_lt_two_pow (hf i hi) (hg i hi)
  have hS (i : ℕ) (hi : i < n) : s i*(2^w-1) < 2^w := by
    rcases hs i hi with h|h <;> rw [h] <;> simp
  have band := bitwise_eq wp Bool.and rfl (fun i=>f i ^^^ g i) (fun i=>s i*(2^w-1)) hX hS
  have out := bitwise_eq wp Bool.xor rfl f (fun i=>(f i ^^^ g i) &&& (s i*(2^w-1))) hf
    (fun i hi => Nat.and_le_left.trans_lt (hX i hi))
  change _ ^^^ ((_ ^^^ _) &&& (_*((1 <<< w)-1))) = _
  have hx : packed w n f ^^^ packed w n g = packed w n (fun i=>f i ^^^ g i) :=
    bitwise_eq wp Bool.xor rfl f g hf hg
  have hand : (packed w n (fun i=>f i ^^^ g i) &&& packed w n (fun i=>s i*(2^w-1))) =
      packed w n (fun i=>(f i ^^^ g i) &&& (s i*(2^w-1))) := band
  have hout : (packed w n f ^^^ packed w n (fun i=>(f i ^^^ g i) &&& (s i*(2^w-1)))) =
      packed w n (fun i=>f i ^^^ ((f i ^^^ g i) &&& (s i*(2^w-1)))) := out
  rw [Nat.one_shiftLeft,pack_scale,hx,hand,hout]
  apply sum_congr rfl
  intro i hi
  have inR := mem_range.mp hi
  rcases hs i inR with z|z
  · simp [z]
  · simp [z,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (hX i inR),← Nat.xor_assoc]

-- compact / pairs

theorem pairs (w m : ℕ) (f : ℕ → ℕ) : packed w (2*m) f =
    packed (2*w) m (fun i => f (2*i)+f (2*i+1)*2^w) := by
  induction m with
  | zero => simp [packed,word]
  | succ m ih =>
    rw [Nat.mul_succ]
    simp only [packed,word,Finset.sum_range_succ] at ih ⊢
    rw [ih]
    have sq : (2^w)^(2*m) = (2^(2*w))^m := by simp only [← pow_mul]; congr 1; ring
    rw [pow_succ,sq]; ring

theorem pair_bound {h w : ℕ} (hw : h ≤ w) {x y : ℕ} (hx : x < 2^h) (hy : y < 2^h) :
    x+y*2^w < 2^(2*w) := by
  have he : 2^h ≤ 2^w := Nat.pow_le_pow_right (by decide) hw
  have low := hx.trans_le he
  have high := Nat.mul_le_mul_right (2^w) (Nat.succ_le_of_lt (hy.trans_le he))
  rw [Nat.succ_mul] at high
  rw [two_mul,pow_add]; omega

private theorem read_pair {h w x y : ℕ} (hw : h ≤ w) (hx : x < 2^h) (hy : y < 2^h) :
    ((x+y*2^w) >>> 0) % (2^h) = x ∧ ((x+y*2^w) >>> w) % (2^h) = y := by
  have hi : x < 2^w := hx.trans_le (Nat.pow_le_pow_right (by decide) hw)
  have dvd := pow_dvd_pow (2:ℕ) hw
  have m : (x+y*2^w) % (2^h) = x := by
    calc
      _ = ((x+y*2^w) % (2^w)) % (2^h) := (Nat.mod_mod_of_dvd _ dvd).symm
      _ = x := by rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hx]
  simp only [Nat.shiftRight_eq_div_pow,pow_zero,Nat.div_one,Nat.add_mul_div_right _ _ (Nat.two_pow_pos w),
    Nat.div_eq_of_lt hi,Nat.zero_add,Nat.mod_eq_of_lt hy,m,true_and]

def one (w h m x : ℕ) := slice (2*w) m 0 h x + slice (2*w) m w h x*(1 <<< h)

theorem one_eq {w h m : ℕ} (wp : 0 < w) (hw : h ≤ w) (f : ℕ → ℕ) (fit : Fits h (2*m) f) :
    one w h m (packed w (2*m) f) = packed (2*w) m (fun i => f (2*i)+f (2*i+1)*2^h) := by
  let paired := fun i => f (2*i)+f (2*i+1)*2^w
  have lo (i : ℕ) (hi : i < m) := fit (2*i) (by omega)
  have up (i : ℕ) (hi : i < m) := fit (2*i+1) (by omega)
  have cap : Fits (2*w) m paired := fun i hi => pair_bound hw (lo i hi) (up i hi)
  rw [one,pairs w m f,Nat.one_shiftLeft]
  rw [slice_eq (by omega) 0 h paired cap (by omega),slice_eq (by omega) w h paired cap (by omega),pack_scale,pack_add]
  apply sum_congr rfl
  intro i hi
  obtain ⟨a,b⟩ := read_pair hw (lo i (mem_range.mp hi)) (up i (mem_range.mp hi))
  simp only [paired,a,b]

def compact : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, x => x
  | d+1, w, h, x => compact d (2*w) (2*h) (one w h (2^d) x)

theorem compact_eq (d w h : ℕ) (wp : 0 < w) (hw : h ≤ w) (f : ℕ → ℕ) (fit : Fits h (2^d) f) :
    compact d w h (packed w (2^d) f) = packed h (2^d) f := by
  induction d generalizing w h f with
  | zero => simp [compact,packed,word]
  | succ d ih =>
    rw [pow_succ'] at fit ⊢
    rw [compact,one_eq wp hw f fit,pairs h (2^d) f]
    apply ih (2*w) (2*h) (by omega) (by omega)
    intro i hi
    exact pair_bound (le_rfl (a:=h)) (fit (2*i) (by omega)) (fit (2*i+1) (by omega))

-- widening (spread / expand)

def spread : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,x => x
  | d+1,w,h,x =>
    let m := 1 <<< d
    let r := spread d (2*w) (2*h) x
    slice (2*h) m 0 w r + ((slice (2*h) m w w r) <<< h)

theorem widen (d w h : ℕ) (hp : 0 < h) (hw : w ≤ h) (f : ℕ → ℕ) (fit : Fits w (2^d) f) :
    spread d w h (packed w (2^d) f) = packed h (2^d) f := by
  induction d generalizing w h f with
  | zero => simp [spread,packed,word]
  | succ d ih =>
    let n := 2^d
    let pair := fun i => f (2*i)+f (2*i+1)*2^w
    have sz : 2^(d+1)=2*n := pow_succ' ..
    have lo (i : ℕ) (hi : i < n) : f (2*i) < 2^w := fit _ (sz ▸ (by omega : 2*i < 2*n))
    have up (i : ℕ) (hi : i < n) : f (2*i+1) < 2^w := fit _ (sz ▸ (by omega : 2*i+1 < 2*n))
    have pairsFit : Fits (2*w) n pair := by
      intro i hi
      have a := lo i hi
      have b := Nat.mul_le_mul_right (2^w) (Nat.succ_le_of_lt (up i hi))
      rw [Nat.succ_mul] at b
      unfold pair
      rw [show 2*w = w+w by omega,pow_add]
      omega
    have inH : Fits (2*h) n pair := fun i hi =>
      (pairsFit i hi).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have lowest (i : ℕ) (hi : i < n) : (pair i >>> 0) % 2^w = f (2*i) := by
      simp only [pair,Nat.shiftRight_zero,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (lo i hi)]
    have highest (i : ℕ) (hi : i < n) : (pair i >>> w) % 2^w = f (2*i+1) := by
      rw [Nat.shiftRight_eq_div_pow]
      dsimp only [pair]
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt (lo i hi),Nat.zero_add,
        Nat.mod_eq_of_lt (up i hi)]
    rw [sz,pairs w n f,spread,Nat.one_shiftLeft]
    rw [ih (2*w) (2*h) (by omega) (by omega) pair pairsFit]
    rw [slice_eq (by omega) _ _ pair inH (by omega),slice_eq (by omega) _ _ pair inH (by omega)]
    rw [Nat.shiftLeft_eq,pack_scale,pack_add,pairs h n f]
    apply sum_congr rfl
    intro i hi
    dsimp only
    rw [lowest i (mem_range.mp hi),highest i (mem_range.mp hi)]

def repeatSlots : ℕ → ℕ → ℕ → ℕ
  | 0,_,v => v
  | d+1,w,v => repeatSlots d (2*w) (v+(v <<< w))

theorem repeat_ok (d w v : ℕ) : repeatSlots d w v = packed w (2^d) (fun _ => v) := by
  induction d generalizing w v with
  | zero => simp [repeatSlots,packed,word]
  | succ d ih =>
    rw [repeatSlots,ih,pow_succ',pairs]
    simp only [Nat.shiftLeft_eq]

def blockMask (d w k : ℕ) := repeatSlots d w ((1 <<< k)-1)

theorem mask_ok {w : ℕ} (wp : 0 < w) (d k : ℕ) : blockMask d w k = mask w (2^d) k := by
  rw [blockMask,repeat_ok,mask_eq _ _ _ wp,Nat.one_shiftLeft]

-- the widening used in the class words (explicit Nat primitives for the evaluator)
def expand : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,x => x
  | d+1,w,h,x =>
    let r := expand d (2*w) (2*h) x
    let m := blockMask d (2*h) w
    Nat.add (Nat.land r m) (Nat.shiftLeft (Nat.land (Nat.shiftRight r w) m) h)

theorem expand_agrees (d w h x : ℕ) (hp : 0 < h) :
    expand d w h x = spread d w h x := by
  induction d generalizing w h x with
  | zero => rfl
  | succ d ih =>
    rw [expand,spread,ih _ _ _ (by omega),mask_ok (by omega : 0 < 2*h)]
    simp only [slice,Nat.shiftRight_zero,Nat.one_shiftLeft]
    rfl

theorem expand_eq (d w h : ℕ) (hp : 0 < h) (hw : w ≤ h) (f : ℕ → ℕ) (fit : Fits w (2^d) f) :
    expand d w h (packed w (2^d) f) = packed h (2^d) f := by
  rw [expand_agrees _ _ _ _ hp]; exact widen d w h hp hw f fit

-- bits of packed words

theorem bit_packed {w n : ℕ} (wp : 0 < w) (f : ℕ → ℕ) (fit : Fits w n f) (j : ℕ) :
    (packed w n f).testBit j = (decide (j/w < n) && (f (j/w)).testBit (j % w)) := by
  by_cases live : j/w < n
  · have atLane := congrArg (fun x : ℕ => x.testBit (j % w)) (lane_word w n f fit live)
    simpa only [lane,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.mod_lt _ wp,
      decide_true,Bool.true_and,live,Nat.div_add_mod] using atLane
  · have le : w*n ≤ j := Nat.mul_comm n w ▸ (Nat.le_div_iff_mul_le wp).mp (by omega)
    have upper : (2^w)^n ≤ 2^j := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) le
    simp [live,Nat.testBit_lt_two_pow ((word_bound _ n f (Nat.two_pow_pos w) fit).trans_le upper)]

theorem bit_ones {w n : ℕ} (hw : 0 < w) (j : ℕ) :
    (ones w n).testBit j = decide (j/w < n ∧ j % w=0) := by
  have fit : Fits w n (fun _=>1) := fun _ _ => Nat.one_lt_two_pow_iff.mpr hw.ne'
  rw [ones_eq w n hw,bit_packed hw _ fit]
  have single (k : ℕ) : (1:ℕ).testBit k = decide (k=0) := by
    change (2^0:ℕ).testBit k = _
    rw [Nat.testBit_two_pow]; simp [eq_comm]
  simp only [single,Bool.decide_and]

theorem packed_bound {w n : ℕ} (f : ℕ → ℕ) (fit : Fits w n f) : packed w n f < 2^(w*n) := by
  rw [pow_mul]; exact word_bound _ _ _ (Nat.two_pow_pos w) fit

-- joins, splits, padding, nesting

def join (w n x y : ℕ) := x + (y <<< (w*n))

theorem join_eq (w l h : ℕ) (f : ℕ → ℕ) :
    join w l (packed w l f) (packed w h (fun j=>f (l+j))) = packed w (l+h) f := by
  rw [join,Nat.shiftLeft_eq,pow_mul,Nat.mul_comm _ ((2^w)^l)]
  exact (Ap105Words.split _ _ _ _).symm

theorem splitWord (w l h : ℕ) (f : ℕ → ℕ) (fit : Fits w l f) :
    let v := packed w (l+h) f
    v % (1 <<< (w*l))=packed w l f ∧
    v >>> (w*l)=packed w h (fun j=>f (l+j)) := by
  intro v
  have low := word_bound (2^w) l f (Nat.two_pow_pos w) fit
  have divpos : 0 < (2^w)^l := Nat.pow_pos (Nat.two_pow_pos w)
  simp only [v,packed,Ap105Words.split (2^w) l h,Nat.one_shiftLeft,
    Nat.shiftRight_eq_div_pow,pow_mul,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt low,
    Nat.add_mul_div_left _ _ divpos,Nat.div_eq_of_lt low,Nat.zero_add,and_self]

theorem firstLane {w n : ℕ} (f : ℕ → ℕ) (fit : Fits w n f) (pos : 0 < n) :
    packed w n f % (1 <<< w)=f 0 := by
  simpa only [lane,Nat.mul_zero,Nat.shiftRight_zero,Nat.one_shiftLeft] using lane_word w n f fit pos

theorem padded (w n l : ℕ) (f : ℕ → ℕ) (hn : n ≤ l) :
    packed w l (fun i => if i < n then f i else 0) = packed w n f := by
  let z := fun i => if i < n then f i else 0
  have low : packed w n z = packed w n f := by
    apply sum_congr rfl
    intro i hi
    simp only [z,mem_range.mp hi,ite_true]
  have high : packed w (l-n) (fun j=>z (n+j))=0 := by
    apply sum_eq_zero
    intro j _
    simp only [z,show ¬n+j < n by omega,ite_false,zero_mul]
  change word (2^w) n z = _ at low
  change word (2^w) (l-n) (fun j => z (n+j))=0 at high
  calc
    packed w l z = packed w (n+(l-n)) z := congrArg (fun k=>packed w k z) (by omega)
    _ = _ := (Ap105Words.split _ _ _ _).trans (by rw [low,high,Nat.mul_zero,Nat.add_zero])

theorem nest (w m n : ℕ) (f : ℕ → ℕ) :
    packed (w*m) n (fun i => packed w m (fun j => f (m*i+j))) = packed w (m*n) f := by
  induction n with
  | zero => simp [packed,word]
  | succ n ih =>
    have e1 : m*(n+1) = m*n+m := by ring
    have e2 : (2^(w*m))^n = (2^w)^(m*n) := by rw [← pow_mul, ← pow_mul]; ring_nf
    change word (2^(w*m)) (n+1) _ = word (2^w) (m*(n+1)) f
    rw [e1, Ap105Words.split (2^w) (m*n) m f]
    change word (2^(w*m)) n _ = word (2^w) (m*n) f at ih
    rw [word, Finset.sum_range_succ, ← ih]
    change word (2^(w*m)) n _ + _ = _
    rw [e2, Nat.mul_comm ((packed w m fun j => f (m * n + j)))]

theorem lane_of_packed {w n : ℕ} (f : ℕ → ℕ) (fit : Fits w n f) {i : ℕ} (hi : i < n) :
    Nat.land (Nat.shiftRight (packed w n f) (w*i)) (Nat.sub (Nat.shiftLeft 1 w) 1) = f i := by
  have h := lane_word w n f fit hi
  change (packed w n f >>> (w*i)) &&& ((1 <<< w) - 1) = f i
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  exact h

end Ap105HistLanes
end


-- Index-bit permutations of big words by delta swaps, and the 2D byte transpose
-- (bin-major cells of 128 byte lanes  ->  residue-major rows of 8-bit lanes).

section
namespace Ap105HistSwap
open Ap105HistLanes

theorem bit_add_pow {x k : ℕ} (h : x.testBit k = false) (i : ℕ) :
    (x + 2^k).testBit i = (x.testBit i || decide (i = k)) := by
  have hdec : 2^(k+1) * (x / 2^(k+1)) + x % 2^(k+1) = x := Nat.div_add_mod x _
  have hr1 : x % 2^(k+1) < 2^(k+1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hrk : (x % 2^(k+1)).testBit k = false := by
    rw [Nat.testBit_mod_two_pow]; simp [h]
  have hr : x % 2^(k+1) < 2^k := by
    by_contra hc
    have := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (Nat.le_of_not_lt hc) hr1
    rw [hrk] at this; exact Bool.false_ne_true this
  have hs : 2^k + x % 2^(k+1) < 2^(k+1) := by have e := pow_succ 2 k; omega
  have ex : x + 2^k = 2^(k+1) * (x / 2^(k+1)) + (2^k + x % 2^(k+1)) := by omega
  rw [ex, Nat.testBit_two_pow_mul_add _ hs]
  conv_rhs => rw [← hdec, Nat.testBit_two_pow_mul_add _ hr1]
  by_cases hi : i < k+1
  · simp only [hi, if_true]
    by_cases hik : i = k
    · subst hik; rw [Nat.testBit_two_pow_add_eq, hrk]; simp
    · rw [Nat.testBit_two_pow_add_gt (by omega)]; simp [hik]
  · simp only [hi, if_false]
    simp [show i ≠ k by omega]

theorem bit_sub_pow {x k : ℕ} (h : x.testBit k = true) (i : ℕ) :
    (x - 2^k).testBit i = (x.testBit i && !decide (i = k)) := by
  have hdec : 2^(k+1) * (x / 2^(k+1)) + x % 2^(k+1) = x := Nat.div_add_mod x _
  have hr1 : x % 2^(k+1) < 2^(k+1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hrk : (x % 2^(k+1)).testBit k = true := by
    rw [Nat.testBit_mod_two_pow]; simp [h]
  have hr : 2^k ≤ x % 2^(k+1) := Nat.ge_two_pow_of_testBit hrk
  have hs : x % 2^(k+1) - 2^k < 2^k := by have e := pow_succ 2 k; omega
  have hs' : x % 2^(k+1) - 2^k < 2^(k+1) := by have e := pow_succ 2 k; omega
  have ex : x - 2^k = 2^(k+1) * (x / 2^(k+1)) + (x % 2^(k+1) - 2^k) := by omega
  have er : x % 2^(k+1) = 2^k + (x % 2^(k+1) - 2^k) := by omega
  rw [ex, Nat.testBit_two_pow_mul_add _ hs']
  conv_rhs => rw [← hdec, Nat.testBit_two_pow_mul_add _ hr1]
  by_cases hi : i < k+1
  · simp only [hi, if_true]
    by_cases hik : i = k
    · subst hik; rw [Nat.testBit_lt_two_pow hs]; simp
    · rw [er, Nat.testBit_two_pow_add_gt (by omega)]; simp [hik]
  · simp only [hi, if_false]
    simp [show i ≠ k by omega]

theorem bit_mod_iff (j k : ℕ) : j.testBit k = decide (2^k ≤ j % 2^(k+1)) := by
  have hm : (j % 2^(k+1)).testBit k = j.testBit k := by
    rw [Nat.testBit_mod_two_pow]; simp
  rw [← hm]
  by_cases h : 2^k ≤ j % 2^(k+1)
  · rw [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h (Nat.mod_lt _ (Nat.two_pow_pos _))]
    simp [h]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_not_le h)]; simp [h]

theorem add_shuffle (j a b : ℕ) (hb : b ≤ j) (hab : b ≤ a) : j + (a - b) = (j - b) + a := by omega
theorem sub_shuffle (j a b : ℕ) (hab : b ≤ a) (ha : a ≤ j) : j - (a - b) = (j - a) + b := by omega

def tau (A B i : ℕ) : ℕ := if i = A then B else if i = B then A else i

def sw (A B j : ℕ) : ℕ :=
  if j.testBit A = j.testBit B then j else if j.testBit B then j + (2^A - 2^B) else j - (2^A - 2^B)

theorem sw_bit {A B : ℕ} (hBA : B < A) (j i : ℕ) : (sw A B j).testBit i = j.testBit (tau A B i) := by
  have p2 : 2^B < 2^A := Nat.pow_lt_pow_right (by decide) hBA
  unfold sw tau
  by_cases he : j.testBit A = j.testBit B
  · rw [if_pos he]
    by_cases hA : i = A
    · subst hA; simp [he]
    · by_cases hB : i = B
      · subst hB; simp [hA, he]
      · simp [hA, hB]
  · rw [if_neg he]
    by_cases hb : j.testBit B = true
    · have ha : j.testBit A = false := by
        cases h : j.testBit A <;> simp_all
      rw [if_pos hb]
      have le : 2^B ≤ j := Nat.ge_two_pow_of_testBit hb
      have ex : j + (2^A - 2^B) = (j - 2^B) + 2^A := add_shuffle j _ _ le p2.le
      have ha' : (j - 2^B).testBit A = false := by
        rw [bit_sub_pow hb]; simp [ha]
      rw [ex, bit_add_pow ha', bit_sub_pow hb]
      by_cases hA : i = A
      · subst hA; simp [hb, hBA.ne']
      · by_cases hB : i = B
        · subst hB; simp [hA, ha]
        · simp [hA, hB]
    · have hb' : j.testBit B = false := by simpa using hb
      have ha : j.testBit A = true := by
        cases h : j.testBit A <;> simp_all
      rw [if_neg hb]
      have le : 2^A ≤ j := Nat.ge_two_pow_of_testBit ha
      have ex : j - (2^A - 2^B) = (j - 2^A) + 2^B := sub_shuffle j _ _ p2.le le
      have hb2 : (j - 2^A).testBit B = false := by
        rw [bit_sub_pow ha]; simp [hb']
      rw [ex, bit_add_pow hb2, bit_sub_pow ha]
      by_cases hA : i = A
      · subst hA; simp [hb', hBA.ne']
      · by_cases hB : i = B
        · subst hB; simp [hA, ha]
        · simp [hA, hB]

-- periodic masks

def rep : ℕ → ℕ → ℕ → ℕ
  | 0, _, v => v
  | d+1, w, v => rep d (2*w) (Nat.lor v (Nat.shiftLeft v w))

theorem rep_spec (d : ℕ) : ∀ (w v : ℕ), 0 < w → v < 2^w →
    rep d w v < 2^(w*2^d) ∧ ∀ j, (rep d w v).testBit j = (decide (j < w*2^d) && v.testBit (j % w)) := by
  induction d with
  | zero =>
    intro w v _ hv
    refine ⟨by simpa [rep] using hv, ?_⟩
    intro j
    simp only [rep, pow_zero, Nat.mul_one]
    by_cases hj : j < w
    · simp [hj, Nat.mod_eq_of_lt hj]
    · simp only [hj, decide_false, Bool.false_and]
      exact Nat.testBit_lt_two_pow (hv.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hj)))
  | succ d ih =>
    intro w v hw hv
    have hsh : Nat.shiftLeft v w < 2^(2*w) := by
      change v <<< w < _
      rw [Nat.shiftLeft_eq, two_mul, pow_add]
      exact Nat.mul_lt_mul_of_pos_right hv (Nat.two_pow_pos w)
    have hv2 : v < 2^(2*w) := hv.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hor : Nat.lor v (Nat.shiftLeft v w) < 2^(2*w) := Nat.or_lt_two_pow hv2 hsh
    obtain ⟨b1, b2⟩ := ih (2*w) _ (by omega) hor
    have e : 2*w*2^d = w*2^(d+1) := by rw [pow_succ]; ring
    refine ⟨by simpa [rep, e] using b1, ?_⟩
    intro j
    change (rep d (2*w) (Nat.lor v (Nat.shiftLeft v w))).testBit j = _
    rw [b2 j, e]
    congr 1
    have hk : j % (2*w) < 2*w := Nat.mod_lt _ (by omega)
    have hmod : j % w = j % (2*w) % w := (Nat.mod_mod_of_dvd j (Dvd.intro_left 2 rfl)).symm
    change (v ||| (v <<< w)).testBit (j % (2*w)) = _
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, hmod]
    by_cases hlt : j % (2*w) < w
    · rw [Nat.mod_eq_of_lt hlt]; simp [Nat.not_le.mpr hlt]
    · have hge : w ≤ j % (2*w) := Nat.le_of_not_lt hlt
      have e2 : j % (2*w) % w = j % (2*w) - w := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      rw [e2, Nat.testBit_lt_two_pow (hv.trans_le (Nat.pow_le_pow_right (by decide) hge))]
      simp [hge]

-- bits j < 2^n with bit A of j clear and bit B of j set
def swapMask (n A B : ℕ) : ℕ :=
  rep (n-A-1) (2^(A+1)) (rep (A-B-1) (2^(B+1))
    (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (2^B)) 1) (2^B)))

theorem swapMask_bit {n A B : ℕ} (hBA : B < A) (hA : A < n) (j : ℕ) :
    (swapMask n A B).testBit j = (decide (j < 2^n) && !j.testBit A && j.testBit B) := by
  let v0 := Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (2^B)) 1) (2^B)
  have v0e : v0 = (2^(2^B) - 1) * 2^(2^B) := by
    change ((1 <<< 2^B) - 1) <<< 2^B = _
    rw [Nat.shiftLeft_eq, Nat.one_shiftLeft]
  have v0lt : v0 < 2^(2^(B+1)) := by
    rw [v0e, pow_succ, pow_mul, sq]
    exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (Nat.two_pow_pos _) (by decide)) (Nat.two_pow_pos _)
  have v0bit (k : ℕ) (hk : k < 2^(B+1)) : v0.testBit k = decide (2^B ≤ k) := by
    change ((((1 <<< 2^B) - 1) <<< 2^B)).testBit k = _
    rw [Nat.testBit_shiftLeft, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
    by_cases h : 2^B ≤ k
    · have : k - 2^B < 2^B := by rw [pow_succ] at hk; omega
      simp [h, this]
    · simp [h]
  obtain ⟨i1, i2⟩ := rep_spec (A-B-1) (2^(B+1)) v0 (Nat.two_pow_pos _) v0lt
  have eA : 2^(B+1)*2^(A-B-1) = 2^A := by rw [← pow_add]; congr 1; omega
  rw [eA] at i1
  have i1' : rep (A-B-1) (2^(B+1)) v0 < 2^(2^(A+1)) :=
    i1.trans_le (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega)))
  obtain ⟨_, o2⟩ := rep_spec (n-A-1) (2^(A+1)) _ (Nat.two_pow_pos _) i1'
  have eN : 2^(A+1)*2^(n-A-1) = 2^n := by rw [← pow_add]; congr 1; omega
  change (rep (n-A-1) (2^(A+1)) (rep (A-B-1) (2^(B+1)) v0)).testBit j = _
  rw [o2, eN, i2, eA]
  have dv : 2^(B+1) ∣ 2^(A+1) := Nat.pow_dvd_pow 2 (by omega)
  rw [Nat.mod_mod_of_dvd _ dv, v0bit _ (Nat.mod_lt _ (Nat.two_pow_pos _)), bit_mod_iff j A, bit_mod_iff j B]
  by_cases hlt : j % 2^(A+1) < 2^A
  · simp [hlt, Nat.not_le.mpr hlt]
  · simp [hlt, Nat.le_of_not_lt hlt]

def dswap (S M x : ℕ) : ℕ :=
  let t := Nat.land (Nat.xor (Nat.shiftRight x S) x) M
  Nat.xor (Nat.xor x t) (Nat.shiftLeft t S)

theorem sw_ne {A B : ℕ} (hBA : B < A) {k : ℕ} (ha : k.testBit A = false) (hb : k.testBit B = true) :
    sw A B k = k + (2^A - 2^B) := by
  unfold sw; simp [ha, hb]

theorem partner {A B : ℕ} (hBA : B < A) {k : ℕ} (ha : k.testBit A = false) (hb : k.testBit B = true) :
    (k + (2^A - 2^B)).testBit A = true ∧ (k + (2^A - 2^B)).testBit B = false := by
  have h1 := sw_bit hBA k A
  have h2 := sw_bit hBA k B
  rw [sw_ne hBA ha hb] at h1 h2
  simp only [tau, if_true, hBA.ne, if_false] at h1 h2
  exact ⟨h1.trans hb, h2.trans ha⟩

theorem dswap_bit {n A B x : ℕ} (hBA : B < A) (hA : A < n) (hx : x < 2^(2^n)) (j : ℕ) :
    (dswap (2^A - 2^B) (swapMask n A B) x).testBit j = x.testBit (sw A B j) := by
  have p2 : 2^B < 2^A := Nat.pow_lt_pow_right (by decide) hBA
  have xb : ∀ k, 2^n ≤ k → x.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) hk))
  have noPrev : ∀ k, 2^A - 2^B ≤ k → (k - (2^A - 2^B)).testBit A = false →
      (k - (2^A - 2^B)).testBit B = true → k.testBit A = true ∧ k.testBit B = false := by
    intro k hk ha hb
    have := partner hBA ha hb
    rwa [Nat.sub_add_cancel hk] at this
  have Mb := swapMask_bit hBA hA
  have ex : ∀ a b : ℕ, Nat.xor a b = a ^^^ b := fun _ _ => rfl
  have ea : ∀ a b : ℕ, Nat.land a b = a &&& b := fun _ _ => rfl
  have er : ∀ a b : ℕ, Nat.shiftRight a b = a >>> b := fun _ _ => rfl
  have el : ∀ a b : ℕ, Nat.shiftLeft a b = a <<< b := fun _ _ => rfl
  simp only [dswap, ex, ea, er, el, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft, Mb]
  cases hjA : j.testBit A <;> cases hjB : j.testBit B
  · -- 0 0
    have e : sw A B j = j := by unfold sw; simp [hjA, hjB]
    rw [e]
    have z : (decide (j ≥ 2^A - 2^B) && ((x.testBit (2^A - 2^B + (j - (2^A - 2^B))) ^^ x.testBit (j - (2^A - 2^B))) &&
        (decide (j - (2^A - 2^B) < 2^n) && !(j - (2^A - 2^B)).testBit A && (j - (2^A - 2^B)).testBit B))) = false := by
      by_cases hs : j ≥ 2^A - 2^B
      · cases h1 : (j - (2^A - 2^B)).testBit A <;> cases h2 : (j - (2^A - 2^B)).testBit B <;> simp
        have := noPrev j hs h1 h2; rw [hjA] at this; simp at this
      · simp [hs]
    rw [z]; simp
  · -- A = 0, B = 1
    rw [sw_ne hBA hjA hjB]
    have z : (decide (j ≥ 2^A - 2^B) && ((x.testBit (2^A - 2^B + (j - (2^A - 2^B))) ^^ x.testBit (j - (2^A - 2^B))) &&
        (decide (j - (2^A - 2^B) < 2^n) && !(j - (2^A - 2^B)).testBit A && (j - (2^A - 2^B)).testBit B))) = false := by
      by_cases hs : j ≥ 2^A - 2^B
      · cases h1 : (j - (2^A - 2^B)).testBit A <;> cases h2 : (j - (2^A - 2^B)).testBit B <;> simp
        have := noPrev j hs h1 h2; rw [hjA] at this; simp at this
      · simp [hs]
    rw [z]
    rw [Nat.add_comm (2^A - 2^B) j]
    by_cases hj : j < 2^n
    · simp only [hj, decide_true, Bool.not_false, Bool.and_true, Bool.true_and, Bool.xor_false]
      cases x.testBit j <;> simp
    · have h1 := xb j (Nat.le_of_not_lt hj)
      have h2 := xb (j + (2^A - 2^B)) ((Nat.le_of_not_lt hj).trans (Nat.le_add_right _ _))
      simp [hj, h1, h2]
  · -- A = 1, B = 0
    have le : 2^A ≤ j := Nat.ge_two_pow_of_testBit hjA
    have hs : 2^A - 2^B ≤ j := (Nat.sub_le _ _).trans le
    have e : sw A B j = j - (2^A - 2^B) := by unfold sw; simp [hjA, hjB]
    have k1 := sw_bit hBA j A
    have k2 := sw_bit hBA j B
    rw [e] at k1 k2
    simp only [tau, if_true, hBA.ne, if_false, hjA, hjB] at k1 k2
    rw [e, Nat.add_sub_cancel' hs, k1, k2]
    by_cases hk : j - (2^A - 2^B) < 2^n
    · simp [hs, hk]
    · have h1 := xb j ((Nat.le_of_not_lt hk).trans (Nat.sub_le _ _))
      have h2 := xb (j - (2^A - 2^B)) (Nat.le_of_not_lt hk)
      simp [h1, h2]
  · -- 1 1
    have e : sw A B j = j := by unfold sw; simp [hjA, hjB]
    rw [e]
    have z : (decide (j ≥ 2^A - 2^B) && ((x.testBit (2^A - 2^B + (j - (2^A - 2^B))) ^^ x.testBit (j - (2^A - 2^B))) &&
        (decide (j - (2^A - 2^B) < 2^n) && !(j - (2^A - 2^B)).testBit A && (j - (2^A - 2^B)).testBit B))) = false := by
      by_cases hs : j ≥ 2^A - 2^B
      · cases h1 : (j - (2^A - 2^B)).testBit A <;> cases h2 : (j - (2^A - 2^B)).testBit B <;> simp
        have := noPrev j hs h1 h2; rw [hjB] at this; simp at this
      · simp [hs]
    rw [z]; simp

def swapAB (n A B x : ℕ) : ℕ := dswap (2^A - 2^B) (swapMask n A B) x

theorem sw_high {A B n : ℕ} (hBA : B < A) (hA : A < n) (j : ℕ) (hj : 2^n ≤ j) : 2^n ≤ sw A B j := by
  by_contra hc
  have small := Nat.lt_of_not_le hc
  have : j < 2^n := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    have e := sw_bit hBA j i
    have t : tau A B i = i := by unfold tau; simp [show i ≠ A by omega, show i ≠ B by omega]
    rw [t] at e
    rw [← e]
    exact Nat.testBit_lt_two_pow (small.trans_le (Nat.pow_le_pow_right (by decide) hi))
  omega

theorem swapAB_spec {n A B x : ℕ} (hBA : B < A) (hA : A < n) (hx : x < 2^(2^n)) :
    swapAB n A B x < 2^(2^n) ∧ ∀ j, (swapAB n A B x).testBit j = x.testBit (sw A B j) := by
  refine ⟨?_, dswap_bit hBA hA hx⟩
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  rw [swapAB, dswap_bit hBA hA hx]
  exact Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) (sw_high hBA hA j hj)))

def applySwaps (n : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], x => x
  | p :: L, x => applySwaps n L (swapAB n p.1 p.2 x)

def perm : List (ℕ × ℕ) → ℕ → ℕ
  | [], j => j
  | p :: L, j => sw p.1 p.2 (perm L j)

def rho : List (ℕ × ℕ) → ℕ → ℕ
  | [], i => i
  | p :: L, i => rho L (tau p.1 p.2 i)

def ValidL (n : ℕ) (L : List (ℕ × ℕ)) : Prop := ∀ p ∈ L, p.2 < p.1 ∧ p.1 < n

theorem perm_bit (n : ℕ) (L : List (ℕ × ℕ)) (hL : ValidL n L) (j i : ℕ) :
    (perm L j).testBit i = j.testBit (rho L i) := by
  induction L generalizing i with
  | nil => rfl
  | cons p L ih =>
    have hp := hL p List.mem_cons_self
    have hL' : ValidL n L := fun q hq => hL q (List.mem_cons_of_mem _ hq)
    simp only [perm, rho]
    rw [sw_bit hp.1, ih hL']

theorem apply_spec (n : ℕ) (L : List (ℕ × ℕ)) (hL : ValidL n L) (x : ℕ) (hx : x < 2^(2^n)) :
    applySwaps n L x < 2^(2^n) ∧ ∀ j, (applySwaps n L x).testBit j = x.testBit (perm L j) := by
  induction L generalizing x with
  | nil => exact ⟨hx, fun j => rfl⟩
  | cons p L ih =>
    have hp := hL p List.mem_cons_self
    have hL' : ValidL n L := fun q hq => hL q (List.mem_cons_of_mem _ hq)
    obtain ⟨b1, b2⟩ := swapAB_spec hp.1 hp.2 hx
    obtain ⟨c1, c2⟩ := ih hL' _ b1
    refine ⟨c1, fun j => ?_⟩
    simp only [applySwaps, perm]
    rw [c2, b2]

theorem rho_high (n : ℕ) (L : List (ℕ × ℕ)) (hL : ValidL n L) (i : ℕ) (hi : n ≤ i) : rho L i = i := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    have hp := hL p List.mem_cons_self
    have hL' : ValidL n L := fun q hq => hL q (List.mem_cons_of_mem _ hq)
    simp only [rho]
    have t : tau p.1 p.2 i = i := by unfold tau; simp [show i ≠ p.1 by omega, show i ≠ p.2 by omega]
    rw [t, ih hL']

-- the transpose: byte (b, r) of the bin-major word goes to byte (r, b)

def tgt (m i : ℕ) : ℕ := if i < 3 then i else if i < 10 then i + 8 + m else i - 7

theorem bits3 (u b r W k : ℕ) (hu : u < 8) (hb : b < 2^W) :
    (2^3 * (b + 2^W * r) + u).testBit k =
      if k < 3 then u.testBit k else if k - 3 < W then b.testBit (k - 3) else r.testBit (k - 3 - W) := by
  rw [Nat.testBit_two_pow_mul_add _ (by simpa using hu)]
  by_cases h1 : k < 3
  · simp [h1]
  · simp only [h1, if_false]
    rw [Nat.add_comm b, Nat.testBit_two_pow_mul_add _ hb]

theorem transpose_eq (m : ℕ) (L : List (ℕ × ℕ)) (hL : ValidL (18+m) L)
    (hr : ∀ i < 18+m, rho L i = tgt m i) (f : ℕ → ℕ → ℕ) (hf : ∀ b r, f b r < 256) :
    applySwaps (18+m) L (packed 1024 (2^(8+m)) (fun b => packed 8 128 (f b))) =
      packed (2^(11+m)) 128 (fun r => packed 8 (2^(8+m)) (fun b => f b r)) := by
  have f8 : ∀ b r, f b r < 2^8 := fun b r => hf b r
  have gfit : Fits 1024 (2^(8+m)) (fun b => packed 8 128 (f b)) := fun b _ =>
    (packed_bound (f b) (fun r _ => f8 b r)).trans_le (le_of_eq (by norm_num))
  have e1 : 1024 * 2^(8+m) = 2^(18+m) := by
    rw [show (1024:ℕ) = 2^10 by norm_num, ← pow_add]; congr 1; omega
  have e2 : 8 * 2^(8+m) = 2^(11+m) := by
    rw [show (8:ℕ) = 2^3 by norm_num, ← pow_add]; congr 1; omega
  have e3 : 2^(11+m) * 128 = 2^(18+m) := by
    rw [show (128:ℕ) = 2^7 by norm_num, ← pow_add]; congr 1; omega
  have Ylt : packed 1024 (2^(8+m)) (fun b => packed 8 128 (f b)) < 2^(2^(18+m)) := by
    rw [← e1]; exact packed_bound _ gfit
  have rfit : Fits (2^(11+m)) 128 (fun r => packed 8 (2^(8+m)) (fun b => f b r)) := by
    intro r _; rw [← e2]; exact packed_bound _ (fun b _ => f8 b r)
  have Rlt : packed (2^(11+m)) 128 (fun r => packed 8 (2^(8+m)) (fun b => f b r)) < 2^(2^(18+m)) := by
    rw [← e3]; exact packed_bound _ rfit
  obtain ⟨Alt, Abit⟩ := apply_spec (18+m) L hL _ Ylt
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 2^(18+m)
  · rw [Abit]
    have hp8 : (0:ℕ) < 2^(8+m) := Nat.two_pow_pos _
    let u := j % 8
    let b := j / 8 % 2^(8+m)
    let r := j / 2^(11+m)
    have hu : u < 8 := Nat.mod_lt _ (by decide)
    have hb : b < 2^(8+m) := Nat.mod_lt _ hp8
    have hr128 : r < 128 := by
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
      rw [Nat.mul_comm, e3]; exact hj
    have jdec : j = 2^3 * (b + 2^(8+m) * r) + u := by
      have a1 := Nat.div_add_mod j 8
      have a2 := Nat.div_add_mod (j/8) (2^(8+m))
      have a3 : j / 8 / 2^(8+m) = r := by
        rw [Nat.div_div_eq_div_mul, e2]
      rw [a3] at a2
      change j = 8 * (j / 8 % 2^(8+m) + 2^(8+m) * r) + j % 8
      omega
    have hperm : perm L j = 2^3 * (r + 2^7 * b) + u := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [perm_bit (18+m) L hL, bits3 u r b 7 i hu (by simpa using hr128)]
      conv_lhs => rw [jdec]
      by_cases hi : i < 18+m
      · rw [hr i hi, bits3 u b r (8+m) _ hu hb]
        unfold tgt
        split_ifs <;> first | rfl | (congr 1 <;> omega) | omega
      · rw [rho_high (18+m) L hL i (by omega), bits3 u b r (8+m) _ hu hb]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        rw [Nat.testBit_lt_two_pow ((show r < 2^7 by simpa using hr128).trans_le
              (Nat.pow_le_pow_right (by decide) (by omega))),
            Nat.testBit_lt_two_pow (hb.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
    have hT : 2^3 * (r + 2^7 * b) + u = 1024 * b + (8 * r + u) := by ring
    rw [hperm, hT, bit_packed (by decide) _ gfit]
    have q1 : (1024 * b + (8 * r + u)) / 1024 = b := by omega
    have q2 : (1024 * b + (8 * r + u)) % 1024 = 8 * r + u := by omega
    rw [q1, q2, bit_packed (by decide) _ (fun r _ => f8 b r)]
    have q3 : (8 * r + u) / 8 = r := by omega
    have q4 : (8 * r + u) % 8 = u := by omega
    rw [q3, q4, bit_packed (Nat.two_pow_pos _) _ rfit]
    have q5 : j / 2^(11+m) = r := rfl
    have q6 : j % 2^(11+m) = 8 * b + u := by
      rw [← e2]
      have := Nat.mod_add_div j (8 * 2^(8+m))
      rw [e2] at this ⊢
      have r' : j / 2^(11+m) = r := rfl
      rw [jdec] at this ⊢
      rw [show (2^3 * (b + 2^(8+m) * r) + u) = (8 * b + u) + 2^(11+m) * r by rw [← e2]; ring]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
      rw [← e2]; omega
    rw [q5, q6, bit_packed (by decide) _ (fun b _ => f8 b r)]
    have q7 : (8 * b + u) / 8 = b := by omega
    have q8 : (8 * b + u) % 8 = u := by omega
    rw [q7, q8]
    simp [hr128, hb]
  · have hj' : 2^(18+m) ≤ j := Nat.le_of_not_lt hj
    rw [Nat.testBit_lt_two_pow (Alt.trans_le (Nat.pow_le_pow_right (by decide) hj')),
      Nat.testBit_lt_two_pow (Rlt.trans_le (Nat.pow_le_pow_right (by decide) hj'))]

end Ap105HistSwap
end


-- One histogram tile (256 fine bins): certified bin ends, byte sieve of the 31-rough integers,
-- residue fold modulo 105 into 1024-bit cells, and the theorem that the computed tile word is
-- the semantic one-atom count  count 105 1e9 logBin 1 r j  (r < 105) of every bin j of the tile.

section
namespace Ap105HistTile
open Finset Ap105HistLanes Ap105Words Ap105TilesChecked Ap105Edges Ap105LogShort
open Ap105BinTransfer

abbrev bound : ℕ := 1000000000
def e (j : ℕ) := min bound (Ap105Tiles.edge j - 1)
def rangeTile (t : ℕ) := 1848 ≤ t ∧ t ≤ 10615

theorem topBin : 2717696 ≤ logBin (2^30) := by
  rw [← Ap105IntegerBin.bin_eq (by decide) (by decide)]
  decide +kernel

theorem edge_small {j : ℕ} (hj : j ≤ 2717696) : Ap105Tiles.edge j ≤ 2^30 :=
  (cutoff (by omega : j ≤ 4063020) (by decide : 0 < 2^30)).mpr (hj.trans topBin)

theorem edge_big {j : ℕ} (lo : 0 < j) (hi : j ≤ 4063020) : 1 < Ap105Tiles.edge j := by
  apply Nat.lt_of_not_ge
  intro small
  have below := (cutoff hi (by decide : 0 < 1)).mp small
  simp [logBin] at below; omega

-- bin ends of a tile

def packedEnds (s : ℕ) :=
  let m := ones 288 256
  (((Ap105Tiles.lower*s+((1 <<< 224)-1)*m) >>> 224) &&& (((1 <<< 48)-1)*m))

theorem packedEnds_eq (s : ℕ) : packedEnds s = Ap105Tiles.packed Ap105Tiles.lower s := by
  simp only [packedEnds, Ap105Tiles.packed, Ap105Tiles.roundInput, Ap105Tiles.outputMask,
    Ap105Tiles.rep, ones, Nat.one_shiftLeft, Ap105Tiles.tileSize]

def boundsWord (t : ℕ) := compact 8 288 96 (packedEnds (Ap105Tiles.seedAt t).1)

theorem bounds_eq {t : ℕ} (ht : t ≤ 10615) :
    boundsWord t = packed 96 256 (fun i => Ap105Tiles.edge (256*t+i)) := by
  have pass : Ap105Tiles.passes t = true := by
    simpa only [Nat.mul_div_cancel_left t (by decide : 0 < 256)] using certified (j:=256*t) (by omega)
  change (decide ((Ap105Tiles.seedAt t).2 ≤ 2^158) && _) = true at pass
  have seedCap := of_decide_eq_true (Bool.and_eq_true_iff.mp pass).1
  have ord : (Ap105Tiles.seedAt t).1 ≤ (Ap105Tiles.seedAt t).2 := Ap105Tiles.ordered (Ap105Seeds.seed_covers t)
  have upper (i : ℕ) (hi : i < 256) :=
    (Ap105Tiles.ordered (atIndex_covers i)).trans (Ap105Tiles.micro_upper hi)
  have small (i : ℕ) (hi : i < 256) : Ap105Tiles.edge (256*t+i) < 2^96 :=
    (edge_small (by omega)).trans_lt (by decide)
  have lanes : Ap105Tiles.packed Ap105Tiles.lower (Ap105Tiles.seedAt t).1 =
      packed 288 256 (fun i => Ap105Tiles.edge (256*t+i)) := by
    apply extWord (by decide)
    · unfold Ap105Tiles.packed
      exact Nat.and_le_right.trans_lt (by decide +kernel : Ap105Tiles.outputMask < (2^288)^256)
    · intro i hi; exact (edge_small (by omega)).trans_lt (by decide)
    · intro i hi
      rw [Ap105Tiles.packed_at (fun k => (atIndex k).1) Ap105Tiles.lower_spec (ord.trans seedCap) upper hi]
      unfold Ap105Tiles.edge
      rw [Nat.mul_add_div (by decide : 0 < 256),Nat.div_eq_of_lt hi,Nat.add_zero,Nat.mul_add_mod,
        Nat.mod_eq_of_lt hi]
  rw [boundsWord, packedEnds_eq]
  exact (congrArg (compact 8 288 96) lanes).trans
    (compact_eq 8 288 96 (by decide) (by decide) _ small)

def clip (n x : ℕ) :=
  let v := x - ones 96 n
  let biased := v + ones 96 n*(2^30-1-bound)
  select 96 n v (ones 96 n*bound) (slice 96 n 30 1 biased)

theorem clip_eq {n : ℕ} (f : ℕ → ℕ) (fit : ∀ i < n, f i ≤ 2^30) (pos : ∀ i < n, 0 < f i) :
    clip n (packed 96 n f) = packed 96 n (fun i=>min bound (f i-1)) := by
  let g := fun i => f i-1
  let y := fun i => g i+(2^30-1-bound)
  have small (i : ℕ) (hi : i < n) : g i < 2^30 := by
    have h1 := fit i hi; have h2 := pos i hi; show f i - 1 < 2^30; omega
  have yfit (i : ℕ) (hi : i < n) : y i < 2^96 :=
    (Nat.add_le_add_right (small i hi).le _).trans_lt (by decide)
  have fl (i : ℕ) (hi : i < n) : (y i >>> 30) % 2^1 = if g i ≤ bound then 0 else 1 := by
    have h := small i hi
    simp only [y,Nat.shiftRight_eq_div_pow]
    split_ifs with v <;> norm_num [bound] at * <;> omega
  have flag (i : ℕ) (hi : i < n) : (y i >>> 30) % 2^1=0 ∨ (y i >>> 30) % 2^1=1 := by
    rw [fl i hi]; split <;> simp
  have fpos : ∀ i < n, 1 ≤ f i := fun i hi => pos i hi
  have off : packed 96 n f - ones 96 n = packed 96 n g := by
    rw [ones_eq 96 n (by decide),pack_sub _ _ _ _ fpos]
  rw [clip,off,constant_eq 96 n bound (by decide),constant_eq 96 n (2^30-1-bound) (by decide),pack_add]
  rw [slice_eq (by decide) 30 1 y yfit (by decide),select_eq (by decide) g (fun _=>bound) _
    (fun i hi => (small i hi).trans (by decide)) (fun _ _ => (by decide : bound < 2^96)) flag]
  apply Finset.sum_congr rfl
  intro i hi
  have h := fl i (Finset.mem_range.mp hi)
  change (if ((y i >>> 30) % 2^1) = 0 then g i else bound) * _ = min bound (g i) * _
  rw [h]
  by_cases low : g i ≤ bound
  · rw [if_pos low, if_pos rfl, min_eq_right low]
  · rw [if_neg low, if_neg (by decide : ¬ (1:ℕ) = 0), min_eq_left (le_of_not_ge low)]

def ends (t : ℕ) := clip 256 (boundsWord t)

theorem ends_eq {t : ℕ} (ht : rangeTile t) :
    ends t = packed 96 256 (fun i => e (256*t+i)) := by
  rw [ends, bounds_eq ht.2]
  exact clip_eq _ (fun i hi => edge_small (by have := ht.2; omega))
    (fun i hi => (edge_big (by have := ht.1; omega) (by have := ht.2; omega)).trans' (by decide))

def startEdge (t : ℕ) := min bound ((((Ap105Tiles.seedAt t).1 * scale + (1 <<< 224) - 1) >>> 224) - 1)

theorem atIndex_zero : atIndex 0 = Ap105Edges.one := by
  rw [atIndex, if_pos rfl]

theorem startEdge_eq (t : ℕ) : startEdge t = e (256*t) := by
  have h1 : Ap105Tiles.edge (256*t) =
      ((Ap105Tiles.seedAt t).1 * scale + (1 <<< 224) - 1) >>> 224 := by
    unfold Ap105Tiles.edge Ap105Tiles.ceilProd
    have d1 : 256*t / Ap105Tiles.tileSize = t := by
      change 256*t/256 = t; omega
    have d2 : 256*t % Ap105Tiles.tileSize = 0 := by
      change 256*t % 256 = 0; omega
    rw [d1, d2, atIndex_zero, Nat.shiftRight_eq_div_pow, Nat.one_shiftLeft,
      Nat.add_sub_assoc Nat.one_le_two_pow]
    rfl
  unfold startEdge e
  rw [h1]

-- byte sieve of the integers coprime to the wheel

def strike (start size p : ℕ) :=
  ones (8*p) ((size+p-1)/p) <<< (8*((p-start % p) % p))

def ps : List ℕ := [2,3,5,7,11,13,17,19,23,29,31]

def sieved (start size : ℕ) :=
  let allBytes := ones 8 size
  let hit := ps.foldl (fun acc p => acc ||| strike start size p) 0
  allBytes ^^^ (allBytes &&& hit)

theorem phase_iff {start p i : ℕ} (hp : 0 < p) :
    (let phase := (p-start % p) % p
     phase ≤ i ∧ (i-phase) % p = 0) ↔ (start+i) % p = 0 := by
  let s := start % p
  have hs : s < p := Nat.mod_lt _ hp
  have startmod : (start+i) % p = (s+i) % p := (Nat.mod_add_mod ..).symm
  rw [startmod]
  by_cases sz : s=0
  · change ((p-s) % p ≤ i ∧ (i-(p-s) % p) % p=0) ↔ (s+i) % p=0
    simp [sz]
  · have sp : p-s < p := by omega
    change ((p-s) % p ≤ i ∧ (i-(p-s) % p) % p=0) ↔ (s+i) % p=0
    rw [Nat.mod_eq_of_lt sp]
    by_cases enough : p-s ≤ i
    · rw [and_iff_right enough,show s+i=(i-(p-s))+p by omega,Nat.add_mod_right]
    · have sumlt : s+i < p := by omega
      rw [Nat.mod_eq_of_lt sumlt]; omega

theorem bit_strike {start size p i : ℕ} (hp : 0 < p) (hi : i < size) :
    (strike start size p).testBit (8*i) = decide ((start+i) % p = 0) := by
  let phase := (p-start % p) % p
  have small : (i-phase)/p < (size+p-1)/p := by
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    have h := Nat.mod_add_div (size+p-1) p
    have hr := Nat.mod_lt (size+p-1) hp
    rw [Nat.mul_comm p] at h
    omega
  have equivalence := phase_iff (start:=start) (i:=i) hp
  simp only [strike,Nat.testBit_shiftLeft,bit_ones (by omega : 0 < 8*p),
    ← Nat.mul_sub, Nat.mul_div_mul_left _ _ (by decide : 0 < 8),Nat.mul_mod_mul_left]
  change (decide (8*phase ≤ 8*i) && decide ((i-phase)/p < (size+p-1)/p ∧ 8*((i-phase) % p)=0)) = decide ((start+i) % p = 0)
  simp only [small,true_and,(show (8*phase ≤ 8*i) ↔ phase ≤ i by omega),Nat.mul_eq_zero,
    show (8:ℕ) ≠ 0 by decide,false_or,← Bool.decide_and]
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using equivalence

private theorem folded_hit (l : List ℕ) (good : ∀ p ∈ l, 0 < p) (acc start size i : ℕ) (hi : i < size) :
    (l.foldl (fun x p => x ||| strike start size p) acc).testBit (8*i) =
      (acc.testBit (8*i) || l.any (fun p => decide ((start+i) % p=0))) := by
  induction l generalizing acc with
  | nil => simp
  | cons p l ih =>
    simp only [List.foldl_cons,List.any_cons,ih (fun r h => good r (List.mem_cons_of_mem _ h)),
      Nat.testBit_or,bit_strike (good p List.mem_cons_self) hi,Bool.or_assoc]

private theorem cop_of_primes (l : List ℕ) (pr : ∀ p∈l, Nat.Prime p) (m : ℕ) :
    m.Coprime l.prod ↔ ∀ p ∈ l, m % p ≠ 0 := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.prod_cons,Nat.coprime_mul_iff_right,Nat.coprime_comm (n:=m) (m:=p),
      (pr p List.mem_cons_self).coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero,
      ih (fun r h => pr r (List.mem_cons_of_mem p h))]
    simp only [List.forall_mem_cons]

def countBit (start i : ℕ) : ℕ := if (start+i).Coprime wheel then 1 else 0

theorem sieved_eq (start size : ℕ) : sieved start size = packed 8 size (countBit start) := by
  have primes : ∀ p∈ps, Nat.Prime p := by
    intro p hp
    simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have product : ps.prod=wheel := by decide
  have fit : Fits 8 size (countBit start) := fun i _ => by unfold countBit; split <;> decide
  apply Nat.eq_of_testBit_eq
  intro j
  rw [bit_packed (by decide) _ fit]
  unfold sieved
  rw [Nat.testBit_xor,Nat.testBit_and,bit_ones (by decide)]
  by_cases live : j/8 < size
  · by_cases atBit : j % 8 = 0
    · let i := j/8
      have mul : 8*i=j := by have h := Nat.div_add_mod j 8; omega
      have hit := folded_hit ps (fun p h => (primes p h).pos) 0 start size i live
      rw [mul] at hit
      have cop := cop_of_primes ps primes (start+i)
      rw [product] at cop
      have test : ps.any (fun p => decide ((start+i) % p=0)) = !decide ((start+i).Coprime wheel) := by
        cases val : ps.any (fun p => decide ((start+i) % p=0)) <;>
          simp [List.any_eq_false,List.any_eq_true,cop] at val ⊢ <;> tauto
      rw [test] at hit
      simp [live,atBit,hit,countBit,Nat.testBit_zero,i]
      split_ifs with hc <;> simp [hc] <;> assumption
    · have zero : (countBit start (j/8)).testBit (j % 8)=false := by
        apply Nat.testBit_lt_two_pow
        have small : countBit start (j/8) ≤ 1 := by unfold countBit; split <;> decide
        exact small.trans_lt (Nat.one_lt_two_pow_iff.mpr atBit)
      simp [live,atBit,zero]
  · simp [live]

theorem sieve_split (start l h : ℕ) :
    let s := sieved start (l+h)
    s % (1 <<< (8*l)) = sieved start l ∧
    s >>> (8*l) = sieved (start+l) h := by
  have fit : Fits 8 l (countBit start) := fun i _ => by unfold countBit; split <;> decide
  have H := splitWord 8 l h _ fit
  have shift : (fun j=>countBit start (l+j)) = countBit (start+l) := by
    funext j; simp only [countBit,Nat.add_assoc]
  simpa only [sieved_eq,shift] using H

-- residue fold of one bin

def foldCell (q start z : ℕ) :=
  (z <<< (8*(start % q))) % ((1 <<< (8*q))-1)

def active (start size : ℕ) := (range size).filter fun i => (start+i).Coprime wheel

def cellCount (q start size a : ℕ) :=
  ((active start size).filter fun i => (start+i) % q=a).card

theorem count_cap {q start size a : ℕ} (hq : 40 ≤ q) (hs : size ≤ 8000) :
    cellCount q start size a ≤ 200 := by
  let S := (active start size).filter (fun i => (start+i) % q=a)
  have inside {i : ℕ} (hi : i∈S) : i < size ∧ (start+i) % q=a :=
    ⟨mem_range.mp (mem_filter.mp (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩
  have card : S.card ≤ (range 200).card := by
    apply card_le_card_of_injOn (fun i => i/q)
    · intro i hi
      apply mem_range.mpr
      apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
      exact (inside hi).1.trans_le (hs.trans (by omega))
    · intro x hx y hy hqxy
      have modSum : start+x ≡ start+y [MOD q] := (inside hx).2.trans (inside hy).2.symm
      have rem : x % q = y % q := Nat.ModEq.add_left_cancel' start modSum
      have xe := Nat.div_add_mod x q
      have ye := Nat.div_add_mod y q
      change x / q = y / q at hqxy
      rw [hqxy,rem] at xe
      exact xe.symm.trans ye
  change S.card ≤ 200
  simpa only [card_range] using card

private theorem pow_wrap (q u : ℕ) :
    256^u ≡ 256^(u % q) [MOD 256^q-1] := by
  have modbase : 256^q ≡ 1 [MOD 256^q-1] := Nat.modEq_sub (show 1 ≤ 256^q from Nat.one_le_pow _ _ (by decide))
  have power := (modbase.pow (u/q)).mul_left (256^(u % q))
  rw [← pow_mul,← pow_add, Nat.mod_add_div,one_pow,mul_one] at power
  exact power

theorem fold_eq {q start size : ℕ} (hq : 40 ≤ q) (hs : size ≤ 8000) :
    foldCell q start (sieved start size) = packed 8 q (cellCount q start size) := by
  let modulus := 256^q-1
  let r := fun i => (start+i) % q
  let S := active start size
  have pos : 0 < q := by omega
  have lift : (sieved start size) <<< (8*(start % q)) =
      ∑ i ∈ S, (256:ℕ)^(i+start % q) := by
    rw [sieved_eq,Nat.shiftLeft_eq,Nat.pow_mul]
    change (∑ i ∈ range size, countBit start i*256^i)*256^(start % q) = _
    rw [sum_mul]
    unfold S active
    rw [sum_filter]
    apply sum_congr rfl
    intro i hi
    by_cases h : (start+i).Coprime wheel <;> simp [countBit,h,pow_add]
  have per (i : ℕ) : (i+start % q) % q = r i := by
    unfold r
    rw [Nat.add_comm i,Nat.mod_add_mod]
  have reduce : (∑ i ∈ S, (256:ℕ)^(i+start % q)) ≡ ∑ i ∈ S, 256^(r i) [MOD modulus] :=
    Nat.ModEq.sum fun i _ => by simpa only [per i] using pow_wrap q (i+start % q)
  have organize : (∑ i ∈ S, (256:ℕ)^(r i)) = packed 8 q (cellCount q start size) := by
    rw [← sum_fiberwise_of_maps_to' (t:=range q) (fun i (_ : i∈S) => mem_range.mpr (Nat.mod_lt (start+i) pos)) (fun j => (256:ℕ)^j)]
    simp only [Finset.sum_const,smul_eq_mul]
    rfl
  have cap (a : ℕ) : cellCount q start size a ≤ 200 := count_cap hq hs
  have low : packed 8 q (cellCount q start size) < modulus := by
    let f := cellCount q start size
    have fit : Fits 8 q (fun a => f a + if a=0 then 1 else 0) := by
      intro a _
      have h := cap a
      change cellCount q start size a + _ < 256
      split <;> omega
    have upper := word_bound (2^8) q _ (by decide) fit
    change packed 8 q (fun a => f a + if a=0 then 1 else 0) < (2^8)^q at upper
    rw [← pack_add 8 q f (fun a => if a=0 then 1 else 0)] at upper
    have one : packed 8 q (fun a => if a=0 then 1 else 0) = 1 := by
      simp [packed,word,ite_mul,mem_range.mpr pos]
    rw [one] at upper
    change packed 8 q f + 1 < 256^q at upper
    change packed 8 q f < 256^q-1
    omega
  unfold foldCell
  rw [lift,Nat.one_shiftLeft,Nat.pow_mul]
  change (∑ i ∈ S, 256^(i+start % q)) % modulus = _
  rw [reduce,organize,Nat.mod_eq_of_lt low]

-- consecutive bin ends

theorem mono {j k : ℕ} (lo : 0 < j) (order : j ≤ k) (hi : k ≤ 4063020) : e j ≤ e k := by
  have p := (edge_big (lo.trans_le order) hi).le.trans' (by decide : 0 < 1)
  have ek := (cutoff hi p).mp (le_rfl (a:=Ap105Tiles.edge k))
  exact min_le_min_left _ (Nat.sub_le_sub_right ((cutoff (order.trans hi) p).mpr (order.trans ek)) 1)

private theorem stepLog {x : ℕ} (xp : 0 < x) (xc : x ≤ 1000000000) :
    logBin x+1 ≤ logBin (x+8000) := by
  have expBound : Real.exp (1/131072) ≤ 1+1/131000 := by
    have hu := unit_covers.2
    norm_num only [unit, scale, unitLo, Nat.cast_ofNat, Nat.cast_one, Nat.cast_add,Prod.snd] at hu
    linarith only [hu]
  have xr : (0:ℝ) < x := by exact_mod_cast xp
  have top : (x:ℝ) ≤ 1000000000 := by exact_mod_cast xc
  have lift : (x:ℝ)*Real.exp (1/131072) ≤ x+8000 :=
    (mul_le_mul_of_nonneg_left expBound xr.le).trans (by linarith only [top])
  have logUpper := Real.log_le_log (mul_pos xr (Real.exp_pos _)) lift
  rw [Real.log_mul xr.ne' (Real.exp_pos _).ne', Real.log_exp] at logUpper
  have nonneg : 0 ≤ (131072:ℝ)*Real.log x :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast xp))
  have floor := Nat.floor_le nonneg
  unfold logBin
  apply Nat.le_floor
  push_cast
  linarith only [floor,logUpper]

theorem gap {j : ℕ} (lo : 0 < j) (hi : j+1 ≤ 4063020) : e (j+1)-e j ≤ 8000 := by
  by_cases h : Ap105Tiles.edge j ≤ 1000000000
  · have p := (edge_big lo (by omega)).le.trans' (by decide : 0 < 1)
    have a := (cutoff (by omega : j ≤ 4063020) p).mp (le_rfl (a:=Ap105Tiles.edge j))
    have b := (cutoff hi (by omega : 0 < Ap105Tiles.edge j+8000)).mpr ((Nat.succ_le_succ a).trans (stepLog p h))
    unfold e bound
    omega
  · have equal : e j=bound := min_eq_left (by change 1000000000 ≤ Ap105Tiles.edge j-1; omega)
    rw [equal]
    have le : e (j+1) ≤ bound := min_le_left ..
    omega

-- recursive split of a tile into bins (semantic form, 1024-bit cells)

abbrev cellWidth : ℕ := 1024

def halves : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, start, _, z => foldCell 105 start z
  | d+1, start, ends, z =>
    let n := 1 <<< d
    let upperEnds := ends >>> (96*n)
    let mid := (upperEnds % (1 <<< 96))+1
    let bits := 8*(mid-start)
    let lower := halves d start (ends % (1 <<< (96*n))) (z % (1 <<< bits))
    let upper := halves d mid upperEnds (z >>> bits)
    lower + (upper <<< (cellWidth*n))

theorem halves_zero (d s e : ℕ) : halves d s e 0 = 0 := by
  induction d generalizing s e with
  | zero => simp [halves, foldCell]
  | succ d ih => simp only [halves, Nat.zero_mod, Nat.zero_shiftRight, ih, Nat.zero_shiftLeft, Nat.add_zero]

def blockRow (a : ℕ → ℕ) (i : ℕ) :=
  packed 8 105 (cellCount 105 (a i+1) (a (i+1)-a i))

theorem halves_eq (d : ℕ) (a : ℕ → ℕ)
    (fit : Fits 96 (2^d) a)
    (mon : ∀ i j, i ≤ j → j ≤ 2^d → a i ≤ a j)
    (gap : ∀ i < 2^d, a (i+1)-a i ≤ 8000) :
    halves d (a 0+1) (packed 96 (2^d) a)
      (sieved (a 0+1) (a (2^d)-a 0)) =
      packed cellWidth (2^d) (blockRow a) := by
  induction d generalizing a with
  | zero =>
    simp only [pow_zero,halves,packed,word,Finset.sum_range_one,pow_zero,mul_one]
    exact fold_eq (by decide) (gap 0 (by decide))
  | succ d ih =>
    let n := 2^d
    have np : 0 < n := Nat.two_pow_pos d
    have dim : 2^(d+1)=n+n := by rw [pow_succ]; change n*2=n+n; omega
    let b := fun i => a (n+i)
    have fl : Fits 96 n a := fun i hi => fit i (by rw [dim]; omega)
    have fr : Fits 96 n b := fun i hi => fit (n+i) (by rw [dim]; omega)
    have ml : ∀ i j, i ≤ j → j ≤ n → a i ≤ a j := fun i j h k => mon i j h (by rw [dim]; omega)
    have mr : ∀ i j, i ≤ j → j ≤ n → b i ≤ b j := fun i j h k => mon (n+i) (n+j) (by omega) (by rw [dim]; omega)
    have gl : ∀ i < n, a (i+1)-a i ≤ 8000 := fun i hi => gap i (by rw [dim]; omega)
    have gr : ∀ i < n, b (i+1)-b i ≤ 8000 := fun i hi => by
      dsimp only [b]; rw [← Nat.add_assoc]; exact gap (n+i) (by rw [dim]; omega)
    have lower := ih a fl ml gl
    have upper := ih b fr mr gr
    let l := a n - a 0
    let h := a (n+n)-a n
    have before := ml 0 n (Nat.zero_le _) le_rfl
    have after := mon n (n+n) (by omega) (by rw [dim])
    have len : a (n+n)-a 0=l+h := by dsimp only [l,h]; omega
    have start : a 0+1+l=a n+1 := by dsimp only [l]; omega
    have es := splitWord 96 n n a fl
    have ss := sieve_split (a 0+1) l h
    have one := firstLane b fr np
    have at0 : b 0=a n := by simp [b]
    have atN : b n=a (n+n) := rfl
    rw [at0,atN] at upper
    rw [start] at ss
    simp only [halves,Nat.one_shiftLeft (n:=d),dim]
    change halves d (a 0+1) _ _ + (halves d _ _ _ <<< (cellWidth*n)) = _
    rw [es.1,es.2,one,at0,len,show 8*(a n+1-(a 0+1))=8*l by dsimp [l]; omega,ss.1,ss.2,lower,upper]
    have shifted : blockRow b = fun i => blockRow a (n+i) := by
      funext i; simp only [blockRow,b,Nat.add_assoc]
    rw [shifted,Nat.shiftLeft_eq,pow_mul,Nat.mul_comm _ ((2^cellWidth)^n)]
    exact (Ap105Words.split (2^cellWidth) n n _).symm

-- the evaluator form of the split (explicit Nat primitives, zero short-cut)

def r0 (s _e z : ℕ) : ℕ := if z = 0 then 0 else
  Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 105)))
    7331559403129590068331208687020758653624765228075687047537011123791632385370343464792392772051104864109916034360063928339045596353810784435313926666640532382851295822842678298180301122938618566718730242107326783353838221723324821405531849499257419595775

def stepRuns (n : ℕ) (rec : ℕ → ℕ → ℕ → ℕ) (s e z : ℕ) : ℕ :=
  if z = 0 then 0 else
  let u := Nat.shiftRight e (Nat.mul 96 n)
  let m := Nat.add (Nat.land u 79228162514264337593543950335) 1
  let b := Nat.mul 8 (Nat.sub m s)
  Nat.add (rec s (Nat.land e (Nat.sub (Nat.shiftLeft 1 (Nat.mul 96 n)) 1))
      (Nat.land z (Nat.sub (Nat.shiftLeft 1 b) 1)))
    (Nat.shiftLeft (rec m u (Nat.shiftRight z b)) (Nat.mul 1024 n))

def r1 := stepRuns 1 r0
def r2 := stepRuns 2 r1
def r3 := stepRuns 4 r2
def r4 := stepRuns 8 r3
def r5 := stepRuns 16 r4
def r6 := stepRuns 32 r5
def r7 := stepRuns 64 r6
def r8 := stepRuns 128 r7

theorem mask_mod (x k : ℕ) : Nat.land x (Nat.sub (Nat.shiftLeft 1 k) 1) = x % (1 <<< k) := by
  change x &&& ((1 <<< k) - 1) = _
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]

theorem r0_eq (s e z : ℕ) : r0 s e z = halves 0 s e z := by
  unfold r0 halves foldCell
  split_ifs with h
  · subst h; simp
  · rfl

theorem step_eq (d n : ℕ) (hn : n = 2^d) (rec : ℕ → ℕ → ℕ → ℕ)
    (hr : ∀ s e z, rec s e z = halves d s e z) (s e z : ℕ) :
    stepRuns n rec s e z = halves (d+1) s e z := by
  have m96 : (79228162514264337593543950335:ℕ) = Nat.sub (Nat.shiftLeft 1 96) 1 := by decide
  unfold stepRuns
  by_cases hz : z = 0
  · subst hz; rw [if_pos rfl, halves_zero]
  · rw [if_neg hz]
    simp only [hr, m96, mask_mod]
    simp only [halves, Nat.one_shiftLeft, hn]
    rfl

theorem r8_eq (s e z : ℕ) : r8 s e z = halves 8 s e z := by
  have h1 := step_eq 0 1 rfl r0 r0_eq
  have h2 := step_eq 1 2 rfl r1 h1
  have h3 := step_eq 2 4 rfl r2 h2
  have h4 := step_eq 3 8 rfl r3 h3
  have h5 := step_eq 4 16 rfl r4 h4
  have h6 := step_eq 5 32 rfl r5 h5
  have h7 := step_eq 6 64 rfl r6 h6
  exact step_eq 7 128 rfl r7 h7 s e z

-- one tile

def raw (t : ℕ) : ℕ :=
  let p := ends t
  let s := Nat.add (Nat.land p 79228162514264337593543950335) 1
  r8 s p (sieved s (Nat.sub (Nat.add (startEdge (t+1)) 1) s))

noncomputable def cnt (r j : ℕ) : ℕ := if r < 105 then count 105 bound logBin 1 r j else 0

theorem cell_row {a j : ℕ} (ha : a < 105) (lo : 0 < j) (hi : j < 4063020) :
    cellCount 105 (e j+1) (e (j+1)-e j) a = count 105 bound logBin 1 a j := by
  have hl : ∀ m, 0 < m → (Ap105Tiles.edge j ≤ m ↔ j ≤ logBin m) := fun m hm => cutoff (by omega) hm
  have hh : ∀ m, 0 < m → (Ap105Tiles.edge (j+1) ≤ m ↔ j+1 ≤ logBin m) := fun m hm => cutoff (by omega) hm
  rw [Ap105BinRows.row_count_of_edges 105 bound a j _ _ hl hh]
  have p : 1 < Ap105Tiles.edge j := edge_big lo (by omega)
  have char (m : ℕ) : e j < m ∧ m ≤ e (j+1) ↔
      Ap105Tiles.edge j ≤ m ∧ m < Ap105Tiles.edge (j+1) ∧ 1 < m ∧ m ≤ bound := by
    unfold e bound; omega
  let S := (active (e j+1) (e (j+1)-e j)).filter (fun i => (e j+1+i) % 105=a)
  change S.card = _
  have domain (i : ℕ) : i∈S ↔ i < e (j+1)-e j ∧ (e j+1+i).Coprime wheel ∧ (e j+1+i) % 105 = a := by
    simp only [S,active,mem_filter,mem_range,and_assoc]
  have codomain (m : ℕ) : m ∈ (Ico (Ap105Tiles.edge j) (Ap105Tiles.edge (j+1))).filter
      (fun m => 1 < m ∧ m ≤ bound ∧ m.Coprime wheel ∧ m % 105 = a % 105) ↔
      (e j < m ∧ m ≤ e (j+1)) ∧ m.Coprime wheel ∧ m % 105=a := by
    rw [char]
    simp only [mem_filter,mem_Ico,Nat.mod_eq_of_lt ha,and_assoc]
  apply card_bij (fun i _ => e j+1+i)
  · intro i h
    obtain ⟨h1,h2,h3⟩ := (domain i).mp h
    exact (codomain _).mpr ⟨⟨by omega,by omega⟩,h2,h3⟩
  · intro i _ k _ eq; omega
  · intro m hm
    obtain ⟨⟨ml,mu⟩,mc,mr⟩ := (codomain m).mp hm
    have eq : e j+1+(m-(e j+1))=m := by omega
    refine ⟨m-(e j+1),(domain _).mpr ⟨by omega,?_,?_⟩,eq⟩ <;> rwa [eq]

theorem cnt_lt (r j : ℕ) (lo : 0 < j) (hi : j < 4063020) : cnt r j < 256 := by
  unfold cnt
  split_ifs with hr
  · rw [← cell_row hr lo hi]
    exact (count_cap (by decide) (gap lo (by omega))).trans_lt (by decide)
  · decide

theorem raw_eq {t : ℕ} (ht : rangeTile t) :
    raw t = packed 1024 256 (fun i => packed 8 128 (fun r => cnt r (256*t+i))) := by
  let a := fun i => e (256*t+i)
  have lo := ht.1
  have hi := ht.2
  have fit : Fits 96 256 a := fun i _ => (min_le_left .. : e (256*t+i) ≤ bound).trans_lt (by decide)
  have monot : ∀ i j : ℕ, i ≤ j → j ≤ 256 → a i ≤ a j := fun i j h k =>
    mono (by omega) (by omega) (by omega)
  have gaps : ∀ i < 256, a (i+1)-a i ≤ 8000 := by
    intro i h; unfold a; rw [← Nat.add_assoc]; exact gap (by omega) (by omega)
  have H := halves_eq 8 a fit monot gaps
  rw [show (2:ℕ)^8 = 256 by norm_num] at H
  have head := firstLane a fit (by decide)
  have se : startEdge (t+1) = a 256 := by
    rw [startEdge_eq]; change e (256*(t+1)) = e (256*t+256); ring_nf
  have m96 : (79228162514264337593543950335:ℕ) = Nat.sub (Nat.shiftLeft 1 96) 1 := by decide
  unfold raw
  simp only [m96, mask_mod]
  rw [ends_eq ht, r8_eq]
  change halves 8 (packed 96 256 a % (1 <<< 96) + 1) (packed 96 256 a)
    (sieved (packed 96 256 a % (1 <<< 96) + 1) (startEdge (t+1) + 1 - (packed 96 256 a % (1 <<< 96) + 1))) = _
  rw [head, se, show a 256 + 1 - (a 0 + 1) = a 256 - a 0 by omega]
  rw [H]
  apply same_pack
  intro i hi
  unfold blockRow
  rw [← padded 8 105 128 _ (by decide)]
  apply same_pack
  intro r hr
  unfold cnt a
  split_ifs with h
  · rw [← Nat.add_assoc]; exact cell_row h (by omega) (by omega)
  · rfl

end Ap105HistTile
end


-- Banks of 2^m tiles: join, transpose to residue-major rows, the 48 unit-class rows,
-- page rows, and the 48 class words over bins 473290 .. 2716239 (30-bit lanes).

section
namespace Ap105HistBank
open Finset Ap105HistLanes Ap105HistSwap Ap105HistTile Ap105Words Ap105Edges Ap105BinTransfer

def joinTiles : ℕ → ℕ → ℕ
  | 0, t => raw t
  | m+1, t => Nat.add (joinTiles m t)
      (Nat.shiftLeft (joinTiles m (Nat.add t (2^m))) (2^(18+m)))

def InRange (t m : ℕ) : Prop := 1848 ≤ t ∧ t + 2^m ≤ 10616

theorem joinTiles_eq (m : ℕ) : ∀ t, InRange t m →
    joinTiles m t = packed (2^18) (2^m) (fun k => raw (t+k)) := by
  induction m with
  | zero =>
    intro t _
    simp [joinTiles, packed, word]
  | succ m ih =>
    intro t ht
    have p1 := Nat.two_pow_pos m
    have p2 : 2^(m+1) = 2^m + 2^m := by rw [pow_succ]; ring
    have h1 : InRange t m := ⟨ht.1, by have := ht.2; omega⟩
    have h2 : InRange (t + 2^m) m := ⟨by have := ht.1; omega, by have := ht.2; omega⟩
    have A := ih t h1
    have B := ih (t + 2^m) h2
    have B' : packed (2^18) (2^m) (fun k => raw (t + 2^m + k)) =
        packed (2^18) (2^m) (fun k => raw (t + (2^m + k))) := by
      apply same_pack; intro k _; rw [Nat.add_assoc]
    have e : 2^(18+m) = 2^18 * 2^m := by rw [pow_add]
    have step : joinTiles (m+1) t = join (2^18) (2^m) (joinTiles m t) (joinTiles m (t + 2^m)) := by
      unfold join; rw [← e]; rfl
    rw [step, A, B, B', p2]
    exact join_eq (2^18) (2^m) (2^m) (fun k => raw (t+k))

theorem tiles_cells (m t : ℕ) (ht : InRange t m) :
    joinTiles m t = packed 1024 (2^(8+m)) (fun b => packed 8 128 (fun r => cnt r (256*t+b))) := by
  rw [joinTiles_eq m t ht]
  have each : ∀ k < 2^m, raw (t+k) = packed 1024 256 (fun j =>
      (fun b => packed 8 128 (fun r => cnt r (256*t+b))) (256*k+j)) := by
    intro k hk
    have hr : rangeTile (t+k) := ⟨by have := ht.1; omega, by
      have := ht.2; omega⟩
    rw [raw_eq hr]
    apply same_pack
    intro j _
    simp only [Nat.mul_add, Nat.add_assoc]
  rw [same_pack each]
  have hn := nest 1024 256 (2^m) (fun b => packed 8 128 (fun r => cnt r (256*t+b)))
  rw [show (1024:ℕ)*256 = 2^18 by norm_num, show 256 * 2^m = 2^(8+m) by rw [pow_add]; norm_num] at hn
  exact hn

def swaps (m : ℕ) : List (ℕ × ℕ) :=
  if m = 0 then [(11,3), (12,4), (13,5), (14,6), (15,7), (16,8), (17,9), (10,3), (10,4), (10,5), (10,6), (10,7), (10,8), (10,9)]
  else if m = 1 then [(12,3), (13,4), (14,5), (15,6), (16,7), (17,8), (18,9), (10,3), (11,4), (10,5), (11,6), (10,7), (11,8), (10,9), (11,10)]
  else if m = 2 then [(13,3), (14,4), (15,5), (16,6), (17,7), (18,8), (19,9), (10,3), (11,4), (12,5), (10,6), (11,7), (12,8), (10,9), (11,10), (12,11)]
  else if m = 3 then [(14,3), (15,4), (16,5), (17,6), (18,7), (19,8), (20,9), (10,3), (11,4), (12,5), (13,6), (10,7), (11,8), (12,9), (13,10), (13,11), (13,12)]
  else if m = 4 then [(15,3), (16,4), (17,5), (18,6), (19,7), (20,8), (21,9), (10,3), (11,4), (12,5), (13,6), (14,7), (10,8), (11,9), (12,10), (13,11), (14,12), (14,13)]
  else if m = 5 then [(16,3), (17,4), (18,5), (19,6), (20,7), (21,8), (22,9), (10,3), (11,4), (12,5), (13,6), (14,7), (15,8), (10,9), (11,10), (12,11), (13,12), (14,13), (15,14)]
  else [(17,3), (18,4), (19,5), (20,6), (21,7), (22,8), (23,9), (10,3), (11,4), (12,5), (13,6), (14,7), (15,8), (16,9)]

theorem swaps_ok : ∀ m < 7, ValidL (18+m) (swaps m) ∧ ∀ i < 18+m, rho (swaps m) i = tgt m i := by
  unfold ValidL; decide

def transposeLocal (m x : ℕ) : ℕ := applySwaps (18+m) (swaps m) x

def rowOf (m r z : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight z (Nat.mul (2^(11+m)) r)) (Nat.sub (Nat.shiftLeft 1 (2^(11+m))) 1)

theorem res_lt (c : ℕ) : Ap105Fourier.res c < 105 := by
  unfold Ap105Fourier.res; exact Nat.mod_lt _ (by decide)

theorem rows_eq (m t r : ℕ) (hm : m < 7) (ht : InRange t m) (hr : r < 105) :
    rowOf m r (transposeLocal m (joinTiles m t)) =
      packed 8 (2^(8+m)) (fun b => count 105 bound logBin 1 r (256*t+b)) := by
  let f := fun b r => if b < 2^(8+m) then cnt r (256*t+b) else 0
  have hf : ∀ b r, f b r < 256 := by
    intro b r
    dsimp only [f]
    split_ifs with hb
    · have := ht.1; have := ht.2
      have hb' : b < 256 * 2^m := by rw [show 256 * 2^m = 2^(8+m) by rw [pow_add]; norm_num]; exact hb
      exact cnt_lt _ _ (by omega) (by
        have : 2^m ≤ 2^6 * 2^m := Nat.le_mul_of_pos_left _ (by decide)
        have hpow : 2^m ≤ 10616 := by omega
        omega)
    · decide
  have hs := swaps_ok m hm
  have T := transpose_eq m (swaps m) hs.1 hs.2 f hf
  have J : joinTiles m t = packed 1024 (2^(8+m)) (fun b => packed 8 128 (f b)) := by
    rw [tiles_cells m t ht]
    apply same_pack
    intro b hb
    simp only [f, hb, if_true]
  unfold transposeLocal
  rw [J, T]
  have fits : Fits (2^(11+m)) 128 (fun r => packed 8 (2^(8+m)) (fun b => f b r)) := by
    intro r _
    have := packed_bound (w := 8) (n := 2^(8+m)) (fun b => f b r) (fun b _ => hf b r)
    rwa [show 8 * 2^(8+m) = 2^(11+m) by rw [show (8:ℕ) = 2^3 by norm_num, ← pow_add]; congr 1; omega] at this
  have L := lane_of_packed (w := 2^(11+m)) _ fits (show r < 128 by omega)
  unfold rowOf
  rw [show Nat.mul (2^(11+m)) r = 2^(11+m) * r from rfl, L]
  apply same_pack
  intro b hb
  simp only [f, hb, if_true, cnt, hr]

/-- list lookup written with the recursors directly: the kernel walks it about 3x faster than
the structural-recursion form, and the class-word caches walk it 283 times per class -/
def nth (l : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun x _ ih n => Nat.casesOn (motive := fun _ => ℕ) n x (fun k => ih k)) l

theorem nth_eq (l : List ℕ) (c : ℕ) : nth l c = (l[c]?).getD 0 := by
  induction l generalizing c with
  | nil => rfl
  | cons x xs ih => cases c with
    | zero => rfl
    | succ c =>
      rw [show nth (x :: xs) (c+1) = nth xs c from rfl, ih]
      simp

def bankRows (t m : ℕ) : List ℕ :=
  (List.range 48).map (fun c => Nat.xor (rowOf m (Ap105Fourier.res c) (transposeLocal m (joinTiles m t))) 0)

theorem bank_get (t m c : ℕ) (hm : m < 7) (ht : InRange t m) (hc : c < 48) :
    nth (bankRows t m) c =
      packed 8 (2^(8+m)) (fun b => count 105 bound logBin 1 (Ap105Fourier.res c) (256*t+b)) := by
  rw [nth_eq, bankRows, List.getElem?_map, List.getElem?_range hc]
  have hx : ∀ a : ℕ, Nat.xor a 0 = a := fun a => Nat.xor_zero a
  simp only [Option.map_some, Option.getD_some, hx]
  exact rows_eq m t _ hm ht (res_lt c)

-- partition tables (generated): page p uses 2^(6 - pageM p) banks of 2^(pageM p) tiles

def tPageM : ℕ := 1510987953583832181776428482214320108990299937376255162189197320081983165925205693051078083384061118387859921459403430784438
def tFirst : ℕ := 77272343228352800315294524015292454701280280660965246243489224953613753406857603758095864706758594183654855819576067151851662018742639449994229472442188449887563522816014908391004588479277006918793106155011943139479207290919781984424118992839029026844504869574286589757653581217560762063436669734150444752517613576012195067404287803044913880479811946913901409793022099968
def tBankPage : ℕ := 1815134916926100380741990992847093952987463351220234665090588147801414935210193553598032759161712960062465158374807381011691893791811678013344674155946822101175303925899115586944292688284620059635516507447563912883901371148766106256361876838976411000670834166750303793276911379750835217753310693465266587189821417820115197364502291990112713553041136329326982121106081296962066040375940025539320256184760124990830291746697388483653917384458860332209307318961867188481180303725894728544402756459825922905371564872092843850071138646029037863135270046390641631729598006524652631896938404172160285101059859977735123244245400961753219136414172765671908361159807368354566803350214586532096
def tBankK : ℕ := 3351378913733798109970944313354073212130751017618914114449332495922208072784267720609640226168774976488395502780982603555206557773306587099567412646874205259043799806870382050169236377790768819499305008883996774590588383089358596253808098111642145929046724940157801864793604281279418265446251618686799406592344877193516675925972603965326205218355003407044687215970583637760163367796104766828929671919160389531340120859611786416410333242330514419582789001108214221650211243523499161006693190008859130713555861504
def pageM (p : ℕ) : ℕ := Nat.land (Nat.shiftRight tPageM (Nat.mul 3 p)) 7
def firstBank (p : ℕ) : ℕ := Nat.land (Nat.shiftRight tFirst (Nat.mul 9 p)) 511
def bankPage (b : ℕ) : ℕ := Nat.land (Nat.shiftRight tBankPage (Nat.mul 8 b)) 255
def bankK (b : ℕ) : ℕ := Nat.land (Nat.shiftRight tBankK (Nat.mul 6 b)) 63
def mOf (b : ℕ) : ℕ := pageM (bankPage b)
def firstTile (b : ℕ) : ℕ := 1848 + 64 * bankPage b + bankK b * 2^(mOf b)

theorem tables_ok : ∀ p < 137, pageM p ≤ 6 ∧ ∀ k < 2^(6 - pageM p),
    bankPage (firstBank p + k) = p ∧ bankK (firstBank p + k) = k := by
  decide +kernel

abbrev V (b : ℕ) := {xs : List ℕ // xs = bankRows (firstTile b) (mOf b)}

noncomputable def asAt (i : ℕ) (v : V i) (b : ℕ) : V b :=
  if h : i = b then h ▸ v else ⟨_, rfl⟩

def layers (w b : ℕ) (leaf : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,t => leaf t
  | d+1,t =>
      let n := 1 <<< d
      join w (b*n) (layers w b leaf d t) (layers w b leaf d (t+n))

theorem layers_eq (w b : ℕ) (data : ℕ → ℕ) (leaf : ℕ → ℕ) (d : ℕ) : ∀ t,
    (∀ s, t ≤ s → s < t + 2^d → leaf s = packed w b (fun i => data (b*s+i))) →
    layers w b leaf d t = packed w (b*2^d) (fun i=>data (b*t+i)) := by
  induction d with
  | zero =>
    intro t ok
    simpa only [layers,pow_zero,Nat.mul_one] using ok t le_rfl (by simp)
  | succ d ih =>
    intro t ok
    let n := 2^d
    have matchUp : (fun i=> data (b*(t+n)+i)) = (fun j=>data (b*t+(b*n+j))) := by
      funext i; rw [Nat.mul_add,Nat.add_assoc]
    have length : b*2^(d+1) = b*n+b*n := by rw [pow_succ]; dsimp only [n]; ring
    have o1 : ∀ s, t ≤ s → s < t + 2^d → leaf s = packed w b (fun i => data (b*s+i)) :=
      fun s h1 h2 => ok s h1 (by rw [pow_succ]; omega)
    have o2 : ∀ s, t + n ≤ s → s < t + n + 2^d → leaf s = packed w b (fun i => data (b*s+i)) :=
      fun s h1 h2 => ok s (by omega) (by rw [pow_succ]; dsimp only [n] at h2; omega)
    rw [layers,Nat.one_shiftLeft,ih t o1,ih (t+n) o2,matchUp,length]
    exact join_eq w (b*n) (b*n) _

noncomputable def pageRow8 (E : (b : ℕ) → V b) (c p : ℕ) : ℕ :=
  layers 8 (2^(8 + pageM p)) (fun k => nth (E (firstBank p + k)).val c) (6 - pageM p) 0

theorem pageRow8_eq (E : (b : ℕ) → V b) (c p : ℕ) (hc : c < 48) (hp : p < 137) :
    pageRow8 E c p = packed 8 16384
      (fun b => count 105 bound logBin 1 (Ap105Fourier.res c) (256*(1848+64*p)+b)) := by
  obtain ⟨hm, hk⟩ := tables_ok p hp
  let m := pageM p
  have e14 : 2^(8+m) * 2^(6-m) = 16384 := by
    rw [← pow_add, show 8 + m + (6 - m) = 14 by omega]; norm_num
  unfold pageRow8
  rw [layers_eq 8 (2^(8+m)) (fun b => count 105 bound logBin 1 (Ap105Fourier.res c) (256*(1848+64*p)+b))
    _ (6 - m) 0, e14]
  · simp
  · intro k _ hk2
    simp only [Nat.zero_add] at hk2
    obtain ⟨hb1, hb2⟩ := hk k hk2
    rw [(E (firstBank p + k)).property]
    have mo : mOf (firstBank p + k) = m := by unfold mOf; rw [hb1]
    have ft : firstTile (firstBank p + k) = 1848 + 64*p + k * 2^m := by
      unfold firstTile; rw [hb1, hb2, mo]
    have rng : InRange (1848 + 64*p + k * 2^m) m := by
      refine ⟨by omega, ?_⟩
      have h1 : (k+1) * 2^m ≤ 2^(6-m) * 2^m := Nat.mul_le_mul_right _ hk2
      rw [← pow_add, show 6 - m + m = 6 by omega] at h1
      have : (k+1) * 2^m = k * 2^m + 2^m := by ring
      omega
    rw [ft, mo, bank_get _ m c (by omega) rng hc]
    apply same_pack
    intro b _
    congr 1
    rw [show 2^(8+m) = 256 * 2^m by rw [pow_add]; norm_num]
    ring

noncomputable def pageRow30 (E : (b : ℕ) → V b) (c p : ℕ) : ℕ := expand 14 8 30 (pageRow8 E c p)

theorem count_small (r j : ℕ) (hr : r < 105) (lo : 0 < j) (hi : j < 4063020) :
    count 105 bound logBin 1 r j < 256 := by
  have := cnt_lt r j lo hi; simpa [cnt, hr] using this

theorem pageRow30_eq (E : (b : ℕ) → V b) (c p : ℕ) (hc : c < 48) (hp : p < 137) :
    pageRow30 E c p = packed 30 16384
      (fun b => count 105 bound logBin 1 (Ap105Fourier.res c) (256*(1848+64*p)+b)) := by
  unfold pageRow30
  rw [pageRow8_eq E c p hc hp, show (16384:ℕ) = 2^14 by norm_num]
  apply expand_eq 14 8 30 (by decide) (by decide)
  intro b hb
  have hb' : b < 16384 := by simpa using hb
  exact count_small _ _ (res_lt c) (by omega) (by omega)

noncomputable def classJoin (E : (b : ℕ) → V b) (c : ℕ) : ℕ :=
  layers 30 16384 (fun p => if p < 137 then pageRow30 E c p else 0) 8 0

noncomputable def classWord (E : (b : ℕ) → V b) (c : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight (classJoin E c) 6060) (Nat.sub (Nat.shiftLeft 1 67288500) 1)

theorem classWord_eq (E : (b : ℕ) → V b) (c : ℕ) (hc : c < 48) :
    classWord E c = packed 30 2242950
      (fun b => count 105 bound logBin 1 (Ap105Fourier.res c) (473290+b)) := by
  let data := fun i => if i < 2244608 then count 105 bound logBin 1 (Ap105Fourier.res c) (473088+i) else 0
  have J0 := layers_eq 30 16384 data (fun p => if p < 137 then pageRow30 E c p else 0) 8 0 (by
    intro p _ hp
    split_ifs with h
    · rw [pageRow30_eq E c p hc h]
      apply same_pack
      intro b hb
      simp only [data]
      rw [if_pos (by omega)]
      congr 1; ring
    · symm
      apply Finset.sum_eq_zero
      intro i hi
      simp only [data]
      rw [if_neg (by have := Finset.mem_range.mp hi; omega), Nat.zero_mul])
  simp only [Nat.mul_zero, Nat.zero_add] at J0
  rw [show (16384:ℕ)*2^8 = 4194304 by norm_num] at J0
  have J : classJoin E c = packed 30 4194304 data := J0
  have fit : Fits 30 4194304 data := by
    intro i hi
    simp only [data]
    split_ifs with h
    · exact (count_small _ _ (res_lt c) (by omega) (by omega)).trans_le (by decide)
    · exact Nat.two_pow_pos _
  unfold classWord
  rw [J, show (4194304:ℕ) = 202 + 4194102 by norm_num]
  have s1 := (splitWord 30 202 4194102 data (fun i hi => fit i (by omega))).2
  rw [show 30 * 202 = 6060 by norm_num] at s1
  rw [show Nat.shiftRight (packed 30 (202 + 4194102) data) 6060 = packed 30 (202 + 4194102) data >>> 6060 from rfl,
    s1, mask_mod, show (4194102:ℕ) = 2242950 + 1951152 by norm_num]
  have s2 := (splitWord 30 2242950 1951152 (fun j => data (202 + j))
    (fun i hi => fit (202 + i) (by omega))).1
  rw [show 30 * 2242950 = 67288500 by norm_num] at s2
  rw [s2]
  apply same_pack
  intro b hb
  simp only [data]
  rw [if_pos (by omega), show 473088 + (202 + b) = 473290 + b by omega]

end Ap105HistBank
end


section
namespace Ap105HistBank

-- bank 0: page 0, tiles 1848..1911, 5 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk0 : V 0 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 8: page 8, tiles 2360..2423, 13 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk8 : V 8 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 16: page 16, tiles 2872..2935, 37 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk16 : V 16 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 24: page 24, tiles 3384..3447, 98 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk24 : V 24 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 32: page 32, tiles 3896..3959, 268 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk32 : V 32 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 40: page 40, tiles 4408..4471, 730 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk40 : V 40 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 48: page 48, tiles 4920..4983, 1985 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk48 : V 48 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 56: page 56, tiles 5432..5495, 5395 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk56 : V 56 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 64: page 64, tiles 5944..6007, 14663 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk64 : V 64 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 72: page 72, tiles 6456..6519, 39859 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk72 : V 72 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 80: page 80, tiles 6968..7031, 108346 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk80 : V 80 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 88: page 88, tiles 7480..7543, 294515 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk88 : V 88 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 96: page 96, tiles 7992..8055, 800574 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk96 : V 96 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 104: page 104, tiles 8504..8567, 2176186 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk104 : V 104 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 112: page 112, tiles 9016..9079, 5915487 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk112 : V 112 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 120: page 117, tiles 9368..9399, 5698418 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk120 : V 120 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 128: page 121, tiles 9608..9623, 4481887 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk128 : V 128 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 136: page 123, tiles 9736..9751, 5754857 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk136 : V 136 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 144: page 125, tiles 9864..9879, 7389383 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk144 : V 144 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 152: page 126, tiles 9952..9959, 4353278 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk152 : V 152 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 160: page 127, tiles 10016..10023, 4932910 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk160 : V 160 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 168: page 128, tiles 10080..10087, 5589719 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk168 : V 168 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 176: page 129, tiles 10144..10151, 6333981 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk176 : V 176 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 184: page 130, tiles 10208..10215, 7177341 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk184 : V 184 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 192: page 131, tiles 10252..10255, 3895435 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk192 : V 192 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 200: page 131, tiles 10284..10287, 4146669 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk200 : V 200 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 208: page 132, tiles 10316..10319, 4414107 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk208 : V 208 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 216: page 132, tiles 10348..10351, 4698792 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk216 : V 216 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 224: page 133, tiles 10380..10383, 5001838 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk224 : V 224 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 232: page 133, tiles 10412..10415, 5324429 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk232 : V 232 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 240: page 134, tiles 10444..10447, 5667825 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk240 : V 240 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 248: page 134, tiles 10476..10479, 6033368 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk248 : V 248 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 256: page 135, tiles 10508..10511, 6422488 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk256 : V 256 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 264: page 135, tiles 10540..10543, 6836702 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk264 : V 264 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 272: page 136, tiles 10572..10575, 7277631 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk272 : V 272 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 280: page 136, tiles 10604..10607, 7746999 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk280 : V 280 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

end Ap105HistBank
end


section
namespace Ap105HistBank

-- bank 1: page 1, tiles 1912..1975, 6 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk1 : V 1 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 9: page 9, tiles 2424..2487, 15 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk9 : V 9 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 17: page 17, tiles 2936..2999, 41 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk17 : V 17 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 25: page 25, tiles 3448..3511, 112 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk25 : V 25 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 33: page 33, tiles 3960..4023, 304 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk33 : V 33 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 41: page 41, tiles 4472..4535, 828 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk41 : V 41 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 49: page 49, tiles 4984..5047, 2248 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk49 : V 49 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 57: page 57, tiles 5496..5559, 6112 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk57 : V 57 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 65: page 65, tiles 6008..6071, 16615 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk65 : V 65 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 73: page 73, tiles 6520..6583, 45165 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk73 : V 73 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 81: page 81, tiles 7032..7095, 122772 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk81 : V 81 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 89: page 89, tiles 7544..7607, 333729 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk89 : V 89 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 97: page 97, tiles 8056..8119, 907169 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk97 : V 97 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 105: page 105, tiles 8568..8631, 2465942 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk105 : V 105 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 113: page 113, tiles 9080..9143, 6703125 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk113 : V 113 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 121: page 118, tiles 9400..9431, 6065933 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk121 : V 121 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 129: page 121, tiles 9624..9639, 4624158 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk129 : V 129 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 137: page 123, tiles 9752..9767, 5937536 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk137 : V 137 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 145: page 125, tiles 9880..9895, 7623947 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk145 : V 145 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 153: page 126, tiles 9960..9967, 4421831 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk153 : V 153 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 161: page 127, tiles 10024..10031, 5010592 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk161 : V 161 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 169: page 128, tiles 10088..10095, 5677745 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk169 : V 169 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 177: page 129, tiles 10152..10159, 6433727 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk177 : V 177 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 185: page 130, tiles 10216..10223, 7290368 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk185 : V 185 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 193: page 131, tiles 10256..10259, 3925988 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk193 : V 193 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 201: page 131, tiles 10288..10291, 4179192 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk201 : V 201 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 209: page 132, tiles 10320..10323, 4448727 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk209 : V 209 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 217: page 132, tiles 10352..10355, 4735645 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk217 : V 217 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 225: page 133, tiles 10384..10387, 5041068 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk225 : V 225 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 233: page 133, tiles 10416..10419, 5366189 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk233 : V 233 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 241: page 134, tiles 10448..10451, 5712279 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk241 : V 241 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 249: page 134, tiles 10480..10483, 6080689 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk249 : V 249 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 257: page 135, tiles 10512..10515, 6472859 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk257 : V 257 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 265: page 135, tiles 10544..10547, 6890323 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk265 : V 265 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 273: page 136, tiles 10576..10579, 7334711 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk273 : V 273 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 281: page 136, tiles 10608..10611, 4505656 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk281 : V 281 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

end Ap105HistBank
end


section
namespace Ap105HistBank

-- bank 2: page 2, tiles 1976..2039, 6 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk2 : V 2 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 10: page 10, tiles 2488..2551, 18 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk10 : V 10 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 18: page 18, tiles 3000..3063, 47 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk18 : V 18 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 26: page 26, tiles 3512..3575, 127 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk26 : V 26 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 34: page 34, tiles 4024..4087, 345 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk34 : V 34 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 42: page 42, tiles 4536..4599, 937 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk42 : V 42 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 50: page 50, tiles 5048..5111, 2548 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk50 : V 50 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 58: page 58, tiles 5560..5623, 6926 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk58 : V 58 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 66: page 66, tiles 6072..6135, 18828 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk66 : V 66 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 74: page 74, tiles 6584..6647, 51179 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk74 : V 74 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 82: page 82, tiles 7096..7159, 139119 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk82 : V 82 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 90: page 90, tiles 7608..7671, 378164 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk90 : V 90 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 98: page 98, tiles 8120..8183, 1027958 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk98 : V 98 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 106: page 106, tiles 8632..8695, 2794278 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk106 : V 106 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 114: page 114, tiles 9144..9207, 7595636 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk114 : V 114 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 122: page 118, tiles 9432..9463, 6457153 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk122 : V 122 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 130: page 121, tiles 9640..9655, 4770944 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk130 : V 130 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 138: page 123, tiles 9768..9783, 6126014 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk138 : V 138 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 146: page 125, tiles 9896..9911, 7865957 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk146 : V 146 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 154: page 126, tiles 9968..9975, 4491466 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk154 : V 154 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 162: page 127, tiles 10032..10039, 5089497 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk162 : V 162 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 170: page 128, tiles 10096..10103, 5767155 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk170 : V 170 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 178: page 129, tiles 10160..10167, 6535044 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk178 : V 178 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 186: page 130, tiles 10224..10231, 7405175 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk186 : V 186 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 194: page 131, tiles 10260..10263, 3956780 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk194 : V 194 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 202: page 131, tiles 10292..10295, 4211970 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk202 : V 202 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 210: page 132, tiles 10324..10327, 4483619 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk210 : V 210 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 218: page 132, tiles 10356..10359, 4772787 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk218 : V 218 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 226: page 133, tiles 10388..10391, 5080606 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk226 : V 226 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 234: page 133, tiles 10420..10423, 5408277 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk234 : V 234 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 242: page 134, tiles 10452..10455, 5757080 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk242 : V 242 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 250: page 134, tiles 10484..10487, 6128380 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk250 : V 250 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 258: page 135, tiles 10516..10519, 6523627 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk258 : V 258 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 266: page 135, tiles 10548..10551, 6944364 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk266 : V 266 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 274: page 136, tiles 10580..10583, 7392238 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk274 : V 274 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 282: page 136, tiles 10612..10615, 0 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk282 : V 282 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

end Ap105HistBank
end


section
namespace Ap105HistBank

-- bank 3: page 3, tiles 2040..2103, 7 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk3 : V 3 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 11: page 11, tiles 2552..2615, 19 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk11 : V 11 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 19: page 19, tiles 3064..3127, 53 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk19 : V 19 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 27: page 27, tiles 3576..3639, 144 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk27 : V 27 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 35: page 35, tiles 4088..4151, 391 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk35 : V 35 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 43: page 43, tiles 4600..4663, 1062 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk43 : V 43 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 51: page 51, tiles 5112..5175, 2888 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk51 : V 51 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 59: page 59, tiles 5624..5687, 7849 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk59 : V 59 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 67: page 67, tiles 6136..6199, 21335 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk67 : V 67 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 75: page 75, tiles 6648..6711, 57993 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk75 : V 75 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 83: page 83, tiles 7160..7223, 157643 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk83 : V 83 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 91: page 91, tiles 7672..7735, 428517 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk91 : V 91 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 99: page 99, tiles 8184..8247, 1164828 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk99 : V 99 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 107: page 107, tiles 8696..8759, 3166333 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk107 : V 107 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 115: page 115, tiles 9208..9239, 4169051 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk115 : V 115 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 123: page 119, tiles 9464..9495, 6873604 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk123 : V 123 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 131: page 122, tiles 9656..9671, 4922390 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk131 : V 131 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 139: page 124, tiles 9784..9799, 6320474 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk139 : V 139 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 147: page 126, tiles 9912..9919, 4026124 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk147 : V 147 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 155: page 127, tiles 9976..9983, 4562196 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk155 : V 155 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 163: page 128, tiles 10040..10047, 5169645 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk163 : V 163 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 171: page 129, tiles 10104..10111, 5857976 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk171 : V 171 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 179: page 130, tiles 10168..10175, 6637956 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk179 : V 179 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 187: page 131, tiles 10232..10235, 3746203 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk187 : V 187 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 195: page 131, tiles 10264..10267, 3987813 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk195 : V 195 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 203: page 132, tiles 10296..10299, 4245005 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk203 : V 203 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 211: page 132, tiles 10328..10331, 4518784 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk211 : V 211 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 219: page 133, tiles 10360..10363, 4810221 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk219 : V 219 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 227: page 133, tiles 10392..10395, 5120453 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk227 : V 227 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 235: page 134, tiles 10424..10427, 5450694 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk235 : V 235 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 243: page 134, tiles 10456..10459, 5802234 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk243 : V 243 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 251: page 135, tiles 10488..10491, 6176446 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk251 : V 251 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 259: page 135, tiles 10520..10523, 6574792 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk259 : V 259 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 267: page 136, tiles 10552..10555, 6998830 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk267 : V 267 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 275: page 136, tiles 10584..10587, 7450215 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk275 : V 275 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

end Ap105HistBank
end


section
namespace Ap105HistBank

-- bank 4: page 4, tiles 2104..2167, 9 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk4 : V 4 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 12: page 12, tiles 2616..2679, 22 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk12 : V 12 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 20: page 20, tiles 3128..3191, 59 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk20 : V 20 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 28: page 28, tiles 3640..3703, 163 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk28 : V 28 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 36: page 36, tiles 4152..4215, 443 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk36 : V 36 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 44: page 44, tiles 4664..4727, 1204 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk44 : V 44 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 52: page 52, tiles 5176..5239, 3272 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk52 : V 52 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 60: page 60, tiles 5688..5751, 8894 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk60 : V 60 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 68: page 68, tiles 6200..6263, 24175 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk68 : V 68 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 76: page 76, tiles 6712..6775, 65715 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk76 : V 76 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 84: page 84, tiles 7224..7287, 178632 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk84 : V 84 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 92: page 92, tiles 7736..7799, 485573 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk92 : V 92 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 100: page 100, tiles 8248..8311, 1319924 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk100 : V 100 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 108: page 108, tiles 8760..8823, 3587924 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk108 : V 108 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 116: page 115, tiles 9240..9271, 4437932 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk116 : V 116 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 124: page 119, tiles 9496..9527, 7316912 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk124 : V 124 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 132: page 122, tiles 9672..9687, 5078644 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk132 : V 132 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 140: page 124, tiles 9800..9815, 6521107 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk140 : V 140 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 148: page 126, tiles 9920..9927, 4089526 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk148 : V 148 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 156: page 127, tiles 9984..9991, 4634039 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk156 : V 156 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 164: page 128, tiles 10048..10055, 5251055 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk164 : V 164 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 172: page 129, tiles 10112..10119, 5950225 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk172 : V 172 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 180: page 130, tiles 10176..10183, 6742488 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk180 : V 180 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 188: page 131, tiles 10236..10239, 3775586 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk188 : V 188 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 196: page 131, tiles 10268..10271, 4019090 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk196 : V 196 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 204: page 132, tiles 10300..10303, 4278299 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk204 : V 204 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 212: page 132, tiles 10332..10335, 4554225 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk212 : V 212 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 220: page 133, tiles 10364..10367, 4847948 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk220 : V 220 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 228: page 133, tiles 10396..10399, 5160613 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk228 : V 228 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 236: page 134, tiles 10428..10431, 5493444 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk236 : V 236 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 244: page 134, tiles 10460..10463, 5847741 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk244 : V 244 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 252: page 135, tiles 10492..10495, 6224888 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk252 : V 252 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 260: page 135, tiles 10524..10527, 6626359 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk260 : V 260 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 268: page 136, tiles 10556..10559, 7053723 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk268 : V 268 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 276: page 136, tiles 10588..10591, 7508649 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk276 : V 276 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

end Ap105HistBank
end


section
namespace Ap105HistBank

-- bank 5: page 5, tiles 2168..2231, 9 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk5 : V 5 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 13: page 13, tiles 2680..2743, 25 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk13 : V 13 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 21: page 21, tiles 3192..3255, 68 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk21 : V 21 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 29: page 29, tiles 3704..3767, 184 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk29 : V 29 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 37: page 37, tiles 4216..4279, 502 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk37 : V 37 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 45: page 45, tiles 4728..4791, 1364 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk45 : V 45 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 53: page 53, tiles 5240..5303, 3707 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk53 : V 53 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 61: page 61, tiles 5752..5815, 10077 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk61 : V 61 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 69: page 69, tiles 6264..6327, 27394 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk69 : V 69 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 77: page 77, tiles 6776..6839, 74465 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk77 : V 77 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 85: page 85, tiles 7288..7351, 202417 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk85 : V 85 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 93: page 93, tiles 7800..7863, 550226 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk93 : V 93 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 101: page 101, tiles 8312..8375, 1495669 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk101 : V 101 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 109: page 109, tiles 8824..8887, 4065651 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk109 : V 109 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 117: page 116, tiles 9272..9303, 4724154 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk117 : V 117 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 125: page 120, tiles 9528..9559, 7788813 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk125 : V 125 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 133: page 122, tiles 9688..9703, 5239857 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk133 : V 133 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 141: page 124, tiles 9816..9831, 6728110 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk141 : V 141 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 149: page 126, tiles 9928..9935, 4153926 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk149 : V 149 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 157: page 127, tiles 9992..9999, 4707016 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk157 : V 157 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 165: page 128, tiles 10056..10063, 5333747 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk165 : V 165 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 173: page 129, tiles 10120..10127, 6043927 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk173 : V 173 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 181: page 130, tiles 10184..10191, 6848667 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk181 : V 181 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 189: page 131, tiles 10240..10243, 3805198 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk189 : V 189 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 197: page 131, tiles 10272..10275, 4050612 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk197 : V 197 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 205: page 132, tiles 10304..10307, 4311854 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk205 : V 205 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 213: page 132, tiles 10336..10339, 4589945 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk213 : V 213 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 221: page 133, tiles 10368..10371, 4885970 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk221 : V 221 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 229: page 133, tiles 10400..10403, 5201089 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk229 : V 229 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 237: page 134, tiles 10432..10435, 5536531 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk237 : V 237 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 245: page 134, tiles 10464..10467, 5893606 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk245 : V 245 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 253: page 135, tiles 10496..10499, 6273711 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk253 : V 253 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 261: page 135, tiles 10528..10531, 6678330 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk261 : V 261 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 269: page 136, tiles 10560..10563, 7109045 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk269 : V 269 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 277: page 136, tiles 10592..10595, 7567539 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk277 : V 277 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

end Ap105HistBank
end


section
namespace Ap105HistBank

-- bank 6: page 6, tiles 2232..2295, 10 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk6 : V 6 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 14: page 14, tiles 2744..2807, 28 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk14 : V 14 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 22: page 22, tiles 3256..3319, 77 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk22 : V 22 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 30: page 30, tiles 3768..3831, 210 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk30 : V 30 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 38: page 38, tiles 4280..4343, 568 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk38 : V 38 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 46: page 46, tiles 4792..4855, 1545 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk46 : V 46 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 54: page 54, tiles 5304..5367, 4201 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk54 : V 54 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 62: page 62, tiles 5816..5879, 11420 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk62 : V 62 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 70: page 70, tiles 6328..6391, 31042 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk70 : V 70 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 78: page 78, tiles 6840..6903, 84380 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk78 : V 78 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 86: page 86, tiles 7352..7415, 229368 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk86 : V 86 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 94: page 94, tiles 7864..7927, 623487 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk94 : V 94 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 102: page 102, tiles 8376..8439, 1694816 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk102 : V 102 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 110: page 110, tiles 8888..8951, 4606986 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk110 : V 110 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 118: page 116, tiles 9304..9335, 5028836 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk118 : V 118 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 126: page 120, tiles 9560..9591, 8291149 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk126 : V 126 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 134: page 122, tiles 9704..9719, 5406188 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk134 : V 134 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 142: page 124, tiles 9832..9847, 6941683 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk142 : V 142 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 150: page 126, tiles 9936..9943, 4219342 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk150 : V 150 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 158: page 127, tiles 10000..10007, 4781140 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk158 : V 158 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 166: page 128, tiles 10064..10071, 5417742 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk166 : V 166 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 174: page 129, tiles 10128..10135, 6139105 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk174 : V 174 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 182: page 130, tiles 10192..10199, 6956518 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk182 : V 182 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 190: page 131, tiles 10244..10247, 3835042 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk190 : V 190 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 198: page 131, tiles 10276..10279, 4082381 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk198 : V 198 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 206: page 132, tiles 10308..10311, 4345672 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk206 : V 206 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 214: page 132, tiles 10340..10343, 4625944 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk214 : V 214 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 222: page 133, tiles 10372..10375, 4924292 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk222 : V 222 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 230: page 133, tiles 10404..10407, 5241881 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk230 : V 230 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 238: page 134, tiles 10436..10439, 5579953 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk238 : V 238 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 246: page 134, tiles 10468..10471, 5939829 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk246 : V 246 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 254: page 135, tiles 10500..10503, 6322915 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk254 : V 254 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 262: page 135, tiles 10532..10535, 6730709 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk262 : V 262 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 270: page 136, tiles 10564..10567, 7164802 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk270 : V 270 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 278: page 136, tiles 10596..10599, 7626892 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk278 : V 278 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

end Ap105HistBank
end


section
namespace Ap105HistBank

-- bank 7: page 7, tiles 2296..2359, 12 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk7 : V 7 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 15: page 15, tiles 2808..2871, 32 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk15 : V 15 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 23: page 23, tiles 3320..3383, 88 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk23 : V 23 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 31: page 31, tiles 3832..3895, 237 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk31 : V 31 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 39: page 39, tiles 4344..4407, 644 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk39 : V 39 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 47: page 47, tiles 4856..4919, 1751 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk47 : V 47 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 55: page 55, tiles 5368..5431, 4760 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk55 : V 55 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 63: page 63, tiles 5880..5943, 12940 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk63 : V 63 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 71: page 71, tiles 6392..6455, 35174 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk71 : V 71 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 79: page 79, tiles 6904..6967, 95615 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk79 : V 79 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 87: page 87, tiles 7416..7479, 259908 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk87 : V 87 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 95: page 95, tiles 7928..7991, 706505 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk95 : V 95 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 103: page 103, tiles 8440..8503, 1920477 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk103 : V 103 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 111: page 111, tiles 8952..9015, 5220399 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk111 : V 111 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 119: page 117, tiles 9336..9367, 5353167 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk119 : V 119 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 127: page 121, tiles 9592..9607, 4343994 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk127 : V 127 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 135: page 123, tiles 9720..9735, 5577799 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk135 : V 135 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 143: page 125, tiles 9848..9863, 7162035 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk143 : V 143 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 151: page 126, tiles 9944..9951, 4285786 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk151 : V 151 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 159: page 127, tiles 10008..10015, 4856432 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk159 : V 159 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 167: page 128, tiles 10072..10079, 5503058 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk167 : V 167 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 175: page 129, tiles 10136..10143, 6235783 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk175 : V 175 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 183: page 130, tiles 10200..10207, 7066067 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk183 : V 183 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 191: page 131, tiles 10248..10251, 3865121 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk191 : V 191 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 199: page 131, tiles 10280..10283, 4114400 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk199 : V 199 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 207: page 132, tiles 10312..10315, 4379756 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk207 : V 207 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 215: page 132, tiles 10344..10347, 4662226 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk215 : V 215 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 223: page 133, tiles 10376..10379, 4962914 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk223 : V 223 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 231: page 133, tiles 10408..10411, 5282994 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk231 : V 231 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 239: page 134, tiles 10440..10443, 5623718 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk239 : V 239 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 247: page 134, tiles 10472..10475, 5986417 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk247 : V 247 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 255: page 135, tiles 10504..10507, 6372507 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk255 : V 255 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 263: page 135, tiles 10536..10539, 6783499 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk263 : V 263 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 271: page 136, tiles 10568..10571, 7220997 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk271 : V 271 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

-- bank 279: page 136, tiles 10600..10603, 7686711 sieve bytes
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bk279 : V 279 := by
  refine ⟨?v,?h⟩
  case h => reduce; rfl

end Ap105HistBank
end


/-!
Sub-module of `Ap105Hist` (redesign R3): the bank selector `entry` over the 283 cached bank rows
(moved out of the retired class-word cache module Ap105HistClass0, unchanged). No class word is
cached any more: `Ap105Hist.P c = classWord entry c` is evaluated on demand, and the transform
coordinates of the histogram come from `Ap105FwdHist`.
-/

section
namespace Ap105HistBank

noncomputable def entry (b : ℕ) : V b := (if b < 141 then (if b < 70 then (if b < 35 then (if b < 17 then (if b < 8 then (if b < 4 then (if b < 2 then (if b < 1 then asAt 0 bk0 b else asAt 1 bk1 b) else (if b < 3 then asAt 2 bk2 b else asAt 3 bk3 b)) else (if b < 6 then (if b < 5 then asAt 4 bk4 b else asAt 5 bk5 b) else (if b < 7 then asAt 6 bk6 b else asAt 7 bk7 b))) else (if b < 12 then (if b < 10 then (if b < 9 then asAt 8 bk8 b else asAt 9 bk9 b) else (if b < 11 then asAt 10 bk10 b else asAt 11 bk11 b)) else (if b < 14 then (if b < 13 then asAt 12 bk12 b else asAt 13 bk13 b) else (if b < 15 then asAt 14 bk14 b else (if b < 16 then asAt 15 bk15 b else asAt 16 bk16 b))))) else (if b < 26 then (if b < 21 then (if b < 19 then (if b < 18 then asAt 17 bk17 b else asAt 18 bk18 b) else (if b < 20 then asAt 19 bk19 b else asAt 20 bk20 b)) else (if b < 23 then (if b < 22 then asAt 21 bk21 b else asAt 22 bk22 b) else (if b < 24 then asAt 23 bk23 b else (if b < 25 then asAt 24 bk24 b else asAt 25 bk25 b)))) else (if b < 30 then (if b < 28 then (if b < 27 then asAt 26 bk26 b else asAt 27 bk27 b) else (if b < 29 then asAt 28 bk28 b else asAt 29 bk29 b)) else (if b < 32 then (if b < 31 then asAt 30 bk30 b else asAt 31 bk31 b) else (if b < 33 then asAt 32 bk32 b else (if b < 34 then asAt 33 bk33 b else asAt 34 bk34 b)))))) else (if b < 52 then (if b < 43 then (if b < 39 then (if b < 37 then (if b < 36 then asAt 35 bk35 b else asAt 36 bk36 b) else (if b < 38 then asAt 37 bk37 b else asAt 38 bk38 b)) else (if b < 41 then (if b < 40 then asAt 39 bk39 b else asAt 40 bk40 b) else (if b < 42 then asAt 41 bk41 b else asAt 42 bk42 b))) else (if b < 47 then (if b < 45 then (if b < 44 then asAt 43 bk43 b else asAt 44 bk44 b) else (if b < 46 then asAt 45 bk45 b else asAt 46 bk46 b)) else (if b < 49 then (if b < 48 then asAt 47 bk47 b else asAt 48 bk48 b) else (if b < 50 then asAt 49 bk49 b else (if b < 51 then asAt 50 bk50 b else asAt 51 bk51 b))))) else (if b < 61 then (if b < 56 then (if b < 54 then (if b < 53 then asAt 52 bk52 b else asAt 53 bk53 b) else (if b < 55 then asAt 54 bk54 b else asAt 55 bk55 b)) else (if b < 58 then (if b < 57 then asAt 56 bk56 b else asAt 57 bk57 b) else (if b < 59 then asAt 58 bk58 b else (if b < 60 then asAt 59 bk59 b else asAt 60 bk60 b)))) else (if b < 65 then (if b < 63 then (if b < 62 then asAt 61 bk61 b else asAt 62 bk62 b) else (if b < 64 then asAt 63 bk63 b else asAt 64 bk64 b)) else (if b < 67 then (if b < 66 then asAt 65 bk65 b else asAt 66 bk66 b) else (if b < 68 then asAt 67 bk67 b else (if b < 69 then asAt 68 bk68 b else asAt 69 bk69 b))))))) else (if b < 105 then (if b < 87 then (if b < 78 then (if b < 74 then (if b < 72 then (if b < 71 then asAt 70 bk70 b else asAt 71 bk71 b) else (if b < 73 then asAt 72 bk72 b else asAt 73 bk73 b)) else (if b < 76 then (if b < 75 then asAt 74 bk74 b else asAt 75 bk75 b) else (if b < 77 then asAt 76 bk76 b else asAt 77 bk77 b))) else (if b < 82 then (if b < 80 then (if b < 79 then asAt 78 bk78 b else asAt 79 bk79 b) else (if b < 81 then asAt 80 bk80 b else asAt 81 bk81 b)) else (if b < 84 then (if b < 83 then asAt 82 bk82 b else asAt 83 bk83 b) else (if b < 85 then asAt 84 bk84 b else (if b < 86 then asAt 85 bk85 b else asAt 86 bk86 b))))) else (if b < 96 then (if b < 91 then (if b < 89 then (if b < 88 then asAt 87 bk87 b else asAt 88 bk88 b) else (if b < 90 then asAt 89 bk89 b else asAt 90 bk90 b)) else (if b < 93 then (if b < 92 then asAt 91 bk91 b else asAt 92 bk92 b) else (if b < 94 then asAt 93 bk93 b else (if b < 95 then asAt 94 bk94 b else asAt 95 bk95 b)))) else (if b < 100 then (if b < 98 then (if b < 97 then asAt 96 bk96 b else asAt 97 bk97 b) else (if b < 99 then asAt 98 bk98 b else asAt 99 bk99 b)) else (if b < 102 then (if b < 101 then asAt 100 bk100 b else asAt 101 bk101 b) else (if b < 103 then asAt 102 bk102 b else (if b < 104 then asAt 103 bk103 b else asAt 104 bk104 b)))))) else (if b < 123 then (if b < 114 then (if b < 109 then (if b < 107 then (if b < 106 then asAt 105 bk105 b else asAt 106 bk106 b) else (if b < 108 then asAt 107 bk107 b else asAt 108 bk108 b)) else (if b < 111 then (if b < 110 then asAt 109 bk109 b else asAt 110 bk110 b) else (if b < 112 then asAt 111 bk111 b else (if b < 113 then asAt 112 bk112 b else asAt 113 bk113 b)))) else (if b < 118 then (if b < 116 then (if b < 115 then asAt 114 bk114 b else asAt 115 bk115 b) else (if b < 117 then asAt 116 bk116 b else asAt 117 bk117 b)) else (if b < 120 then (if b < 119 then asAt 118 bk118 b else asAt 119 bk119 b) else (if b < 121 then asAt 120 bk120 b else (if b < 122 then asAt 121 bk121 b else asAt 122 bk122 b))))) else (if b < 132 then (if b < 127 then (if b < 125 then (if b < 124 then asAt 123 bk123 b else asAt 124 bk124 b) else (if b < 126 then asAt 125 bk125 b else asAt 126 bk126 b)) else (if b < 129 then (if b < 128 then asAt 127 bk127 b else asAt 128 bk128 b) else (if b < 130 then asAt 129 bk129 b else (if b < 131 then asAt 130 bk130 b else asAt 131 bk131 b)))) else (if b < 136 then (if b < 134 then (if b < 133 then asAt 132 bk132 b else asAt 133 bk133 b) else (if b < 135 then asAt 134 bk134 b else asAt 135 bk135 b)) else (if b < 138 then (if b < 137 then asAt 136 bk136 b else asAt 137 bk137 b) else (if b < 139 then asAt 138 bk138 b else (if b < 140 then asAt 139 bk139 b else asAt 140 bk140 b)))))))) else (if b < 212 then (if b < 176 then (if b < 158 then (if b < 149 then (if b < 145 then (if b < 143 then (if b < 142 then asAt 141 bk141 b else asAt 142 bk142 b) else (if b < 144 then asAt 143 bk143 b else asAt 144 bk144 b)) else (if b < 147 then (if b < 146 then asAt 145 bk145 b else asAt 146 bk146 b) else (if b < 148 then asAt 147 bk147 b else asAt 148 bk148 b))) else (if b < 153 then (if b < 151 then (if b < 150 then asAt 149 bk149 b else asAt 150 bk150 b) else (if b < 152 then asAt 151 bk151 b else asAt 152 bk152 b)) else (if b < 155 then (if b < 154 then asAt 153 bk153 b else asAt 154 bk154 b) else (if b < 156 then asAt 155 bk155 b else (if b < 157 then asAt 156 bk156 b else asAt 157 bk157 b))))) else (if b < 167 then (if b < 162 then (if b < 160 then (if b < 159 then asAt 158 bk158 b else asAt 159 bk159 b) else (if b < 161 then asAt 160 bk160 b else asAt 161 bk161 b)) else (if b < 164 then (if b < 163 then asAt 162 bk162 b else asAt 163 bk163 b) else (if b < 165 then asAt 164 bk164 b else (if b < 166 then asAt 165 bk165 b else asAt 166 bk166 b)))) else (if b < 171 then (if b < 169 then (if b < 168 then asAt 167 bk167 b else asAt 168 bk168 b) else (if b < 170 then asAt 169 bk169 b else asAt 170 bk170 b)) else (if b < 173 then (if b < 172 then asAt 171 bk171 b else asAt 172 bk172 b) else (if b < 174 then asAt 173 bk173 b else (if b < 175 then asAt 174 bk174 b else asAt 175 bk175 b)))))) else (if b < 194 then (if b < 185 then (if b < 180 then (if b < 178 then (if b < 177 then asAt 176 bk176 b else asAt 177 bk177 b) else (if b < 179 then asAt 178 bk178 b else asAt 179 bk179 b)) else (if b < 182 then (if b < 181 then asAt 180 bk180 b else asAt 181 bk181 b) else (if b < 183 then asAt 182 bk182 b else (if b < 184 then asAt 183 bk183 b else asAt 184 bk184 b)))) else (if b < 189 then (if b < 187 then (if b < 186 then asAt 185 bk185 b else asAt 186 bk186 b) else (if b < 188 then asAt 187 bk187 b else asAt 188 bk188 b)) else (if b < 191 then (if b < 190 then asAt 189 bk189 b else asAt 190 bk190 b) else (if b < 192 then asAt 191 bk191 b else (if b < 193 then asAt 192 bk192 b else asAt 193 bk193 b))))) else (if b < 203 then (if b < 198 then (if b < 196 then (if b < 195 then asAt 194 bk194 b else asAt 195 bk195 b) else (if b < 197 then asAt 196 bk196 b else asAt 197 bk197 b)) else (if b < 200 then (if b < 199 then asAt 198 bk198 b else asAt 199 bk199 b) else (if b < 201 then asAt 200 bk200 b else (if b < 202 then asAt 201 bk201 b else asAt 202 bk202 b)))) else (if b < 207 then (if b < 205 then (if b < 204 then asAt 203 bk203 b else asAt 204 bk204 b) else (if b < 206 then asAt 205 bk205 b else asAt 206 bk206 b)) else (if b < 209 then (if b < 208 then asAt 207 bk207 b else asAt 208 bk208 b) else (if b < 210 then asAt 209 bk209 b else (if b < 211 then asAt 210 bk210 b else asAt 211 bk211 b))))))) else (if b < 247 then (if b < 229 then (if b < 220 then (if b < 216 then (if b < 214 then (if b < 213 then asAt 212 bk212 b else asAt 213 bk213 b) else (if b < 215 then asAt 214 bk214 b else asAt 215 bk215 b)) else (if b < 218 then (if b < 217 then asAt 216 bk216 b else asAt 217 bk217 b) else (if b < 219 then asAt 218 bk218 b else asAt 219 bk219 b))) else (if b < 224 then (if b < 222 then (if b < 221 then asAt 220 bk220 b else asAt 221 bk221 b) else (if b < 223 then asAt 222 bk222 b else asAt 223 bk223 b)) else (if b < 226 then (if b < 225 then asAt 224 bk224 b else asAt 225 bk225 b) else (if b < 227 then asAt 226 bk226 b else (if b < 228 then asAt 227 bk227 b else asAt 228 bk228 b))))) else (if b < 238 then (if b < 233 then (if b < 231 then (if b < 230 then asAt 229 bk229 b else asAt 230 bk230 b) else (if b < 232 then asAt 231 bk231 b else asAt 232 bk232 b)) else (if b < 235 then (if b < 234 then asAt 233 bk233 b else asAt 234 bk234 b) else (if b < 236 then asAt 235 bk235 b else (if b < 237 then asAt 236 bk236 b else asAt 237 bk237 b)))) else (if b < 242 then (if b < 240 then (if b < 239 then asAt 238 bk238 b else asAt 239 bk239 b) else (if b < 241 then asAt 240 bk240 b else asAt 241 bk241 b)) else (if b < 244 then (if b < 243 then asAt 242 bk242 b else asAt 243 bk243 b) else (if b < 245 then asAt 244 bk244 b else (if b < 246 then asAt 245 bk245 b else asAt 246 bk246 b)))))) else (if b < 265 then (if b < 256 then (if b < 251 then (if b < 249 then (if b < 248 then asAt 247 bk247 b else asAt 248 bk248 b) else (if b < 250 then asAt 249 bk249 b else asAt 250 bk250 b)) else (if b < 253 then (if b < 252 then asAt 251 bk251 b else asAt 252 bk252 b) else (if b < 254 then asAt 253 bk253 b else (if b < 255 then asAt 254 bk254 b else asAt 255 bk255 b)))) else (if b < 260 then (if b < 258 then (if b < 257 then asAt 256 bk256 b else asAt 257 bk257 b) else (if b < 259 then asAt 258 bk258 b else asAt 259 bk259 b)) else (if b < 262 then (if b < 261 then asAt 260 bk260 b else asAt 261 bk261 b) else (if b < 263 then asAt 262 bk262 b else (if b < 264 then asAt 263 bk263 b else asAt 264 bk264 b))))) else (if b < 274 then (if b < 269 then (if b < 267 then (if b < 266 then asAt 265 bk265 b else asAt 266 bk266 b) else (if b < 268 then asAt 267 bk267 b else asAt 268 bk268 b)) else (if b < 271 then (if b < 270 then asAt 269 bk269 b else asAt 270 bk270 b) else (if b < 272 then asAt 271 bk271 b else (if b < 273 then asAt 272 bk272 b else asAt 273 bk273 b)))) else (if b < 278 then (if b < 276 then (if b < 275 then asAt 274 bk274 b else asAt 275 bk275 b) else (if b < 277 then asAt 276 bk276 b else asAt 277 bk277 b)) else (if b < 280 then (if b < 279 then asAt 278 bk278 b else asAt 279 bk279 b) else (if b < 281 then asAt 280 bk280 b else (if b < 282 then asAt 281 bk281 b else asAt 282 bk282 b)))))))))

end Ap105HistBank
end


/-!
INTERFACE (workstream W1, histogram).

`P c` is the class word of the one-atom histogram for class c (residue `Ap105Fourier.res c`):
lane b (30 bits) holds the number of 31-rough integers m in (1, 10^9] with logBin m = o + b and
m congruent to `res c` modulo 105, for b < n1 = 2242950 (bins 473290 .. 2716239).

Implementation (sub-modules Ap105HistLanes, Ap105HistSwap, Ap105HistTile, Ap105HistBank,
Ap105HistBanks0..7, Ap105HistEntry): byte sieve over the certified edges per tile of 256 bins,
283 banks of at most 64 tiles cached with the rooted reduce recipe (8-bit lanes), delta-swap
transpose into the 48 residue rows, page joins widened from 8-bit to 30-bit lanes.

Redesign R3: the 48 class words are NOT cached (they were 404 MB of olean). `P c` is evaluated on
demand by `classWord entry c`; no kernel decision of the chain evaluates it (the scalar chain and
the transform coordinates read the cached transform pages of `Ap105FwdHist` instead).
-/

section
namespace Ap105Hist
open Ap105Words Ap105Edges Ap105Spec Ap105ResolvedCoarse
open Ap105BinTransfer (count)

/-- class words of the one-atom histogram (computed on demand from the bank caches) -/
noncomputable def P (c : ℕ) : ℕ := Ap105HistBank.classWord Ap105HistBank.entry c

theorem hist_words_correct : ∀ c < 48,
    P c = word (2^30) n1 (fun b => count 105 capB logBin 1 (Ap105Fourier.res c) (o+b)) := by
  intro c hc
  exact Ap105HistBank.classWord_eq Ap105HistBank.entry c hc

end Ap105Hist
end


/-!
Redesign R3, generic part of the transform-domain engine (no data).

The 48 integer coordinates of the transform ring `Ap105Fourier.Out S` are numbered
a = a1 + 2 a2 + 4 a3 + 16 a4 (a1, a2 < 2, a3 < 4, a4 < 3), following the stage nesting of `tf48`:
a1 / a2 select the two `C2` stages (sum, difference), a3 the `C4` stage (sum, alternating, real
and imaginary Gaussian part), a4 the `C3` stage (sum, real and omega part). The engine model
`X5` has the same nesting (`c5` casts it coordinate by coordinate).

* `epsZ a c` (entries -1, 0, 1): coordinate a of the forward transform is the combination
  `sum_c epsZ a c * u c` (`coord_fwd`);
* `intCoord a` / `intCoordR a`: coordinate a of an engine value / of a transform ring element;
  `build f` assembles an engine value from 48 coordinates;
* `lev n T1 k`: the power schedule 2 = 1 1, 3 = 1 2, 4 = 2 2, 5 = 2 3, 6 = 3 3, 7 = 3 4, 8 = 4 4 at
  precisions `n k` from a level-one engine value `T1` (`lev_cast`).

Every engine operation acts coordinate-wise on the 24 transform coordinates (8 rational, 4
Gaussian, 8 Eisenstein, 4 cyclotomic of order 12), so a kernel evaluation of `intCoord a (lev n T1 k)`
only computes the coordinate that contains a: this is what makes one kernel decision per
transform coordinate possible.
-/

section
namespace Ap105CoordRing
open Finset Ap105Fourier

/-! ### coefficient tables -/

/-- `C2` stage: component a of digit j -/
def e2 (a j : ℕ) : ℤ := if a = 0 then 1 else if j = 0 then 1 else -1
/-- `C4` stage: sum, alternating, real part u0 - u2, imaginary part u1 - u3 -/
def e4 (a j : ℕ) : ℤ :=
  if a = 0 then 1 else if a = 1 then (if j % 2 = 0 then 1 else -1)
  else if a = 2 then (if j = 0 then 1 else if j = 2 then -1 else 0)
  else (if j = 1 then 1 else if j = 3 then -1 else 0)
/-- `C3` stage: sum, real part u0 - u2, omega part u1 - u2 -/
def e3 (a j : ℕ) : ℤ :=
  if a = 0 then 1 else if a = 1 then (if j = 0 then 1 else if j = 2 then -1 else 0)
  else (if j = 1 then 1 else if j = 2 then -1 else 0)

/-- coefficient of class c in the integer transform coordinate a -/
def epsZ (a c : ℕ) : ℤ :=
  e2 (a % 2) (c % 2) * e2 (a / 2 % 2) (c / 2 % 2) * e4 (a / 4 % 4) (c / 4 % 4) * e3 (a / 16) (c / 16)

theorem epsZ_abs : ∀ a < 48, ∀ c < 48, |epsZ a c| ≤ 1 := by decide

/-! ### coordinates of engine values and of transform ring elements -/

def sel3 (a : ℕ) (x : X3) : ℕ :=
  let y := if a / 2 % 2 = 0 then x.1 else x.2
  if a % 2 = 0 then y.1 else y.2

def sel4 (a : ℕ) (x : X4) : ℕ :=
  let a3 := a / 4 % 4
  if a3 = 0 then sel3 a x.1 else if a3 = 1 then sel3 a x.2.1 else if a3 = 2 then sel3 a x.2.2.1
  else sel3 a x.2.2.2

/-- integer coordinate a of an engine value -/
def intCoord (a : ℕ) (x : X5) : ℕ :=
  let a4 := a / 16
  if a4 = 0 then sel4 a x.1 else if a4 = 1 then sel4 a x.2.1 else sel4 a x.2.2

def mk3 (f : ℕ → ℕ) (b : ℕ) : X3 := ((f b, f (b+1)), (f (b+2), f (b+3)))
def mk4 (f : ℕ → ℕ) (b : ℕ) : X4 := (mk3 f b, mk3 f (b+4), (mk3 f (b+8), mk3 f (b+12)))
/-- the engine value with integer coordinates f 0, ..., f 47 -/
def build (f : ℕ → ℕ) : X5 := (mk4 f 0, mk4 f 16, mk4 f 32)

theorem intCoord_build (f : ℕ → ℕ) : ∀ a < 48, intCoord a (build f) = f a := by
  intro a ha
  interval_cases a <;> rfl

variable {S : Type} [CommRing S]

def selR3 (a : ℕ) (x : T2 (T2 S)) : S :=
  let y := if a / 2 % 2 = 0 then x.1 else x.2
  if a % 2 = 0 then y.1 else y.2

def selR4 (a : ℕ) (x : T4 (T2 (T2 S))) : S :=
  let a3 := a / 4 % 4
  if a3 = 0 then selR3 a x.1 else if a3 = 1 then selR3 a x.2.1 else if a3 = 2 then selR3 a x.2.2.re
  else selR3 a x.2.2.im

/-- integer coordinate a of a transform ring element -/
def intCoordR (a : ℕ) (x : Out S) : S :=
  let a4 := a / 16
  if a4 = 0 then selR4 a x.1 else if a4 = 1 then selR4 a x.2.re else selR4 a x.2.im

/-- the cast of an engine value has the cast coordinates -/
theorem intCoord_cast (M : ℕ) (a : ℕ) (x : X5) :
    ((intCoord a x : ℕ) : ZMod M) = intCoordR a (c5 M x) := by
  simp only [intCoord, intCoordR, sel4, selR4, sel3, selR3]
  split_ifs <;> rfl

/-! ### the coordinates of the forward transform -/

/-- selection of a `C2` component, followed by an additive map -/
private def r3a_q2 {X : Type} [CommRing X] (b : ℕ) (g : X →+ S) : T2 X →+ S where
  toFun x := if b = 0 then g x.1 else g x.2
  map_zero' := by simp
  map_add' x y := by split_ifs <;> simp

/-- selection of a `C4` component, followed by an additive map -/
private def r3a_q4 {X : Type} [CommRing X] (b : ℕ) (g : X →+ S) : T4 X →+ S where
  toFun x := if b = 0 then g x.1 else if b = 1 then g x.2.1 else if b = 2 then g x.2.2.re
    else g x.2.2.im
  map_zero' := by simp
  map_add' x y := by split_ifs <;> simp

/-- selection of a `C3` component, followed by an additive map -/
private def r3a_q3 {X : Type} [CommRing X] (b : ℕ) (g : X →+ S) : T3 X →+ S where
  toFun x := if b = 0 then g x.1 else if b = 1 then g x.2.re else g x.2.im
  map_zero' := by simp
  map_add' x y := by split_ifs <;> simp

/-- component b of a `C2` stage: the stage matrix `e2` -/
private theorem r3a_s2 {X : Type} [CommRing X] (g : X →+ S) (b : ℕ) (hb : b < 2) (w : ℕ → X) :
    r3a_q2 b g ((stage2 X).fwd w) = ∑ j ∈ range 2, (e2 b j : S) * g (w j) := by
  interval_cases b <;> simp [r3a_q2, stage2, e2, sum_range_succ, sub_eq_add_neg]

/-- component b of the `C4` stage: the stage matrix `e4` -/
private theorem r3a_s4 {X : Type} [CommRing X] (g : X →+ S) (b : ℕ) (hb : b < 4) (w : ℕ → X) :
    r3a_q4 b g ((stage4 X).fwd w) = ∑ j ∈ range 4, (e4 b j : S) * g (w j) := by
  interval_cases b <;> simp [r3a_q4, stage4, e4, sum_range_succ, sub_eq_add_neg]

/-- component b of the `C3` stage: the stage matrix `e3` -/
private theorem r3a_s3 {X : Type} [CommRing X] (g : X →+ S) (b : ℕ) (hb : b < 3) (w : ℕ → X) :
    r3a_q3 b g ((stage3 X).fwd w) = ∑ j ∈ range 3, (e3 b j : S) * g (w j) := by
  interval_cases b <;> simp [r3a_q3, stage3, e3, sum_range_succ, sub_eq_add_neg]

private theorem r3a_sel3 (a : ℕ) (z : T2 (T2 S)) :
    selR3 a z = r3a_q2 (a / 2 % 2) (r3a_q2 (a % 2) (AddMonoidHom.id S)) z := by
  simp only [selR3, r3a_q2, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.id_apply]
  split_ifs <;> rfl

/-- the coordinate selector as a composite of stage selectors -/
private theorem r3a_sel (a : ℕ) (x : Out S) : intCoordR a x =
    r3a_q3 (a / 16) (r3a_q4 (a / 4 % 4) (r3a_q2 (a / 2 % 2) (r3a_q2 (a % 2) (AddMonoidHom.id S)))) x := by
  simp only [intCoordR, selR4, r3a_q3, r3a_q4, AddMonoidHom.coe_mk, ZeroHom.coe_mk, r3a_sel3]

/-- the forward transform as nested stages -/
private theorem r3a_fwd (u : ℕ → S) : (tf48 S).fwd u =
    (stage3 (T4 (T2 (T2 S)))).fwd (fun j4 => (stage4 (T2 (T2 S))).fwd (fun j3 =>
      (stage2 (T2 S)).fwd (fun j2 => (stage2 S).fwd (fun j1 =>
        u (j1 + 2 * (j2 + 2 * (j3 + 4 * j4))))))) := rfl

/-- the 48 classes as digits c = j1 + 2 (j2 + 2 (j3 + 4 j4)) -/
private theorem r3a_sum48 {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    ∑ c ∈ range 48, f c = ∑ j4 ∈ range 3, ∑ j3 ∈ range 4, ∑ j2 ∈ range 2, ∑ j1 ∈ range 2,
      f (j1 + 2 * (j2 + 2 * (j3 + 4 * j4))) :=
  (sum_range_mul 2 24 f).trans ((sum_range_mul 2 12 _).trans (sum_range_mul 4 3 _))

/-- INTERFACE (W4'): coordinate a of the forward transform is the eps combination of the classes -/
theorem coord_fwd (u : ℕ → S) : ∀ a < 48,
    intCoordR a ((tf48 S).fwd u) = ∑ c ∈ range 48, (epsZ a c : S) * u c := by
  intro a ha
  rw [r3a_sel, r3a_fwd, r3a_s3 _ _ (by omega)]
  simp only [r3a_s4 _ _ (Nat.mod_lt _ (by norm_num : 0 < 4)),
    r3a_s2 _ _ (Nat.mod_lt _ (by norm_num : 0 < 2)), AddMonoidHom.id_apply, mul_sum]
  rw [r3a_sum48]
  refine sum_congr rfl fun j4 h4 => sum_congr rfl fun j3 h3 => sum_congr rfl fun j2 h2 =>
    sum_congr rfl fun j1 h1 => ?_
  simp only [mem_range] at h4 h3 h2 h1
  have d1 : (j1 + 2 * (j2 + 2 * (j3 + 4 * j4))) % 2 = j1 := by omega
  have d2 : (j1 + 2 * (j2 + 2 * (j3 + 4 * j4))) / 2 % 2 = j2 := by omega
  have d3 : (j1 + 2 * (j2 + 2 * (j3 + 4 * j4))) / 4 % 4 = j3 := by omega
  have d4 : (j1 + 2 * (j2 + 2 * (j3 + 4 * j4))) / 16 = j4 := by omega
  rw [epsZ, d1, d2, d3, d4]
  push_cast
  ring

/-! ### the power schedule -/

/-- levels 1 .. 8 from the level-one value `T1`, products at decreasing precisions `n k` -/
def lev (n : ℕ → ℕ) (T1 : X5) : ℕ → X5
  | 2 => sqN (n 2) T1
  | 3 => mulN (n 3) (redN (n 3) T1) (redN (n 3) (lev n T1 2))
  | 4 => sqN (n 4) (redN (n 4) (lev n T1 2))
  | 5 => mulN (n 5) (redN (n 5) (lev n T1 2)) (redN (n 5) (lev n T1 3))
  | 6 => sqN (n 6) (redN (n 6) (lev n T1 3))
  | 7 => mulN (n 7) (redN (n 7) (lev n T1 3)) (redN (n 7) (lev n T1 4))
  | 8 => sqN (n 8) (redN (n 8) (lev n T1 4))
  | _ => T1

/-- precisions decrease from level 2 to level 8 -/
def Dec (n : ℕ → ℕ) : Prop := ∀ j k, 2 ≤ j → j ≤ k → k ≤ 8 → n k ≤ n j

/-- INTERFACE (W4'): level k of the schedule is the k-th power of the level-one value -/
theorem lev_cast (n : ℕ → ℕ) (hn : Dec n) (T1 : X5) (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ 8)
    {M : ℕ} (hM : M ∣ 2 ^ n k) : c5 M (lev n T1 k) = c5 M T1 ^ k := by
  have d : ∀ j, 2 ≤ j → j ≤ k → M ∣ 2 ^ n j := fun j h1 h2 =>
    hM.trans (dvd_of_le (hn j k h1 h2 hk))
  interval_cases k
  · simp [lev]
  · simp only [lev, sqN_cast (d 2 le_rfl le_rfl)]; ring
  · have d2 := d 2 (by norm_num) (by norm_num); have d3 := d 3 (by norm_num) le_rfl
    simp only [lev, mulN_cast d3, redN_cast d3, sqN_cast d2]; ring
  · have d2 := d 2 (by norm_num) (by norm_num); have d4 := d 4 (by norm_num) le_rfl
    simp only [lev, sqN_cast d4, redN_cast d4, sqN_cast d2]; ring
  · have d2 := d 2 (by norm_num) (by norm_num); have d3 := d 3 (by norm_num) (by norm_num)
    have d5 := d 5 (by norm_num) le_rfl
    simp only [lev, mulN_cast d5, redN_cast d5, mulN_cast d3, redN_cast d3, sqN_cast d2]; ring
  · have d2 := d 2 (by norm_num) (by norm_num); have d3 := d 3 (by norm_num) (by norm_num)
    have d6 := d 6 (by norm_num) le_rfl
    simp only [lev, sqN_cast d6, redN_cast d6, mulN_cast d3, redN_cast d3, sqN_cast d2]; ring
  · have d2 := d 2 (by norm_num) (by norm_num); have d3 := d 3 (by norm_num) (by norm_num)
    have d4 := d 4 (by norm_num) (by norm_num); have d7 := d 7 (by norm_num) le_rfl
    simp only [lev, mulN_cast d7, redN_cast d7, mulN_cast d3, redN_cast d3, sqN_cast d4, redN_cast d4,
      sqN_cast d2]; ring
  · have d2 := d 2 (by norm_num) (by norm_num); have d4 := d 4 (by norm_num) (by norm_num)
    have d8 := d 8 (by norm_num) le_rfl
    simp only [lev, sqN_cast d8, redN_cast d8, sqN_cast d4, redN_cast d4, sqN_cast d2]; ring

end Ap105CoordRing
end


/-!
Sub-module of `Ap105FwdHist` (redesign R1, transform pages): the page computation.

Page p < 137 covers the 16384 absolute bins 473088 + 16384 p + j (the pages of
`Ap105HistBank.pageRow8`). From the 48 class rows (8-bit lanes) the page computes, for every
integer transform coordinate a < 48, the eps combination of the class counts:
* the rows are split into their even and odd lanes, each as a word of 8192 lanes of 16 bits
  (one mask, one shift and one mask: no lane-by-lane widening);
* coordinate 0 (all codes +1) is the plain sum, at most 48 * 255 per lane, stored at 16 bits in
  the natural lane order (two widenings of 8192 lanes);
* a coordinate a >= 1 is (sum of the rows with code +1, plus 128 per lane) minus (sum of the rows
  with code -1), as an exact Nat subtraction on the even and on the odd half, recombined into one
  word of 16384 lanes of 8 bits;
* the last list entry is the fit residue: over a >= 1, the high bytes of both halves plus the
  reverse subtractions. It is 0 exactly when no lane borrows and every lane fits in 8 bits.
-/

section
namespace Ap105FwdPages
open Ap105HistBank Ap105HistLanes

/-- 2-bit codes of `Ap105CoordRing.epsZ` (0: zero, 1: plus one, 2: minus one), entry 48 a + c -/
def epsT : ℕ := 5743529027265333249232652915020536638935592492888452811357340317844813850385938014076963242150141863271896125004495561569739976180037043278511508896915345640517502897766203871158498107449332499485454025876932680071132878260964664907194918743312487842114314849251684629517889627117911852851375082690478182152200330919693450606008958937240845294072383100415069332367378228608632598479461456194354856783768284020408988372311260365365704222057100391224214934614512130583288691511234500388258993391938454748666098710404293253314622068513478777172748423526743173713473394012909651865650358093275846691154243102368314321475002296659819248824964904373368607013011054263582231490756498754458274440201619713118805654716338271772302700544345532323574079009034759857649407764408304038130589747140979122720126794096639165324948218014349987372993811475994070624939670864589843362264667588722445948236631142312584313668121742774973685208664942751709930946597559205185936039321682916657060480724992802943225866871364000568357335932052971855293632817410880430043879718914564642094065994746034561139860426315935920302555210175840582785973771230936253619793383161881573150292527740659677883524296284135193420788146921415205721753854320960778122660346699037035034739108331023488907158652098908027792504090132693829276091938427596837878911118160563230769610164163393775261285670024150181323005885458731586901
def code (a c : ℕ) : ℕ := Nat.land (Nat.shiftRight epsT (2*(48*a+c))) 3

/-- low byte of every 16-bit lane (8192 lanes) -/
def m8 : ℕ := mask 16 8192 8
/-- high byte of every 16-bit lane -/
def hiM : ℕ := ones 16 8192 * 65280
/-- 128 in every 16-bit lane -/
def bias : ℕ := ones 16 8192 * 128

/-- even lanes of an 8-bit row, as 16-bit lanes -/
def ev (x : ℕ) : ℕ := slice 16 8192 0 8 x
/-- odd lanes of an 8-bit row, as 16-bit lanes -/
def od (x : ℕ) : ℕ := slice 16 8192 8 8 x

def sumIf (rows : ℕ → ℕ) (s a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => if code a n = s then Nat.add (sumIf rows s a n) (rows n) else sumIf rows s a n

def sumAll (rows : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => Nat.add (sumAll rows n) (rows n)

def xs (rows : ℕ → ℕ) (a : ℕ) : ℕ := Nat.add (sumIf rows 1 a 48) bias
def ys (rows : ℕ → ℕ) (a : ℕ) : ℕ := sumIf rows 2 a 48
def zc (rows : ℕ → ℕ) (a : ℕ) : ℕ := Nat.sub (xs rows a) (ys rows a)
def under (rows : ℕ → ℕ) (a : ℕ) : ℕ := Nat.sub (ys rows a) (xs rows a)

/-- natural 16-bit word of 16384 lanes from its even and odd halves -/
def nat16 (e o : ℕ) : ℕ := Nat.add (expand 13 16 32 e) (Nat.shiftLeft (expand 13 16 32 o) 16)
/-- natural 8-bit word of 16384 lanes from its even and odd halves -/
def nat8 (e o : ℕ) : ℕ := Nat.add e (Nat.shiftLeft o 8)

def resid (e o : ℕ) : ℕ := Nat.land (Nat.lor e o) hiM

/-- the page list from the 48 class rows: coordinate 0, coordinates 1 .. 47, the fit residue -/
def pageOf (rows : ℕ → ℕ) : List ℕ :=
  nat16 (sumAll (fun c => ev (rows c)) 48) (sumAll (fun c => od (rows c)) 48) ::
  ((List.range 47).map (fun a =>
      nat8 (zc (fun c => ev (rows c)) (a+1)) (zc (fun c => od (rows c)) (a+1)))) ++
  [((List.range 47).map (fun a =>
      Nat.add (resid (zc (fun c => ev (rows c)) (a+1)) (zc (fun c => od (rows c)) (a+1)))
        (Nat.add (under (fun c => ev (rows c)) (a+1)) (under (fun c => od (rows c)) (a+1))))).sum]

noncomputable def page (p : ℕ) : List ℕ := pageOf (fun c => pageRow8 entry c p)

/-- cached page values (rooted at a Nat primitive, as the bank caches) -/
abbrev PV (p : ℕ) := {v : List ℕ // v = (page p).map (fun x => Nat.xor x 0)}

end Ap105FwdPages
end


/-!
Sub-module of `Ap105FwdHist` (redesign R1): correctness of the page computation `pageOf`, generic
in the 48 class rows (8-bit lanes). Entry 0 is the plain sum at 16 bits; if the fit residue (the
last entry) is 0, every entry a >= 1 is the signed combination plus 128, each lane in [0, 256).
-/

section
namespace Ap105FwdPages
open Finset Ap105Words Ap105HistLanes Ap105HistBank

/-- the code table is the sign table of `epsZ` -/
theorem code_eps : ∀ a < 48, ∀ c < 48,
    Ap105CoordRing.epsZ a c = if code a c = 1 then 1 else if code a c = 2 then -1 else 0 := by
  decide +kernel

theorem eps_zero : ∀ c < 48, Ap105CoordRing.epsZ 0 c = 1 := by decide

/-! ### even and odd halves -/

theorem pair_lo {x y : ℕ} (hx : x < 2^8) : ((x + y * 2^8) >>> 0) % 2^8 = x := by
  rw [Nat.shiftRight_zero, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]

theorem pair_hi {x y : ℕ} (hx : x < 2^8) (hy : y < 2^8) : ((x + y * 2^8) >>> 8) % 2^8 = y := by
  rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 8), Nat.div_eq_of_lt hx,
    Nat.zero_add, Nat.mod_eq_of_lt hy]

theorem pair_fit {f : ℕ → ℕ} (hf : Fits 8 16384 f) :
    Fits 16 8192 (fun i => f (2*i) + f (2*i+1) * 2^8) := by
  intro i hi
  exact pair_bound (h := 8) (w := 8) le_rfl (hf _ (by omega)) (hf _ (by omega))

theorem ev_eq (f : ℕ → ℕ) (hf : Fits 8 16384 f) :
    ev (packed 8 16384 f) = packed 16 8192 (fun i => f (2*i)) := by
  have hp : packed 8 16384 f = packed 16 8192 (fun i => f (2*i) + f (2*i+1) * 2^8) :=
    pairs 8 8192 f
  rw [hp]
  unfold ev
  rw [slice_eq (by norm_num) 0 8 _ (pair_fit hf) (by norm_num)]
  apply same_pack
  intro i hi
  exact pair_lo (hf _ (by omega))

theorem od_eq (f : ℕ → ℕ) (hf : Fits 8 16384 f) :
    od (packed 8 16384 f) = packed 16 8192 (fun i => f (2*i+1)) := by
  have hp : packed 8 16384 f = packed 16 8192 (fun i => f (2*i) + f (2*i+1) * 2^8) :=
    pairs 8 8192 f
  rw [hp]
  unfold od
  rw [slice_eq (by norm_num) 8 8 _ (pair_fit hf) (by norm_num)]
  apply same_pack
  intro i hi
  exact pair_hi (hf _ (by omega)) (hf _ (by omega))

/-! ### sums of rows -/

theorem sumIf_eq (rows : ℕ → ℕ) (h : ℕ → ℕ → ℕ) (s a : ℕ) : ∀ n,
    (∀ c < n, rows c = packed 16 8192 (h c)) →
    sumIf rows s a n = packed 16 8192 (fun i => ∑ c ∈ range n, if code a c = s then h c i else 0) := by
  intro n
  induction n with
  | zero => intro _; simp [sumIf, packed, word]
  | succ n ih =>
    intro hr
    have ih' := ih (fun c hc => hr c (by omega))
    unfold sumIf
    split_ifs with hc
    · rw [show Nat.add (sumIf rows s a n) (rows n) = sumIf rows s a n + rows n from rfl, ih',
        hr n (by omega), pack_add]
      apply same_pack
      intro i _
      rw [sum_range_succ, if_pos hc]
    · rw [ih']
      apply same_pack
      intro i _
      rw [sum_range_succ, if_neg hc, Nat.add_zero]

theorem sumAll_eq (rows : ℕ → ℕ) (h : ℕ → ℕ → ℕ) : ∀ n,
    (∀ c < n, rows c = packed 16 8192 (h c)) →
    sumAll rows n = packed 16 8192 (fun i => ∑ c ∈ range n, h c i) := by
  intro n
  induction n with
  | zero => intro _; simp [sumAll, packed, word]
  | succ n ih =>
    intro hr
    unfold sumAll
    rw [show Nat.add (sumAll rows n) (rows n) = sumAll rows n + rows n from rfl,
      ih (fun c hc => hr c (by omega)), hr n (by omega), pack_add]
    apply same_pack
    intro i _
    rw [sum_range_succ]

theorem sum_cap (g : ℕ → ℕ → ℕ) (hg : ∀ c < 48, Fits 8 16384 (g c)) (P : ℕ → Prop) [DecidablePred P]
    {j : ℕ} (hj : j < 16384) : ∑ c ∈ range 48, (if P c then g c j else 0) ≤ 12240 := by
  have := Finset.sum_le_card_nsmul (range 48) (fun c => if P c then g c j else 0) 255 (by
    intro c hc
    have h1 := hg c (mem_range.mp hc) j hj
    split_ifs
    · have : (2:ℕ)^8 = 256 := by norm_num
      omega
    · omega)
  simpa using this

theorem sum_cap' (g : ℕ → ℕ → ℕ) (hg : ∀ c < 48, Fits 8 16384 (g c)) {j : ℕ} (hj : j < 16384) :
    ∑ c ∈ range 48, g c j ≤ 12240 := by
  have := sum_cap g hg (fun _ => True) hj
  simpa using this

/-! ### exact subtraction with the fit residue -/

theorem small_of_hi {v : ℕ} (hv : v < 2^16) (h : v &&& 65280 = 0) : v < 256 := by
  have : v < 2^8 := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    by_cases hi16 : 16 ≤ i
    · exact Nat.testBit_lt_two_pow (hv.trans_le (Nat.pow_le_pow_right (by norm_num) hi16))
    · have hb := congrArg (fun z => Nat.testBit z i) h
      simp only [Nat.testBit_and, Nat.zero_testBit] at hb
      have hm : Nat.testBit 65280 i = true := by
        have : i < 16 := by omega
        interval_cases i <;> decide
      rw [hm, Bool.and_true] at hb
      exact hb
  simpa using this

theorem land_lor_zero {e o m : ℕ} (h : Nat.land (Nat.lor e o) m = 0) :
    Nat.land e m = 0 ∧ Nat.land o m = 0 := by
  change (e ||| o) &&& m = 0 at h
  change e &&& m = 0 ∧ o &&& m = 0
  constructor <;> apply Nat.eq_of_testBit_eq <;> intro j <;>
    have hb := congrArg (fun z => Nat.testBit z j) h <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hb ⊢ <;>
    revert hb <;> cases Nat.testBit e j <;> cases Nat.testBit o j <;> cases Nat.testBit m j <;> simp

theorem sub_fit (n : ℕ) (x y : ℕ → ℕ) (hx : Fits 16 n x) (hy : ∀ i < n, y i + 256 ≤ 2^16)
    (hund : packed 16 n y - packed 16 n x = 0)
    (hhi : Nat.land (packed 16 n x - packed 16 n y) (ones 16 n * 65280) = 0) :
    packed 16 n x - packed 16 n y = packed 16 n (fun i => x i - y i) ∧
      ∀ i < n, y i ≤ x i ∧ x i - y i < 256 := by
  have hYX : packed 16 n y ≤ packed 16 n x := Nat.sub_eq_zero_iff_le.mp hund
  have hX : packed 16 n x < 2^(16*n) := packed_bound x hx
  set Z := packed 16 n x - packed 16 n y with hZdef
  have hZ : Z < (2^16)^n := by
    rw [← pow_mul]; exact lt_of_le_of_lt (Nat.sub_le _ _) hX
  have lfit : Fits 16 n (fun i => lane 16 i Z) := fun i _ => Nat.mod_lt _ (Nat.two_pow_pos 16)
  have Zp : Z = packed 16 n (fun i => lane 16 i Z) :=
    extWord (by norm_num) hZ lfit (fun i _ => rfl)
  have hiM : ones 16 n * 65280 = packed 16 n (fun _ => 65280) := constant_eq 16 n 65280 (by norm_num)
  have band := bitwise_eq (w := 16) (n := n) (by norm_num) and rfl (fun i => lane 16 i Z)
    (fun _ => 65280) lfit (fun _ _ => by norm_num)
  rw [← Zp, ← hiM] at band
  have hl : ∀ i < n, lane 16 i Z < 256 := by
    intro i hi
    have h0 : packed 16 n (fun i => Nat.bitwise and (lane 16 i Z) 65280) = 0 := by
      rw [← band]; exact hhi
    have hfit : Fits 16 n (fun i => Nat.bitwise and (lane 16 i Z) 65280) :=
      fun i hi => lt_of_le_of_lt Nat.and_le_left (lfit i hi)
    have hw : lane 16 i (packed 16 n (fun i => Nat.bitwise and (lane 16 i Z) 65280)) =
        Nat.bitwise and (lane 16 i Z) 65280 := lane_word 16 n _ hfit hi
    rw [h0] at hw
    have hz : lane 16 i 0 = 0 := by simp [lane]
    rw [hz] at hw
    exact small_of_hi (lfit i hi) hw.symm
  have hsum : Z + packed 16 n y = packed 16 n x := Nat.sub_add_cancel hYX
  have e1 : packed 16 n (fun i => lane 16 i Z) + packed 16 n y =
      packed 16 n (fun i => lane 16 i Z + y i) := pack_add 16 n _ _
  rw [← Zp, hsum] at e1
  have sfit : Fits 16 n (fun i => lane 16 i Z + y i) := by
    intro i hi
    have := hl i hi; have := hy i hi
    show lane 16 i Z + y i < 2^16
    omega
  have hlane : ∀ i < n, x i = lane 16 i Z + y i := by
    intro i hi
    have a1 := lane_word 16 n x hx hi
    have a2 : lane 16 i (packed 16 n (fun i => lane 16 i Z + y i)) = lane 16 i Z + y i :=
      lane_word 16 n _ sfit hi
    rw [← e1] at a2
    rw [← a1, a2]
  refine ⟨?_, ?_⟩
  · rw [Zp]
    apply same_pack
    intro i hi
    have := hlane i hi
    omega
  · intro i hi
    have := hlane i hi
    have := hl i hi
    omega

/-! ### recombination of the halves -/

theorem nat8_eq (z : ℕ → ℕ) (hz : Fits 8 16384 z) :
    nat8 (packed 16 8192 (fun i => z (2*i))) (packed 16 8192 (fun i => z (2*i+1))) =
      packed 8 16384 z := by
  have hp : packed 8 16384 z = packed 16 8192 (fun i => z (2*i) + z (2*i+1) * 2^8) := pairs 8 8192 z
  rw [hp]
  unfold nat8
  rw [show Nat.add (packed 16 8192 (fun i => z (2*i))) (Nat.shiftLeft (packed 16 8192
      (fun i => z (2*i+1))) 8) = packed 16 8192 (fun i => z (2*i)) +
      packed 16 8192 (fun i => z (2*i+1)) * 2^8 from by
    rw [← Nat.shiftLeft_eq]; rfl, pack_scale, pack_add]

theorem nat16_eq (s : ℕ → ℕ) (hs : Fits 16 16384 s) :
    nat16 (packed 16 8192 (fun i => s (2*i))) (packed 16 8192 (fun i => s (2*i+1))) =
      packed 16 16384 s := by
  have hp : packed 16 16384 s = packed 32 8192 (fun i => s (2*i) + s (2*i+1) * 2^16) :=
    pairs 16 8192 s
  rw [hp]
  have ee : ∀ f : ℕ → ℕ, Fits 16 8192 f → expand 13 16 32 (packed 16 8192 f) = packed 32 8192 f := by
    intro f hf
    exact expand_eq 13 16 32 (by norm_num) (by norm_num) f hf
  unfold nat16
  rw [ee _ (fun i hi => hs _ (by omega)), ee _ (fun i hi => hs _ (by omega))]
  rw [show Nat.add (packed 32 8192 (fun i => s (2*i))) (Nat.shiftLeft (packed 32 8192
      (fun i => s (2*i+1))) 16) = packed 32 8192 (fun i => s (2*i)) +
      packed 32 8192 (fun i => s (2*i+1)) * 2^16 from by
    rw [← Nat.shiftLeft_eq]; rfl, pack_scale, pack_add]

/-! ### the page list -/

theorem nth_cons (x : ℕ) (l r : List ℕ) (k : ℕ) : nth ((x :: l) ++ r) (k+1) = nth (l ++ r) k := rfl

theorem nth_head (x : ℕ) (l r : List ℕ) : nth ((x :: l) ++ r) 0 = x := rfl

theorem nth_mid (f : ℕ → ℕ) (r : ℕ) {k : ℕ} (hk : k < 47) :
    nth ((List.range 47).map f ++ [r]) k = f k := by
  rw [nth_eq, List.getElem?_append_left (by simpa using hk), List.getElem?_map,
    List.getElem?_range hk]
  rfl

theorem nth_last (f : ℕ → ℕ) (r : ℕ) : nth ((List.range 47).map f ++ [r]) 47 = r := by
  rw [nth_eq, List.getElem?_append_right (by simp)]
  simp

theorem nth_map0 (f : ℕ → ℕ) (hf : f 0 = 0) : ∀ (l : List ℕ) (k : ℕ),
    nth (l.map f) k = f (nth l k) := by
  intro l
  induction l with
  | nil => intro k; exact hf.symm
  | cons x l ih =>
    intro k
    cases k with
    | zero => rfl
    | succ k => exact ih k

/-- lane values of coordinate a >= 1: plus part with the bias, minus part -/
def Xp (g : ℕ → ℕ → ℕ) (a j : ℕ) : ℕ := ∑ c ∈ range 48, (if code a c = 1 then g c j else 0) + 128
def Ym (g : ℕ → ℕ → ℕ) (a j : ℕ) : ℕ := ∑ c ∈ range 48, (if code a c = 2 then g c j else 0)

theorem pageOf_zero (rows : ℕ → ℕ) (g : ℕ → ℕ → ℕ) (hg : ∀ c < 48, Fits 8 16384 (g c))
    (hr : ∀ c < 48, rows c = packed 8 16384 (g c)) :
    nth (pageOf rows) 0 = packed 16 16384 (fun j => ∑ c ∈ range 48, g c j) := by
  unfold pageOf
  rw [nth_head]
  rw [sumAll_eq _ (fun c i => g c (2*i)) 48 (fun c hc => by rw [hr c hc]; exact ev_eq _ (hg c hc)),
    sumAll_eq _ (fun c i => g c (2*i+1)) 48 (fun c hc => by rw [hr c hc]; exact od_eq _ (hg c hc))]
  apply nat16_eq (fun j => ∑ c ∈ range 48, g c j)
  intro j hj
  have := sum_cap' g hg hj
  have : (2:ℕ)^16 = 65536 := by norm_num
  show ∑ c ∈ range 48, g c j < 2^16
  omega

theorem pageOf_coord (rows : ℕ → ℕ) (g : ℕ → ℕ → ℕ) (hg : ∀ c < 48, Fits 8 16384 (g c))
    (hr : ∀ c < 48, rows c = packed 8 16384 (g c)) (hres : nth (pageOf rows) 48 = 0) :
    ∀ a, 1 ≤ a → a < 48 →
      nth (pageOf rows) a = packed 8 16384 (fun j => Xp g a j - Ym g a j) ∧
        ∀ j < 16384, Ym g a j ≤ Xp g a j ∧ Xp g a j - Ym g a j < 256 := by
  intro a ha1 ha
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  have hk : k < 47 := by omega
  set E := fun c => ev (rows c) with hE
  set O := fun c => od (rows c) with hO
  have hEp : ∀ c < 48, E c = packed 16 8192 (fun i => g c (2*i)) := fun c hc => by
    simp only [hE]; rw [hr c hc]; exact ev_eq _ (hg c hc)
  have hOp : ∀ c < 48, O c = packed 16 8192 (fun i => g c (2*i+1)) := fun c hc => by
    simp only [hO]; rw [hr c hc]; exact od_eq _ (hg c hc)
  have hbias : bias = packed 16 8192 (fun _ => 128) := constant_eq 16 8192 128 (by norm_num)
  -- the residue
  have hres' := hres
  unfold pageOf at hres'
  rw [nth_cons, nth_last] at hres'
  have hall := List.sum_eq_zero_iff_forall_eq_nat.mp hres'
  have hterm := hall _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
  have hterm' : resid (zc E (k+1)) (zc O (k+1)) = 0 ∧
      under E (k+1) = 0 ∧ under O (k+1) = 0 := by
    change resid (zc E (k+1)) (zc O (k+1)) + (under E (k+1) + under O (k+1)) = 0 at hterm
    omega
  obtain ⟨hr0, hue, huo⟩ := hterm'
  obtain ⟨hhe, hho⟩ := land_lor_zero hr0
  -- one half
  have half : ∀ (R : ℕ → ℕ) (t : ℕ), t < 2 →
      (∀ c < 48, R c = packed 16 8192 (fun i => g c (2*i+t))) →
      under R (k+1) = 0 → Nat.land (zc R (k+1)) hiM = 0 →
      zc R (k+1) = packed 16 8192 (fun i => Xp g (k+1) (2*i+t) - Ym g (k+1) (2*i+t)) ∧
        ∀ i < 8192, Ym g (k+1) (2*i+t) ≤ Xp g (k+1) (2*i+t) ∧
          Xp g (k+1) (2*i+t) - Ym g (k+1) (2*i+t) < 256 := by
    intro R t ht hR hu hz
    have hx : xs R (k+1) = packed 16 8192 (fun i => Xp g (k+1) (2*i+t)) := by
      unfold xs
      rw [sumIf_eq R _ 1 (k+1) 48 hR, hbias,
        show Nat.add (packed 16 8192 fun i => ∑ c ∈ range 48,
          if code (k+1) c = 1 then g c (2*i+t) else 0) (packed 16 8192 fun _ => 128) =
          (packed 16 8192 fun i => ∑ c ∈ range 48,
          if code (k+1) c = 1 then g c (2*i+t) else 0) + (packed 16 8192 fun _ => 128) from rfl,
        pack_add]
      rfl
    have hy : ys R (k+1) = packed 16 8192 (fun i => Ym g (k+1) (2*i+t)) := by
      unfold ys
      rw [sumIf_eq R _ 2 (k+1) 48 hR]
      rfl
    have xfit : Fits 16 8192 (fun i => Xp g (k+1) (2*i+t)) := by
      intro i hi
      have := sum_cap g hg (fun c => code (k+1) c = 1) (j := 2*i+t) (by omega)
      have : (2:ℕ)^16 = 65536 := by norm_num
      simp only [Xp]
      omega
    have yfit : ∀ i < 8192, Ym g (k+1) (2*i+t) + 256 ≤ 2^16 := by
      intro i hi
      have := sum_cap g hg (fun c => code (k+1) c = 2) (j := 2*i+t) (by omega)
      have : (2:ℕ)^16 = 65536 := by norm_num
      simp only [Ym]
      omega
    unfold under at hu
    unfold zc at hz ⊢
    rw [hx, hy] at hu hz ⊢
    exact sub_fit 8192 _ _ xfit yfit hu hz
  obtain ⟨he1, he2⟩ := half E 0 (by norm_num) (fun c hc => by rw [hEp c hc]; rfl) hue hhe
  obtain ⟨ho1, ho2⟩ := half O 1 (by norm_num) hOp huo hho
  have bnd : ∀ j < 16384, Ym g (k+1) j ≤ Xp g (k+1) j ∧ Xp g (k+1) j - Ym g (k+1) j < 256 := by
    intro j hj
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' j
    · exact he2 i (by omega)
    · exact ho2 i (by omega)
  refine ⟨?_, bnd⟩
  unfold pageOf
  rw [nth_cons, nth_mid _ _ hk]
  rw [he1, ho1]
  exact nat8_eq (fun j => Xp g (k+1) j - Ym g (k+1) j) (fun j hj => (bnd j hj).2)

end Ap105FwdPages
end


-- cached transform pages 0 .. 17 (redesign R1)

section
namespace Ap105FwdPages

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg0 : PV 0 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg1 : PV 1 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg2 : PV 2 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg3 : PV 3 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg4 : PV 4 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg5 : PV 5 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg6 : PV 6 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg7 : PV 7 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg8 : PV 8 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg9 : PV 9 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg10 : PV 10 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg11 : PV 11 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg12 : PV 12 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg13 : PV 13 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg14 : PV 14 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg15 : PV 15 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg16 : PV 16 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg17 : PV 17 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

end Ap105FwdPages
end


-- cached transform pages 18 .. 35 (redesign R1)

section
namespace Ap105FwdPages

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg18 : PV 18 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg19 : PV 19 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg20 : PV 20 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg21 : PV 21 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg22 : PV 22 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg23 : PV 23 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg24 : PV 24 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg25 : PV 25 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg26 : PV 26 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg27 : PV 27 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg28 : PV 28 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg29 : PV 29 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg30 : PV 30 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg31 : PV 31 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg32 : PV 32 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg33 : PV 33 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg34 : PV 34 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg35 : PV 35 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

end Ap105FwdPages
end


-- cached transform pages 36 .. 53 (redesign R1)

section
namespace Ap105FwdPages

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg36 : PV 36 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg37 : PV 37 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg38 : PV 38 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg39 : PV 39 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg40 : PV 40 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg41 : PV 41 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg42 : PV 42 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg43 : PV 43 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg44 : PV 44 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg45 : PV 45 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg46 : PV 46 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg47 : PV 47 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg48 : PV 48 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg49 : PV 49 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg50 : PV 50 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg51 : PV 51 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg52 : PV 52 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg53 : PV 53 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

end Ap105FwdPages
end


-- cached transform pages 54 .. 71 (redesign R1)

section
namespace Ap105FwdPages

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg54 : PV 54 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg55 : PV 55 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg56 : PV 56 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg57 : PV 57 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg58 : PV 58 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg59 : PV 59 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg60 : PV 60 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg61 : PV 61 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg62 : PV 62 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg63 : PV 63 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg64 : PV 64 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg65 : PV 65 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg66 : PV 66 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg67 : PV 67 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg68 : PV 68 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg69 : PV 69 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg70 : PV 70 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg71 : PV 71 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

end Ap105FwdPages
end


-- cached transform pages 72 .. 89 (redesign R1)

section
namespace Ap105FwdPages

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg72 : PV 72 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg73 : PV 73 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg74 : PV 74 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg75 : PV 75 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg76 : PV 76 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg77 : PV 77 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg78 : PV 78 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg79 : PV 79 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg80 : PV 80 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg81 : PV 81 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg82 : PV 82 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg83 : PV 83 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg84 : PV 84 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg85 : PV 85 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg86 : PV 86 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg87 : PV 87 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg88 : PV 88 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg89 : PV 89 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

end Ap105FwdPages
end


-- cached transform pages 90 .. 107 (redesign R1)

section
namespace Ap105FwdPages

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg90 : PV 90 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg91 : PV 91 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg92 : PV 92 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg93 : PV 93 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg94 : PV 94 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg95 : PV 95 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg96 : PV 96 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg97 : PV 97 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg98 : PV 98 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg99 : PV 99 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg100 : PV 100 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg101 : PV 101 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg102 : PV 102 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg103 : PV 103 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg104 : PV 104 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg105 : PV 105 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg106 : PV 106 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg107 : PV 107 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

end Ap105FwdPages
end


-- cached transform pages 108 .. 125 (redesign R1)

section
namespace Ap105FwdPages

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg108 : PV 108 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg109 : PV 109 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg110 : PV 110 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg111 : PV 111 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg112 : PV 112 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg113 : PV 113 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg114 : PV 114 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg115 : PV 115 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg116 : PV 116 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg117 : PV 117 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg118 : PV 118 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg119 : PV 119 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg120 : PV 120 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg121 : PV 121 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg122 : PV 122 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg123 : PV 123 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg124 : PV 124 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg125 : PV 125 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

end Ap105FwdPages
end


-- cached transform pages 126 .. 136 (redesign R1)

section
namespace Ap105FwdPages

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg126 : PV 126 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg127 : PV 127 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg128 : PV 128 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg129 : PV 129 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg130 : PV 130 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg131 : PV 131 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg132 : PV 132 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg133 : PV 133 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg134 : PV 134 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg135 : PV 135 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def pg136 : PV 136 := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

end Ap105FwdPages
end


/-!
Sub-module of `Ap105FwdHist` (redesign R1): the selector over the 137 cached transform pages and
the fit residue of every page, read from the cached values.
-/

section
namespace Ap105FwdPages
open Ap105HistBank

noncomputable def asAtP (i : ℕ) (v : PV i) (p : ℕ) : PV p :=
  if h : i = p then h ▸ v else ⟨_, rfl⟩

noncomputable def pageE (p : ℕ) : PV p := (if p < 69 then (if p < 35 then (if p < 18 then (if p < 9 then (if p < 5 then (if p < 3 then (if p < 2 then (if p < 1 then asAtP 0 pg0 p else asAtP 1 pg1 p) else asAtP 2 pg2 p) else (if p < 4 then asAtP 3 pg3 p else asAtP 4 pg4 p)) else (if p < 7 then (if p < 6 then asAtP 5 pg5 p else asAtP 6 pg6 p) else (if p < 8 then asAtP 7 pg7 p else asAtP 8 pg8 p))) else (if p < 14 then (if p < 12 then (if p < 11 then (if p < 10 then asAtP 9 pg9 p else asAtP 10 pg10 p) else asAtP 11 pg11 p) else (if p < 13 then asAtP 12 pg12 p else asAtP 13 pg13 p)) else (if p < 16 then (if p < 15 then asAtP 14 pg14 p else asAtP 15 pg15 p) else (if p < 17 then asAtP 16 pg16 p else asAtP 17 pg17 p)))) else (if p < 27 then (if p < 23 then (if p < 21 then (if p < 20 then (if p < 19 then asAtP 18 pg18 p else asAtP 19 pg19 p) else asAtP 20 pg20 p) else (if p < 22 then asAtP 21 pg21 p else asAtP 22 pg22 p)) else (if p < 25 then (if p < 24 then asAtP 23 pg23 p else asAtP 24 pg24 p) else (if p < 26 then asAtP 25 pg25 p else asAtP 26 pg26 p))) else (if p < 31 then (if p < 29 then (if p < 28 then asAtP 27 pg27 p else asAtP 28 pg28 p) else (if p < 30 then asAtP 29 pg29 p else asAtP 30 pg30 p)) else (if p < 33 then (if p < 32 then asAtP 31 pg31 p else asAtP 32 pg32 p) else (if p < 34 then asAtP 33 pg33 p else asAtP 34 pg34 p))))) else (if p < 52 then (if p < 44 then (if p < 40 then (if p < 38 then (if p < 37 then (if p < 36 then asAtP 35 pg35 p else asAtP 36 pg36 p) else asAtP 37 pg37 p) else (if p < 39 then asAtP 38 pg38 p else asAtP 39 pg39 p)) else (if p < 42 then (if p < 41 then asAtP 40 pg40 p else asAtP 41 pg41 p) else (if p < 43 then asAtP 42 pg42 p else asAtP 43 pg43 p))) else (if p < 48 then (if p < 46 then (if p < 45 then asAtP 44 pg44 p else asAtP 45 pg45 p) else (if p < 47 then asAtP 46 pg46 p else asAtP 47 pg47 p)) else (if p < 50 then (if p < 49 then asAtP 48 pg48 p else asAtP 49 pg49 p) else (if p < 51 then asAtP 50 pg50 p else asAtP 51 pg51 p)))) else (if p < 61 then (if p < 57 then (if p < 55 then (if p < 54 then (if p < 53 then asAtP 52 pg52 p else asAtP 53 pg53 p) else asAtP 54 pg54 p) else (if p < 56 then asAtP 55 pg55 p else asAtP 56 pg56 p)) else (if p < 59 then (if p < 58 then asAtP 57 pg57 p else asAtP 58 pg58 p) else (if p < 60 then asAtP 59 pg59 p else asAtP 60 pg60 p))) else (if p < 65 then (if p < 63 then (if p < 62 then asAtP 61 pg61 p else asAtP 62 pg62 p) else (if p < 64 then asAtP 63 pg63 p else asAtP 64 pg64 p)) else (if p < 67 then (if p < 66 then asAtP 65 pg65 p else asAtP 66 pg66 p) else (if p < 68 then asAtP 67 pg67 p else asAtP 68 pg68 p)))))) else (if p < 103 then (if p < 86 then (if p < 78 then (if p < 74 then (if p < 72 then (if p < 71 then (if p < 70 then asAtP 69 pg69 p else asAtP 70 pg70 p) else asAtP 71 pg71 p) else (if p < 73 then asAtP 72 pg72 p else asAtP 73 pg73 p)) else (if p < 76 then (if p < 75 then asAtP 74 pg74 p else asAtP 75 pg75 p) else (if p < 77 then asAtP 76 pg76 p else asAtP 77 pg77 p))) else (if p < 82 then (if p < 80 then (if p < 79 then asAtP 78 pg78 p else asAtP 79 pg79 p) else (if p < 81 then asAtP 80 pg80 p else asAtP 81 pg81 p)) else (if p < 84 then (if p < 83 then asAtP 82 pg82 p else asAtP 83 pg83 p) else (if p < 85 then asAtP 84 pg84 p else asAtP 85 pg85 p)))) else (if p < 95 then (if p < 91 then (if p < 89 then (if p < 88 then (if p < 87 then asAtP 86 pg86 p else asAtP 87 pg87 p) else asAtP 88 pg88 p) else (if p < 90 then asAtP 89 pg89 p else asAtP 90 pg90 p)) else (if p < 93 then (if p < 92 then asAtP 91 pg91 p else asAtP 92 pg92 p) else (if p < 94 then asAtP 93 pg93 p else asAtP 94 pg94 p))) else (if p < 99 then (if p < 97 then (if p < 96 then asAtP 95 pg95 p else asAtP 96 pg96 p) else (if p < 98 then asAtP 97 pg97 p else asAtP 98 pg98 p)) else (if p < 101 then (if p < 100 then asAtP 99 pg99 p else asAtP 100 pg100 p) else (if p < 102 then asAtP 101 pg101 p else asAtP 102 pg102 p))))) else (if p < 120 then (if p < 112 then (if p < 108 then (if p < 106 then (if p < 105 then (if p < 104 then asAtP 103 pg103 p else asAtP 104 pg104 p) else asAtP 105 pg105 p) else (if p < 107 then asAtP 106 pg106 p else asAtP 107 pg107 p)) else (if p < 110 then (if p < 109 then asAtP 108 pg108 p else asAtP 109 pg109 p) else (if p < 111 then asAtP 110 pg110 p else asAtP 111 pg111 p))) else (if p < 116 then (if p < 114 then (if p < 113 then asAtP 112 pg112 p else asAtP 113 pg113 p) else (if p < 115 then asAtP 114 pg114 p else asAtP 115 pg115 p)) else (if p < 118 then (if p < 117 then asAtP 116 pg116 p else asAtP 117 pg117 p) else (if p < 119 then asAtP 118 pg118 p else asAtP 119 pg119 p)))) else (if p < 129 then (if p < 125 then (if p < 123 then (if p < 122 then (if p < 121 then asAtP 120 pg120 p else asAtP 121 pg121 p) else asAtP 122 pg122 p) else (if p < 124 then asAtP 123 pg123 p else asAtP 124 pg124 p)) else (if p < 127 then (if p < 126 then asAtP 125 pg125 p else asAtP 126 pg126 p) else (if p < 128 then asAtP 127 pg127 p else asAtP 128 pg128 p))) else (if p < 133 then (if p < 131 then (if p < 130 then asAtP 129 pg129 p else asAtP 130 pg130 p) else (if p < 132 then asAtP 131 pg131 p else asAtP 132 pg132 p)) else (if p < 135 then (if p < 134 then asAtP 133 pg133 p else asAtP 134 pg134 p) else (if p < 136 then asAtP 135 pg135 p else asAtP 136 pg136 p)))))))

/-- the fit residue of every cached page is 0 (a lookup in the cached literals) -/
theorem resid_cached : ∀ p < 137, nth (pageE p).val 48 = 0 := by
  decide +kernel

theorem resid_page : ∀ p < 137, nth (page p) 48 = 0 := by
  intro p hp
  have h := resid_cached p hp
  rw [(pageE p).property, nth_map0 (fun x => Nat.xor x 0) rfl] at h
  simpa using h

end Ap105FwdPages
end


/-!
Workstream W1' (redesign R3, task R1): the transform-domain histogram.

`comp1 a` is integer coordinate a of the forward transform of the 48 class words of the
one-atom histogram, written with 30-bit lanes over the n1 = 2242950 histogram bins and biased by
`beta1 a` per lane (0 for the scalar coordinate a = 0, 128 otherwise): lane b is
`Ek 1 a b + beta1 a`, where `Ek k a b = sum_c epsZ a c * count_k(res c, k o + b)`.

Implementation (sub-modules Ap105FwdPagesDefs, Ap105FwdPagesProof, Ap105FwdPages0..7,
Ap105FwdPagesSel):
* 137 cached pages of 16384 bins (the pages of `Ap105HistBank.pageRow8`), each a list of 49
  numbers: coordinate 0 at 16 bits, coordinates 1 .. 47 biased by 128 at 8 bits, and the fit
  residue, which is 0 on every page (`resid_page`, read from the cached literals);
* `comp1 a` (not cached): every page entry widened to 30-bit lanes, the 137 pages joined, shifted
  by 202 lanes (bin o) and cut to n1 lanes, exactly as `Ap105HistBank.classWord`.

The level-one coordinate values are at most 47 in absolute value for a > 0 (1175 for a = 0),
so the 8-bit biased lanes fit; the fit residue decides it.
-/

section
namespace Ap105FwdHist
open Finset Ap105Words Ap105Edges Ap105Spec Ap105ResolvedCoarse Ap105CoordRing
open Ap105BinTransfer (count)
open Ap105HistLanes (packed Fits expand expand_eq same_pack splitWord)
open Ap105HistBank (nth layers layers_eq pageRow8 pageRow8_eq entry count_small res_lt)
open Ap105FwdPages (code page pageE nth_map0 pageOf_zero pageOf_coord resid_page Xp Ym code_eps eps_zero
  sum_cap sum_cap')

/-- signed integer coordinate a of the level-k class counts at absolute bin b -/
noncomputable def EkAbs (k a b : ℕ) : ℤ :=
  ∑ c ∈ range 48, epsZ a c * (count 105 capB logBin k (Ap105Fourier.res c) b : ℤ)

/-- the same at lane b of level k (absolute bin k o + b) -/
noncomputable def Ek (k a b : ℕ) : ℤ := EkAbs k a (k*o + b)

/-- lane bias of the stored level-one coordinates -/
def beta1 (a : ℕ) : ℤ := if a = 0 then 0 else 128

/-- lane width of the cached page entry of coordinate a -/
def pw (a : ℕ) : ℕ := if a = 0 then 16 else 8

/-- the page entry of coordinate a widened to 30-bit lanes -/
noncomputable def pageW (a p : ℕ) : ℕ := expand 14 (pw a) 30 (nth (pageE p).val a)

/-- level-one coordinate a, 30-bit lanes, biased: page join, shift to bin o, cut to n1 lanes -/
noncomputable def comp1 (a : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight (layers 30 16384 (fun p => if p < 137 then pageW a p else 0) 8 0) 6060)
    (Nat.sub (Nat.shiftLeft 1 67288500) 1)

/-- stored lane value at absolute bin j -/
noncomputable def val (a j : ℕ) : ℕ := (EkAbs 1 a j + beta1 a).toNat

theorem eps_split (a : ℕ) (ha : a < 48) (c : ℕ) (hc : c < 48) (v : ℕ) :
    epsZ a c * (v : ℤ) = ((if code a c = 1 then v else 0 : ℕ) : ℤ) -
      ((if code a c = 2 then v else 0 : ℕ) : ℤ) := by
  rw [code_eps a ha c hc]
  split_ifs with h1 h2 <;> simp_all

theorem page_val (a : ℕ) (ha : a < 48) (p : ℕ) (hp : p < 137) :
    nth (page p) a = packed (pw a) 16384 (fun j => val a (473088 + 16384*p + j)) ∧
      ∀ j < 16384, 0 ≤ EkAbs 1 a (473088 + 16384*p + j) + beta1 a ∧
        EkAbs 1 a (473088 + 16384*p + j) + beta1 a < 2^(pw a) := by
  set g : ℕ → ℕ → ℕ := fun c j => count 105 capB logBin 1 (Ap105Fourier.res c) (473088 + 16384*p + j)
    with hgdef
  have hg : ∀ c < 48, Fits 8 16384 (g c) := by
    intro c hc j hj
    have := count_small (Ap105Fourier.res c) (473088 + 16384*p + j) (res_lt c) (by omega) (by omega)
    simpa [hgdef] using this
  have hr : ∀ c < 48, (fun c => pageRow8 entry c p) c = packed 8 16384 (g c) := by
    intro c hc
    dsimp only
    rw [pageRow8_eq entry c p hc hp]
    apply same_pack
    intro j _
    simp only [hgdef]
    congr 1
    omega
  have hE : ∀ j, EkAbs 1 a (473088 + 16384*p + j) = ∑ c ∈ range 48, epsZ a c * (g c j : ℤ) := by
    intro j; rfl
  by_cases ha0 : a = 0
  · subst ha0
    have hpw : pw 0 = 16 := rfl
    have hb : beta1 0 = 0 := rfl
    have hsum : ∀ j, EkAbs 1 0 (473088 + 16384*p + j) = ((∑ c ∈ range 48, g c j : ℕ) : ℤ) := by
      intro j
      rw [hE, Nat.cast_sum]
      apply sum_congr rfl
      intro c hc
      rw [eps_zero c (mem_range.mp hc), one_mul]
    refine ⟨?_, ?_⟩
    · rw [hpw]
      unfold page
      rw [pageOf_zero _ g hg hr]
      apply same_pack
      intro j _
      simp only [val, hsum, hb, add_zero, Int.toNat_natCast]
    · intro j hj
      rw [hsum, hb, hpw]
      have := sum_cap' g hg hj
      constructor
      · omega
      · have : (2:ℤ)^16 = 65536 := by norm_num
        omega
  · have hpw : pw a = 8 := by simp [pw, ha0]
    have hb : beta1 a = 128 := by simp [beta1, ha0]
    have hres : nth (Ap105FwdPages.pageOf (fun c => pageRow8 entry c p)) 48 = 0 := resid_page p hp
    obtain ⟨h1, h2⟩ := pageOf_coord _ g hg hr hres a (by omega) ha
    have hdiff : ∀ j, EkAbs 1 a (473088 + 16384*p + j) + 128 = (Xp g a j : ℤ) - (Ym g a j : ℤ) := by
      intro j
      rw [hE, sum_congr rfl (fun c hc => eps_split a ha c (mem_range.mp hc) (g c j)),
        sum_sub_distrib]
      simp only [Xp, Ym, Nat.cast_add, Nat.cast_sum]
      ring
    refine ⟨?_, ?_⟩
    · rw [hpw]
      unfold page
      rw [h1]
      apply same_pack
      intro j hj
      have := (h2 j hj).1
      simp only [val, hb, hdiff]
      omega
    · intro j hj
      rw [hb, hdiff, hpw]
      have := h2 j hj
      constructor
      · omega
      · have : (2:ℤ)^8 = 256 := by norm_num
        omega

theorem val_lt (a : ℕ) (ha : a < 48) (i : ℕ) (hi : i < 2244608) :
    0 ≤ EkAbs 1 a (473088 + i) + beta1 a ∧ EkAbs 1 a (473088 + i) + beta1 a < 2^(pw a) := by
  have h := (page_val a ha (i / 16384) (by omega)).2 (i % 16384) (Nat.mod_lt _ (by norm_num))
  rwa [show 473088 + 16384 * (i / 16384) + i % 16384 = 473088 + i by omega] at h

theorem pw_le (a : ℕ) : pw a ≤ 30 := by unfold pw; split_ifs <;> norm_num

theorem pageW_eq (a : ℕ) (ha : a < 48) (p : ℕ) (hp : p < 137) :
    pageW a p = packed 30 16384 (fun j => val a (473088 + 16384*p + j)) := by
  have hn : nth (pageE p).val a = nth (page p) a := by
    rw [(pageE p).property, nth_map0 (fun x => Nat.xor x 0) rfl]
    exact Nat.xor_zero _
  unfold pageW
  rw [hn, (page_val a ha p hp).1]
  apply expand_eq 14 (pw a) 30 (by norm_num) (pw_le a)
  intro j hj
  have h := (page_val a ha p hp).2 j (by simpa using hj)
  have h2 : (2:ℤ)^(pw a) = ((2^(pw a) : ℕ) : ℤ) := by push_cast; rfl
  simp only [val]
  omega

theorem comp1_spec : ∀ a < 48,
    comp1 a = word (2^30) n1 (fun b => (Ek 1 a b + beta1 a).toNat) ∧
      ∀ b < n1, 0 ≤ Ek 1 a b + beta1 a ∧ Ek 1 a b + beta1 a < 2^30 := by
  intro a ha
  have hpow : ∀ a, (2:ℤ)^(pw a) ≤ 2^30 := fun a => pow_le_pow_right₀ (by norm_num) (pw_le a)
  let data := fun i => if i < 2244608 then val a (473088 + i) else 0
  have J0 := layers_eq 30 16384 data (fun p => if p < 137 then pageW a p else 0) 8 0 (by
    intro p _ hp
    split_ifs with h
    · rw [pageW_eq a ha p h]
      apply same_pack
      intro b hb
      simp only [data]
      rw [if_pos (by omega)]
      congr 1; ring
    · symm
      apply Finset.sum_eq_zero
      intro i hi
      simp only [data]
      rw [if_neg (by have := Finset.mem_range.mp hi; omega), Nat.zero_mul])
  simp only [Nat.mul_zero, Nat.zero_add] at J0
  rw [show (16384:ℕ)*2^8 = 4194304 by norm_num] at J0
  have fit : Fits 30 4194304 data := by
    intro i hi
    simp only [data]
    split_ifs with h
    · have := val_lt a ha i h
      have := hpow a
      have h2 : (2:ℤ)^30 = ((2^30 : ℕ) : ℤ) := by norm_num
      simp only [val]
      omega
    · exact Nat.two_pow_pos _
  have hw : comp1 a = packed 30 2242950 (fun b => data (202 + b)) := by
    unfold comp1
    rw [J0, show (4194304:ℕ) = 202 + 4194102 by norm_num]
    have s1 := (splitWord 30 202 4194102 data (fun i hi => fit i (by omega))).2
    rw [show 30 * 202 = 6060 by norm_num] at s1
    rw [show Nat.shiftRight (packed 30 (202 + 4194102) data) 6060 =
      packed 30 (202 + 4194102) data >>> 6060 from rfl, s1, Ap105HistTile.mask_mod,
      show (4194102:ℕ) = 2242950 + 1951152 by norm_num]
    have s2 := (splitWord 30 2242950 1951152 (fun j => data (202 + j))
      (fun i hi => fit (202 + i) (by omega))).1
    rw [show 30 * 2242950 = 67288500 by norm_num] at s2
    rw [s2]
  have hlane : ∀ b < n1, data (202 + b) = (Ek 1 a b + beta1 a).toNat := by
    intro b hb
    simp only [data]
    rw [if_pos (by simp only [n1] at hb; omega)]
    have e : 473088 + (202 + b) = 1 * o + b := by show _ = 1 * 473290 + b; omega
    simp only [val, Ek]
    rw [e]
  refine ⟨?_, ?_⟩
  · rw [hw]
    exact same_pack hlane
  · intro b hb
    have h := val_lt a ha (202 + b) (by simp only [n1] at hb; omega)
    have e0 : 473088 + (202 + b) = 1 * o + b := by show _ = 1 * 473290 + b; omega
    have e : Ek 1 a b = EkAbs 1 a (473088 + (202 + b)) := by
      rw [e0]; rfl
    rw [e]
    exact ⟨h.1, lt_of_lt_of_le h.2 (hpow a)⟩

/-- the scalar coordinate is the sum of the class words (used by the scalar chain of W3) -/
theorem comp1_scalar : comp1 0 = ∑ d ∈ range 48, Ap105Hist.P d := by
  have lane : ∀ b, (Ek 1 0 b + beta1 0).toNat =
      ∑ d ∈ range 48, count 105 capB logBin 1 (Ap105Fourier.res d) (o + b) := by
    intro b
    have hb : beta1 0 = 0 := rfl
    have hs : Ek 1 0 b = ((∑ d ∈ range 48,
        count 105 capB logBin 1 (Ap105Fourier.res d) (o + b) : ℕ) : ℤ) := by
      simp only [Ek, EkAbs, Nat.cast_sum, Nat.one_mul]
      apply sum_congr rfl
      intro c hc
      rw [eps_zero c (mem_range.mp hc), one_mul]
    rw [hb, add_zero, hs, Int.toNat_natCast]
  rw [(comp1_spec 0 (by norm_num)).1,
    sum_congr rfl (fun d hd => Ap105Hist.hist_words_correct d (mem_range.mp hd)),
    show (fun b => (Ek 1 0 b + beta1 0).toNat) = (fun b =>
      ∑ d ∈ range 48, count 105 capB logBin 1 (Ap105Fourier.res d) (o + b)) from funext lane]
  unfold word
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro b _
  rw [Finset.sum_mul]

end Ap105FwdHist
end


/-!
Packed words with `w`-bit lanes, and the lane-exactness certificate (sub-module of the count
layer; from fourierprod/FPWords, namespace renamed so that it does not clash with the
`Ap105Words.lane` of the tiles).

* `lane w x i` is lane `i` of `x`.  A polynomial over `ℕ` evaluated at `2^w` has its
  coefficients in the lanes, provided the coefficients up to the lane read are below `2^w`
  (`lane_poly`), also after truncation modulo `2^(w*L)` (`lane_trunc`).
* Even/odd split: `ev2 p` and `od2 p` collect the even and odd coefficients of `p`, so
  `p = expand 2 (ev2 p) + X * expand 2 (od2 p)`; the product rule is `ev2_mul`/`od2_mul`.
* The scalar chain: the even and odd words of the scalar power `S_k = S_(k-1) * S_1` are
  computed with `2w`-bit lanes (`stepU`, `stepV`).  The lanes cannot overflow, because every
  coefficient of `S_(k-1)` below the cut is below `2^w` (certified at the previous level) and the
  coefficient sum of `S_1` is below `2^w`, so every coefficient of `S_k` is below `2^(2w)`.  A mask
  test (`x &&& meven w h = x`) then shows that every lane of level `k` is below `2^w`
  (`level_step`).  The level one words come from the `w`-bit word of `S_1` by one mask and one
  shift (`base_words`).
-/

section
namespace Ap105LaneWords
open Finset Polynomial

/-! ## Lanes -/

/-- Lane `i` of the word `x` with `w`-bit lanes. -/
def lane (w x i : ℕ) : ℕ := x / 2 ^ (w * i) % 2 ^ w

theorem two_pow_step (w a : ℕ) : 2 ^ (w * a) + (2 ^ w - 1) * 2 ^ (w * a) = 2 ^ (w * (a + 1)) := by
  have h1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  rw [Nat.mul_succ, pow_add, Nat.sub_mul, one_mul, mul_comm (2 ^ w)]
  have : 2 ^ (w * a) ≤ 2 ^ (w * a) * 2 ^ w := Nat.le_mul_of_pos_right _ (by positivity)
  omega

theorem low_lt (w : ℕ) (f : ℕ → ℕ) (i : ℕ) (hf : ∀ j < i, f j < 2 ^ w) :
    ∑ j ∈ range i, f j * 2 ^ (w * j) < 2 ^ (w * i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ]
    have h1 := ih (fun j hj => hf j (by omega))
    have h2 : f i ≤ 2 ^ w - 1 := by have := hf i (by omega); omega
    have h3 := Nat.mul_le_mul_right (2 ^ (w * i)) h2
    have h4 := two_pow_step w i
    omega

theorem lane_sum (w : ℕ) (f : ℕ → ℕ) (n i : ℕ) (hi : i < n) (hf : ∀ j ≤ i, f j < 2 ^ w) :
    lane w (∑ j ∈ range n, f j * 2 ^ (w * j)) i = f i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = i + 1 + m := ⟨n - i - 1, by omega⟩
  rw [sum_range_add, sum_range_succ]
  have hlow := low_lt w f i (fun j hj => hf j hj.le)
  set H := ∑ j ∈ range m, f (i + 1 + j) * 2 ^ (w * j)
  have e : ∑ j ∈ range m, f (i + 1 + j) * 2 ^ (w * (i + 1 + j)) =
      2 ^ (w * i) * (2 ^ w * H) := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_add, mul_add, pow_add, pow_add, mul_one]
    ring
  unfold lane
  rw [e, show ∑ j ∈ range i, f j * 2 ^ (w * j) + f i * 2 ^ (w * i) + 2 ^ (w * i) * (2 ^ w * H) =
      ∑ j ∈ range i, f j * 2 ^ (w * j) + 2 ^ (w * i) * (f i + 2 ^ w * H) by ring,
    Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlow, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf i le_rfl)]

/-- Evaluation of a polynomial whose coefficients vanish from `n` on. -/
theorem eval_of_vanish (p : ℕ[X]) (x n : ℕ) (hp : ∀ j, n ≤ j → p.coeff j = 0) :
    p.eval x = ∑ j ∈ range n, p.coeff j * x ^ j := by
  by_cases hd : p.natDegree < n
  · exact eval_eq_sum_range' hd x
  · have h0 : p.leadingCoeff = 0 := hp _ (by omega)
    rw [leadingCoeff_eq_zero] at h0
    subst h0
    simp

theorem eval_word (p : ℕ[X]) (w n : ℕ) (hp : ∀ j, n ≤ j → p.coeff j = 0) :
    p.eval (2 ^ w) = ∑ j ∈ range n, p.coeff j * 2 ^ (w * j) := by
  rw [eval_of_vanish p _ n hp]
  exact sum_congr rfl fun j _ => by rw [pow_mul]

/-- Lanes of an evaluated polynomial are its coefficients, given the coefficients up to the lane
read fit in a lane. -/
theorem lane_poly (p : ℕ[X]) (w i : ℕ) (hp : ∀ j ≤ i, p.coeff j < 2 ^ w) :
    lane w (p.eval (2 ^ w)) i = p.coeff i := by
  have hv : ∀ j, p.natDegree + i + 1 ≤ j → p.coeff j = 0 := fun j hj =>
    coeff_eq_zero_of_natDegree_lt (by omega)
  rw [eval_word p w _ hv]
  exact lane_sum w _ _ i (by omega) hp

theorem lane_trunc (w x L i : ℕ) (hi : i < L) : lane w (x % 2 ^ (w * L)) i = lane w x i := by
  unfold lane
  have e : 2 ^ (w * L) = 2 ^ (w * i) * 2 ^ (w * (L - i)) := by
    rw [← pow_add, ← Nat.mul_add, Nat.add_sub_cancel' hi.le]
  rw [e, Nat.mod_mul_right_div_self]
  apply Nat.mod_mod_of_dvd
  apply Nat.pow_dvd_pow
  have : 1 ≤ L - i := by omega
  calc w = w * 1 := (mul_one w).symm
    _ ≤ w * (L - i) := Nat.mul_le_mul_left _ this

theorem lane_congr (w L x y i : ℕ) (h : x ≡ y [MOD 2 ^ (w * L)]) (hi : i < L) :
    lane w x i = lane w y i := by
  rw [← lane_trunc w x L i hi, ← lane_trunc w y L i hi]
  exact congrArg (fun z => lane w z i) h

/-- A number below `2^(w*h)` is the sum of its lanes. -/
theorem word_expand (w h x : ℕ) (hx : x < 2 ^ (w * h)) :
    x = ∑ j ∈ range h, lane w x j * 2 ^ (w * j) := by
  induction h generalizing x with
  | zero => simp at hx; simp [hx]
  | succ h ih =>
    rw [sum_range_succ']
    have hq : x / 2 ^ w < 2 ^ (w * h) := by
      apply Nat.div_lt_of_lt_mul
      rw [← pow_add]; rwa [show w + w * h = w * (h + 1) by ring]
    have e : ∀ j, lane w x (j + 1) = lane w (x / 2 ^ w) j := by
      intro j; unfold lane
      rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.mul_succ, add_comm (w * j)]
    simp only [e]
    have e2 : ∑ j ∈ range h, lane w (x / 2 ^ w) j * 2 ^ (w * (j + 1)) =
        2 ^ w * ∑ j ∈ range h, lane w (x / 2 ^ w) j * 2 ^ (w * j) := by
      rw [mul_sum]; refine sum_congr rfl fun j _ => ?_
      rw [Nat.mul_succ, pow_add]; ring
    rw [e2, ← ih _ hq]
    unfold lane
    simp only [mul_zero, pow_zero, Nat.div_one, mul_one]
    have := Nat.div_add_mod x (2 ^ w)
    omega

/-! ## Bit masks -/

theorem and_split (K a b c d : ℕ) (ha : a < 2 ^ K) (hc : c < 2 ^ K) :
    (a + 2 ^ K * b) &&& (c + 2 ^ K * d) = (a &&& c) + 2 ^ K * (b &&& d) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [add_comm a, add_comm c, add_comm (a &&& c), Nat.testBit_and,
    Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hc,
    Nat.testBit_two_pow_mul_add _ (Nat.and_lt_two_pow _ hc)]
  split_ifs <;> simp [Nat.testBit_and]

/-- The mask selecting the low `w` bits of every `2w`-bit lane, `h` lanes. -/
def meven (w h : ℕ) : ℕ := ∑ j ∈ range h, (2 ^ w - 1) * 2 ^ (2 * w * j)

theorem and_meven (w : ℕ) (h : ℕ) (a : ℕ → ℕ) (ha : ∀ j < h, a j < 2 ^ (2 * w)) :
    (∑ j ∈ range h, a j * 2 ^ (2 * w * j)) &&& meven w h =
      ∑ j ∈ range h, (a j % 2 ^ w) * 2 ^ (2 * w * j) := by
  induction h generalizing a with
  | zero => simp [meven]
  | succ h ih =>
    have shift : ∀ f : ℕ → ℕ, ∑ j ∈ range (h + 1), f j * 2 ^ (2 * w * j) =
        f 0 + 2 ^ (2 * w) * ∑ j ∈ range h, f (j + 1) * 2 ^ (2 * w * j) := by
      intro f
      rw [sum_range_succ', mul_sum]
      simp only [mul_zero, pow_zero, mul_one]
      rw [add_comm]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [Nat.mul_succ, pow_add]; ring
    have hm : meven w (h + 1) = (2 ^ w - 1) + 2 ^ (2 * w) * meven w h := by
      unfold meven
      exact shift (fun _ => 2 ^ w - 1)
    rw [shift a, shift (fun j => a j % 2 ^ w), hm]
    have h0 : 2 ^ w - 1 < 2 ^ (2 * w) := by
      have : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 1 ≤ 2 ^ w := Nat.one_le_two_pow
      omega
    rw [and_split _ _ _ _ _ (ha 0 (by omega)) h0, Nat.and_two_pow_sub_one_eq_mod,
      ih (fun j => a (j + 1)) (fun j hj => ha (j + 1) (by omega))]

/-- Computable form of the mask (one shift, one division by `2^(2w) - 1`, one product). -/
def mevenC (w h : ℕ) : ℕ := ((1 <<< w) - 1) * (((1 <<< (2 * w * h)) - 1) / ((1 <<< (2 * w)) - 1))

theorem mevenC_eq (w h : ℕ) (hw : 0 < w) : mevenC w h = meven w h := by
  unfold mevenC meven
  simp only [Nat.one_shiftLeft]
  rw [← mul_sum]
  congr 1
  have h2 : 2 ≤ 2 ^ (2 * w) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [show ∑ j ∈ range h, 2 ^ (2 * w * j) = ∑ j ∈ range h, (2 ^ (2 * w)) ^ j from
    sum_congr rfl fun j _ => pow_mul _ _ _, Nat.geomSum_eq h2, ← pow_mul]

/-- A mask test: if `x &&& meven w h = x` then every `2w`-bit lane of `x` is below `2^w`. -/
theorem lanes_small (w h x : ℕ) (hx : x < 2 ^ (2 * w * h)) (hm : x &&& meven w h = x) :
    ∀ j < h, lane (2 * w) x j < 2 ^ w := by
  intro j hj
  have ex := word_expand (2 * w) h x hx
  have hl : ∀ i, lane (2 * w) x i < 2 ^ (2 * w) := fun i => Nat.mod_lt _ (by positivity)
  have e := and_meven w h (fun i => lane (2 * w) x i) (fun i _ => hl i)
  rw [← ex, hm] at e
  have hs : ∀ i, lane (2 * w) x i % 2 ^ w < 2 ^ (2 * w) := fun i =>
    lt_of_le_of_lt (Nat.mod_le _ _) (hl i)
  have l1 := lane_sum (2 * w) (fun i => lane (2 * w) x i % 2 ^ w) h j hj (fun i _ => hs i)
  have l2 := lane_sum (2 * w) (fun i => lane (2 * w) x i) h j hj (fun i _ => hl i)
  rw [← e] at l1
  rw [l1]
  exact Nat.mod_lt _ (by positivity)

/-! ## Even and odd parts of a polynomial -/

/-- Even coefficients: `(ev2 p).coeff j = p.coeff (2 j)`. -/
noncomputable def ev2 (p : ℕ[X]) : ℕ[X] := contract 2 p

/-- Odd coefficients: `(od2 p).coeff j = p.coeff (2 j + 1)`. -/
noncomputable def od2 (p : ℕ[X]) : ℕ[X] := contract 2 (divX p)

theorem ev2_coeff (p : ℕ[X]) (j : ℕ) : (ev2 p).coeff j = p.coeff (2 * j) := by
  rw [ev2, coeff_contract two_ne_zero, mul_comm]

theorem od2_coeff (p : ℕ[X]) (j : ℕ) : (od2 p).coeff j = p.coeff (2 * j + 1) := by
  rw [od2, coeff_contract two_ne_zero, coeff_divX, mul_comm]

theorem od2_eq_ev2_divX (p : ℕ[X]) : od2 p = ev2 (divX p) := rfl

theorem coeff_X_mul_any (q : ℕ[X]) (n : ℕ) :
    (X * q).coeff n = if n = 0 then 0 else q.coeff (n - 1) := by
  rcases n with _ | n
  · simp
  · simp [coeff_X_mul]

theorem split_coeff (a b : ℕ[X]) (n : ℕ) :
    (expand ℕ 2 a + X * expand ℕ 2 b).coeff n =
      if n % 2 = 0 then a.coeff (n / 2) else b.coeff (n / 2) := by
  rw [coeff_add, coeff_X_mul_any, coeff_expand two_pos, coeff_expand two_pos]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have h1 : 2 ∣ 2 * m := dvd_mul_right 2 m
    rw [if_pos h1]
    rcases m with _ | m
    · simp
    · have h2 : ¬ 2 ∣ 2 * (m + 1) - 1 := by omega
      rw [if_neg (by omega), if_neg h2, if_pos (by omega)]
      simp [Nat.mul_div_cancel_left]
  · have h1 : ¬ 2 ∣ 2 * m + 1 := by omega
    rw [if_neg h1, if_neg (by omega), if_pos (by omega), if_neg (by omega)]
    simp only [Nat.add_sub_cancel, zero_add]
    rw [Nat.mul_div_cancel_left _ two_pos]
    congr 1
    omega

theorem decomp (p : ℕ[X]) : p = expand ℕ 2 (ev2 p) + X * expand ℕ 2 (od2 p) := by
  ext n
  rw [split_coeff, ev2_coeff, od2_coeff]
  split_ifs with h <;> congr 1 <;> omega

theorem ev2_split (a b : ℕ[X]) : ev2 (expand ℕ 2 a + X * expand ℕ 2 b) = a := by
  ext j
  rw [ev2_coeff, split_coeff, if_pos (by omega), Nat.mul_div_cancel_left _ two_pos]

theorem od2_split (a b : ℕ[X]) : od2 (expand ℕ 2 a + X * expand ℕ 2 b) = b := by
  ext j
  rw [od2_coeff, split_coeff, if_neg (by omega)]
  congr 1
  omega

theorem mul_split (p q : ℕ[X]) : p * q =
    expand ℕ 2 (ev2 p * ev2 q + X * (od2 p * od2 q)) + X * expand ℕ 2 (ev2 p * od2 q + od2 p * ev2 q) := by
  conv_lhs => rw [decomp p, decomp q]
  simp only [map_add, map_mul, expand_X]
  ring

theorem ev2_mul (p q : ℕ[X]) : ev2 (p * q) = ev2 p * ev2 q + X * (od2 p * od2 q) := by
  rw [mul_split, ev2_split]

theorem od2_mul (p q : ℕ[X]) : od2 (p * q) = ev2 p * od2 q + od2 p * ev2 q := by
  rw [mul_split, od2_split]

/-! ## The level one words -/

theorem regroup (w h : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ range (2 * h), f i * 2 ^ (w * i) =
      ∑ j ∈ range h, (f (2 * j) + 2 ^ w * f (2 * j + 1)) * 2 ^ (2 * w * j) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [show 2 * (h + 1) = 2 * h + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    rw [add_assoc]
    congr 1
    rw [show w * (2 * h + 1) = w * (2 * h) + w by ring, pow_add,
      show 2 * w * h = w * (2 * h) by ring]
    ring

/-- `S &&& meven` is the even word of a polynomial whose coefficients fit in `w` bits. -/
theorem even_word (w h : ℕ) (p : ℕ[X]) (hc : ∀ i, p.coeff i < 2 ^ w)
    (hv : ∀ i, 2 * h ≤ i → p.coeff i = 0) :
    p.eval (2 ^ w) &&& meven w h = (ev2 p).eval (2 ^ (2 * w)) := by
  rw [eval_word p w (2 * h) hv, regroup]
  have hlt : ∀ j < h, p.coeff (2 * j) + 2 ^ w * p.coeff (2 * j + 1) < 2 ^ (2 * w) := by
    intro j _
    have a := hc (2 * j)
    have b := hc (2 * j + 1)
    have : 2 ^ w * p.coeff (2 * j + 1) + 2 ^ w ≤ 2 ^ w * 2 ^ w := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ b
    rw [show 2 ^ (2 * w) = 2 ^ w * 2 ^ w by rw [two_mul, pow_add]]
    omega
  rw [and_meven w h _ hlt, eval_word (ev2 p) (2 * w) h (fun j hj => by rw [ev2_coeff]; exact hv _ (by omega))]
  refine sum_congr rfl fun j _ => ?_
  rw [ev2_coeff, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc _)]

theorem eval_divX (w : ℕ) (p : ℕ[X]) (hc : p.coeff 0 < 2 ^ w) :
    p.eval (2 ^ w) >>> w = (divX p).eval (2 ^ w) := by
  conv_lhs => rw [← divX_mul_X_add p]
  rw [eval_add, eval_mul, eval_X, eval_C, Nat.shiftRight_eq_div_pow, mul_comm,
    Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hc, add_zero]

theorem odd_word (w h : ℕ) (p : ℕ[X]) (hc : ∀ i, p.coeff i < 2 ^ w)
    (hv : ∀ i, 2 * h ≤ i → p.coeff i = 0) :
    (p.eval (2 ^ w) >>> w) &&& meven w h = (od2 p).eval (2 ^ (2 * w)) := by
  rw [eval_divX w p (hc 0), od2_eq_ev2_divX]
  exact even_word w h (divX p) (fun i => by rw [coeff_divX]; exact hc _)
    (fun i hi => by rw [coeff_divX]; exact hv _ (by omega))

/-! ## The scalar chain -/

/-- `u, v` are the even and odd words of `p`, modulo `2^(2 w h)`. -/
def Inv (w h : ℕ) (p : ℕ[X]) (u v : ℕ) : Prop :=
  u ≡ (ev2 p).eval (2 ^ (2 * w)) [MOD 2 ^ (2 * w * h)] ∧
    v ≡ (od2 p).eval (2 ^ (2 * w)) [MOD 2 ^ (2 * w * h)]

theorem Inv.mono {w h h' : ℕ} {p : ℕ[X]} {u v : ℕ} (H : Inv w h p u v) (hh : h' ≤ h) :
    Inv w h' p u v := by
  have d : 2 ^ (2 * w * h') ∣ 2 ^ (2 * w * h) := Nat.pow_dvd_pow 2 (Nat.mul_le_mul_left _ hh)
  exact ⟨Nat.ModEq.of_dvd d H.1, Nat.ModEq.of_dvd d H.2⟩

/-- Truncation by masking. -/
def cut (N x : ℕ) : ℕ := x &&& ((1 <<< N) - 1)

theorem cut_eq (N x : ℕ) : cut N x = x % 2 ^ N := by
  rw [cut, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]

/-- Even word of the next level. -/
def stepU (w h u v u1 v1 : ℕ) : ℕ := cut (2 * w * h) (u * u1 + ((v * v1) <<< (2 * w)))

/-- Odd word of the next level. -/
def stepV (w h u v u1 v1 : ℕ) : ℕ := cut (2 * w * h) (u * v1 + v * u1)

theorem step_inv (w h : ℕ) {p q : ℕ[X]} {u v u1 v1 : ℕ} (hp : Inv w h p u v)
    (hq : Inv w h q u1 v1) : Inv w h (p * q) (stepU w h u v u1 v1) (stepV w h u v u1 v1) := by
  constructor
  · unfold stepU
    rw [cut_eq, ev2_mul, eval_add, eval_mul, eval_mul, eval_mul, eval_X, Nat.shiftLeft_eq]
    refine (Nat.mod_modEq _ _).trans ?_
    have h1 := Nat.ModEq.mul hp.1 hq.1
    have h2 := Nat.ModEq.mul (Nat.ModEq.mul hp.2 hq.2) (Nat.ModEq.refl (2 ^ (2 * w)))
    have := Nat.ModEq.add h1 h2
    rw [show (2 : ℕ) ^ (2 * w) * ((od2 p).eval (2 ^ (2 * w)) * (od2 q).eval (2 ^ (2 * w))) =
      (od2 p).eval (2 ^ (2 * w)) * (od2 q).eval (2 ^ (2 * w)) * 2 ^ (2 * w) by ring]
    exact this
  · unfold stepV
    rw [cut_eq, od2_mul, eval_add, eval_mul, eval_mul]
    refine (Nat.mod_modEq _ _).trans ?_
    exact Nat.ModEq.add (Nat.ModEq.mul hp.1 hq.2) (Nat.ModEq.mul hp.2 hq.1)

theorem coeff_sum_le (q : ℕ[X]) (t : ℕ) : ∑ k ∈ range (t + 1), q.coeff k ≤ q.eval 1 := by
  have hv : ∀ j, q.natDegree + t + 1 ≤ j → q.coeff j = 0 := fun j hj =>
    coeff_eq_zero_of_natDegree_lt (by omega)
  rw [eval_of_vanish q 1 _ hv]
  simp only [one_pow, mul_one]
  exact sum_le_sum_of_subset (range_subset_range.mpr (by omega))

/-- Coefficients of `p * q` fit in `2w` bits when those of `p` up to `t` fit in `w` bits and the
coefficient sum of `q` is below `2^w`. -/
theorem coeff_mul_bound (w : ℕ) (p q : ℕ[X]) (t : ℕ) (hp : ∀ i ≤ t, p.coeff i < 2 ^ w)
    (hq : q.eval 1 < 2 ^ w) : (p * q).coeff t < 2 ^ (2 * w) := by
  rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => q.coeff i * p.coeff j)]
  have b : ∀ k ∈ range t.succ, q.coeff k * p.coeff (t - k) ≤ q.coeff k * (2 ^ w - 1) := by
    intro k _
    exact Nat.mul_le_mul_left _ (by have := hp (t - k) (by omega); omega)
  have s := sum_le_sum b
  rw [← sum_mul] at s
  have s2 := coeff_sum_le q t
  have s3 : (∑ k ∈ range (t + 1), q.coeff k) * (2 ^ w - 1) ≤ (2 ^ w - 1) * (2 ^ w - 1) := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have s4 : (2 ^ w - 1) * (2 ^ w - 1) < 2 ^ (2 * w) := by
    rw [two_mul, pow_add]
    have : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    exact Nat.mul_lt_mul'' (by omega) (by omega)
  exact lt_of_le_of_lt (s.trans s3) s4

theorem lane_ev2 (w h : ℕ) (r : ℕ[X]) (x : ℕ) (hx : x ≡ r.eval (2 ^ (2 * w)) [MOD 2 ^ (2 * w * h)])
    (j : ℕ) (hj : j < h) (hr : ∀ i ≤ j, r.coeff i < 2 ^ (2 * w)) :
    lane (2 * w) x j = r.coeff j := by
  rw [lane_congr (2 * w) h x _ j hx hj]
  exact lane_poly r (2 * w) j hr

/-- One certified level: the next words satisfy the invariant, and if they pass the mask test then
every coefficient of `p * q` below `2h` is below `2^w`. -/
theorem level_step (w h : ℕ) {p q : ℕ[X]} {u v u1 v1 : ℕ}
    (hp : Inv w h p u v) (hq : Inv w h q u1 v1) (bp : ∀ i < 2 * h, p.coeff i < 2 ^ w)
    (bq : q.eval 1 < 2 ^ w)
    (cu : stepU w h u v u1 v1 &&& meven w h = stepU w h u v u1 v1)
    (cv : stepV w h u v u1 v1 &&& meven w h = stepV w h u v u1 v1) :
    Inv w h (p * q) (stepU w h u v u1 v1) (stepV w h u v u1 v1) ∧
      ∀ i < 2 * h, (p * q).coeff i < 2 ^ w := by
  have I := step_inv w h hp hq
  refine ⟨I, ?_⟩
  have big : ∀ t < 2 * h, (p * q).coeff t < 2 ^ (2 * w) := fun t ht =>
    coeff_mul_bound w p q t (fun i hi => bp i (by omega)) bq
  have su : stepU w h u v u1 v1 < 2 ^ (2 * w * h) := by
    unfold stepU; rw [cut_eq]; exact Nat.mod_lt _ (by positivity)
  have sv : stepV w h u v u1 v1 < 2 ^ (2 * w * h) := by
    unfold stepV; rw [cut_eq]; exact Nat.mod_lt _ (by positivity)
  have lu := lanes_small w h _ su cu
  have lv := lanes_small w h _ sv cv
  intro i hi
  rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
  · have hj : j < h := by omega
    have e := lane_ev2 w h (ev2 (p * q)) _ I.1 j hj
      (fun i' hi' => by rw [ev2_coeff]; exact big _ (by omega))
    rw [ev2_coeff] at e
    rw [← e]; exact lu j hj
  · have hj : j < h := by omega
    have e := lane_ev2 w h (od2 (p * q)) _ I.2 j hj
      (fun i' hi' => by rw [od2_coeff]; exact big _ (by omega))
    rw [od2_coeff] at e
    rw [← e]; exact lv j hj

/-- The level one words, exact (hence valid modulo every `2^(2 w h)`). -/
theorem base_words (w h1 h : ℕ) (p : ℕ[X]) (hc : p.eval 1 < 2 ^ w)
    (hv : ∀ i, 2 * h1 ≤ i → p.coeff i = 0) :
    Inv w h p (p.eval (2 ^ w) &&& meven w h1) ((p.eval (2 ^ w) >>> w) &&& meven w h1) := by
  have hc' : ∀ i, p.coeff i < 2 ^ w := fun i =>
    lt_of_le_of_lt ((Finset.single_le_sum (fun k _ => Nat.zero_le _)
      (mem_range.mpr (Nat.lt_succ_self i))).trans (coeff_sum_le p i)) hc
  rw [even_word w h1 p hc' hv, odd_word w h1 p hc' hv]
  exact ⟨Nat.ModEq.refl _, Nat.ModEq.refl _⟩

theorem coeff_lt_of_eval (p : ℕ[X]) (w : ℕ) (hc : p.eval 1 < 2 ^ w) (i : ℕ) : p.coeff i < 2 ^ w :=
  lt_of_le_of_lt ((Finset.single_le_sum (fun k _ => Nat.zero_le _)
    (mem_range.mpr (Nat.lt_succ_self i))).trans (coeff_sum_le p i)) hc

end Ap105LaneWords
end


/-!
Count layer for the group ring engine.

The short-sum bracket of Core (`Ap105Coarse.lower/upper`) is written with
`Ap105BinTransfer.count 105 B logBin k r i`, the number of ordered `k`-tuples of atoms with bin sum
`i` and product congruent to `r` modulo `105`.  Here the class `c < 48` stands for the residue
`res c`, and bins are measured from the first atom bin `b0 = logBin 37 = 473290`.

* `tp B bin k c` is the generating polynomial of the `k`-tuples in class `c`; its coefficients
  are Core's counts (`tp_coeff`), and the group ring product of the class polynomials is the
  polynomial of the concatenated tuples (`tp_add`), so `gpow (tp B bin 1) (k-1) c = tp B bin k c`
  (`gpow_tp`).
* Evaluating at `2^w` (a ring hom) gives the packed words: if the histogram words satisfy
  `P d = (tp capB bin0 1 d).eval (2^w)`, then `gpow P (k-1) c = (tp capB bin0 k c).eval (2^w)`
  (`gpow_word`).
* The scalar polynomial `sp` (no residue condition) is the sum of the class polynomials and
  satisfies `sp (a + b) = sp a * sp b`.

(Sub-module of the count layer; from fourierprod/FPCount.)
-/

section
namespace Ap105CountPoly
open Finset Polynomial Ap105AtomTuples Ap105BinTransfer Ap105Fourier Ap105LaneWords

/-! ## The class of an atom tuple -/

theorem wheel_105 : 105 ∣ Ap105LogShort.wheel := by
  unfold Ap105LogShort.wheel; norm_num

theorem value_coprime {B : ℕ} (a : Atom B) : (value a).Coprime 105 :=
  Nat.Coprime.coprime_dvd_right wheel_105 a.prop.2

theorem product_coprime {B k : ℕ} (t : Tuple B k) : (product t).Coprime 105 := by
  unfold product
  exact Nat.Coprime.prod_left (fun i _ => value_coprime (t i))

/-- Class of a number prime to `105`. -/
def cls (n : ℕ) : ℕ := dl105 (n % 105)

theorem coprime_mod105 {n : ℕ} (h : n.Coprime 105) : (n % 105).Coprime 105 := by
  unfold Nat.Coprime at *
  rw [← Nat.gcd_rec, Nat.gcd_comm, h]

theorem cls_spec {n : ℕ} (hn : n.Coprime 105) : cls n < 48 ∧ res (cls n) = n % 105 :=
  dl105_spec _ (Nat.mod_lt _ (by norm_num)) (coprime_mod105 hn)

theorem gop48_lt : ∀ a < 48, ∀ b < 48, gop48 a b < 48 := by decide +kernel

theorem res_lt (c : ℕ) : res c < 105 := by unfold res; exact Nat.mod_lt _ (by norm_num)

theorem cls_mul {m n : ℕ} (hm : m.Coprime 105) (hn : n.Coprime 105) :
    cls (m * n) = gop48 (cls m) (cls n) := by
  obtain ⟨a1, a2⟩ := cls_spec hm
  obtain ⟨b1, b2⟩ := cls_spec hn
  obtain ⟨c1, c2⟩ := cls_spec (Nat.Coprime.mul_left hm hn)
  apply res_inj _ c1 _ (gop48_lt _ a1 _ b1)
  rw [c2, res_gop _ a1 _ b1, a2, b2, Nat.mul_mod]

theorem cls_eq_iff {n c : ℕ} (hn : n.Coprime 105) (hc : c < 48) :
    cls n = c ↔ n % 105 = res c % 105 := by
  obtain ⟨h1, h2⟩ := cls_spec hn
  rw [Nat.mod_eq_of_lt (res_lt c)]
  constructor
  · intro h; rw [← h2, h]
  · intro h; exact res_inj _ h1 _ hc (h2.trans h)

theorem index_append {B a b : ℕ} (bin : ℕ → ℕ) (u : Tuple B a) (v : Tuple B b) :
    index bin (Fin.append u v) = index bin u + index bin v := by
  simp only [index, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

theorem product_append {B a b : ℕ} (u : Tuple B a) (v : Tuple B b) :
    product (Fin.append u v) = product u * product v := by
  simp only [product, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

/-! ## Generating polynomials -/

/-- Generating polynomial of the `k`-tuples of atoms in class `c`, by bin sum. -/
noncomputable def tp (B : ℕ) (bin : ℕ → ℕ) (k c : ℕ) : ℕ[X] :=
  ∑ t : Tuple B k, if cls (product t) = c then X ^ index bin t else 0

/-- Generating polynomial of all `k`-tuples of atoms (the scalar, residue-free count). -/
noncomputable def sp (B : ℕ) (bin : ℕ → ℕ) (k : ℕ) : ℕ[X] := ∑ t : Tuple B k, X ^ index bin t

theorem tp_add (B : ℕ) (bin : ℕ → ℕ) (a b c : ℕ) (hc : c < 48) :
    tp B bin (a + b) c = ∑ d ∈ range 48, tp B bin a d * tp B bin b (cdiv48 c d) := by
  unfold tp
  rw [← Equiv.sum_comp (Fin.appendEquiv (α := Atom B) a b)
    (fun t : Tuple B (a + b) => (if cls (product t) = c then X ^ index bin t else 0 : ℕ[X])),
    Fintype.sum_prod_type]
  simp only [Finset.sum_mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  change (if cls (product (Fin.append u v)) = c then X ^ index bin (Fin.append u v) else 0) = _
  rw [product_append, index_append, cls_mul (product_coprime u) (product_coprime v), pow_add]
  have hu := (cls_spec (product_coprime u)).1
  have hv := (cls_spec (product_coprime v)).1
  rw [Finset.sum_eq_single (cls (product u))]
  · rw [if_pos rfl]
    by_cases h : gop48 (cls (product u)) (cls (product v)) = c
    · rw [if_pos h, if_pos ((gop48_eq_iff hu hv hc).mp h)]
    · rw [if_neg h, if_neg (fun e => h ((gop48_eq_iff hu hv hc).mpr e)), mul_zero]
  · intro d _ hd
    rw [if_neg (Ne.symm hd), zero_mul]
  · intro h; exact absurd (mem_range.mpr hu) h

theorem sp_add (B : ℕ) (bin : ℕ → ℕ) (a b : ℕ) : sp B bin (a + b) = sp B bin a * sp B bin b := by
  unfold sp
  rw [← Equiv.sum_comp (Fin.appendEquiv (α := Atom B) a b)
    (fun t : Tuple B (a + b) => (X ^ index bin t : ℕ[X])), Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  change X ^ index bin (Fin.append u v) = _
  rw [index_append, pow_add]

theorem sp_eq_sum (B : ℕ) (bin : ℕ → ℕ) (k : ℕ) : sp B bin k = ∑ c ∈ range 48, tp B bin k c := by
  unfold sp tp
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_ite_eq (range 48) (cls (product t)) (fun _ => (X ^ index bin t : ℕ[X])),
    if_pos (mem_range.mpr (cls_spec (product_coprime t)).1)]

theorem tp_coeff (B : ℕ) (bin : ℕ → ℕ) (k c s : ℕ) (hc : c < 48) :
    (tp B bin k c).coeff s = count 105 B bin k (res c) s := by
  rw [count_tuples, tp, finsetSum_coeff]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hiff := cls_eq_iff (product_coprime t) hc
  by_cases h : cls (product t) = c
  · rw [if_pos h, coeff_X_pow]
    by_cases h2 : index bin t = s
    · rw [if_pos h2.symm, if_pos ⟨h2, hiff.mp h⟩]
    · rw [if_neg (Ne.symm h2), if_neg (fun e => h2 e.1)]
  · rw [if_neg h, coeff_zero, if_neg (fun e => h (hiff.mpr e.2))]

theorem sp_coeff (B : ℕ) (bin : ℕ → ℕ) (k s : ℕ) :
    (sp B bin k).coeff s = count 1 B bin k 0 s := by
  rw [count_tuples, sp, finsetSum_coeff]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [coeff_X_pow]
  by_cases h2 : index bin t = s
  · rw [if_pos h2.symm, if_pos ⟨h2, Nat.mod_one _⟩]
  · rw [if_neg (Ne.symm h2), if_neg (fun e => h2 e.1)]

theorem sp_eval_one (B : ℕ) (bin : ℕ → ℕ) : (sp B bin 1).eval 1 ≤ B + 1 := by
  unfold sp
  rw [eval_finsetSum]
  simp only [eval_pow, eval_X, one_pow, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  rw [Fintype.card_fun, Fintype.card_fin, pow_one]
  calc Fintype.card (Atom B) ≤ Fintype.card (Fin (B + 1)) := Fintype.card_subtype_le _
    _ = B + 1 := Fintype.card_fin _

/-! ## Powers in the engine -/

theorem gpow_congr {S : Type} [CommSemiring S] (f g : ℕ → S) (h : ∀ d < 48, f d = g d) (k : ℕ) :
    ∀ c < 48, gpow f k c = gpow g k c := by
  induction k with
  | zero => intro c hc; exact h c hc
  | succ k ih =>
    intro c hc
    show gconv 48 cdiv48 f (gpow f k) c = gconv 48 cdiv48 g (gpow g k) c
    unfold gconv
    exact Finset.sum_congr rfl fun d hd => by
      rw [h d (mem_range.mp hd), ih _ (cdiv48_lt c hc d (mem_range.mp hd))]

theorem gpow_map {S T : Type} [CommSemiring S] [CommSemiring T] (φ : S →+* T) (f : ℕ → S)
    (k : ℕ) : ∀ c, gpow (fun d => φ (f d)) k c = φ (gpow f k c) := by
  induction k with
  | zero => intro c; rfl
  | succ k ih =>
    intro c
    show gconv 48 cdiv48 _ (gpow _ k) c = φ (gconv 48 cdiv48 f (gpow f k) c)
    unfold gconv
    rw [map_sum]
    exact Finset.sum_congr rfl fun d _ => by rw [map_mul, ih]

theorem gpow_tp (B : ℕ) (bin : ℕ → ℕ) (k : ℕ) :
    ∀ c < 48, gpow (tp B bin 1) k c = tp B bin (k + 1) c := by
  induction k with
  | zero => intro c _; rfl
  | succ k ih =>
    intro c hc
    show gconv 48 cdiv48 (tp B bin 1) (gpow (tp B bin 1) k) c = _
    unfold gconv
    rw [show k + 1 + 1 = 1 + (k + 1) by ring, tp_add B bin 1 (k + 1) c hc]
    exact Finset.sum_congr rfl fun d hd => by rw [ih _ (cdiv48_lt c hc d (mem_range.mp hd))]

/-- The engine's group ring power of packed class words is the packed `k`-tuple word. -/
theorem gpow_word (B : ℕ) (bin : ℕ → ℕ) (x : ℕ) (P : ℕ → ℕ)
    (hP : ∀ d < 48, P d = (tp B bin 1 d).eval x) (k c : ℕ) (hk : 1 ≤ k) (hc : c < 48) :
    gpow P (k - 1) c = (tp B bin k c).eval x := by
  have e1 := gpow_congr P (fun d => evalRingHom x (tp B bin 1 d)) hP (k - 1) c hc
  rw [e1, gpow_map (evalRingHom x) (tp B bin 1) (k - 1) c, gpow_tp B bin (k - 1) c hc,
    Nat.sub_add_cancel hk]
  rfl

/-! ## Bins of the atoms -/

theorem atom_ge {B : ℕ} (a : Atom B) : 37 ≤ value a := by
  by_contra h'
  have h : value a < 37 := Nat.lt_of_not_le h'
  have h1 : 1 < value a := a.prop.1
  have hc : (value a).Coprime Ap105LogShort.wheel := a.prop.2
  have key : ∀ n < 37, 1 < n → ¬ n.Coprime 200560490130 := by decide +kernel
  exact key _ h h1 hc

theorem atom_le {B : ℕ} (a : Atom B) : value a ≤ B := Nat.lt_succ_iff.mp a.val.isLt

theorem logBin_mono {m n : ℕ} (hm : 0 < m) (h : m ≤ n) :
    Ap105Edges.logBin m ≤ Ap105Edges.logBin n := by
  unfold Ap105Edges.logBin
  apply Nat.floor_mono
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast h)

set_option maxRecDepth 10000 in
theorem logBin_37 : Ap105Edges.logBin 37 = 473290 :=
  Ap105Registers.bin_of_ok (by decide +kernel) (by decide)

/-- First atom bin. -/
abbrev b0 : ℕ := 473290

/-- Bins measured from the first atom bin. -/
noncomputable def bin0 (m : ℕ) : ℕ := Ap105Edges.logBin m - b0

theorem bin_ge {B : ℕ} (a : Atom B) : b0 ≤ Ap105Edges.logBin (value a) := by
  show 473290 ≤ _
  rw [← logBin_37]; exact logBin_mono (by norm_num) (atom_ge a)

theorem index_shift {B k : ℕ} (t : Tuple B k) :
    index Ap105Edges.logBin t = k * b0 + index bin0 t := by
  unfold index bin0
  have : ∑ i : Fin k, Ap105Edges.logBin (value (t i)) =
      ∑ i : Fin k, (b0 + (Ap105Edges.logBin (value (t i)) - b0)) :=
    Finset.sum_congr rfl fun i _ => (Nat.add_sub_cancel' (bin_ge (t i))).symm
  rw [this, Finset.sum_add_distrib]
  simp

theorem count_shift (q B k r s : ℕ) :
    count q B bin0 k r s = count q B Ap105Edges.logBin k r (k * b0 + s) := by
  rw [count_tuples, count_tuples]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [index_shift t]
  by_cases h : index bin0 t = s
  · simp [h]
  · have : ¬ k * b0 + index bin0 t = k * b0 + s := by omega
    simp [h, this]

/-- Atom bins (shifted) are at most `logBin B - b0`. -/
theorem index_le {B k : ℕ} (t : Tuple B k) :
    index bin0 t ≤ k * (Ap105Edges.logBin B - b0) := by
  unfold index
  calc ∑ i : Fin k, bin0 (value (t i)) ≤ ∑ _i : Fin k, (Ap105Edges.logBin B - b0) :=
        Finset.sum_le_sum fun i _ => Nat.sub_le_sub_right
          (logBin_mono (by have := atom_ge (t i); omega) (atom_le (t i))) _
    _ = k * (Ap105Edges.logBin B - b0) := by simp

theorem tp_vanish (B k c : ℕ) (j : ℕ) (hj : k * (Ap105Edges.logBin B - b0) < j) :
    (tp B bin0 k c).coeff j = 0 := by
  rw [tp, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro t _
  split_ifs
  · rw [coeff_X_pow, if_neg]; have := index_le t; omega
  · rw [coeff_zero]

theorem sp_vanish (B k : ℕ) (j : ℕ) (hj : k * (Ap105Edges.logBin B - b0) < j) :
    (sp B bin0 k).coeff j = 0 := by
  rw [sp, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro t _
  rw [coeff_X_pow, if_neg]; have := index_le t; omega

/-! ## The interface with the histogram words (capB = 1e9, n1 = 2242950 lanes) -/

abbrev capB : ℕ := Ap105ResolvedCoarse.capB

/-- Number of level one lanes: bins `b0 .. logBin capB = 2716239`. -/
abbrev n1 : ℕ := 2242950

theorem capB_top : Ap105Edges.logBin capB = 2716239 := Ap105ResolvedCoarse.logBin_capB

theorem capB_lt (j : ℕ) (hj : n1 ≤ j) : 1 * (Ap105Edges.logBin capB - b0) < j := by
  rw [capB_top]; simp only [b0, n1] at *; omega

/-- The histogram interface: the packed word of class `d` with `w`-bit lanes. -/
def HistWords (w : ℕ) (P : ℕ → ℕ) : Prop :=
  ∀ d < 48, P d = ∑ s ∈ range n1, count 105 capB Ap105Edges.logBin 1 (res d) (b0 + s) * 2 ^ (w * s)

theorem hist_eval {w : ℕ} {P : ℕ → ℕ} (hP : HistWords w P) :
    ∀ d < 48, P d = (tp capB bin0 1 d).eval (2 ^ w) := by
  intro d hd
  rw [hP d hd, eval_word _ w n1 (fun j hj => tp_vanish capB 1 d j (capB_lt j hj))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [tp_coeff _ _ _ _ _ hd, count_shift, one_mul]

/-- The scalar level one word is the sum of the class words. -/
theorem scalar_word {w : ℕ} {P : ℕ → ℕ} (hP : HistWords w P) :
    ∑ d ∈ range 48, P d = (sp capB bin0 1).eval (2 ^ w) := by
  rw [sp_eq_sum, eval_finsetSum]
  exact Finset.sum_congr rfl fun d hd => hist_eval hP d (mem_range.mp hd)

theorem atoms_small : (sp capB bin0 1).eval 1 < 2 ^ 30 :=
  lt_of_le_of_lt (sp_eval_one _ _) (by norm_num [capB, Ap105ResolvedCoarse.capB])

/-! ## Lane exactness -/

/-- Class counts are bounded by the scalar counts. -/
theorem class_le_scalar (k c s : ℕ) (hc : c < 48) :
    (tp capB bin0 k c).coeff s ≤ (sp capB bin0 k).coeff s := by
  rw [tp_coeff _ _ _ _ _ hc, sp_coeff]
  exact Ap105Scalar.count_le_scalar 105 capB bin0 k (res c) s

end Ap105CountPoly
end


/-!
INTERFACE (workstream W2, count layer: pure mathematics, no computation).

The group-ring power of the one-atom class words is the class word of ordered k-tuples, as an
exact identity of natural numbers (evaluation of polynomials at 2^30; no lane condition), and the
scalar (residue-free) analogue. Model: haor's BmorShortParamCount generalised to the 48 classes
of `Ap105Fourier` (use `gop48_eq_iff`, `res_div`, `res_inj`, `dl105_spec`), plus the support
facts: atoms are at least 37 (31-rough, larger than 1), so logBin of an atom lies in
[473290, 2716239] (`logBin 37 = 473290` by `Ap105Registers.bin_of_ok (by decide +kernel)`).
-/

section
namespace Ap105CountLayer
open Finset Ap105Words Ap105Edges Ap105Spec Ap105ResolvedCoarse
open Ap105BinTransfer (count)

/-- untruncated level-k word of residue r (lane b = absolute bin k*o + b, enough lanes for every
nonzero count) -/
noncomputable def fullWord (k r : ℕ) : ℕ :=
  word (2^30) (k*n1) (fun b => count 105 capB logBin k r (k*o+b))

/-- untruncated scalar (q = 1) level-k word -/
noncomputable def scalarWord (k : ℕ) : ℕ :=
  word (2^30) (k*n1) (fun b => count 1 capB logBin k 0 (k*o+b))

/-! ### evaluation of the generating polynomials (sub-module `Ap105CountLayerPoly`) -/

theorem eval_eq_word (p : Polynomial ℕ) (n : ℕ) (hv : ∀ j, n ≤ j → p.coeff j = 0) :
    p.eval (2^30) = word (2^30) n (fun j => p.coeff j) := by
  rw [Ap105LaneWords.eval_of_vanish p _ n hv]
  rfl

theorem span_lt {k j : ℕ} (hk : 1 ≤ k) (hj : k*n1 ≤ j) : k * (logBin capB - 473290) < j := by
  rw [logBin_capB]
  have : k * (2716239 - 473290) < k * n1 := Nat.mul_lt_mul_of_pos_left (by norm_num) (by omega)
  omega

theorem fullWord_eval (k : ℕ) (hk : 1 ≤ k) (c : ℕ) (hc : c < 48) :
    fullWord k (Ap105Fourier.res c) = (Ap105CountPoly.tp capB Ap105CountPoly.bin0 k c).eval (2^30) := by
  rw [eval_eq_word _ (k*n1) (fun j hj => Ap105CountPoly.tp_vanish capB k c j (span_lt hk hj))]
  unfold fullWord
  congr 1
  funext b
  rw [Ap105CountPoly.tp_coeff _ _ _ _ _ hc, Ap105CountPoly.count_shift]

theorem scalarWord_eval (k : ℕ) (hk : 1 ≤ k) :
    scalarWord k = (Ap105CountPoly.sp capB Ap105CountPoly.bin0 k).eval (2^30) := by
  rw [eval_eq_word _ (k*n1) (fun j hj => Ap105CountPoly.sp_vanish capB k j (span_lt hk hj))]
  unfold scalarWord
  congr 1
  funext b
  rw [Ap105CountPoly.sp_coeff, Ap105CountPoly.count_shift]

theorem sp_pow (B : ℕ) (bin : ℕ → ℕ) (k : ℕ) (hk : 1 ≤ k) :
    Ap105CountPoly.sp B bin k = Ap105CountPoly.sp B bin 1 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => rw [pow_one]
  | succ k _ ih => rw [Ap105CountPoly.sp_add, ih, pow_succ]

/-- k-tuple counts live in the bins k*o .. k*o + k*n1 - 1 -/
theorem count_support : ∀ q k r i, 1 ≤ k → count q capB logBin k r i ≠ 0 →
    k*o ≤ i ∧ i < k*o + k*n1 := by
  intro q k r i hk h
  rw [Ap105BinTransfer.count_tuples] at h
  obtain ⟨t, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hi : Ap105AtomTuples.index logBin t = i := by
    by_contra hne
    exact ht (if_neg (fun e => hne e.1))
  have e1 : Ap105AtomTuples.index logBin t = k * 473290 + Ap105AtomTuples.index Ap105CountPoly.bin0 t :=
    Ap105CountPoly.index_shift t
  have e2 : Ap105AtomTuples.index Ap105CountPoly.bin0 t ≤ k * 2242949 := by
    have h2 := Ap105CountPoly.index_le t
    rw [logBin_capB] at h2
    exact h2
  show k * 473290 ≤ i ∧ i < k * 473290 + k * 2242950
  omega

/-- group-ring power of the class words = class words of the k-fold counts -/
theorem count_layer : ∀ k, 1 ≤ k → ∀ c < 48,
    Ap105Fourier.gpow (fun d => fullWord 1 (Ap105Fourier.res d)) (k-1) c =
      fullWord k (Ap105Fourier.res c) := by
  intro k hk c hc
  rw [fullWord_eval k hk c hc]
  exact Ap105CountPoly.gpow_word capB Ap105CountPoly.bin0 (2^30) _
    (fun d hd => fullWord_eval 1 le_rfl d hd) k c hk hc

/-- scalar power -/
theorem scalar_power : ∀ k, 1 ≤ k → scalarWord 1 ^ k = scalarWord k := by
  intro k hk
  rw [scalarWord_eval k hk, scalarWord_eval 1 le_rfl, sp_pow _ _ k hk, Polynomial.eval_pow]

/-- the scalar count is the sum of the 48 class counts -/
theorem scalar_split : ∀ k i, 1 ≤ k →
    count 1 capB logBin k 0 i = ∑ c ∈ range 48, count 105 capB logBin k (Ap105Fourier.res c) i := by
  intro k i _
  rw [← Ap105CountPoly.sp_coeff, Ap105CountPoly.sp_eq_sum, Polynomial.finsetSum_coeff]
  exact Finset.sum_congr rfl fun c hc => Ap105CountPoly.tp_coeff _ _ _ _ _ (mem_range.mp hc)

end Ap105CountLayer
end


/-!
Sub-module of `Ap105Lanes`: the scalar exactness chain (from fourierprod/FPChain and
fourierprod/gen/chaingen.py, rebased on the dev chain).

The scalar polynomial `S_k = sp capB bin0 k` satisfies `S_k = S_(k-1) * S_1`, and the coefficient
sum of `S_1` (the number of atoms) is below `2^30`.  The even and odd coefficient words of `S_k`
are computed with 60-bit lanes (`stepU`, `stepV`, cached level by level from the histogram words);
one mask test per word shows that every lane is below `2^30`, which certifies the next level.
Generated by gen/w24/chaingen.py (J = 4063013).
-/

section
namespace Ap105LanesChain
open Finset Polynomial Ap105AtomTuples Ap105BinTransfer Ap105Fourier Ap105LaneWords Ap105CountPoly

/-! ## The certificate, instantiated -/

theorem S_succ (k : ℕ) : sp capB bin0 (k + 1) = sp capB bin0 k * sp capB bin0 1 := sp_add capB bin0 k 1

theorem S1_vanish (h1 : ℕ) (hh : n1 ≤ 2 * h1) : ∀ i, 2 * h1 ≤ i → (sp capB bin0 1).coeff i = 0 :=
  fun i hi => sp_vanish capB 1 i (capB_lt i (by omega))

/-- Level one words of the scalar chain, from the sum of the class words. -/
theorem chain_base (P : ℕ → ℕ) (hP : HistWords 30 P) (h1 h : ℕ) (hh : n1 ≤ 2 * h1) :
    Inv 30 h (sp capB bin0 1) ((∑ d ∈ range 48, P d) &&& meven 30 h1)
      (((∑ d ∈ range 48, P d) >>> 30) &&& meven 30 h1) := by
  rw [scalar_word hP]
  exact base_words 30 h1 h (sp capB bin0 1) atoms_small (S1_vanish h1 hh)

theorem S1_bound : ∀ i, (sp capB bin0 1).coeff i < 2 ^ 30 := coeff_lt_of_eval (sp capB bin0 1) 30 atoms_small

/-- The certified scalar chain: if every level passes the mask test, every scalar count of level
`k ≤ 8` below lane `2 h k` is below `2^30`. -/
theorem chain_cert (P : ℕ → ℕ) (hP : HistWords 30 P) (h : ℕ → ℕ) (hh1 : n1 ≤ 2 * h 1)
    (hmono : ∀ k, 2 ≤ k → k < 8 → h (k + 1) ≤ h k) (U V : ℕ → ℕ)
    (hU1 : U 1 = (∑ d ∈ range 48, P d) &&& mevenC 30 (h 1))
    (hV1 : V 1 = ((∑ d ∈ range 48, P d) >>> 30) &&& mevenC 30 (h 1))
    (hU : ∀ k, 1 ≤ k → k < 8 → U (k + 1) = stepU 30 (h (k + 1)) (U k) (V k) (U 1) (V 1))
    (hV : ∀ k, 1 ≤ k → k < 8 → V (k + 1) = stepV 30 (h (k + 1)) (U k) (V k) (U 1) (V 1))
    (cU : ∀ k, 2 ≤ k → k ≤ 8 → U k &&& mevenC 30 (h k) = U k)
    (cV : ∀ k, 2 ≤ k → k ≤ 8 → V k &&& mevenC 30 (h k) = V k) :
    ∀ k, 2 ≤ k → k ≤ 8 → Inv 30 (h k) (sp capB bin0 k) (U k) (V k) ∧
      ∀ i < 2 * h k, (sp capB bin0 k).coeff i < 2 ^ 30 := by
  have m : ∀ x, mevenC 30 x = meven 30 x := fun x => mevenC_eq 30 x (by norm_num)
  have base : ∀ x, Inv 30 x (sp capB bin0 1) (U 1) (V 1) := fun x => by
    rw [hU1, hV1, m]; exact chain_base P hP (h 1) x hh1
  intro k hk2 hk8
  induction k, hk2 using Nat.le_induction with
  | base =>
    have hU2 : U 2 = stepU 30 (h 2) (U 1) (V 1) (U 1) (V 1) := hU 1 le_rfl (by norm_num)
    have hV2 : V 2 = stepV 30 (h 2) (U 1) (V 1) (U 1) (V 1) := hV 1 le_rfl (by norm_num)
    have cu := cU 2 le_rfl (by norm_num)
    have cv := cV 2 le_rfl (by norm_num)
    rw [hU2, m] at cu
    rw [hV2, m] at cv
    rw [hU2, hV2, show sp capB bin0 2 = sp capB bin0 1 * sp capB bin0 1 from sp_add capB bin0 1 1]
    exact level_step 30 (h 2) (base _) (base _) (fun i _ => S1_bound i) atoms_small cu cv
  | succ k hk ih =>
    have ih' := ih (by omega)
    have hm := hmono k hk (by omega)
    have cu := cU (k + 1) (by omega) hk8
    have cv := cV (k + 1) (by omega) hk8
    rw [hU k (by omega) (by omega), m] at cu
    rw [hV k (by omega) (by omega), m] at cv
    rw [hU k (by omega) (by omega), hV k (by omega) (by omega), S_succ]
    exact level_step 30 (h (k + 1)) (ih'.1.mono hm) (base _) (fun i hi => ih'.2 i (by omega))
      atoms_small cu cv

/-- The histogram interface in the form of the certificate. -/
theorem hist_words : HistWords 30 Ap105Hist.P := by
  intro d hd
  rw [Ap105Hist.hist_words_correct d hd]
  unfold Ap105Words.word
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← pow_mul]

/-! ## The 29-bit mask test (redesign R3, `lanes_exact29`) -/

/-- the low `b` bits of every `W`-bit lane, `h` lanes -/
def mB (W b h : ℕ) : ℕ := ∑ j ∈ range h, (2 ^ b - 1) * 2 ^ (W * j)

/-- computable form of `mB` (one shift, one division, one product) -/
def mBC (W b h : ℕ) : ℕ := ((1 <<< b) - 1) * (((1 <<< (W * h)) - 1) / ((1 <<< W) - 1))

theorem mBC_eq (W b h : ℕ) (hW : 0 < W) : mBC W b h = mB W b h := by
  unfold mBC mB
  simp only [Nat.one_shiftLeft]
  rw [← mul_sum]
  congr 1
  have h2 : 2 ≤ 2 ^ W := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
  rw [show ∑ j ∈ range h, 2 ^ (W * j) = ∑ j ∈ range h, (2 ^ W) ^ j from
    sum_congr rfl fun j _ => pow_mul _ _ _, Nat.geomSum_eq h2, ← pow_mul]

theorem and_mB (W b h : ℕ) (hb : b ≤ W) (a : ℕ → ℕ) (ha : ∀ j < h, a j < 2 ^ W) :
    (∑ j ∈ range h, a j * 2 ^ (W * j)) &&& mB W b h = ∑ j ∈ range h, (a j % 2 ^ b) * 2 ^ (W * j) := by
  induction h generalizing a with
  | zero => simp [mB]
  | succ h ih =>
    have shift : ∀ f : ℕ → ℕ, ∑ j ∈ range (h + 1), f j * 2 ^ (W * j) =
        f 0 + 2 ^ W * ∑ j ∈ range h, f (j + 1) * 2 ^ (W * j) := by
      intro f
      rw [sum_range_succ', mul_sum]
      simp only [mul_zero, pow_zero, mul_one]
      rw [add_comm]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [Nat.mul_succ, pow_add]; ring
    have hm : mB W b (h + 1) = (2 ^ b - 1) + 2 ^ W * mB W b h := by
      unfold mB
      exact shift (fun _ => 2 ^ b - 1)
    rw [shift a, shift (fun j => a j % 2 ^ b), hm]
    have h0 : 2 ^ b - 1 < 2 ^ W := by
      have : 2 ^ b ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hb
      have : 1 ≤ 2 ^ b := Nat.one_le_two_pow
      omega
    rw [and_split _ _ _ _ _ (ha 0 (by omega)) h0, Nat.and_two_pow_sub_one_eq_mod,
      ih (fun j => a (j + 1)) (fun j hj => ha (j + 1) (by omega))]

/-- the mask test: if `x &&& mB W b h = x` then every `W`-bit lane of `x` is below `2^b` -/
theorem lanesB (W b h x : ℕ) (hb : b ≤ W) (hm : x &&& mB W b h = x) :
    ∀ j < h, lane W x j < 2 ^ b := by
  intro j hj
  have hmb : mB W b h < 2 ^ (W * h) := by
    unfold mB
    have : 2 ^ b ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hb
    have : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    exact low_lt W (fun _ => 2 ^ b - 1) h (fun _ _ => by omega)
  have hx : x < 2 ^ (W * h) := lt_of_le_of_lt (hm ▸ Nat.and_le_right) hmb
  have ex := word_expand W h x hx
  have hl : ∀ i, lane W x i < 2 ^ W := fun i => Nat.mod_lt _ (by positivity)
  have e := and_mB W b h hb (fun i => lane W x i) (fun i _ => hl i)
  rw [← ex, hm] at e
  have hs : ∀ i, lane W x i % 2 ^ b < 2 ^ W := fun i =>
    lt_of_le_of_lt (Nat.mod_le _ _) (hl i)
  have l1 := lane_sum W (fun i => lane W x i % 2 ^ b) h j hj (fun i _ => hs i)
  rw [← e] at l1
  rw [l1]
  exact Nat.mod_lt _ (by positivity)

/-- the 29-bit mask of `h` lanes of 60 bits (computable form) -/
def m29C (h : ℕ) : ℕ := mBC 60 29 h

/-- the invariant plus the 29-bit mask tests bound the coefficients below `2^29` -/
theorem inv_bound29 (h : ℕ) (p : ℕ[X]) (u v : ℕ) (I : Inv 30 h p u v)
    (bp : ∀ i < 2 * h, p.coeff i < 2 ^ 30) (cu : u &&& m29C h = u) (cv : v &&& m29C h = v) :
    ∀ i < 2 * h, p.coeff i < 2 ^ 29 := by
  have m : m29C h = mB 60 29 h := mBC_eq 60 29 h (by norm_num)
  rw [m] at cu cv
  have lu : ∀ j < h, lane (2 * 30) u j < 2 ^ 29 := lanesB 60 29 h u (by norm_num) cu
  have lv : ∀ j < h, lane (2 * 30) v j < 2 ^ 29 := lanesB 60 29 h v (by norm_num) cv
  have b60 : ∀ i < 2 * h, p.coeff i < 2 ^ (2 * 30) := fun i hi =>
    lt_of_lt_of_le (bp i hi) (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  intro i hi
  rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
  · have hj : j < h := by omega
    have e := lane_ev2 30 h (ev2 p) u I.1 j hj
      (fun i' hi' => by rw [ev2_coeff]; exact b60 _ (by omega))
    rw [ev2_coeff] at e
    rw [← e]; exact lu j hj
  · have hj : j < h := by omega
    have e := lane_ev2 30 h (od2 p) v I.2 j hj
      (fun i' hi' => by rw [od2_coeff]; exact b60 _ (by omega))
    rw [od2_coeff] at e
    rw [← e]; exact lv j hj

/-- lanes of 60 bits per level: level one covers the 2242950 histogram lanes, level k >= 2 covers
len k = J + 1 - k o lanes, J = 4063013 -/
def hk : ℕ → ℕ
  | 1 => 1121475
  | 2 => 1558217
  | 3 => 1321572
  | 4 => 1084927
  | 5 => 848282
  | 6 => 611637
  | 7 => 374992
  | 8 => 138347
  | _ => 0

/-- scalar level one word (30-bit lanes): the scalar transform coordinate of the histogram
(redesign R3: read from the transform pages, no class word is evaluated) -/
noncomputable def Ssum : ℕ := Ap105FwdHist.comp1 0

/-- even word of level one -/
noncomputable def U1 : ℕ := Ssum &&& mevenC 30 1121475

/-- odd word of level one -/
noncomputable def V1 : ℕ := (Ssum >>> 30) &&& mevenC 30 1121475

noncomputable def U2 : ℕ := stepU 30 1558217 U1 V1 U1 V1

noncomputable def V2 : ℕ := stepV 30 1558217 U1 V1 U1 V1

noncomputable def U3 : ℕ := stepU 30 1321572 U2 V2 U1 V1

noncomputable def V3 : ℕ := stepV 30 1321572 U2 V2 U1 V1

noncomputable def U4 : ℕ := stepU 30 1084927 U3 V3 U1 V1

noncomputable def V4 : ℕ := stepV 30 1084927 U3 V3 U1 V1

noncomputable def U5 : ℕ := stepU 30 848282 U4 V4 U1 V1

noncomputable def V5 : ℕ := stepV 30 848282 U4 V4 U1 V1

noncomputable def U6 : ℕ := stepU 30 611637 U5 V5 U1 V1

noncomputable def V6 : ℕ := stepV 30 611637 U5 V5 U1 V1

noncomputable def U7 : ℕ := stepU 30 374992 U6 V6 U1 V1

noncomputable def V7 : ℕ := stepV 30 374992 U6 V6 U1 V1

noncomputable def U8 : ℕ := stepU 30 138347 U7 V7 U1 V1

noncomputable def V8 : ℕ := stepV 30 138347 U7 V7 U1 V1

-- The mask tests in one kernel evaluation (each level is computed once): the 14 tests at 30 bits
-- of the chain certificate, and the 29-bit tests of the 16 level words (`lanes_exact29`), each
-- 29-bit test next to the 30-bit test of the same word (in this order the decision takes 9 s and
-- 2.3 GB; with all 29-bit tests after the 30-bit ones it took 48 s). A noncomputable PLift
-- definition, so that the decision is checked on its own (WORK3 rule 7').
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def masksD : PLift (
    U1 &&& m29C 1121475 = U1 ∧ V1 &&& m29C 1121475 = V1 ∧
    U2 &&& mevenC 30 1558217 = U2 ∧ U2 &&& m29C 1558217 = U2 ∧
    V2 &&& mevenC 30 1558217 = V2 ∧ V2 &&& m29C 1558217 = V2 ∧
    U3 &&& mevenC 30 1321572 = U3 ∧ U3 &&& m29C 1321572 = U3 ∧
    V3 &&& mevenC 30 1321572 = V3 ∧ V3 &&& m29C 1321572 = V3 ∧
    U4 &&& mevenC 30 1084927 = U4 ∧ U4 &&& m29C 1084927 = U4 ∧
    V4 &&& mevenC 30 1084927 = V4 ∧ V4 &&& m29C 1084927 = V4 ∧
    U5 &&& mevenC 30 848282 = U5 ∧ U5 &&& m29C 848282 = U5 ∧
    V5 &&& mevenC 30 848282 = V5 ∧ V5 &&& m29C 848282 = V5 ∧
    U6 &&& mevenC 30 611637 = U6 ∧ U6 &&& m29C 611637 = U6 ∧
    V6 &&& mevenC 30 611637 = V6 ∧ V6 &&& m29C 611637 = V6 ∧
    U7 &&& mevenC 30 374992 = U7 ∧ U7 &&& m29C 374992 = U7 ∧
    V7 &&& mevenC 30 374992 = V7 ∧ V7 &&& m29C 374992 = V7 ∧
    U8 &&& mevenC 30 138347 = U8 ∧ U8 &&& m29C 138347 = U8 ∧
    V8 &&& mevenC 30 138347 = V8 ∧ V8 &&& m29C 138347 = V8) := ⟨by decide +kernel⟩

theorem masks :
    U2 &&& mevenC 30 1558217 = U2 ∧ V2 &&& mevenC 30 1558217 = V2 ∧
    U3 &&& mevenC 30 1321572 = U3 ∧ V3 &&& mevenC 30 1321572 = V3 ∧
    U4 &&& mevenC 30 1084927 = U4 ∧ V4 &&& mevenC 30 1084927 = V4 ∧
    U5 &&& mevenC 30 848282 = U5 ∧ V5 &&& mevenC 30 848282 = V5 ∧
    U6 &&& mevenC 30 611637 = U6 ∧ V6 &&& mevenC 30 611637 = V6 ∧
    U7 &&& mevenC 30 374992 = U7 ∧ V7 &&& mevenC 30 374992 = V7 ∧
    U8 &&& mevenC 30 138347 = U8 ∧ V8 &&& mevenC 30 138347 = V8 := by
  obtain ⟨h⟩ := masksD
  obtain ⟨-, -, u2, -, v2, -, u3, -, v3, -, u4, -, v4, -, u5, -, v5, -, u6, -, v6, -, u7, -, v7, -,
    u8, -, v8, -⟩ := h
  exact ⟨u2, v2, u3, v3, u4, v4, u5, v5, u6, v6, u7, v7, u8, v8⟩

theorem cU2 : U2 &&& mevenC 30 1558217 = U2 := masks.1
theorem cV2 : V2 &&& mevenC 30 1558217 = V2 := masks.2.1

theorem cU3 : U3 &&& mevenC 30 1321572 = U3 := masks.2.2.1
theorem cV3 : V3 &&& mevenC 30 1321572 = V3 := masks.2.2.2.1

theorem cU4 : U4 &&& mevenC 30 1084927 = U4 := masks.2.2.2.2.1
theorem cV4 : V4 &&& mevenC 30 1084927 = V4 := masks.2.2.2.2.2.1

theorem cU5 : U5 &&& mevenC 30 848282 = U5 := masks.2.2.2.2.2.2.1
theorem cV5 : V5 &&& mevenC 30 848282 = V5 := masks.2.2.2.2.2.2.2.1

theorem cU6 : U6 &&& mevenC 30 611637 = U6 := masks.2.2.2.2.2.2.2.2.1
theorem cV6 : V6 &&& mevenC 30 611637 = V6 := masks.2.2.2.2.2.2.2.2.2.1

theorem cU7 : U7 &&& mevenC 30 374992 = U7 := masks.2.2.2.2.2.2.2.2.2.2.1
theorem cV7 : V7 &&& mevenC 30 374992 = V7 := masks.2.2.2.2.2.2.2.2.2.2.2.1

theorem cU8 : U8 &&& mevenC 30 138347 = U8 := masks.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem cV8 : V8 &&& mevenC 30 138347 = V8 := masks.2.2.2.2.2.2.2.2.2.2.2.2.2

-- The level words as functions of the level. Written with `Nat.casesOn` (not a match on
-- literals): the kernel then reduces `UT 2` to `U2` without unfolding the other side of a
-- definitional check, which would evaluate the level words again (about 9 s per check).
noncomputable def UT (k : ℕ) : ℕ :=
  Nat.casesOn (motive := fun _ => ℕ) k 0 fun k =>
  Nat.casesOn (motive := fun _ => ℕ) k U1 fun k =>
  Nat.casesOn (motive := fun _ => ℕ) k U2 fun k =>
  Nat.casesOn (motive := fun _ => ℕ) k U3 fun k =>
  Nat.casesOn (motive := fun _ => ℕ) k U4 fun k =>
  Nat.casesOn (motive := fun _ => ℕ) k U5 fun k =>
  Nat.casesOn (motive := fun _ => ℕ) k U6 fun k =>
  Nat.casesOn (motive := fun _ => ℕ) k U7 fun k =>
  Nat.casesOn (motive := fun _ => ℕ) k U8 fun _ =>
  0

noncomputable def VT (k : ℕ) : ℕ :=
  Nat.casesOn (motive := fun _ => ℕ) k 0 fun k =>
  Nat.casesOn (motive := fun _ => ℕ) k V1 fun k =>
  Nat.casesOn (motive := fun _ => ℕ) k V2 fun k =>
  Nat.casesOn (motive := fun _ => ℕ) k V3 fun k =>
  Nat.casesOn (motive := fun _ => ℕ) k V4 fun k =>
  Nat.casesOn (motive := fun _ => ℕ) k V5 fun k =>
  Nat.casesOn (motive := fun _ => ℕ) k V6 fun k =>
  Nat.casesOn (motive := fun _ => ℕ) k V7 fun k =>
  Nat.casesOn (motive := fun _ => ℕ) k V8 fun _ =>
  0

/-- the 29-bit tests, as a function of the level -/
theorem masks29 : ∀ k, 1 ≤ k → k ≤ 8 →
    UT k &&& m29C (hk k) = UT k ∧ VT k &&& m29C (hk k) = VT k := by
  obtain ⟨h⟩ := masksD
  obtain ⟨a1, b1, -, a2, -, b2, -, a3, -, b3, -, a4, -, b4, -, a5, -, b5, -, a6, -, b6, -, a7, -, b7,
    -, a8, -, b8⟩ := h
  intro k hk1 hk8
  interval_cases k
  · rw [show UT 1 = U1 from rfl, show VT 1 = V1 from rfl, show hk 1 = 1121475 from rfl]
    exact ⟨a1, b1⟩
  · rw [show UT 2 = U2 from rfl, show VT 2 = V2 from rfl, show hk 2 = 1558217 from rfl]
    exact ⟨a2, b2⟩
  · rw [show UT 3 = U3 from rfl, show VT 3 = V3 from rfl, show hk 3 = 1321572 from rfl]
    exact ⟨a3, b3⟩
  · rw [show UT 4 = U4 from rfl, show VT 4 = V4 from rfl, show hk 4 = 1084927 from rfl]
    exact ⟨a4, b4⟩
  · rw [show UT 5 = U5 from rfl, show VT 5 = V5 from rfl, show hk 5 = 848282 from rfl]
    exact ⟨a5, b5⟩
  · rw [show UT 6 = U6 from rfl, show VT 6 = V6 from rfl, show hk 6 = 611637 from rfl]
    exact ⟨a6, b6⟩
  · rw [show UT 7 = U7 from rfl, show VT 7 = V7 from rfl, show hk 7 = 374992 from rfl]
    exact ⟨a7, b7⟩
  · rw [show UT 8 = U8 from rfl, show VT 8 = V8 from rfl, show hk 8 = 138347 from rfl]
    exact ⟨a8, b8⟩

theorem sum48 : Ssum = ∑ d ∈ range 48, Ap105Hist.P d := Ap105FwdHist.comp1_scalar

/-- The certified chain: invariant and lane exactness of every scalar level `2 <= k <= 8`. -/
theorem chain_full : ∀ k, 2 ≤ k → k ≤ 8 → Inv 30 (hk k) (sp capB bin0 k) (UT k) (VT k) ∧
    ∀ i < 2 * hk k, (sp capB bin0 k).coeff i < 2 ^ 30 := by
  intro k hk2 hk8
  refine chain_cert Ap105Hist.P hist_words hk (by decide) ?_ UT VT ?_ ?_ ?_ ?_ ?_ ?_ k hk2 hk8
  · intro j h1 h2
    match j, h1, h2 with
    | 2, _, _ => decide
    | 3, _, _ => decide
    | 4, _, _ => decide
    | 5, _, _ => decide
    | 6, _, _ => decide
    | 7, _, _ => decide
    | 0, h, _ => exact absurd h (by norm_num)
    | 1, h, _ => exact absurd h (by norm_num)
    | _ + 8, _, h => exact absurd h (by omega)
  · rw [show UT 1 = U1 from rfl, show hk 1 = 1121475 from rfl, U1, sum48]
  · rw [show VT 1 = V1 from rfl, show hk 1 = 1121475 from rfl, V1, sum48]
  · intro j h1 h2
    match j, h1, h2 with
    | 1, _, _ => rfl
    | 2, _, _ => rfl
    | 3, _, _ => rfl
    | 4, _, _ => rfl
    | 5, _, _ => rfl
    | 6, _, _ => rfl
    | 7, _, _ => rfl
    | 0, h, _ => exact absurd h (by norm_num)
    | _ + 8, _, h => exact absurd h (by omega)
  · intro j h1 h2
    match j, h1, h2 with
    | 1, _, _ => rfl
    | 2, _, _ => rfl
    | 3, _, _ => rfl
    | 4, _, _ => rfl
    | 5, _, _ => rfl
    | 6, _, _ => rfl
    | 7, _, _ => rfl
    | 0, h, _ => exact absurd h (by norm_num)
    | _ + 8, _, h => exact absurd h (by omega)
  · intro j h1 h2
    match j, h1, h2 with
    | 2, _, _ => rw [show UT 2 = U2 from rfl, show hk 2 = 1558217 from rfl]; exact cU2
    | 3, _, _ => rw [show UT 3 = U3 from rfl, show hk 3 = 1321572 from rfl]; exact cU3
    | 4, _, _ => rw [show UT 4 = U4 from rfl, show hk 4 = 1084927 from rfl]; exact cU4
    | 5, _, _ => rw [show UT 5 = U5 from rfl, show hk 5 = 848282 from rfl]; exact cU5
    | 6, _, _ => rw [show UT 6 = U6 from rfl, show hk 6 = 611637 from rfl]; exact cU6
    | 7, _, _ => rw [show UT 7 = U7 from rfl, show hk 7 = 374992 from rfl]; exact cU7
    | 8, _, _ => rw [show UT 8 = U8 from rfl, show hk 8 = 138347 from rfl]; exact cU8
    | 0, h, _ => exact absurd h (by norm_num)
    | 1, h, _ => exact absurd h (by norm_num)
    | _ + 9, _, h => exact absurd h (by omega)
  · intro j h1 h2
    match j, h1, h2 with
    | 2, _, _ => rw [show VT 2 = V2 from rfl, show hk 2 = 1558217 from rfl]; exact cV2
    | 3, _, _ => rw [show VT 3 = V3 from rfl, show hk 3 = 1321572 from rfl]; exact cV3
    | 4, _, _ => rw [show VT 4 = V4 from rfl, show hk 4 = 1084927 from rfl]; exact cV4
    | 5, _, _ => rw [show VT 5 = V5 from rfl, show hk 5 = 848282 from rfl]; exact cV5
    | 6, _, _ => rw [show VT 6 = V6 from rfl, show hk 6 = 611637 from rfl]; exact cV6
    | 7, _, _ => rw [show VT 7 = V7 from rfl, show hk 7 = 374992 from rfl]; exact cV7
    | 8, _, _ => rw [show VT 8 = V8 from rfl, show hk 8 = 138347 from rfl]; exact cV8
    | 0, h, _ => exact absurd h (by norm_num)
    | 1, h, _ => exact absurd h (by norm_num)
    | _ + 9, _, h => exact absurd h (by omega)

/-- Lane exactness of every scalar level `2 <= k <= 8` below lane `2 hk k`. -/
theorem chain_bound :
    ∀ k, 2 ≤ k → k ≤ 8 → ∀ i < 2 * hk k, (sp capB bin0 k).coeff i < 2 ^ 30 :=
  fun k hk2 hk8 => (chain_full k hk2 hk8).2

/-- Every scalar level `1 <= k <= 8` is below `2^29` below lane `2 hk k` (29-bit mask tests). -/
theorem chain29 :
    ∀ k, 1 ≤ k → k ≤ 8 → ∀ i < 2 * hk k, (sp capB bin0 k).coeff i < 2 ^ 29 := by
  intro k hk1 hk8
  obtain ⟨cu, cv⟩ := masks29 k hk1 hk8
  rcases Nat.lt_or_ge k 2 with hlt | hk2
  · obtain rfl : k = 1 := by omega
    have I : Inv 30 (hk 1) (sp capB bin0 1) (UT 1) (VT 1) := by
      rw [show UT 1 = U1 from rfl, show VT 1 = V1 from rfl, U1, V1, sum48,
        mevenC_eq 30 _ (by norm_num)]
      exact chain_base Ap105Hist.P hist_words 1121475 (hk 1) (by decide)
    exact inv_bound29 (hk 1) _ _ _ I (fun i _ => S1_bound i) cu cv
  · obtain ⟨I, b⟩ := chain_full k hk2 hk8
    exact inv_bound29 (hk k) _ _ _ I b cu cv

end Ap105LanesChain
end


/-!
INTERFACE (workstream W3, lane exactness). Every scalar k-tuple count with k ≤ 8 at a bin read
by the mesh (i ≤ topBin = 4063013) is below 2^30, so every 30-bit lane of every class word is
exact. Proof: k = 1 from the number of atoms (below 2^30); k = 2 .. 8 from the scalar even/odd
chain of `Ap105LanesChain` (fourierprod's mask method: S_k = S_(k-1) * S_1 on 60-bit lanes, one
mask test per word, all 14 tests in one kernel evaluation), plus `count_support` below k*o and
`count_shift` above.
-/

section
namespace Ap105Lanes
open Ap105Words Ap105Edges Ap105Spec Ap105ResolvedCoarse
open Ap105BinTransfer (count)

theorem lanes_exact : ∀ k, 1 ≤ k → k ≤ 8 → ∀ i ≤ topBin, count 1 capB logBin k 0 i < 2^30 := by
  intro k hk1 hk8 i hi
  rcases Nat.lt_or_ge k 2 with hk | hk2
  · obtain rfl : k = 1 := by omega
    rw [← Ap105CountPoly.sp_coeff]
    exact Ap105LaneWords.coeff_lt_of_eval _ 30
      (lt_of_le_of_lt (Ap105CountPoly.sp_eval_one _ _) (by norm_num)) i
  · by_cases hlo : k * o ≤ i
    · obtain ⟨s, rfl⟩ : ∃ s, i = k * o + s := ⟨i - k * o, by omega⟩
      have hs : k * 473290 + s ≤ 4063013 := hi
      rw [show k * o + s = k * Ap105CountPoly.b0 + s from rfl, ← Ap105CountPoly.count_shift,
        ← Ap105CountPoly.sp_coeff]
      apply Ap105LanesChain.chain_bound k hk2 hk8 s
      interval_cases k <;> simp only [Ap105LanesChain.hk] <;> omega
    · have h0 : count 1 capB logBin k 0 i = 0 := by
        by_contra hne
        exact hlo (Ap105CountLayer.count_support 1 k 0 i hk1 hne).1
      rw [h0]
      norm_num

/-- INTERFACE (W3', redesign R3): the scalar counts are even below 2^29 (exact maximum 1.77e8,
level 3), so every signed transform coordinate lane (absolute value at most the scalar count) is
read exactly with 30-bit lanes and the bias 2^29. Intended proof: the chain of `Ap105LanesChain`
with a 29-bit mask test per level word (one more conjunct per word in `masks`). -/
theorem lanes_exact29 : ∀ k, 1 ≤ k → k ≤ 8 → ∀ i ≤ topBin, count 1 capB logBin k 0 i < 2^29 := by
  intro k hk1 hk8 i hi
  by_cases hne : count 1 capB logBin k 0 i = 0
  · rw [hne]; norm_num
  have hsup := Ap105CountLayer.count_support 1 k 0 i hk1 hne
  obtain ⟨s, rfl⟩ : ∃ s, i = k * o + s := ⟨i - k * o, by omega⟩
  have hs : k * 473290 + s ≤ 4063013 := hi
  have hs1 : k * 473290 + s < k * 473290 + k * 2242950 := hsup.2
  rw [show k * o + s = k * Ap105CountPoly.b0 + s from rfl, ← Ap105CountPoly.count_shift,
    ← Ap105CountPoly.sp_coeff]
  apply Ap105LanesChain.chain29 k hk1 hk8 s
  interval_cases k <;> simp only [Ap105LanesChain.hk] <;> omega

/-- per-residue lanes (proved from `lanes_exact`) -/
theorem class_lanes {k : ℕ} (h1 : 1 ≤ k) (h8 : k ≤ 8) (r : ℕ) {i : ℕ} (hi : i ≤ topBin) :
    count 105 capB logBin k r i < 2^30 :=
  (Ap105Scalar.count_le_scalar 105 capB logBin k r i).trans_lt (lanes_exact k h1 h8 i hi)

end Ap105Lanes
end


section
namespace Ap105ThreshRegs
open Ap105Edges Ap105Registers

def pw : ℕ → ℕ → ℕ × ℕ
  | 0, _ => one
  | k+1, j =>
    let t := pw k (j/2)
    let s := mul t t
    if j % 2 = 0 then s else mul s unit

theorem pw_covers (k : ℕ) : ∀ j, j < 2^k → Covers j (pw k j) := by
  induction k with
  | zero =>
    intro j hj
    have : j = 0 := by simpa using hj
    subst j; exact one_covers
  | succ k ih =>
    intro j hj
    have hj2 : j/2 < 2^k := by rw [pow_succ] at hj; omega
    have h := ih (j/2) hj2
    have h2 := mul_covers h h
    simp only [pw]
    split_ifs with hpar
    · rwa [show j/2+j/2 = j by omega] at h2
    · have h3 := mul_covers h2 unit_covers
      rwa [show j/2+j/2+1 = j by omega] at h3

theorem bin_of_cert {j d : ℕ} (hj : j < 4194304) (e1 : exactEdge (pw 22 j) = true)
    (e2 : exactEdge (mul (pw 22 j) unit) = true) (lo : up (pw 22 j).1 ≤ d)
    (hi : d < up (mul (pw 22 j) unit).1) (hd : 0 < d) : logBin d = j := by
  have c1 := pw_covers 22 j (by norm_num; omega)
  have c2 := mul_covers c1 unit_covers
  have l := (index_le c1 e1 hd).mpr lo
  have r : ¬ (j+1 ≤ logBin d) := fun h => (Nat.not_le.mpr hi) ((index_le c2 e2 hd).mp h)
  omega

-- Page p covers n in [64p, 64p+63].  storage p = (checkpoint, k, changes): the checkpoint is
-- record (64p-1) packed (record 0 for p = 0); the k changes of the page are packed 30 bits each,
-- low first: offset+1 in the page (7 bits) | sign of mu, 1 = negative (1 bit) | logBin (22 bits).
def storage (p : ℕ) : ℕ × ℕ × ℕ := (if p < 227 then (if p < 113 then (if p < 56 then (if p < 28 then (if p < 14 then (if p < 7 then (if p < 3 then (if p < 1 then (0x10490624fd5c000000000000000,8,0x20e312f8827b2bc1fc32ad87b346b01e16f2b076d59aa1ce32a980000002) else (if p < 2 then (0x1104240177d4400eda122c510d23,13,0x9b039c025d1b2c8961f8ae2561f6b0944fba824ebc69892640a223e8ba688d6729422f4a240894b78a2219f620868cd84) else (0x2b0338d33fd10028b54134f50e0c,12,0x2a04a700a65a1b6297fc6d0a4e7cae28f1a6a0a3000a428733278a08d898280816589de738c275c1e289c01984))) else (if p < 5 then (if p < 4 then (0x430245956fce0040a1c72c145dfc,11,0xb0d08bc2be0dec8af3f3b02b9bbaa8ade10a62b664e90ad078a02ad09a50a962c882a440218a867f82) else (0x5901580141cb40569501baa754cb,12,0x2e123af8b7e0eba2deb1ae0b7425b42d70fe98b4a789c2d1b5a68b3f7f962cd12240b307e8e2c93c620b192082)) else (if p < 6 then (0x7100487e55c8406e8a3eb2cdf6da,10,0x2f959300be004bc2f5f66d8bcf8bb02f110aa0bbba1a22ed72e78bb2da9c2e8f8648b9aaf8c) else (0x84ff5d5679c5c0828313149d6f32,10,0x30bfa2f0c2b43b83090dec8c21d8b030574e98c1363a4301c1668bfce8922fdf1a38bed5a86)))) else (if p < 10 then (if p < 8 then (0x98fe6bef6bc340967cf1279ee370,11,0xc7703be31c3c6e0c6cdab4319252b0c6064a8315fa680c4aeb94311a1240c444c8e30ff5a28c36cb82) else (if p < 9 then (0xaefd5c733fc080ac770c8185024d,8,0x32c772f0cb011ba32aa8ed0ca527ae326f8290c963b9e32139e30c82f18a) else (0xbefc929bdbbe80bc735071fdd5a4,10,0x339416e0cdb30ac336622a8cd633a63344aa80ccc149a33297e60cc5389233000e30cb73782))) else (if p < 12 then (if p < 11 then (0xd2fb9273c9bc00d06f136b878330,11,0xd1ae2be344e1ed0d0d90ac34243298d0603a233f33658cfb409433da4638cf1d78833baaa10ced1282) else (0xe8fa746541b940e66ad88adf8f9f,9,0xd44eeba3508eed8d3e28b034e2b6a0d35e9a434c6f678d2d8798349f7640d20b186)) else (if p < 13 then (0xfaf986adbdb700f867b88ff865cf,10,0x35c302f8d6f84bc35b422e0d6bc9b635960eb0d643faa35726278d5622943533c618d4a4982) else (0x10ef87b1413b4810c64897c0e9f6e,9,0xd9360b8364442d0d8fe6b236364ab8d8555a0360bd270d81c29a35fd7658d76e488))))) else (if p < 21 then (if p < 17 then (if p < 15 then (0x120f7878f99b2411e61e09e1daf1c,8,0x36e07ee8db4e3b436c68ab8daf74aa36ac4288da5859836842e40d9eca8c) else (if p < 16 then (0x130f6acd285b0412e5fad01cc6b80,10,0x376da6f8dda68bc375d8ad8dd55bb2373cee98dcc24a0371ff660dc4db923706d230dbf9688) else (0x144f598ba53adc1425d19faec4cde,9,0xdfb7bc037cbbab8df00da837bc5a98dea3d9c37a50e68de45b9037859228de06688))) else (if p < 19 then (if p < 18 then (0x156f49e2bdfab81545aea0c8b3996,9,0xe18c6c0383b92a8e0c2aa43825ae78e05bd96380bda40e002b8a37f93618dfd5c84) else (0x168f3a1a841a9416658d7c08a3d3e,8,0x38ce8af8e2e8bb238ac7ea8e288aa43897ca78e21989438785630e19a982)) else (if p < 20 then (0x178f2bf3df5a74176571c5ce1b05b,9,0xe4ec3c03937daf8e46b1ac390a7288e3daa9638ecb640e3a588e38df5a20e355282) else (0x18af1beb129a5018855424c6d2a1a,10,0x398682c0e5f4eaa397a1ea0e59d99c39612260e577e963957ae48e538b8c394b0228e505c84)))) else (if p < 24 then (if p < 22 then (0x19ef09fc5c9a2819c534b965d6854,5,0xe7cadb839d83298e73129e39c35260e6e9492) else (if p < 23 then (0x1a8f00f3b59a141a6525d75f227e7,11,0xe965fc03a48b6d0e9011ae3a3d76b0e8df3a83a2c7280e88f99a3a1e2a58e86d3943a158e40e805382) else (0x1beeecf3f199e81bc5068cc7bc05e,10,0x3aab5ef0ea828b43a988cb8ea41ca83a801e70e9df9963a726648e9be9903a6a2230e99d78a))) else (if p < 26 then (if p < 25 then (0x1d2ede547559c81d04f0aa57250b4,10,0x3b01cef8ebe86383aefc6c0ebaa5ac3ae03290eb6bda03ad07e60eb225923ac34e38eaed688) else (0x1e6ecf9ecd19a81e44dbb56d65a91,10,0x3b54bf00ed355ba3b347a98ec9fb9c3b205a58ec774943b163a38ec4488a3b0e9620ec1bb82)) else (if p < 27 then (0x1faebd230039801f84c28147a85e8,8,0x3b9d56f0ee6bdba3b8c9eb8ee026a43b7e3288ede569e3b5c1e18ed66a84) else (0x20aeae4368f9602084af322469669,11,0xefa94be3be806f0ef8dbb83bdc8ac8ef315243bc7ae80ef02b9a3bb9aa50eeca78e3bb04030eea4b86)))))) else (if p < 42 then (if p < 35 then (if p < 31 then (if p < 29 then (0x220ea12dcbf94421e49ef6f59ee8e,5,0xf0aeab83c19d6a0f0437a03c035a50efe008a) else (if p < 30 then (0x22ae97cb3dd930228493ba257b329,10,0x3c7392e8f1b48b43c66aeb8f166da23c4ed660f132a963c484a48f1186903c41b630f0ec786) else (0x23ee84f0feb90823c47dfb6af4972,8,0x3cb906f0f2cb3b63ca650a8f26f6a03c99be78f22378e3c86be30f209f08))) else (if p < 33 then (if p < 32 then (0x24ee7d5cbc78f824c4759c05c03bd,11,0xf3d8cb83cec22b8f3a87ac3ce40898f37fea23cd9e270f346d943ccd9e40f32e48e3cc77628f305284) else (0x264e6c400c78d4262463423d0023e,9,0xf4f51c03d319ad0f49f4aa3d25daa0f487ba43d1ff688f4507963d0e2a40f410d86)) else (if p < 34 then (0x276e5b0ee478b02744518c76b0d6f,9,0xf5e233e3d6d36c8f5967aa3d5c1680f568a9e3d565668f5425943d4eaa48f4fcd82) else (0x288e4da4b958942864441c2f99e66,8,0x3db5d700f6d00be3da54eb8f677aa63d985a80f65289c3d81f420f5f8c84)))) else (if p < 38 then (if p < 36 then (0x298e421606987c2964390934461af,11,0xf7a8dba3de6a2d8f7851b03ddbe6a8f7686283dd4b288f74459e3dcf4a70f718e123dc0c630f6e5f84) else (if p < 37 then (0x2aee348f1db8602ac42c6e9b2a2a2,8,0x3e1f06d8f8672b03e164eb0f8444a63e0f5290f82839e3df6a620f7d3886) else (0x2bee250bf478402bc41e6769788b8,11,0xf95e4b83e5430d0f949fb23e4d6ab0f90cca03e3e0e68f8ea8963e357e40f8cf08e3e305228f8ac984))) else (if p < 40 then (if p < 39 then (0x2d4e138ad4b81c2d240efd632c3d9,9,0xfa4103c3e865cc0fa12dae3e816aa8f9f1ba43e75c670f9af0903e66ba28f98d886) else (0x2e6e09ca1798082e44069e292e461,10,0x3ec5d2f8fb040b83ebf66d8faea4b03eb75ab0fad6f2a3eb0e290faa319a3e9a1a20fa61d06)) else (if p < 41 then (0x2fadfe072957f02f83fcf3c2a47df,7,0xfbe80403ef872f8fbd54ba3eef0ec8fb89ca23ee0de80fb5d794) else (0x308df4333cf7dc3063f511335120f,10,0x3f2b6300fca14bc3f23bed8fc7c9b03f1902a0fc57ba43f146288fc32a983f01ce28fbf4804))))) else (if p < 49 then (if p < 45 then (if p < 43 then (0x31cde46be257bc31a3e8c9e140beb,13,0xfd686be3f5898f0fd508b63f4ca6b0fd2c9aa3f439e80fcfc69a3f3d9660fcea4943f360438fcd208c3f2ff218fcb3982) else (if p < 44 then (0x336dd2a1c477983343db358486419,9,0xfe07bb43f807ac8fdf63ae3f7926a0fddeba63f6eda68fdaf9163f677640fd74482) else (0x348dc4c001b77c3463d0eb35fa36d,9,0xfee2ec03fb02cd0feaf8ae3fa906a8fe92da43f9ef670fe6a8963f97be48fe36584))) else (if p < 47 then (if p < 46 then (0x35adb6d4f877603583c6d6e28ec89,10,0x3fe2faf0ff6a5b03fd7c8b0ff4e5a63fcf5c80ff37d9e3fc9ba60ff15f923fbe6a20fee8902) else (0x36edaeda9c575036c3c1387a105c6,8,0x400dbae900316b8400840c8ffe499c3ff7c668ffce8943fef7a38ffb2c8a)) else (if p < 48 then (0x37eda2dc07773837c3b8f21212679,10,0x403cf10100e91bc403646d900c392e402e3aa900a35a2402626790072b904019fa310052284) else (0x392d96d5adf7203903b0d61842685,7,0x10187d38405e06c90172db0405622990123a924044ee310109188)))) else (if p < 52 then (if p < 50 then (0x3a0d8cc9b5570c39e3aa37dc8c5ec,9,0x1022dcb84088e2d102141ae407d468901effa04079667101c140e4069cc1101a1f82) else (if p < 51 then (0x3b2d82b4e1b6f83b03a3c7e26de47,11,0x102da8bc40b55ee902cb6b640b19ad102a812840a63889028ec9e409e9e5902704924096f629024c884) else (0x3c8d74909b96dc3c639ae90469512,8,0x40de76f1036ffb840d84ac903524ac40d0da99033e7a440cbe07902f8a88))) else (if p < 54 then (if p < 53 then (0x3d8d6868ca96c43d63937a4fb89d5,11,0x1041fcc04106bef903f42ae40fbd6b103d6fa240f4868103b4c9440eabe41039c40a40e362110388982) else (0x3eed56238816a03ec388831956ec3,7,0x104aabba41212aa9047fd28411532590446590410f2c31042e406)) else (if p < 55 then (0x3fcd5419c8569c3fa38755100ac2e,9,0x1054aabe414f2ae105209ac4143769104da18e4135563104cbe884131ca1904bdb82) else (0x40ed41c05bd67840c37cbe6bbe0e8,13,0x105e2fc041779af905c77b44170b8c905abea84169d299059972041640e710582596415f6e51056fd8e4159a2290561e88))))))) else (if p < 84 then (if p < 70 then (if p < 63 then (if p < 59 then (if p < 57 then (0x428d2f5bca96544263725bb8f14fc,10,0x419ac2f1065d8b64193fec1063dea8418c1689062749e41866a610607710417e722905f0a06) else (if p < 58 then (0x43cd231037363c43a36b9638a30aa,9,0x106fe1be41bb1ad906e38b241b58eb106b719e41ab8e6906a9b9841a3ba310678702) else (0x44ed14b0a3362044c363d0f672ba6,10,0x41e062e9077d3b841dd20d107702b241d00671073bb1a41ccba590725c9041c50a210706e02))) else (if p < 61 then (if p < 60 then (0x462d0c75d9361046035f729c96359,9,0x1080b7ba41ffa8d107f61b041fc72b907dc52441f2c67107be39641ed62490797484) else (0x474d0227fbb5fc47235a0fac291d4,9,0x1089b83e422096c908717aa421a3e99085811e4212d661083628e420c76310829588)) else (if p < 62 then (0x486cf7d56f75e8484354c0c71b11b,12,0x42493f010914738424200c908fb9ac423cd2a108da49c42358a6908c99944230524108bd18e422c222108a8284) else (0x49ece748ddd5c849c34c664e16a7c,9,0x1099ffbc4264f2d9098fab44260dab909772a8425bbe91096aea242549259093990a)))) else (if p < 66 then (if p < 64 then (0x4b0cd8c37c35ac4ae34542067a8a4,9,0x10a252be42884af10a19138428246c109fd0aa4277326909d0a944273264909ac202) else (if p < 65 then (0x4c2cce5f7935984c03403b4c78bb2,10,0x42aa0b010aa43be42a716e90a84a2e42a02eb10a74ca6429b3a890a68ea0429246410a31284) else (0x4d6cbdb82555784d43384db4e2417,11,0x10b2544042c762f10b19aba42c37ed10afa7aa42b8c0790adf21c42b5d4610ad361642b2e2490abfc0c))) else (if p < 68 then (if p < 67 then (0x4eccbfccb2557c4ea3394cca8de07,10,0x42e636f10b85bb242e076c10b6eaa642dab6910b5f49e42d2fe510b4829242cd32210b30e86) else (0x500caae90bb5544fe32fac10758cc,9,0x10c162be4302b4e10c034b442ffdec90bf422c42fb26a10bc6a1442ece6290ba4582)) else (if p < 69 then (0x512ca4a1db954851032cd3b06bff4,8,0x432196e90c73c30431c02b90c64da8431758910c43396430c1e310c25286) else (0x522c9c3f95553852032915308e70a,10,0x433d44d90cea1b04337c6a90cd7b26433502910cccaa0433066690cab70e432816210c9ca86))))) else (if p < 77 then (if p < 73 then (if p < 71 then (0x536c93d9b4552853432564184ebe0,8,0x4355deb10d503a8435326990d455a2434e9e710d20f8e4343ae110d0b182) else (if p < 72 then (0x546c830656150854431e1dccc5cba,10,0x4379caf10de393a43771ed90dd1bb04370dea10da6c98436702490d9871043619e190d82d84) else (0x55ac766203b4f0558318bdfdb34c1,10,0x43944ee10e4db364391aac90e3c1ac438e26a90e2e0a44389be810e2369e438714690e0718e))) else (if p < 75 then (if p < 74 then (0x56ec69b7bf14d856c31373549dd52,11,0x10ecb4be43b116e90eb9fb443ad9ec90eaf82e43a5ce810e9031c43a092510e7b410439b52210e62c82) else (0x584c5f256134c458230f1a1ce2268,9,0x10f3cbc043cc9ee90f2bab643ca0ed10f215b043be0a610ef4b1643ba9a410ee370c)) else (if p < 76 then (0x596c548d8314b059430ad3e384cce,9,0x10fa5ebe43e8a0f10f8e43043e104a90f732a043d7b0510f5b69243d526390f40282) else (0x5a8c526f9774ac5a6309f780b519b,8,0x4401c2e10ff66ae43fb16a10fe252243f610710fd4e9a43f032390fb6b88)))) else (if p < 80 then (if p < 78 then (0x5b8c49f09fd49c5b63069ea1e1613,10,0x441de2f110607ae44167aa910569a844118679103c298440bba411024f8a44079619101b084) else (if p < 79 then (0x5ccc34ab6f34745ca2fe5a523f169,10,0x4437fef110cc7b0442f0c9910b27a0442bca79109ed944426e6491091c8c4422ce211081582) else (0x5e0c23a11954545de2f7d19866146,11,0x1114d8c04450fae9113a4b4444c2ab9112d7ac44468a81111079a4442825910fd10e443cd82110ecf84))) else (if p < 82 then (if p < 81 then (0x5f6c14b062b4385f42f232cf18ace,9,0x111b3540446b3ef111a05b444667ec11183ca2445e8e711173d18445c28591153e04) else (0x608c128c6f14346062f16a3fbdf0a,8,0x44820ed91201fb2447fb6c111f89ac4477126911d921844725a3911bcc86)) else (if p < 83 then (0x618c05b558b41c6162ecb4d1eaafe,10,0x449ec90112781be449bb6e112658b24497d4b9124cca244926a81124059a448b6a39121e104) else (0x62cbfd22a7740c62a2e99b7f27ef7,6,0x44b5ccf112bbb2a44ae2aa112b28a444a74259128da8c)))))) else (if p < 98 then (if p < 91 then (if p < 87 then (if p < 85 then (0x638bf8d8a134046362e810efef60b,11,0x1133b4be44cc8ee1132f33644c806b1131d0aa44c5c299130dea044c0726112f8a9244bbe63112e6686) else (if p < 86 then (0x64ebe581bef3e064c2e13f44d4379,11,0x1139e1c044e6c6f913804ac44de92a113774a644db9681135f51644d71451134d48a44d112111341482) else (0x664bd6715d33c46622dc02ab17e50,9,0x113f6ebc44fcfce913ee1b644f1ea7113c1b9844ee364913b5e9044eb3c2913a4084))) else (if p < 89 then (if p < 88 then (0x676bcbab9c33b06742d84e9d6ddfb,8,0x4513b2e11446132450e98a9142009845068c51141168e45016a1913ffc82) else (0x686bc75bc5d3a86842d6d591d24fe,13,0x114b42be452b9ae914a5cb445251ca114918a64520c671148039a451e9a591477894451c6e411468f8a45198621145d502)) else (if p < 90 then (0x6a0bb3ea08d38469e2d0536ae565d,9,0x115045b6453ef2c114f8fae453ccea914df31c4535aa5914ce090452fea1914bcc04) else (0x6b2ba9189ef3706b02ccc149421b9,10,0x455a92f9155f0b6455658c915569b0455386a9153ffa0454d2a61152ef94454b0849151df08)))) else (if p < 94 then (if p < 92 then (0x6c6ba06dc233606c42c9ef70d3bce,11,0x115be5ba456ee2e115ad9ae456ab2b115a26a645673689159469c4564666915893944560e6411572b84) else (if p < 93 then (0x6dcb88925373346da2c23dfa8da18,8,0x4583aed115fe2a8457e269115f041e45773a4115d498a4573c01915cc304) else (0x6ecb8439fc132c6ea2c0dd2b00789,10,0x459c5af1166bfb84594d8991650aa445921e791642f1a458dfc49162fc0c458a90211622082))) else (if p < 96 then (if p < 95 then (0x700b84391b332c6fe2c0df90a04e0,11,0x116cd9c045b2b8f916c57ba45af5ad116b292c45aa9e9916a25a045a73a711694c9645a328411689e8e) else (0x716b79567d13187142bd7d48679a3,9,0x117236c045c582d917135b445c17ea916fb4a245bd787916eb29645b76e3116db08a)) else (if p < 97 then (0x728b6a148472fc7262b8cd2975c27,10,0x45dcc2f1176dbb845dac6d9176323045d4cc91174b49e45cf8251173b51245cd8039172e088) else (0x73cb65b6ccf2f473a2b77adab2dd1,9,0x117cc5c045f26ef917c1db845ee82c917acea845e55259178ab8e45e15e29177d884))))) else (if p < 105 then (if p < 101 then (if p < 99 then (0x74eb520d08b2d074c2b193238903b,11,0x11817bba4603fed1180ac3046020eb9180302a46001aa117f369e45fc367117e139045f6fc3117d4286) else (if p < 100 then (0x764b471d47b2bc7622ae53b1e114e,10,0x461bd2f918650b646160eb118507a646123281184109a460f9e611836b92460a76211822182) else (0x778b3137b732947762a7e47aa6b8c,9,0x118b42b4462c66c918a4e2846289499189ab2046256671188df96461f04211874602))) else (if p < 103 then (if p < 102 then (0x78ab336848f2987882a88927a8179,9,0x11914140464322e918f0d24463b948918e941e4639b27118da2924634022918caf86) else (0x79cb313730929479a2a7e5d1816ee,11,0x119579b64654a6c9194b2ac46522aa919412a4464e68791934a9a464c8a61192d2944646e4191916982)) else (if p < 104 then (0x7b2b21d586f2787b02a387a936bcc,7,0x119b0bbe466af0e9199d0ae4662ec811986c9c465dfa41196df88) else (0x7c0b1b3c80b26c7be2a1ac108b323,13,0x11a019c0467d5ad919ee1b0467ae6b919e6b2a4677da9119dcea24675647119d0a984672564919c1f0c466ea61919b8184)))) else (if p < 109 then (if p < 107 then (if p < 106 then (0x7dab0bd24912507d829d630d98b14,9,0x11a4cdbe46929af11a3be30468dc6b11a34aaa468a20811a178924684aa391a1030c) else (0x7ecb0534d772447ea29b924755feb,9,0x11a9c34046a542e91a8b6b246a1a6b91a843ac469fdaa11a675944696d6291a58e88)) else (if p < 108 then (0x7feaf5c282d2287fc2975cf63a01e,11,0x11ae86c046b8eaf11adc83646b68ad11ad302e46b2f8a11ac72a446ae36611ab679646abd2411aa828a) else (0x814aeab710d21481229462713c312,8,0x46cbcef11b2a8b846c8dec91b211b046c556991b12fa446c38c811aef886))) else (if p < 111 then (if p < 110 then (0x824add71c071fc822290d9cc6a3da,12,0x46dfaf011b7563846dc32d11b676ac46d81a991b5bc2246d52c711b5269a46d36e591b46b9046cf52211b36482) else (0x83cad029e811e483a28d5718bbf80,9,0x11bc8ec046f07ce91bbd53646ebdca91bad2a846e866791b9f41c46e4ea491b83684)) else (if p < 112 then (0x84eacdf32631e084c28cc195ddc10,7,0x11c093b8470002c11bf492646f9b6691be489846f766491bcfc86) else (0x85cac2dc0af1cc85a289e25b5bcb9,11,0x11c58ebe471366d11c46cae471122b11c3ffa8470c02691c29394470894391c1dc8a4705bc111c14a02)))))))) else (if p < 170 then (if p < 141 then (if p < 127 then (if p < 120 then (if p < 116 then (if p < 114 then (0x872ab7c0d491b88702870c8140d8e,7,0x11c9ca3a47257ad11c7d11e471d06591c6d490471a32311c61f86) else (if p < 115 then (0x880ab1168391ac87e28559dfc6824,11,0x11ce20b84737f2d91cd4a2c47337e991ccbba4473022691cb7912472cc6391cb0d8c472b14211ca5a82) else (0x896aa5f6a8d1988942828e7821fd5,10,0x474be8f91d2b4ba474926d11d10ba2474280711d01214473ea0391cf618a473cf4211cef604))) else (if p < 118 then (if p < 117 then (0x8aaaaa6a2c11a08a8283abca557a9,8,0x475e0f011d71aba475b52d91d598a44755d6891d50b9c4750e0411d3ce8a) else (0x8baa9d098751888b8280614b32a5b,12,0x476ef2f91db99bc476cc6d91daebb2476982a91d9f8a44766c8811d98f9e476382511d8558c475fb0191d7a682)) else (if p < 119 then (0x8d2a8b2f3371688d027c0700d0196,11,0x11dfa7b8477d8ad11defa2e477a4ea11de70a6477826811dda19a477572591dd3914477232291dc6988) else (0x8e8a7b8cf7d14c8e62783eee257d4,8,0x47904ee91e3cfb6478da0c11e3462e4789e6891e2129c478736611e09886)))) else (if p < 123 then (if p < 121 then (0x8f8a729bf2913c8f62761a1d2a16b,12,0x47a262f91e8763c479f30c91e7aab0479d9eb11e701a647984e611e5cf944796b4491e5468c47940a211e49c82) else (if p < 122 then (0x910a652f81512490e272e91bebcc8,8,0x47b3c1011ec05b247af0ab91eb5d2847a722411e9a68e47a58e291e8fd04) else (0x920a60b516f11c91e271dac14d53c,9,0x11f0dcbc47bfceb91efb02a47bcaa891ee831847b986591edfd9047b662291ed3404))) else (if p < 125 then (if p < 124 then (0x932a59fb45311093027049d62ae8a,11,0x11f523be47d302e11f43bb047cf60a91f375a447cc46791f2cf1a47c79a311f1a48847c60a191f14082) else (0x948a4a46baf0f494626ca886748c1,8,0x47e3fee91f8de3847e064b11f7129c47dabc591f64c9047d8ae391f56582)) else (if p < 126 then (0x958a45c97170ec95626ba02b51fec,9,0x11fd34bc47f34ed91fcb23447efbea11faea1847ea22491fa258c47e816291f9a304) else (0x96aa3f0b0390e096826a18c2e7302,11,0x120141bc480382d92007fb047ff7a991ff5c9e47fc6e691fefb9847fae8511fe9a9247f964391fdd786))))) else (if p < 134 then (if p < 130 then (if p < 128 then (0x980a2f4b18b0c497e2668ec1bfc1e,9,0x120586c048131ad120446ac481016a1203a5a2480e1481202c49448088c29201c204) else (if p < 129 then (0x992a2888e530b89902650ef787b54,11,0x1209433c48248ce9208c3b4482192b920824aa482012a1207659e481d1671206e616481a9a49206260a) else (0x9a8a21c5feb0ac9a6263909257594,10,0x48355ef920cf8b84830ecb120c1baa482f729920bbca4482df68120aa0924829823920a0188))) else (if p < 132 then (if p < 131 then (0x9bca0fba74f08c9ba25f9c65ba78d,8,0x48458d0121105ba484222c92102aac483f309920f8da24838522920d9602) else (0x9cca0b3661f0849ca25ea1b16ff74,10,0x485523012150abc48513ec121430ae484f4ea121395a4484cdc792125d1048470619211a184)) else (if p < 133 then (0x9e09fda760106c9de25bb704352d1,9,0x1219063e48639cf12188bb6485cdc81216db1a485af0612167e9448588639215a506) else (0x9f2a04704670789f025d29a45d84a,10,0x487372f921c43b4486fa0b921b6d26486c468121ad49c486ad66921a1b904866fe292194482)))) else (if p < 137 then (if p < 135 then (0xa069f6dc553060a0425a488084cf5,11,0x1220ca404881bce922032b648804ed121fd7b0487ee0b921f2024487c0a8921e699848792e5921d5786) else (if p < 136 then (0xa1c9f011315054a1a258da2af41b1,10,0x489156f1223fab6488efac922345aa488c2699222909e4888d661221800c48850e21220e882) else (0xa309ddee36d034a2e2551349d6bd7,9,0x1227f8ba489e02c922726ac489b329922690a24898da7122582904894a229224cd84))) else (if p < 139 then (if p < 138 then (0xa429c98300d010a40250dad074c21,9,0x122c0bc048addad922b59b448aa9aa122a6ba448a6e061229409048a41631228e70a) else (0xa549be280dcffca5224e880b868cc,11,0x122fa0be48bd1ee122eef3248b8829122de5a048b71e7922d331448b45a4922cbd0c48b2062122c6486)) else (if p < 140 then (0xa6a9b2cb52efe8a6824c38933a52a,8,0x48cbd2e123261ae48c7b299231b1a248c65081231599c48c404592308b0e) else (0xa7a9ae3e6cefe0a7824b4e92bd887,11,0x1236b73a48d9f6d923660b448d896c1235ceaa48d6c6a12351f1e48d1c049234188c48cfee29233a384)))))) else (if p < 155 then (if p < 148 then (if p < 144 then (if p < 142 then (0xa909a2dd2dcfcca8e249076497e5f,9,0x1239e23248e714c12398cac48e46291238879a48e1a861238309448e04e492376586) else (if p < 143 then (0xaa299c0854cfc0aa0247ab1ec4e61,9,0x123e44c048f748e123d7cb248f50ab923ceca848efa65923b939048eb9a1123ac902) else (0xab4990a25d4facab22456c7b180f2,12,0x490674f124180ba4904aed1240f2b049011e9123ff19e48ff547123f7f9648fd184923f291048fb4e2923e9a86))) else (if p < 146 then (if p < 145 then (0xacc98782404f9caca243a3e1b1315,9,0x124545be4913c0e12447f30491118b12442aaa490d1e692432b98490a02312422b86) else (0xade980a964af90adc2424ecedbe35,13,0x1248e6c049232af924892ba491f36b124795a8491d008924724a0491bb071246971649189e39245d208491666112457d82)) else (if p < 147 then (0xaf89753c758f7caf62401c8a6711f,9,0x124c2dbc492f66d924b86b0492da8b924ade24492b0a8924a6e9c4925c8292493a86) else (0xb0a96e602d4f70b0823ecd7ed665b,10,0x493e9af124f6fb8493d4ed924e22a049381a7924dce9a4936ce6124d288e4934323124cb886)))) else (if p < 151 then (if p < 149 then (0xb1e9577e8c6f48b1c23a7685f8f5a,10,0x494cd6f9252ab34494a42c925206a84947a899251459a4943ca51250bb104941322124ff982) else (if p < 150 then (0xb3294e55ecaf38b30238bcda35857,9,0x12566b3a4958d0d925619b4495640a9254d01c49511c492542c90494fd6312538784) else (0xb44950a11ccf3cb42239297e36b5f,10,0x496826f925966b2496452b125871a049615a792580498495f3a51257b312495df239256d882))) else (if p < 153 then (if p < 152 then (0xb5893e48a40f1cb56235c288d1eb7,8,0x4976150125d34ba497466e125c2626496fc28925b849a496bf64125ae28e) else (0xb689351ae4af0cb66234119e34678,11,0x1260e1c04982aef12605bb6497eeaa925f9fa8497d3c8925ead964979764125e278c49775a1925dbb04)) else (if p < 154 then (0xb7e925073beef0b7c23122145b445,11,0x12641c3e49900af1263cc38498d8ac126312aa498b76992623c9a4987b251261818c498530212613106) else (0xb9491e22282ee4b9222fe208fe875,10,0x499db4f9266e9b4499a66b9265e0a04996ae71265901a49942e41264f10e4991b2112645182))))) else (if p < 162 then (if p < 158 then (if p < 156 then (0xba8914ef8a6ed4ba622e3945f3d08,10,0x49ab490126a4fb649a802c1269482249a44e79268c41849a2aa59268268c49a02e29267bc84) else (if p < 157 then (0xbbc90bbb662ec4bba22c9308e5bb1,9,0x126dafb849b656d926d613249b44cb126caa2449b09e6926c0d9849aef84926b3b08) else (0xbce90e08b98ec8bcc22cfc1c9cac1,10,0x49c56301270f0b849c2f2d12706fae49c156b126fb9a049bcde5926f1c9449bb3a3926e9a0a))) else (if p < 160 then (if p < 159 then (0xbe28fb98776ea8be0229bcb0caf80,10,0x49d11ae9273f8b449cf16c12735ea849cca891272dc9e49cb0e71272759649c7d031271a606) else (0xbf68f25e606e98bf42282026ca07a,8,0x49dd24d9276fcb049d98a912762f2049d5ee492752e0c49d38219274ad82)) else (if p < 161 then (0xc068edc127ce90c04227522a34f06,13,0x127afac049eb82f927a613449e922c9279af2649e5f28927962a049e4be71278c99449e1f239278490a49e0be21277fc84) else (0xc208dd96fdce74c1e22487721b788,9,0x127df33c49f69ed927d422e49f3daa127caaa249f1de7927c5d9c49ef7e4927b798a)))) else (if p < 166 then (if p < 164 then (if p < 163 then (0xc328d209752e60c302228ba42dd47,8,0x4a04cef92811abc49ffb09127fb9a049fe807927f549849faf43127e3f82) else (0xc428cd694a8e58c40221c256cefd8,10,0x4a102ae1283bf324a0e36b928342284a0b7a81282ab9c4a0a4a6928260964a0728292816582)) else (if p < 165 then (0xc568c427f42e48c5422031509a813,11,0x12878bc04a1d00e9286f6344a1aacb9286792a4a18be9128616a24a1664612854e924a12e619284a084) else (0xc6c8c1d7c2ee44c6a21fccd5bf7d9,9,0x128a27b64a2776c128993aa4a258a99288ff9e4a220c51288380e4a1fba21287a402))) else (if p < 168 then (if p < 167 then (0xc7e8bae3d14e38c7c21ea4a37738e,10,0x4a36db0128d54384a3364b928cc1ac4a323ea128c46a24a2ff27128b68904a2c162128ad484) else (0xc928acfb04ce20c9021c55a650841,8,0x4a40cad128fe9ae4a3ee2a928f6fa44a3d588928edc984a3b125928de784)) else (if p < 169 then (0xca289f0f958e08ca021a0ab4361cc,9,0x12936e384a4c36c1292c42a4a4a4e992924a204a48ca79291b8944a455c31290dd82) else (0xcb489cbd826e04cb2219a922b8d61,11,0x1296bc3e4a5a30e929643b44a57eeb9295e3ac4a566a9929552a04a542469294d9964a5242412943008))))))) else (if p < 198 then (if p < 184 then (if p < 177 then (if p < 173 then (if p < 171 then (0xcca895c582edf8cc82188720a17b2,9,0x1299a5bc4a6636e9298cd2a4a62d4a12983d9e4a5fd661297648c4a5d32292970484) else (if p < 172 then (0xcdc88a268f4de4cda216a63966e7e,10,0x4a7286f129c2ab24a6f8eb129b9b264a6e0e9129b3c9e4a6ab04929a7c8e4a68d42129a1d86) else (0xcf0880d89d2dd4cee2152878d4e7c,12,0x4a7f270129fb1be4a7ceed129f23b24a7b70b129eada84a79948929dd7164a76fe5129d90104a75e03929ce902))) else (if p < 175 then (if p < 174 then (0xd08880d7b50dd4d0621529d03fe2d,8,0x4a8a36f12a200b04a87a2b92a1b9aa4a8688a12a0cd964a821a412a0578c) else (0xd18872dead6dbcd16212f3494bdf9,10,0x4a9652f92a537364a93c0c12a4aaaa4a91ee992a464a44a8fba692a3d7984a8d86392a34a0c)) else (if p < 176 then (0xd2c8698c924dacd2a2117bb01e2ca,8,0x4aa1fef92a851ba4aa02ed12a7aeac4a9dfea12a739224a9bcc712a64f8e) else (0xd3c860388c2d9cd3a21006e4b71fc,11,0x12ab7d404aace2e92ab0ab64aab12c12aaad2e4aa99ca12aa39a44aa6ba612a951904aa42e292a8dc06)))) else (if p < 180 then (if p < 178 then (0xd5285938cfcd90d5020ef05670fe5,9,0x12ae323c4ab812e12ad7a2c4ab58aa92acef204ab360792acaa9a4ab24e612ab9482) else (if p < 179 then (0xd64856e376ad8cd6220e93a27afb7,8,0x4ac38ee12b0b5b44ac1c2b92afd0a04abd74592af46944abaf2212ae7782) else (0xd74848df974d74d7220c6ce0c2566,10,0x4ad063012b390344acd8ac12b31eaa4acb66912b2c3a24ac9fa712b1f5904ac71e312b18306))) else (if p < 182 then (if p < 181 then (0xd8883ad96aed5cd8620a4969d50e2,9,0x12b6d83e4adb06f12b67e364ad8e8c12b584a04ad5b6792b4e5124ad1ce212b42f02) else (0xd9a83d303a4d60d9820aa404f680d,10,0x4ae59ce12b923b24ae2cca12b89ca64ae1be892b7d1144ade36392b7608a4add24212b71c84)) else (if p < 183 then (0xdae83882592d58dac209ef2b0b53d,10,0x4af07ed92bc09b44aee66a92bb3fa24aec4a792ba75104ae920312ba318a4ae810192b9ee04) else (0xdc2833d2e5ed50dc02093c8667604,8,0x4afd0cf92bf2d3c4af7d6812bddf1e4af5be512bd59124af3a6212bcd286))))) else (if p < 191 then (if p < 187 then (if p < 185 then (0xdd2833d3768d50dd02093bbc08eb0,14,0x4b0883012c1deba4b071ee12c19bb44b0566b92c1422c4b0402992c0bda04b01ee692c04e164affd6392bfb3884afe1a112bf7082) else (if p < 186 then (0xdee81c62752d28dec205c3bd53b2e,7,0x12c4e3c04b12dcf12c4a1ba4b10cac12c3569c4b0ca6612c2e712) else (0xdfc81558e1ad1cdfa204bb1a77c6b,10,0x4b1d2ae12c708b24b1a12992c66fa44b18b6792c6011a4b17ae612c5bf944b14ec212c52586))) else (if p < 189 then (if p < 188 then (0xe1080744000d04e0e202ac35a5996,10,0x4b2975012c9c4324b2660b92c983ac4b255ea12c8be1a4b21f2512c83b8e4b1f36112c7b782) else (0xe24802926b8cfce22201fc83a20ce,9,0x12cce93c4b3248d12cc67304b3096a92cc10a84b2c86492cadf8c4b2b2a292ca9e86)) else (if p < 190 then (0xe367fb86b36cf0e34200f6d10d7ea,12,0x4b3ecaf92cf5cb64b3c6ec12cef02c4b3b68a92ce6e204b3862612cdd7924b36b2392cd968c4b3556192cd2a82) else (0xe4e7ed6c3e2cd8e4c1feef848dab2,8,0x4b47ded12d1a1ac4b4586992d136224b4480812d0340a4b3fce112cfdd82)))) else (if p < 194 then (if p < 192 then (0xe5e7e8b7f5acd0e5c1fe437dfd7ce,11,0x12d4fa3c4b5392e92d4bab64b5192b92d424a84b4ee6792d3a49c4b4de4612d339924b4c8e412d2a384) else (if p < 193 then (0xe747d83eb2acb4e721fbec73982ac,9,0x12d7b83e4b5e8ef12d778b84b5b92a92d6a4a44b59e4812d6641e4b56ea392d53a82) else (0xe867d12e51aca8e841faed0690ab5,11,0x12da5ebe4b68cee92d9f4344b677ec92d975a84b63da712d8e19a4b62de592d8a1144b61dc412d8370a))) else (if p < 196 then (if p < 195 then (0xe9c7ca1c6acc9ce9a1f9ef9e488df,9,0x12dd15c04b735ae92dcac364b70b6a92dbeea44b6f64892db5b964b6cc6492dab286) else (0xeae7be53120c88eac1f84a631c55a,10,0x4b7e7af92df89bc4b7d2cd92df0cb04b7a8e992de64a04b7846612ddd2924b764e312dd6988)) else (if p < 197 then (0xec27ab74b72c68ec01f5abd560118,9,0x12e210ba4b87ece12e193ae4b85f8b12e155a84b845a892e0c39a4b8072292dfdd84) else (0xed479fa84c2c54ed21f40aa0179a4,12,0x4b939b012e4bd3c4b91aad12e42cae4b8fbaa12e3c4244b8ebe892e3869e4b8ccc592e2cb8c4b8a36192e27884)))))) else (if p < 212 then (if p < 205 then (if p < 201 then (if p < 199 then (0xeec7917db3ac3ceea1f218b2cb89f,7,0x12e6eab24b9a62a92e66f264b9968912e631a04b97ce692e5a092) else (if p < 200 then (0xefa78a67636c30ef81f1210c69f76,11,0x12ea0bc04ba7dcf92e9b9b84ba54eb92e901264ba26a712e85d964ba07c412e7cd884b9e92112e78f02) else (0xf1078350076c24f0e1f02abe23295,10,0x4bb0ced92ec1f344baee6a92eba4284bad9c892eb3e9e4baca8712eb01984babb6592ea728a))) else (if p < 203 then (if p < 202 then (0xf2477e955fec1cf221ef8711a3ab7,11,0x12eefbbc4bbb4ee12eebeb64bba58c92ee81b04bb966b12ee08a44bb72e792eda29a4bb4a0392eceb08) else (0xf3a772c018ac08f381edf1415cbe9,8,0x4bc56ae12f132b44bc3d6b92f0b9a84bc1a2812f02b9a4bbeca392ef4c04)) else (if p < 204 then (0xf4a7648b716bf0f481ec0c33e3b45,11,0x12f3f3ba4bceded12f37aae4bcd4aa92f33e284bcb14712f261924bc932412f2248c4bc842292f1e806) else (0xf60758b382ebdcf5e1ea79bd3e03a,8,0x4bd932d92f610b04bd7a2b12f5aca64bd4d0692f4a80c4bd202212f46b06)))) else (if p < 208 then (if p < 206 then (0xf70753f5bd2bd4f6e1e9da01a12b1,10,0x4be4bb012f8f2ba4be2ded12f867ac4be0fea12f82b264bdfc2812f7c89c4bdc02212f6c482) else (if p < 207 then (0xf84740fda24bb4f821e75c57a23cd,11,0x12fb6dba4bec28c12faf7ae4bea52912fa80a24be960792fa1c184be784492f9cd104be644292f95684) else (0xf9a7435c9f8bb8f981e7ac12e5ab2,11,0x12fe0dbe4bf748e12fdbe364bf65ec92fd5bac4bf520a92fd0d244bf1be512fc330e4bf082312fbbd82))) else (if p < 210 then (if p < 209 then (0xfb0740fd386bb4fae1e75cd8ba7ee,8,0x4c0208f930047b84bfcd2712ff209a4bfbe4592fee5944bfafa412fe3482) else (0xfc07377dd8cba4fbe1e6221fd5027,8,0x4c0c1d0130257ae4c08c2a9301f6a44c0602613016d964c051849300d086)) else (if p < 211 then (0xfd072dfd1a6b94fce1e4e914e9f0d,11,0x13054fbc4c1454d9304dab04c12ccb130479a64c10ae79303f1984c0f2851303b6924c0df2313031a82) else (0xfe67221aaa6b80fe41e3639e181a9,8,0x4c1f8701307a73a4c1d6ac9306bfa24c19c86930638944c175e29305c308))))) else (if p < 219 then (if p < 215 then (if p < 213 then (0xff671d58e42b78ff41e2c8cce051a,12,0x4c29290130a24bc4c27a8d9309d7b44c2676b93093d244c240e79308c9984c22d859308550c4c210a293080804) else (if p < 214 then (0x100e71d58bf2b7900c1e2c8f884054,9,0x130c9dbe4c322af130c64b84c30aac930c17b04c2ede9930ba4244c2bde4930a5e82) else (0x102070cae57ab5d01e1e0b02a47aef,11,0x130f13c04c3c02f930ec7b84c3a84d130df5a24c36f27130da99a4c35264130d368e4c33f42130cc382))) else (if p < 217 then (if p < 216 then (0x10366fc021b8b410341de998c948f8,8,0x4c44ece9310dcb04c428ca931090a84c40c67930fe5964c3e183130f3984) else (0x10466f73e300b390441de014e559b2,12,0x4c4eaef131386b84c4dced93134db24c4b6c99312c9a44c495c6131231144c487a49311f80e4c46fe21311ad86)) else (if p < 218 then (0x105e6edb491eb2905c1dcd2ed03a90,9,0x1315e1384c56ecd131583ae4c55c2b131512a24c531a693148e944c51a241314558e) else (0x10706e1c7c1cb1506e1db59e313200,9,0x13185ebc4c6132e9317eeb04c5f6eb93177e244c5be859316d5124c5b0a413169c8c)))) else (if p < 223 then (if p < 221 then (if p < 220 then (0x10826da9eb08b090801da794864f5a,8,0x4c6a3ae131a0caa4c67529131964184c64b249319078e4c6338213189602) else (0x10926d5d7f4cb010901d9e4595245d,11,0x131d2bc04c7464f931cf43a4c72a8c931c02204c6f767131ba6164c6cd82931b23884c6bfa1131aeb82)) else (if p < 222 then (0x10a86d83be44b050a61da2e26f5a59,8,0x4c7def0131f1fb64c799a8931e419e4c78bc7131dc0904c76222931d6386) else (0x10b86c9e52bcaed0b61d8724732129,9,0x132148324c8442b1320feaa4c831e913206b1a4c80d05131ffc8e4c7fa83131fb206))) else (if p < 225 then (if p < 224 then (0x10ca6cc49018af10c81d8bc32e95a8,10,0x4c8f2ae1323a5b44c8e4ec93236e2e4c8c9499322eea04c8b247132292964c8892293221208) else (0x10de6c78019cae90dc1d829c5216d5,10,0x4c9890e932600b64c97b6d1325b72e4c952689325131c4c93b861324a5104c9202313244a86)) else (if p < 226 then (0x10f26c780294ae90f01d829b2dae85,12,0x4ca23af932845364ca086c93280fb04c9ed2993277ea04c9dac7932735984c9c4651326c88c4c9a8e213266d82) else (0x110a6b458dc4ac91081d5e42f68a08,8,0x4cab8d0132a9ab84ca8b8b132a0aa84ca674713298b9a4ca4c641328fb0a))))))))) else (if p < 340 then (if p < 283 then (if p < 255 then (if p < 241 then (if p < 234 then (if p < 230 then (if p < 228 then (0x111a6b458e4eac91181d5e42540a2d,10,0x4cb48f0132cb7344cb09e9132c15a24cafc67932bbb984caea65932b73904cacf62932b1986) else (if p < 229 then (0x112e6a12d2b0aa912c1d3a3a355ed9,9,0x132f4fbe4cbc64e132ed1b04cba72a932e78a64cb99a9132e309e4cb8306932d3582) else (0x1140695302eea9513e1d23d2ded378,12,0x4cc671013318abe4cc59ae933154384cc3ecb9330e9ac4cc240893305b9c4cc1246932fde8e4cbe101132f7282))) else (if p < 232 then (if p < 231 then (0x11586953046aa951561d23d1285235,11,0x1333d4c04ccec6f13336ab44ccd1ac1332ffa84ccb2a89332959c4cc97e593323c924cc81a31331bf84) else (0x116e67aca66ea6916c1cf2f479c647,9,0x1335e7bc4cd6c8d93357db04cd56ab133525a64cd37a79334bb1a4cd21851334508e)) else (if p < 233 then (0x118067396626a5d17e1ce5b2083412,12,0x4cdf54d1337c3b24cde80b93378eac4cddaea133725a04cdbc069336cd964cdaee5133698104cd98c293362e84) else (0x119866ec89aaa551961cdce2b9cea9,10,0x4ce8eee9339d2ae4ce676a13397aa44ce51879339349c4ce40059338dc924ce2a231338960a)))) else (if p < 237 then (if p < 235 then (0x11ac6652bb9ca451aa1ccb5b565e5a,8,0x4cf166e133c13304cef7ea933bbca64cee208133b42184ceada2133aa406) else (if p < 236 then (0x11bc6652b942a451ba1ccb5dde6920,10,0x4cfaeaf933e63b44cf948c933e1eac4cf7a69933dc7a24cf57a5933d198e4cf3d82933ce408) else (0x11d065b8c6c8a351ce1cb9fe3075dd,10,0x4d034cf1340c2ba4d01acc13405aae4d000e9133ff2a24cff3c7933fbe9c4cfd9e4933eee84))) else (if p < 239 then (if p < 238 then (0x11e4651eca8ca251e21ca8a91749ff,9,0x13430c3e4d0beef1342a5b24d0980a93420aa04d075a69341a2944d0574313412986) else (0x11f664ab3f7ca191f41c9bb84540b6,12,0x4d14c8f934510ba4d13fee1344a9ae4d11d6a134464a64d10c6813440e9c4d0f2451343a7104d0dd2293432f82)) else (if p < 240 then (0x120e63c40bc8a0120c1c81f6741235,11,0x134766c04d1c46d934700344d1b78c134677a44d199a8934611984d177649345cc104d16aa313456584) else (0x122463034e6a9ed2221c6c933597ab,9,0x134932b64d2374b1348ccaa4d22a89934877a04d20ce6134800924d1f7a393477782))))) else (if p < 248 then (if p < 244 then (if p < 242 then (0x123662427d709d92341c5744e6b12d,9,0x134b733a4d2cc2c934afdac4d2b2a9934a759c4d28c65134a0f904d27f839349a984) else (if p < 243 then (0x12486181959a9c52461c420ee317cd,10,0x4d370f0134d6eb64d3578d134d092a4d33e2a134ca41e4d31c66134c2e104d2fee2934bd986) else (0x125c613463249bd25a1c399c4eec34,11,0x134fbb3c4d3e6ae134f67b24d3b428134ebf9e4d3a786934e5a924d38a03134e06884d37d41934dd402))) else (if p < 246 then (if p < 245 then (0x1272610dc1cc9b92701c356b8be7fa,11,0x1351f5c04d4790f9351b2b84d4646d13515fae4d43ea89350e9a04d432271350b79a4d414e3934fff84) else (0x12885fb210ea9952861c0fb9db98f6,9,0x1353eabc4d4f66e9353b8b64d4e9ed135386b04d4d50a9352df1c4d4af8613521784)) else (if p < 247 then (0x129a5f3e19429892981c033c18ae30,9,0x1355febc4d5732d93559ab04d55e6b135547264d541679354d3984d5286493543d86) else (0x12ac5e2f709a96d2aa1be628d85fc1,10,0x4d60c101357cdb44d5ef4c93579c2e4d5ca081356f61a4d5a8e41356728a4d5900113562f82)))) else (if p < 251 then (if p < 249 then (0x12c05e7cd23e9752be1bee6a197279,10,0x4d687cf1359ddb44d66f2c13598baa4d656691359289e4d631649358b5904d620e293586286) else (if p < 250 then (0x12d45d4742629552d21bcd6e78918d,9,0x135c0cb84d6fecd935b78a64d6da29135b05984d6acc3935aa30c4d6a082135a5082) else (0x12e65d20897c9512e41bc95619007a,11,0x135e59c04d7922f935e28ba4d76d4b135d95284d75928935d01164d73c45135cc00e4d723e2135c5e82))) else (if p < 253 then (if p < 252 then (0x12fc5cf9cb3494d2fa1bc543311609,11,0x136062c04d8044d935fe0b04d7f3cb935f9fa84d7dba8935f3d9c4d7c726135eaa8a4d7a2a1935e7984) else (0x13125bea98389313101ba8be32da0c,8,0x4d8966f936249bc4d88a2e1361c72c4d85547936104144d835239360c38c)) else (if p < 254 then (0x13225b9d0fac9293201ba0a4a07ff1,10,0x4d917af93643eba4d9034d1363fd324d8eb2a13639ca64d8db2813633b9a4d8aa8213627982) else (0x13365b01f2fe9193341b907d3f4e26,10,0x4d99c70136621364d9782b9365c02a4d94bc613651f164d93fe49364ef104d933e313648e04)))))) else (if p < 269 then (if p < 262 then (if p < 258 then (if p < 256 then (0x134a5b4f86109213481b988c19cb65,9,0x136862be4da00ac9367d2ac4d9f0aa936772204d9d8a7936732184d9c4a51366e18e) else (if p < 257 then (0x135c5a8d78b090d35a1b8484a59945,10,0x4da9c70136a413a4da80ac9369d2ac4da68a9936982a24da54a71369421a4da44851368b208) else (0x13705a3fcdbc90536e1b7c8d9eaa03,10,0x4daf7eb936bb0a84dae409136b80a24dad827936b20164dabc44136ad10c4daa861936a9184))) else (if p < 260 then (if p < 259 then (0x138459f21f528fd3821b749a0a615f,11,0x136e59be4db928f136e2ab84db7eec936dbbaa4db6329136d6c204db4345136cfd924db2ba2136c9e06) else (0x139a597d8b268f13981b68bb1e3f44,10,0x4dc14cf937033ba4dc08ee136fc5ac4dbe549936f66a04dbd1e7136ee8104dbb603936e8904)) else (if p < 261 then (0x13ae597d85ee8f13ac1b68c03b3ac5,11,0x13725ac04dc8eaf13722b3a4dc82ed9371fbb44dc5ba893714f1e4dc44259370f0924dc30631370b18a) else (0x13c4586d51dc8d53c21b4d3c773f29,7,0x137430bc4dd042e1373b2ac4dce0e99373259a4dcc5861372c70e)))) else (if p < 265 then (if p < 263 then (0x13d257f898588c93d01b41824904c7,11,0x137642c04dd8cef937604b84dd754c9375a6ac4dd5608937549204dd3ec59374eb944dd2f0393745e02) else (if p < 264 then (0x13e8581f7b508cd3e61b45705b36e3,8,0x4de016e9377d7b44ddedec1377892a4ddde6a13775a244dda82313767106) else (0x13f857d19a968c53f61b3dae2f5d11,9,0x1379a8b04de5e6a93794ba44de4b281378fd9a4de2803937872884de18a193784302))) else (if p < 267 then (if p < 266 then (0x140a570edd7c8b14081b2a53b73f6f,10,0x4df00af937bb5b44dee94c937b58284decaa8937afb9c4deb365937abe944de9c42937a4284) else (0x141e567304f88a141c1b1ae5b0db19,10,0x4df6c2d937d82304df514a137d16224df3e27937cca984df26e4937c5e8a4df0fe1937c3084)) else (if p < 268 then (0x143255d722f08914301b0b80d59a72,10,0x4dfe68d937f7cb24dfd38b137f11a44dfb8e7937ec41a4dfad46137e96944df9663137e2b86) else (0x144655892a928894441b03d571096a,11,0x1381a1ba4e064ae138174b44e0590c938118a84e042699380dba04e02f471380ad1a4e0186413802488))))) else (if p < 276 then (if p < 272 then (if p < 270 then (0x145c54c61fce87545a1af0c58e9a09,9,0x1383b5404e0cf0c13832d2e4e0c3aa9382d2224e0a907138286984e092641381ed04) else (if p < 271 then (0x146e553b331088146c1afc2940bb4d,9,0x13858bbe4e153ad938521b04e13d2a9384d5a64e113651384208e4e104231383f208) else (0x14805429ee6486547e1ae1ac568b11,10,0x4e1d42e938741384e1c4ec9386f5ae4e1b9ab1386c8a84e1a6e8938631144e184e41385d688))) else (if p < 274 then (if p < 273 then (0x1494533f9e2484d4921acb0c517a3a,9,0x13895ec04e2502f1388b9aa4e22a8a13888ca44e21f48938831984e1f5e31387c88a) else (0x14a6527c48fe8394a41ab842d3037a,11,0x138b2e3e4e2c7cf138ac5b04e2a64a938a7ba64e288669389f4944e279649389b88c4e262e193896d02)) else (if p < 275 then (0x14bc5207109c82d4ba1aad02140394,12,0x4e346f0138d0cbe4e33b8e938cc1344e3252b938c86ac4e31669938c3ba24e2f845938bb5904e2de42138b5b84) else (0x14d4516aacd481d4d21a9e1814d8f0,8,0x4e3b66f138ecaba4e3ab0d938deb9c4e37366138dbe164e36844938d658a)))) else (if p < 279 then (if p < 277 then (0x14e4511c73608154e21a96aa1d8626,8,0x4e42ccf139069b24e4168c13903cac4e3e2e5138f7c924e3cc82138f2386) else (if p < 278 then (0x14f450ce363680d4f21a8f3f99576a,11,0x1392a9c04e4a6af93926eb84e47e0a1391cca24e46446939173964e459251391380e4e446a29390df82) else (0x150a500a830e7f95081a7ccd9a3d7b,8,0x4e518af13940ab04e4feeb9393b2a44e4e1879393771c4e4d2c593931f90))) else (if p < 281 then (if p < 280 then (0x151a4fbc31247f15181a757639a11c,9,0x13961ab84e582ed9395dfb04e561e913953e9a4e541049394e60e4e52ea21394ac06) else (0x152c4f46ab3e7e552a1a6a7d48da88,11,0x139819be4e5ff2e9397d0b44e5de6a13976aa64e5c8471396e7944e5aec393969e8a4e59ca113966382)) else (if p < 282 then (0x15424e3464a07c95401a50f0081d79,11,0x1399f9c04e6772f1399ceba4e652ca13992e244e647c89399029e4e62ac493989c104e614e193984584) else (0x15584e0d2fd87c55561a4d4f1bc177,9,0x139b8f384e6d92c939b392c4e6caaa939ae2204e6b4e7939a5f8e4e69463139a0882))))))) else (if p < 311 then (if p < 297 then (if p < 290 then (if p < 286 then (if p < 284 then (0x156a4d9792ee7b95681a426b1de817,12,0x4e75b2e939d5e384e7504d139d162e4e73729939cb1a04e71a65939c5a944e70f64139c128a4e700e2139bd802) else (if p < 285 then (0x15824cfab1dc7a95801a33f42775d4,10,0x4e7ce6e939f1db64e7bc6c139ec6aa4e7a6e9139e8d224e79887139e45984e782e4139dc386) else (0x15964c0f42347915941a1e5cd77577,10,0x4e8486f93a0cbb24e82f6c13a0a02c4e8248a93a03c9e4e7f9a4939fc98e4e7eee3139f9e08))) else (if p < 288 then (if p < 287 then (0x15aa4b723f287815a81a1004780167,9,0x13a2f9c04e8a56c93a2792e4e88fe993a1ea9a4e86fc513a1778a4e85a6213a14c84) else (0x15bc4aadebc476d5ba19fe23f98c99,10,0x4e9296f13a46c344e9106b93a4252a4e9058a13a3eca24e8f3e793a3a4184e8d3e313a31684)) else (if p < 289 then (0x15d04a5f5e427655ce19f7027a1819,11,0x13a679be4e9892c93a5c1244e9690813a5969e4e95ea693a54f944e945a313a4fa884e93b0193a4cf82) else (0x15e6499ae71e7515e419e541d1b51b,13,0x13a84c404ea08ae93a7cdae4e9efeb13a794264e9da8813a74e9c4e9d02693a723964e9be4413a6eb0e4e9b02213a69602)))) else (if p < 293 then (if p < 291 then (0x16004973965a74d5fe19e1b9ed9dc7,6,0x4ea7ccf13a9e5ba4ea6ecd13a93ca24ea44a713a8f698) else (if p < 292 then (0x160c4924f35c74560a19daab803bee,7,0x13ab99b84eadbcc93ab61b04eac6e993ab0d244eaa70513aa728e) else (0x161a48fd9c7674161819d729067c3d,12,0x4eb60ef93ad59b84eb4bcc93ad05ac4eb3a4a13acbf224eb2c6813ac879a4eb1ac593ac41104eb0ce393abed84))) else (if p < 295 then (if p < 294 then (0x163248aee8fc73963019d0290fb664,8,0x4ebbf2d13aed2ae4ebadaa93ae8da44eb954713ae2b964eb75c293adbb86) else (0x16424811735a72964019c23603c64f,10,0x4ec3fcf93b0d5384ec31ed93b082ac4ec1d0a93b02f204ec014693aff7984ebf34493afa30c)) else (if p < 296 then (0x165648aef4ac73965419d01ed4e5f4,8,0x4ec8f8b13b222a84ec852993b1f9a24ec7ae813b1a6164ec662513b11b02) else (0x166648602b3c73166419c932003ffc,9,0x13b483404ed166e93b3dd284ecf06913b3989e4ece28713b345124eccde413b2e484))))) else (if p < 304 then (if p < 300 then (if p < 298 then (0x16784838c5f672d67619c5bc0df167,10,0x4ed8b6f93b5b2ac4ed690a93b57b244ed57c813b5519e4ed4a2613b50c144ed2b2193b49082) else (if p < 299 then (0x168c47e9f1d672568a19bed870a434,8,0x4ede4ac93b740264edbec713b6d2164edaa6413b6808a4ed9ca213b64982) else (0x169c479b18fa71d69a19b7f8e63762,10,0x4ee6a1013b93bb04ee4b6b93b9122a4ee2ca713b889964ee1b8493b8440c4ee06e193b80e84))) else (if p < 302 then (if p < 301 then (0x16b0474c382e7156ae19b1202988cd,10,0x4eed06f13bafdb24eeb18a93baaba64eea0a813ba4c184ee8c2513ba088e4ee7ea313b9df88) else (0x16c4465f7b4a6fd6c2199caca3a27d,10,0x4ef366e13bc95ae4ef21cb13bc6c284ef17a993bc1b1c4ef036693bbbb0e4eee82293bb7784)) else (if p < 303 then (0x16d846108af06f56d61995e129ab7a,10,0x4efb03013bea5bc4ef9f6d93be6fb44ef91eb93be1e284ef6c8613bd600c4ef54c293bd3886) else (0x16ec45c18c4a6ed6ea198f21cb06b6,10,0x4f0154f13c03ab84f004ac93bfdcaa4eff06993bfb3a44efe62813bf8b9e4efdc2693bf118c)))) else (if p < 307 then (if p < 305 then (0x1700448592626cd6fe197423cfae5d,12,0x4f087d013c1e9384f073ad13c1a6ae4f05c0993c155a24f04b6713c104964f0372413c0ce8e4f029a213c07e82) else (if p < 306 then (0x1718439889b06b5716195ff07d4f30,10,0x4f0f33013c3a4ba4f0deed13c32ba84f0c0e893c2e81e4f0b02613c2b2964f09be313c2620a) else (0x172c42ab624069d72a194bd6fa6527,6,0x4f1508e13c535364f1434c13c47a9a4f1146513c4298e))) else (if p < 309 then (if p < 308 then (0x173842ab675a69d736194bd2b4e056,10,0x4f1c52f93c6d2b44f1b12c93c6aa2e4f1a0aa13c65aa24f1894693c5fd144f1756393c59204) else (0x174c425c495469574a19452d9a21a8,9,0x13c8a33a4f21eed13c860b04f20e6a93c82ba84f1f72713c799124f1e32413c74a86)) else (if p < 310 then (0x175e419679dc68175c193494868ad0,11,0x13ca653e4f28c0d93ca08304f27bab13c9c6a64f25de693c942924f2468313c900084f23c8193c8d882) else (0x177441be0e9a6857721937e2481595,11,0x13cbf13a4f2f26d13cbbcb24f2e50b13cb7a284f2cae713cb03964f2b3a393caa7084f2a32113ca7f82)))))) else (if p < 325 then (if p < 318 then (if p < 314 then (if p < 312 then (0x178a41474ec0679788192dfa36f3e6,11,0x13cdbd404f368ef13cd96ba4f3550c13cd47ae4f3414913ccf8a24f32da613cc82904f316a293cc4006) else (if p < 313 then (0x17a040d0814a66d79e19241d575a62,11,0x13cf53be4f3cb2e13cf1fb64f3c14c93ceddac4f3aa4913ce829e4f39a2693ce5a984f3832313cde486) else (0x17b63fbb35366517b4190d2d2f01e7,8,0x4f43d4f93d0dbba4f4338e13d0a7324f419aa13d032a04f3f8e513cfc990))) else (if p < 316 then (if p < 315 then (0x17c63f6bf7c26497c41906a1fb117c,11,0x13d262b64f4956d13d23bb04f47b4913d1e0a24f46e6713d192964f45e2493d1518c4f44aa193d11d04) else (0x17dc3e567da462d7da18efd76af582,9,0x13d4363e4f50a6f13d3c12c4f4ed2a93d373204f4cfe613d318924f4bfa393d2b082)) else (if p < 317 then (0x17ee3ddf8ca86217ec18e61797e7ae,9,0x13d5e1c04f55b6b93d539a64f547c893d4eb9a4f52a8413d4848a4f51de213d45d04) else (0x18003d688c0e6157fe18dc6468896e,10,0x4f5df9013d764bc4f5cf6d93d70aae4f5b8ea13d6c9a44f5920413d62e0c4f588a293d5fb04)))) else (if p < 321 then (if p < 319 then (0x18143d192cee60d81218d5f4859af2,11,0x13d90c3e4f6402f13d8e6b84f62cec13d88caa4f61ca993d83f1e4f5fca493d7b1884f5e92193d78b82) else (if p < 320 then (0x182a3c035aa05f182818bf714ab3d7,10,0x4f6ad3013daa7be4f6a34e93da67344f68d0b13da0d264f6736713d9c09a4f669c593d98090) else (0x183e3c035b7e5f183c18bf709158f9,8,0x4f7137013dc0db64f6f02a93db8d224f6dce793db679c4f6c9c493dacd84))) else (if p < 323 then (if p < 322 then (0x184e3b647d585e184c18b2aa6411a7,10,0x4f76c6e13dda5364f762ec93dd7e304f73c8693dce6184f7332513dca60e4f7202213dc7386) else (0x18623b647e9a5e186018b2a95bb91c,11,0x13df48b84f7cbcd13defc2c4f7af2893deb0a04f7a28693de63944f7928413de240a4f77fa113ddf102)) else (if p < 324 then (0x18783b8c3a8e5e587618b5d759f94c,9,0x13e0f7bc4f82aec13e09eae4f81e0a13e05fa44f80e4793e006964f7f80413dfba8a) else (0x188a3b14f6e65d988818ac59c93c69,10,0x4f8996d93e2192a4f8802993e1f3a44f86a2613e182924f85a2393e15c8c4f850a213e11d02))))) else (if p < 332 then (if p < 328 then (if p < 326 then (0x189e3a2662325c189c1899694469b8,11,0x13e411ba4f8f7ec93e393264f8de8893e36d204f8d50713e32e164f8c88513e2e38a4f8b5a213e2bd04) else (if p < 327 then (0x18b43a9db48e5cd8b218a2db28057c,8,0x4f968ae93e532a84f9466913e50ca24f9336613e49b904f91d6293e45c06) else (0x18c439aef78c5b58c218900a585610,10,0x4f9d30f93e726b84f9c6ad93e6db2c4f9aa6913e690a04f9916513e6200e4f984e313e5d582))) else (if p < 330 then (if p < 329 then (0x18d8390fc4c05a58d61883870e75eb,10,0x4fa36cf93e890324fa1dcb93e852a84fa082813e8079c4f9fee693e7e2964f9f56513e7978a) else (0x18ec387088f25958ea18770acb35e1,9,0x13ea503a4fa8aed13ea12304fa816b93e9bba24fa5f4613e9328c4fa436193e90084)) else (if p < 331 then (0x18fe37f912505898fc186db537c4e2,11,0x13ebf53e4fafa6f13ebabb24fae7cc13eb86ac4fad86993eb2f9e4fac2a613eaf1944faa9c213ea8282) else (0x19143731e268575912185e36c8c413,9,0x13ed8dc04fb570e13ed12ac4fb3b6993ecaf9c4fb288693ec408a4fb0ce213ec1a84)))) else (if p < 336 then (if p < 334 then (if p < 333 then (0x1926366aa4c6561924184ec2f8ec7b,9,0x13ef17404fbaa4b93ee902a4fb9ae913ee469e4fb884613ee15964fb6c8193eda604) else (0x193836e23ac656d9361858003921c2,10,0x4fc128c93f0192a4fc004993eff5a44fbf42793ef92144fbd86313ef49884fbcf2193ef2482)) else (if p < 335 then (0x194c3692810856594a1851d7a60290,11,0x13f204ba4fc6bab13f171224fc592813f1409a4fc49e593f102904fc3d8393f0d1884fc2e6113f0ad82) else (0x1962357b5058549960183c675dd7ad,12,0x4fcebf013f397bc4fcdcad93f366b44fcd36c13f329aa4fcc74a13f2f8224fcb4e713f296124fc994293f24104))) else (if p < 338 then (if p < 337 then (0x197a352b7c1e541978183653100dc7,9,0x13f51cbc4fd412e13f4f8b64fd198793f44d9a4fd0a6513f41d924fd012393f3d306) else (0x198c3463ed2452d98a18271d9a9811,12,0x4fdae5013f6ad3e4fd992c93f64cae4fd902b13f603a24fd7de813f5ba964fd6ba513f596104fd5c6293f54182)) else (if p < 339 then (0x19a4337469025159a21814e6638ebf,9,0x13f8243c4fdfd2d13f7cf2e4fdedea93f793244fddba793f73e164fdc9a493f71a90) else (0x19b6334c7bce5119b41811de9105e0,9,0x13f9b2be4fe63ae13f946ac4fe4eaa93f921264fe3f6813f8cd184fe2a6493f86086)))))))) else (if p < 397 then (if p < 368 then (if p < 354 then (if p < 347 then (if p < 343 then (if p < 341 then (0x19c83284c0104fd9c61802caffb69c,11,0x13fb3f404feccef93fb1bba4febacc93fac7ac4feabea13faa3264fe99e713fa128e4fe7ba213f9ca02) else (if p < 342 then (0x19de320ce0da4f19dc17f9c5651014,11,0x13fcbf404ff29cf13fc9bba4ff20cd93fc5fb04ff0bea13fc17a44fef9e713fbab924fee7e413fb6306) else (0x19f43194fa824e59f217f0c526d86e,8,0x4ff8c8f93fe0eb84ff808d93fdeab24ff6eaa93fd4f984ff41c313fce386))) else (if p < 345 then (if p < 344 then (0x1a04314505264dda0217eac9d34078,8,0x4ffebef93ff8c384ffdd2d13ff50ae4ffcb2a13fed99a4ffad4513fe798a) else (0x1a1430a50bba4cda1217dede2c11e1,10,0x5004e30140114ba5003c2d1400d9b0500246914004a985000fa594001a9050000e313ffd304)) else (if p < 346 then (0x1a282f6500b84ada2617c718da7d3e,8,0x5009e2d940260b25008f6b1401f6a05007aa794018b8e5005fe314014402) else (0x1a382e74e734495a3617b551a8c826,12,0x5010b501403fe38500f6ec9403c3ae500e50994037c22500d66714032914500c4a41403068e500bba29402cb84)))) else (if p < 350 then (if p < 348 then (0x1a502e24de5e48da4e17af64cf02f0,8,0x50169f014056c36501582d140519a850137879404af96501230414045106) else (if p < 349 then (0x1a602e24db0648da5e17af6740355c,10,0x501c1cf1406f038501a78a94067aa450198e814061c945017b631405d68850172a19405b282) else (0x1a742d84afb247da7217a3a08dc69a,11,0x14088abe50219ee140850345020b2b9407e6a2501f6a81407b71a501e8059407718e501d3a214073604))) else (if p < 352 then (if p < 351 then (0x1a8a2d0c7e26471a88179ad808369d,9,0x1409f43c502746d9409aeb050262ea94095da25024e871408dc0c50234229408ad04) else (0x1a9c2ce4691c46da9a1797edd1b822,12,0x502da4f140b2f32502c92c140b0c2c502ba69940ade24502aec7940aa31a502a606140a80945029d64940a2f86)) else (if p < 353 then (0x1ab42d3497a0475ab2179dbef068b3,9,0x140caf3450328cc940c8cae503202b140c69a85030065940bde90502f4a3940b9884) else (0x1ac62c6c20ba461ac4178f35e998d6,9,0x140e50bc50388ad140e0bb05037feb940da29e50365e7140d74965034bc2940d1706))))) else (if p < 361 then (if p < 357 then (if p < 355 then (0x1ad82ba392e644dad61780bd848788,11,0x140fcebe503e7ed940f7d30503d9ab140f5aaa503cde9140efe1a503bca6140eb88e503a582140e7302) else (if p < 356 then (0x1aee2b2b33c4441aec1778161f705b,10,0x50452b0141127ba5043e6c94109d2250424a814105896504132514102a0e50401e2140fe582) else (0x1b022a3a6c2a429b001766ce121e27,7,0x1412a33c504a00d9412522e50483689411eb9c504752614116184))) else (if p < 359 then (if p < 358 then (0x1b102a124cb2425b0e1763eb6ccc3d,12,0x505046f1413fa38504fbed9413aa2a504dc481413659e504d3c694134398504c2a39412fe8c504b7219412c502) else (0x1b2829c1ffde41db26175e301d44a1,10,0x50562af9415743a505546d141546b2505434a1415012650537e81414bd9a50521041414618a)) else (if p < 360 then (0x1b3c2971aba2415b3a17587a1c2332,11,0x141702c0505b26d9416beb4505a72b941685aa50598e91416359c50587c61415fc925057c441415da0c) else (0x1b5228a8c6ea401b50174a400dacdf,11,0x141857bc50604ec1417fc2c505fc6a9417da26505ee2814178b98505dd2514176992505d4a394170e82)))) else (if p < 364 then (if p < 362 then (0x1b68278f7cce3e5b6617365c345ec8,9,0x1419d9c05066aee1419672c506546a1419452650643671419011a50632441418bd8e) else (if p < 363 then (0x1b7a276748723e1b7817338874ef01,9,0x141b2cbc506b74b941ac6aa506a929141a99a2506a0a7941a55965068cc41419fa86) else (0x1b8c269e3e843cdb8a172568c4f2f8,8,0x50727ef941c94bc507146c141c18a65070349141bf720506ece5141ba812))) else (if p < 366 then (if p < 365 then (0x1b9c264dcb343c5b9a171fc8ca41bc,10,0x50781ef941dcf3450768ab141d80a65075a88941d5fa05075207141d3d9a5074164141cb682) else (0x1bb025ace1283b5bae17148b3bf96b,12,0x507de50141f57ba507cd8d141f1f30507bcea141ed122507a646141e8e165079dc4941e568c50792a2941e2904)) else (if p < 367 then (0x1bc8264dd8183c5bc6171fbfb002bb,7,0x1420b238508242c942042a4508084794200a1a507ffe6141fa688) else (0x1bd6262598dc3c1bd4171cf399b167,10,0x5088e2f942201b45087d6c9421df2e508752b14219c22508566594212d0e50845a29420ea02)))))) else (if p < 382 then (if p < 375 then (if p < 371 then (if p < 369 then (0x1bea25d50f123b9be817176354b940,10,0x508e1ae942364b4508d3ac14232daa508c3091422ea9e508a7241422868c5089ee294226586) else (if p < 370 then (0x1bfe2492e076399bfc1701277e070a,12,0x5093fef9424ddb850934ad9424b1b050926cb1424902a5091bc91424371a50902e49423f58e508faa31423d388) else (0x1c1623f1bdd0389c1416f6116c81b7,10,0x5099b30142660be509878c9425e7a850977099425bb20509694714258316509506294253688))) else (if p < 373 then (if p < 372 then (0x1c2a23f1bd2c389c2816f611d6a154,9,0x1427abba509e54d94277430509da6b9427119e509bc261426cf92509a8e294268284) else (0x1c3c2328391e375c3a16e8475e2b24,9,0x142921be50a3d4d9428dfb250a248914285b9a50a142614283a9450a03a31427ed86)) else (if p < 374 then (0x1c4e225ea65e361c4c16da8707bbb5,11,0x142a6aba50a97ce142a493450a8a6b942a08a850a7f699429c69c50a69659429849050a562214293782) else (0x1c6421445f70345c6216c753a48cb3,9,0x142be94050af22e942b87ae50adc6a942b50a450ac125942ae31050aab01942aa104)))) else (if p < 378 then (if p < 376 then (0x1c76211c0570341c7416c49a06cfaf,10,0x50b4eef942d103650b3eac942cef3050b366b142c8d9e50b1b26142c569450b0562142bf482) else (if p < 377 then (0x1c8a2029f092329c8816b43b8fc851,12,0x50ba0ae942e773850b95ac942e41ae50b8dab142e20a850b7fe8942ddf9c50b6ce5142d938e50b5ca2142d5c04) else (0x1ca21ee7101a309ca0169e79f4a618,10,0x50bf1ed942fbdb450be1aa942f662450bd6c8942f259850bb903142ed98a50bb0e1942eb804))) else (if p < 380 then (if p < 379 then (0x1cb61e965132301cb416990e259b71,11,0x14314d3e50c50af14312db850c406c1430cba650c2ae81430a01e50c228694305f1250c0fe314301e86) else (0x1ccc1e1d2c4a2f5cca1690f0df1cec,8,0x50cac501432a7be50ca44e9432713450c84089432052050c792694316302)) else (if p < 381 then (0x1cdc1ebebd86305cda169bbb4b58cd,9,0x14340a4050cfd2f1433d4b650cf26d143389a850cd2071433281650cc4a49432e78a) else (0x1cee1e4588482f9cec1693a90c73c0,8,0x50d532f143537b850d458c9434d6a650d32e91434ab9e50d22e614343588))))) else (if p < 389 then (if p < 385 then (if p < 383 then (0x1cfe1d530f482e1cfc16838e515c82,11,0x1436b84050dab6f94368d3850d9e2d1436382850d86289435ed9a50d75e59435cd1450d6b039435970a) else (if p < 384 then (0x1d141d7b7a562e5d1216863c5ce7c4,11,0x1437f9bc50dfb8e9437b93050de64a94378ea850dde2914374e1c50dcba594370e9050dbe031436d886) else (0x1d2a1d530d302e1d2816838fa9ea8a,10,0x50e560f943938b850e43ac1438ee2a50e36099438cea450e264694386e9250e164394382e06))) else (if p < 387 then (if p < 386 then (0x1d3e1da3eea02e9d3c1688e43861a4,8,0x50ea5ee943a77b450e936b143a2da650e83681439cd9450e6b4394396d02) else (0x1d4e1d021a042d9d4c167e46d32083,9,0x143c0ac050efd6f143bb53050eeaeb943b8b2850ed5a7943b361850ec584943ad786)) else (if p < 388 then (0x1d601cd9a1642d5d5e167ba1c02433,9,0x143d323850f49ed943cf32c50f3a2a943cb3a050f2a47943c939a50f1523943c490c) else (0x1d721cb128362d1d701678fd0f23fb,10,0x50fa3ae943e843850f9b8d143e643250f93eb943df09c50f71a5143db19050f6462943d8608)))) else (if p < 393 then (if p < 391 then (if p < 390 then (0x1d861c6032382c9d841673b61334e9,10,0x50ff7ee943fca3650feaac143f6b2450fd848943f419c50fcb26143f219650fbb63143ecd06) else (0x1d9a1c0f34ea2c1d98166e73e9a9fa,11,0x1441433e5104e4f144119b6510410c9440a620510272794406794510176494403d8c5100a2214400902)) else (if p < 392 then (0x1db01be6b7802bddae166bd201392d,9,0x14429dc051094ec94421f2851080289441d61a5106dc51441978e51060a294417888) else (0x1dc21b6d2bca2b1dc01663f91a2a84,7,0x1443d6bc510e34b94436da8510d3a89443399e510c6a61442d18a))) else (if p < 395 then (if p < 394 then (0x1dd01aa28b6e29ddce1656ed575caa,9,0x1444e4305112c299444a62451124681444539451112249444298c51105021443f582) else (0x1de21a28f2aa291de0164f1cf55dcb,11,0x1446653a511968e144627ae5117f699445dea051172671445bf1a5116aa59445808e511532114454202)) else (if p < 396 then (0x1df819af519a285df6164751f7ebdf,10,0x511f3f01447bbbc511e44d14475eaa511c7e79447159c511c0261446f696511b84494469904) else (0x1e0c190d157e275e0a163cf860826a,10,0x512398d9448d23251231ec1448b32c512224914486a9e51212e61448188e511fe421447ee86))))))) else (if p < 425 then (if p < 411 then (if p < 404 then (if p < 400 then (if p < 398 then (0x1e20190d184a275e1e163cf68da4b2,12,0x5129930144a59be5128eee144a1cb251281eb9449e8a85126fe814498b16512604514496c905124be114492482) else (if p < 399 then (0x1e3817c8794c255e3616285c67c82d,6,0x512dbed144b3128512bd07144ac012512a5c2944a8306) else (0x1e44186ace6a265e421632a5d43c4b,12,0x513330e144cc2b651328ec144c8eac513212a944c70265131448144c329a5130a06144bea0c512f2e1944bb782))) else (if p < 402 then (if p < 401 then (0x1e5c18199d4425de5a162d8550257e,10,0x5138c8f944e1dba5137fcd144dd6ac513706a144da3a25135965944d288a5134261144cff82) else (0x1e701725fdbe245e6e161e2b8ebbdf,8,0x513d42d944f272e513c22a144ed59e513a604944e8e905139be2944e5084)) else (if p < 403 then (0x1e801683883c235e7e1613f6d7a10b,10,0x5142d0f1450813251418ab1450582a5140ea9145025a051406c7944fe894513f2a3944fa186) else (0x1e9416324b5822de92160eddd6026a,12,0x51480cf9451efba514792e1451d03451471ac9451569c5144e0594512e1451446441450fb8a5143c621450d282)))) else (if p < 407 then (if p < 405 then (0x1eac15e10694225eaa1609c9d455a8,9,0x145351c0514ccee945300b0514bd8b9452b9a25149f0594526892514978414524a8c) else (if p < 406 then (0x1ebe1567144a219ebc160232e58a8f,10,0x51522af9454803c51513ac94541126514fce81453ca98514eda51453ac12514e62394538e8c) else (0x1ed214c475d4209ed015f8182a1930,8,0x5156e6e94557cae515578a145554a651550289454f99451539641454db8e))) else (if p < 409 then (if p < 408 then (0x1ee213d0777e1f1ee015e8fa94d302,12,0x515c630145704bc515b98d9456dcb4515af8b94568ca45159b879456451651589c41456090a5157d619455eb04) else (0x1efa1421cd661f9ef815ee03b179bb,10,0x516116f1458313851604ec9457ebaa515f5c99457af9e515e6c69457550c515d06214572282)) else (if p < 410 then (0x1f0e13d06ea01f1f0c15e9001901bc,11,0x14598fbe5165ece94595db45164d4b145903a25163e481458e59c51627e3945881885161b4114586382) else (0x1f2413565a101e5f2215e17eb93c54,11,0x145abbba516a9ed945a9d34516a24c145a6b2a5168bc7945a259c5168466145a079651675631459cb8a))))) else (if p < 418 then (if p < 414 then (if p < 412 then (0x1f3a12dc3f041d9f3815da01667766,10,0x51700cf145bef38516f9ad945bb4ac516e329145b5a1a516cca4945b1e8e516c042145af786) else (if p < 413 then (0x1f4e128ad2b81d1f4c15d5063efe03,9,0x145d55c05174b6e145d10b25173f0b945cdea85172da8145c989a5171ee5145c2b84) else (0x1f60116dbfd81b5f5e15c3a619b541,11,0x145e7e3c5179d2e945e573451790ec145e1b285177a87945de09c5176ba4945da41051761c2945d7386))) else (if p < 416 then (if p < 415 then (0x1f7611967c681b9f7415c61fa832a1,8,0x517f12f945f9d36517daeb145f4424517cc08145eeb92517ac21945e9c82) else (0x1f86114501b41b1f8415c12d738674,9,0x14610a405183b0e9460a72c51824ca14608aa65181b281460138e517f881145fd882)) else (if p < 417 then (0x1f98116dc60e1b5f9615c3a2349be0,10,0x5189130146231bc51889ee9461f6305187b2b9461bb245186026146162925184ee294611d84) else (0x1fac107931dc19dfaa15b4e1dd76f4,11,0x14635738518ceac94631cac518c4ea9462f5a4518b6279462c49a518aea61462898e5189fe314626286)))) else (if p < 421 then (if p < 419 then (0x1fc20f0a403a179fc0159ecd3bdd56,9,0x1464aebe5191cec9464602e519108a14641ba051901c71463fe9a518fa859463a688) else (if p < 420 then (0x1fd40ee17796175fd2159c5b0db78f,12,0x5197c301465bf365196d4d1465a2b0519662b9465852a51957a894652d9851948c5946510925193c831464d586) else (0x1fec0e8fe27016dfea15977912ee51,8,0x519b6ac1466bdaa519a0879466659851994851466348e5198ae31465fa82))) else (if p < 423 then (if p < 422 then (0x1ffc0decaf6215dffa158dba8137aa,12,0x51a17d014681bb251a01cb9467feac519f8299467cd22519e98694678914519dda41467588a519d3e214673b84) else (0x20140d9b13761560121588dca890a6,10,0x51a60af146965b651a56ed14690da451a34e61468c91651a2b041468990c51a23e294687284)) else (if p < 424 then (0x20280cf7c93e146026157f2c269c3d,12,0x51ab04f946aa4b851aa1cc946a7d3051a9369946a43a451a8c28146a261e51a7da51469ec1251a6ca194699f82) else (0x20400ca6238813e03e157a543e5975,8,0x51affd0146bf6be51af88e946bd9b851ae7eb146b6f2251ad206946af188)))))) else (if p < 439 then (if p < 432 then (if p < 428 then (if p < 426 then (0x20500ca623f213e04e157a53f86b43,10,0x51b4cd0146d20bc51b458e946d03b651b326a946cc0a851b28c8946c901e51b1a45946c398c) else (if p < 427 then (0x20640ca623e813e062157a53f869e3,7,0x146e533c51b8dcd946de0a451b64e5146d8a9251b5de3946d5a88) else (0x20720c2b955613207015731d6a53fc,10,0x51be40f946f733851bce4b146f26a851bc2a8946f002051bacc4146e978a51b9e81146e7082))) else (if p < 430 then (if p < 429 then (0x20860c7d53b213a0841577e66e6c51,10,0x51c2e0f1470aeba51c1d6b947059a851c11691470021651bfbe4946fe69051bf4c3146fb686) else (0x209a0bd9d22612a098156e57362f2b,8,0x51c736d94719d2c51c5dc9147164a051c51e694713e9851c48449470d582)) else (if p < 431 then (0x20aa0b880d701220a8156991f08782,10,0x51ccb70147323be51cbd0d1472ce2c51ca788947295a051c996594725c9451c8b2294722288) else (0x20be0ae47a3a1120bc15600d3f9037,9,0x14745dc051d100e947411b051cf6091473cea251ceec79473b29c51cd70294734906)))) else (if p < 435 then (if p < 433 then (0x20d00b0d5f461160ce15626e3d9ffa,11,0x1475793c51d572d947549b251d4b6b147524aa51d3d081474d89a51d2ec514749f0e51d1e6194746602) else (if p < 434 then (0x20e60ae473061120e415601176abc3,11,0x1476b1be51da52e147681b451d994b947649a851d8fe9947623a051d84271476079a51d7d259475b108) else (0x20fc09c5fa280f60fa154f8a011eea,11,0x1477afb451de72c1477932e51de02a94775aa251dcfa714772b9851dc3e49477059051dbcc31476cd84))) else (if p < 437 then (if p < 436 then (0x211208a774440da110153f0a3d9c06,9,0x14790bbe51e39ad9478c93051e2deb14789a2651e1f8814783c1251e082314780d88) else (0x2124087e82ca0d6122153cb089e6be,10,0x51e9070147a25ba51e86ce1479ffb251e78eb1479d0a851e71e99479609051e55a39479440a)) else (if p < 438 then (0x21380788cc4e0be136152e9e792aac,11,0x147b6dc051ed6af147b34b451ec60b947b062a51eba89147ae0a251eb367947a8c9051e9c02947a5404) else (0x214e075fd3720ba14c152c491afd86,7,0x147c72b851f15ac947c4d3051f0c4a947c1ea651ef9a6947bca94))))) else (if p < 446 then (if p < 442 then (if p < 440 then (0x215c06e4eb380ae15a152547aaa8d9,11,0x147db83e51f698e947d9cb851f5b8b947d1a9c51f4446947ce29051f3663947cbd0851f2aa1147ca182) else (if p < 441 then (0x217206bbf4e80aa1701522f0cf708e,10,0x51fb66f147ebd3651fad2d147ea13051fa16a947e7c2851f9107147e319851f8a25947dd484) else (0x21860669fc9a0a2184151e49ec2f26,7,0x148002bc51ffbee147fe6b651fe709947f5b1851fd205147f0786))) else (if p < 444 then (if p < 443 then (0x21940640fb5409e192151bf971f6e0,10,0x5204f30148133be5203f0c9480e02c5202c889480a8a05201ea59480719452010a294801d82) else (0x21a8059cf7a008e1a61512b6c68474,9,0x148251bc520922e94822db4520844b9481feaa52078e91481c71e5205d0314816b0a)) else (if p < 445 then (0x21ba0573efb608a1b815106a21a2b3,12,0x520e0af94836638520d06c14832f2c520c4c99482f7a0520b4e61482b792520a92394828908520a00194826d02) else (0x21d20573ee1608a1d015106b0b61d2,9,0x1484a8be521256e94847a345211c4c94843aa652109e89483e794520f2e39483b008)))) else (if p < 450 then (if p < 448 then (if p < 447 then (0x21e404f8d4a007e1e21509861d8489,12,0x52175f01485c4bc5216ece9485a9b6521636c1485692852155a914853b9e5214ca71484fa9052133619484c384) else (0x21fc03b0809805e1fa14f72cea3e90,11,0x1486f2be521ba4f1486d7b8521b3ad9486bbb2521a5ea94867ba452191661486329452185e394860e8c)) else (if p < 449 then (0x2212023f0c5603a21014e2950260c7,8,0x52205cf948804ba521fa6d1487b2a8521e3a81487729a521d16414870502) else (0x2222019aceba02a22014d9739e1e77,9,0x148928ba52245ad9488fb30522312914888d985222105948872925221a6414883b06))) else (if p < 452 then (if p < 451 then (0x2234011f994e01e23214d29eaccf3f,10,0x522952f148a0bac522808a9489f0a652273079489959252260e394897a0c5225a2214894c02) else (0x224800cd70cc01624614ce137d1e90,10,0x522e270148b6dba522cdeb948b2e2c522c4e9948ae51c522abe4148aa60e522a2e2148a7884)) else (if p < 453 then (0x225c0029184c00625a14c501617350,10,0x5232a90148c7d365231d2d148c472a5230f8a148c23a2522fb25948bd110522efc3148ba486) else (0x2270007b4a6e00e26e14c987119639,3,0x148cce085233141948cb302))))))))))

def digit (x s b : ℕ) := (x >>> s) % (1 <<< b)

def decode (v : ℕ) : Reg :=
  let il : ℤ := (digit v 0 49 : ℤ) - 0
  let ll : ℤ := (digit v 73 32 : ℤ) - 2185769255
  let nz := digit v 105 13
  ⟨il, il + (digit v 49 13 : ℤ), (digit v 62 11 : ℤ) - 1879, ll, ll + (nz:ℤ), nz⟩

def offOf (c : ℕ) : ℕ := c % 128
def sgnOf (c : ℕ) : ℤ := if (c >>> 7) % 2 = 0 then 1 else -1
def binOf (c : ℕ) : ℕ := c >>> 8

def replay : ℕ → ℕ → ℕ → ℕ → Reg → Reg
  | 0, _, _, _, s => s
  | k+1, w, r, base, s =>
    if offOf (w % 1073741824) ≤ r then
      replay k (w >>> 30) r base
        (update s (sgnOf (w % 1073741824)) (binOf (w % 1073741824)) (base + offOf (w % 1073741824) - 1))
    else s

def find : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _ => none
  | k+1, w, r => if offOf (w % 1073741824) = r then some (w % 1073741824) else find k (w >>> 30) r

def sorted : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, w, lb => decide (lb < offOf (w % 1073741824)) && sorted k (w >>> 30) (offOf (w % 1073741824))

-- the register table: data n = record n for n up to 29000 (read_correct below)
def data (n : ℕ) : Reg :=
  let s := storage (n/64)
  replay s.2.1 s.2.2 (n % 64 + 1) (64*(n/64)) (decode s.1)

theorem replay_low {k w lb base : ℕ} {s : Reg} (h : sorted k w lb = true) : replay k w lb base s = s := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [sorted, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [replay]
    rw [if_neg (by omega)]

theorem find_low {k w lb r : ℕ} (h : sorted k w lb = true) (hr : r ≤ lb) : find k w r = none := by
  induction k generalizing w lb with
  | zero => rfl
  | succ k ih =>
    simp only [sorted, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [find]
    rw [if_neg (by omega)]
    exact ih h.2 (by omega)

theorem replay_succ {k w lb base r : ℕ} {s : Reg} (h : sorted k w lb = true) (hr : lb ≤ r) :
    replay k w (r+1) base s = match find k w (r+1) with
      | some c => update (replay k w r base s) (sgnOf c) (binOf c) (base + r)
      | none => replay k w r base s := by
  induction k generalizing w lb s with
  | zero => rfl
  | succ k ih =>
    simp only [sorted, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    by_cases lo : offOf (w % 1073741824) ≤ r
    · have e1 : offOf (w % 1073741824) ≤ r+1 := by omega
      have e2 : offOf (w % 1073741824) ≠ r+1 := by omega
      simp only [replay, find, if_pos e1, if_pos lo, if_neg e2]
      exact ih h2 lo
    · by_cases eq : offOf (w % 1073741824) = r+1
      · have e1 : offOf (w % 1073741824) ≤ r+1 := by omega
        simp only [replay, find, if_pos e1, if_neg lo, if_pos eq]
        rw [eq] at h2
        rw [replay_low h2]
        congr 1
        omega
      · have e1 : ¬ offOf (w % 1073741824) ≤ r+1 := by omega
        simp only [replay, find, if_neg e1, if_neg lo, if_neg eq]
        rw [find_low h2 (by omega)]

def dcheck (d : ℕ) : Bool :=
  let s := storage (d/64)
  match find s.2.1 s.2.2 (d % 64 + 1) with
  | none => decide (moeb d = 0)
  | some c =>
    let j := binOf c
    let p := pw 22 j
    let r := mul p unit
    decide (moeb d = sgnOf c ∧ j < 4194304 ∧ exactEdge p = true ∧ exactEdge r = true ∧
      up p.1 ≤ d ∧ d < up r.1)

def sortedOK (p : ℕ) : Bool := sorted (storage p).2.1 (storage p).2.2 0

def linkOK (p : ℕ) : Bool :=
  decide (decode (storage (p+1)).1 = replay (storage p).2.1 (storage p).2.2 64 (64*p) (decode (storage p).1))

theorem step_ok {n : ℕ} (ok : dcheck (n+1) = true) (so : sortedOK ((n+1)/64) = true)
    (li : 0 < (n+1)/64 → linkOK ((n+1)/64-1) = true) (prev : data n = record n) :
    data (n+1) = record (n+1) := by
  simp only [dcheck] at ok
  unfold sortedOK at so
  have before : data n = replay (storage ((n+1)/64)).2.1 (storage ((n+1)/64)).2.2 ((n+1) % 64)
      (64*((n+1)/64)) (decode (storage ((n+1)/64)).1) := by
    by_cases r0 : (n+1) % 64 = 0
    · have pp : 0 < (n+1)/64 := by omega
      have l := li pp
      simp only [linkOK, decide_eq_true_eq] at l
      have e1 : n/64 = (n+1)/64-1 := by omega
      have e2 : n % 64 + 1 = 64 := by omega
      have e3 : (n+1)/64-1+1 = (n+1)/64 := by omega
      rw [r0, replay_low so]
      unfold data
      rw [e1, e2]
      rw [e3] at l
      exact l.symm
    · have e1 : n/64 = (n+1)/64 := by omega
      have e2 : n % 64 + 1 = (n+1) % 64 := by omega
      unfold data
      rw [e1, e2]
  have after := replay_succ (base:=64*((n+1)/64)) (s:=decode (storage ((n+1)/64)).1) so
    (Nat.zero_le ((n+1) % 64))
  have dd : 64*((n+1)/64) + (n+1) % 64 = n+1 := by omega
  rw [← before, dd] at after
  have dataD : data (n+1) = replay (storage ((n+1)/64)).2.1 (storage ((n+1)/64)).2.2 ((n+1) % 64 + 1)
      (64*((n+1)/64)) (decode (storage ((n+1)/64)).1) := rfl
  rw [dataD, after, record, prev]
  cases hf : find (storage ((n+1)/64)).2.1 (storage ((n+1)/64)).2.2 ((n+1) % 64 + 1) with
  | none =>
    rw [hf] at ok
    have hz : moeb (n+1) = 0 := of_decide_eq_true ok
    simp only
    rw [hz, no_change]
  | some c =>
    rw [hf] at ok
    obtain ⟨hm, cap, e1, e2, above, below⟩ := of_decide_eq_true ok
    have j := bin_of_cert cap e1 e2 above below (Nat.succ_pos n)
    simp only
    rw [hm, j]

def batch (f len : ℕ) := (List.range len).all fun i => dcheck (f+i+1)

def Valid (f len : ℕ) : Prop := ∀ (i : ℕ), (f ≤ i) → (i < f + len) → dcheck (i+1) = true

theorem checked {f len : ℕ} (h : batch f len=true) : Valid f len := by
  intro i lo hi
  have found : i - f ∈ List.range len := List.mem_range.mpr (by omega)
  have v := List.all_eq_true.mp h (i-f) found
  simpa only [Nat.add_sub_of_le lo] using v

theorem join {s l r : ℕ} (a : Valid s l) (b : Valid (s+l) r) : Valid s (l+r) := by
  intro i lo hi
  by_cases h : i < s+l
  · exact a i lo h
  · exact b i (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem pagesSorted : (List.range 454).all sortedOK = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem pagesLinked : (List.range 453).all linkOK = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers0 : PLift (Valid 0 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers500 : PLift (Valid 500 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers1000 : PLift (Valid 1000 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers1500 : PLift (Valid 1500 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers2000 : PLift (Valid 2000 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers2500 : PLift (Valid 2500 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers3000 : PLift (Valid 3000 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers3500 : PLift (Valid 3500 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers4000 : PLift (Valid 4000 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers4500 : PLift (Valid 4500 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers5000 : PLift (Valid 5000 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers5500 : PLift (Valid 5500 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers6000 : PLift (Valid 6000 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers6500 : PLift (Valid 6500 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers7000 : PLift (Valid 7000 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers7500 : PLift (Valid 7500 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers8000 : PLift (Valid 8000 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers8500 : PLift (Valid 8500 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers9000 : PLift (Valid 9000 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers9500 : PLift (Valid 9500 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers10000 : PLift (Valid 10000 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers10500 : PLift (Valid 10500 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers11000 : PLift (Valid 11000 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers11500 : PLift (Valid 11500 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers12000 : PLift (Valid 12000 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers12500 : PLift (Valid 12500 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers13000 : PLift (Valid 13000 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers13500 : PLift (Valid 13500 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers14000 : PLift (Valid 14000 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers14500 : PLift (Valid 14500 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers15000 : PLift (Valid 15000 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers15500 : PLift (Valid 15500 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers16000 : PLift (Valid 16000 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers16500 : PLift (Valid 16500 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers17000 : PLift (Valid 17000 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers17500 : PLift (Valid 17500 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers18000 : PLift (Valid 18000 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers18500 : PLift (Valid 18500 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers19000 : PLift (Valid 19000 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers19500 : PLift (Valid 19500 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers20000 : PLift (Valid 20000 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers20500 : PLift (Valid 20500 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers21000 : PLift (Valid 21000 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers21500 : PLift (Valid 21500 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers22000 : PLift (Valid 22000 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers22500 : PLift (Valid 22500 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers23000 : PLift (Valid 23000 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers23500 : PLift (Valid 23500 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers24000 : PLift (Valid 24000 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers24500 : PLift (Valid 24500 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers25000 : PLift (Valid 25000 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers25500 : PLift (Valid 25500 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers26000 : PLift (Valid 26000 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers26500 : PLift (Valid 26500 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers27000 : PLift (Valid 27000 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers27500 : PLift (Valid 27500 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers28000 : PLift (Valid 28000 500) :=
  ⟨checked (by decide +kernel)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def registers28500 : PLift (Valid 28500 500) :=
  ⟨checked (by decide +kernel)⟩

theorem every : Valid 0 29000 := (join (join (join (join (join registers0.down (join registers500.down registers1000.down)) (join (join registers1500.down registers2000.down) (join registers2500.down registers3000.down))) (join (join registers3500.down (join registers4000.down registers4500.down)) (join (join registers5000.down registers5500.down) (join registers6000.down registers6500.down)))) (join (join (join registers7000.down (join registers7500.down registers8000.down)) (join (join registers8500.down registers9000.down) (join registers9500.down registers10000.down))) (join (join (join registers10500.down registers11000.down) (join registers11500.down registers12000.down)) (join (join registers12500.down registers13000.down) (join registers13500.down registers14000.down))))) (join (join (join (join registers14500.down (join registers15000.down registers15500.down)) (join (join registers16000.down registers16500.down) (join registers17000.down registers17500.down))) (join (join registers18000.down (join registers18500.down registers19000.down)) (join (join registers19500.down registers20000.down) (join registers20500.down registers21000.down)))) (join (join (join registers21500.down (join registers22000.down registers22500.down)) (join (join registers23000.down registers23500.down) (join registers24000.down registers24500.down))) (join (join (join registers25000.down registers25500.down) (join registers26000.down registers26500.down)) (join (join registers27000.down registers27500.down) (join registers28000.down registers28500.down))))))

theorem data_zero : data 0 = record 0 := by decide +kernel

theorem read_correct {n : ℕ} (hn : n ≤ 29000) : data n=record n := by
  induction n with
  | zero => exact data_zero
  | succ n ih =>
    have so := List.all_eq_true.mp pagesSorted ((n+1)/64) (List.mem_range.mpr (by omega))
    have li : 0 < (n+1)/64 → linkOK ((n+1)/64-1) = true := fun _ =>
      List.all_eq_true.mp pagesLinked ((n+1)/64-1) (List.mem_range.mpr (by omega))
    exact step_ok (every n (Nat.zero_le _) (by omega)) so li (ih (by omega))

theorem nz_at_top : (data 29000).nz = 4411 := by decide +kernel

-- what the mesh consumes: for x/B <= 29000 the table gives the center box and nz exactly
theorem center_at {B x : ℕ} (h : x/B ≤ 29000) :
    centerUse B x (logBin x) (logBin B) (data (x/B)) = Ap105Center.center B x := by
  rw [read_correct h]; exact center_use B x

theorem nz_at {B x : ℕ} (h : x/B ≤ 29000) : (data (x/B)).nz = (Ap105Long.nonzeroDivs B x).card := by
  rw [read_correct h]; exact nz_use B x

end Ap105ThreshRegs
end


/-!
Workstream W5, cells: an evaluation-friendly computation of the per-node reference box. Every
operation is a Nat primitive, every large intermediate is forced once with `bindN`, and signed
quantities are carried with offsets and checked subtractions (a flag records that no subtraction
truncated). Node data: x = edge (J i) by `edgeR`, the register at t = x / 10^9 by `regR` (replay of
the ported page storage), the center box and the reference thresholds by `cellV`.
-/

section
namespace Ap105ThreshCells

/-- force a Nat to a literal before continuing -/
def bindN {α : Type} (n : ℕ) (f : ℕ → α) : α := match n with
  | 0 => f 0
  | Nat.succ k => f (Nat.succ k)

theorem bindN_eq {α : Type} (n : ℕ) (f : ℕ → α) : bindN n f = f n := by cases n <;> rfl

/-- interval product of the edge engine (same as `Ap105Edges.mul`) -/
def mulR (a b c d : ℕ) : ℕ × ℕ :=
  (Nat.div (Nat.mul a c) 5192296858534827628530496329220096,
   Nat.div (Nat.add (Nat.mul b d) 5192296858534827628530496329220095) 5192296858534827628530496329220096)

/-- fuel powering of the bin step, forced at every level (agrees with `atIndex` below 2^k) -/
def pwR : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (5192296858534827628530496329220096, 5192296858534827628530496329220096)
  | k+1, j =>
    match pwR k (Nat.div j 2) with
    | (a, b) =>  
      match mulR a b a b with
      | (c, d) =>  
        bif Nat.beq (Nat.mod j 2) 0 then (c, d)
        else mulR c d 5192336472767200872459022959186194 5192336472767200872459022959186195

/-- lower end of the tile seed for tiles below 15872 (the packed large and mid tables) -/
def seedR (b : ℕ) : ℕ :=
  Nat.div
    (Nat.mul (Nat.mod (Nat.shiftRight Ap105Seeds.largePacked (Nat.mul 320 (Nat.div b 128))) (Nat.shiftLeft 1 160))
      (Nat.mod (Nat.shiftRight Ap105Seeds.midPacked (Nat.mul 256 (Nat.mod b 128))) (Nat.shiftLeft 1 128)))
    5192296858534827628530496329220096

/-- the certified edge of bin j (agrees with `Ap105Tiles.edge j` on the node range) -/
def edgeR (j : ℕ) : ℕ :=
  let s := (seedR (Nat.div j 256));
  match pwR 8 (Nat.mod j 256) with
  | (p, _) => 
    Nat.div (Nat.add (Nat.mul s p) 26959946667150639794667015087019630673637144422540572481103610249215)
      26959946667150639794667015087019630673637144422540572481103610249216

/-- register state with offsets: il, iu, mass + 1879, ll + 2185769255, lu + 2185769255, nz, flag -/
abbrev St := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- replay of at most k page changes up to offset r (Nat form of `Ap105ThreshRegs.replay`) -/
def repR : ℕ → ℕ → ℕ → ℕ → St → St
  | 0, _, _, _, s => s
  | k+1, w, r, base, (il, iu, ma, ll, lu, nz, ok) =>
    let c := (Nat.mod w 1073741824);
    let off := (Nat.mod c 128);
    bif Nat.ble off r then
      let d := (Nat.sub (Nat.add base off) 1);
      let j := (Nat.shiftRight c 8);
      let fl := (Nat.div 281474976710656 d);
      let fc := (Nat.div (Nat.add 281474976710656 (Nat.sub d 1)) d);
      bif Nat.beq (Nat.mod (Nat.shiftRight c 7) 2) 0 then
        let il := (Nat.add il fl); let iu := (Nat.add iu fc);
        let ma := (Nat.add ma 1); let ll := (Nat.add ll j);
        let lu := (Nat.add lu (Nat.add j 1)); let nz := (Nat.add nz 1);
        repR k (Nat.shiftRight w 30) r base (il, iu, ma, ll, lu, nz, ok)
      else
        let ok := (bif Nat.ble fc il && Nat.ble fl iu && Nat.ble 1 ma && Nat.ble (Nat.add j 1) ll &&
          Nat.ble j lu then ok else 0);
        let il := (Nat.sub il fc); let iu := (Nat.sub iu fl);
        let ma := (Nat.sub ma 1); let ll := (Nat.sub ll (Nat.add j 1));
        let lu := (Nat.sub lu j); let nz := (Nat.add nz 1);
        repR k (Nat.shiftRight w 30) r base (il, iu, ma, ll, lu, nz, ok)
    else (il, iu, ma, ll, lu, nz, ok)

/-- checkpoint decoding with offsets (Nat form of `Ap105ThreshRegs.decode`) -/
def decR (v : ℕ) : St :=
  let il := Nat.mod v (Nat.shiftLeft 1 49)
  let ll := Nat.mod (Nat.shiftRight v 73) (Nat.shiftLeft 1 32)
  let nz := Nat.mod (Nat.shiftRight v 105) (Nat.shiftLeft 1 13)
  (il, Nat.add il (Nat.mod (Nat.shiftRight v 49) (Nat.shiftLeft 1 13)),
   Nat.mod (Nat.shiftRight v 62) (Nat.shiftLeft 1 11), ll, Nat.add ll nz, nz, 1)

/-- the register at t, offsets as in `St` (Nat form of `Ap105ThreshRegs.data`) -/
def regR (t : ℕ) : St :=
  match Ap105ThreshRegs.storage (Nat.div t 64) with
  | (v, k, w) =>   
    match decR v with
    | (il, iu, ma, ll, lu, nz, ok) =>
         
       
      repR k w (Nat.add (Nat.mod t 64) 1) (Nat.mul 64 (Nat.div t 64)) (il, iu, ma, ll, lu, nz, ok)

/-- lower ends of exp((J i mod 256)/2^17) for the 32 residues 21 + 8k of the node bins, 113-bit lanes -/
def lowTab : ℕ := 0x8003400a9016e2cfdb3058a34ee8c000a000c800a6ab12d5896ac05d200fd3e8c8d0f47a110fc466a947d007a9d53cd58d3fd8fc99af71bf8803b4db8ade9ecbe6617b7773698c01ca667bc6e2589c9429e616396200dd2fb91d8dd9abf0a2125d1557006a962a32bec16316930df9023c80334a43eeaffc545f7c2b9796ddc018a4bd639a9e2066cfb83e72d2a00bd22e68b3c4f91777264156a51005a900102baee59934cc94de24b802b474f62c05a87f9b84dd046f24014a353236bd972020ae863929fe009d1814b60dd6bca826ea27799d004a8ad82d4731afac4aff66bfc2802344db021812cc9a409b61d8b1c010a228f7e06d3e16bbfb0fea112007d0f437df79d55a8b5533ea42b003a86afa25e628e980d9f3239e9801b42e6c4b4b0c0edee50d91c37c00ca13edcf72f58c4088e09b2d56005d0872c2f0d221b77d73982b21002a838751fc586a18177bfd48ae80134172a2944026e68b08111a72c008a094ceaf35a6cb49e467f0bd6003d03a264f2a463227807962b15001a815f2c1deaf074c5bfdf12a4800b407e93b54cdbb8dc797a0ae04004a02ac907d6198f22cafe6270a001d00d243f843b94065f3625549000a803720c0f1fa7a2798abafab

def lowAt (k : ℕ) : ℕ := Nat.mod (Nat.shiftRight lowTab (Nat.mul 113 k)) (Nat.shiftLeft 1 113)

/-- the edge of node i: seed of tile J i / 256 times the low part of residue J i mod 256 -/
def edgeT (i : ℕ) : ℕ :=
  Nat.div (Nat.add (Nat.mul (seedR (Nat.div (Nat.add 3621653 (Nat.mul 8 i)) 256)) (lowAt (Nat.mod i 32)))
      26959946667150639794667015087019630673637144422540572481103610249215)
    26959946667150639794667015087019630673637144422540572481103610249216

/-- stage 3: thresholds and flag from the reference numerators -/
def st3 (fl a3 b3 a4 b4 : ℕ) : ℕ :=
  let vlo := (Nat.add (Nat.div (Nat.add (Nat.sub a3 b3) 15868193202863261133849640304639999)
    15868193202863261133849640304640000) 4834522686837799287521280);
  let vhi := (Nat.add (Nat.div (Nat.sub a4 b4) 15868193202863261133849640304640000)
    4834522686837799287521280);
  Nat.add (Nat.mod vlo 79228162514264337593543950336) (Nat.add (Nat.shiftLeft (Nat.mod vhi 79228162514264337593543950336) 96)
    (Nat.shiftLeft (bif Nat.beq fl 1 && Nat.ble b3 a3 && Nat.ble b4 a4 && Nat.ble 1 vlo &&
      Nat.blt vlo 9671406556917033397649408 && Nat.ble 1 vhi && Nat.blt vhi 9671406556917033397649408
      then 1 else 0) 192))

/-- stage 2: reference numerators from the center box -/
def st2 (fl j x nz clo chi : ℕ) : ℕ :=
  let p1 := (Nat.mul 25751126016000 clo);
  let q1 := (Nat.mul (Nat.mul 2276175254509074342970235289600 (Nat.mul nz 135)) (Nat.add j 1));
  let X := (Nat.mul x 298342842959013392281794679878451200);
  let a3 := (Nat.add (Nat.mul 121952 X) 18733855931225347269144573102550581694585346835087360000);
  let b3 := (Nat.mul 5856000 (Nat.sub p1 q1));
  let a4 := (Nat.add (Nat.mul 122048 X) 18733855931225347269144573102550581694585346835087360000);
  let b4 := (Nat.mul 5856000 (Nat.add (Nat.mul 25751126016000 chi)
    (Nat.mul (Nat.mul 2276175254509074342970235289600 (Nat.add (Nat.mul nz 135) 11)) (Nat.add j 1))));
  st3 (bif Nat.beq fl 1 && Nat.ble q1 p1 then 1 else 0) a3 b3 a4 b4

/-- stage 1: center box from x, j and the register -/
def st1 (ok t j x il iu ma ll lu nz : ℕ) : ℕ :=
  let ch := (bif Nat.ble 1879 ma then 2585168 else 2585167);
  let cl := (bif Nat.ble 1879 ma then 2585167 else 2585168);
  let a1 := (Nat.add (Nat.mul (Nat.mul x il) (Nat.sub j 131072))
    (Nat.mul 281474976710656000000000 (Nat.add (Nat.mul 1879 ch) 2185769255)));
  let b1 := (Nat.mul 281474976710656000000000 (Nat.add (Nat.mul ma ch) lu));
  let a2 := (Nat.add (Nat.mul (Nat.mul x iu) (Nat.sub (Nat.add j 1) 131072))
    (Nat.mul 281474976710656000000000 (Nat.add (Nat.mul 1879 cl) 2185769255)));
  let b2 := (Nat.mul 281474976710656000000000 (Nat.add (Nat.mul ma cl) ll));
  st2 (bif Nat.beq ok 1 && Nat.ble t 29000 && Nat.ble b1 a1 && Nat.ble b2 a2 then 1 else 0)
    j x nz (Nat.sub a1 b1) (Nat.sub a2 b2)

/-- one page change c (30 bits: offset+1 | sign bit | bin) applied to a state, base 64 q -/
def applyC (c base : ℕ) (s : St) : St :=
  match s with
  | (il, iu, ma, ll, lu, nz, ok) =>
    let d := Nat.sub (Nat.add base (Nat.mod c 128)) 1
    let j := Nat.shiftRight c 8
    let fl := Nat.div 281474976710656 d
    let fc := Nat.div (Nat.add 281474976710656 (Nat.sub d 1)) d
    bif Nat.beq (Nat.mod (Nat.shiftRight c 7) 2) 0 then
      (Nat.add il fl, Nat.add iu fc, Nat.add ma 1, Nat.add ll j, Nat.add lu (Nat.add j 1), Nat.add nz 1, ok)
    else
      (Nat.sub il fc, Nat.sub iu fl, Nat.sub ma 1, Nat.sub ll (Nat.add j 1), Nat.sub lu j, Nat.add nz 1,
        bif Nat.ble fc il && Nat.ble fl iu && Nat.ble 1 ma && Nat.ble (Nat.add j 1) ll && Nat.ble j lu
        then ok else 0)

/-- apply the leading changes of offset at most r; returns the remaining count, word and state -/
def adv : ℕ → ℕ → ℕ → ℕ → St → ℕ × ℕ × St
  | 0, w, _, _, s => (0, w, s)
  | k+1, w, r, base, s =>
    bif Nat.ble (Nat.mod (Nat.mod w 1073741824) 128) r then
      adv k (Nat.shiftRight w 30) r base (applyC (Nat.mod w 1073741824) base s)
    else (k+1, w, s)

/-- 192-bit packing of a state (fields masked to their widths); the flag bit also records that every
field fit its width -/
def packS (s : St) : ℕ :=
  match s with
  | (il, iu, ma, ll, lu, nz, ok) =>
    Nat.add (Nat.mod il 562949953421312) (Nat.add (Nat.shiftLeft (Nat.mod iu 562949953421312) 49)
      (Nat.add (Nat.shiftLeft (Nat.mod ma 2048) 98) (Nat.add (Nat.shiftLeft (Nat.mod ll 4294967296) 109)
      (Nat.add (Nat.shiftLeft (Nat.mod lu 4294967296) 141) (Nat.add (Nat.shiftLeft (Nat.mod nz 8192) 173)
        (Nat.shiftLeft (bif Nat.beq ok 1 && Nat.blt il 562949953421312 && Nat.blt iu 562949953421312 &&
          Nat.blt ma 2048 && Nat.blt ll 4294967296 && Nat.blt lu 4294967296 && Nat.blt nz 8192
          then 1 else 0) 186))))))

def unpackS (v : ℕ) : St :=
  (Nat.mod v 562949953421312, Nat.mod (Nat.shiftRight v 49) 562949953421312,
   Nat.mod (Nat.shiftRight v 98) 2048, Nat.mod (Nat.shiftRight v 109) 4294967296,
   Nat.mod (Nat.shiftRight v 141) 4294967296, Nat.mod (Nat.shiftRight v 173) 8192,
   Nat.mod (Nat.shiftRight v 186) 2)

/-- packed states for offsets r .. r+n-1 of one storage page (slot r-1 is the register at 64 q + r - 1) -/
def scan : ℕ → ℕ → ℕ → ℕ → ℕ → St → ℕ
  | 0, _, _, _, _, _ => 0
  | n+1, r, k, w, base, s =>
    match adv k w r base s with
    | (k', w', s') => Nat.add (packS s') (Nat.shiftLeft (scan n (Nat.add r 1) k' w' base s') 192)

/-- the 64 registers of storage page q, 192-bit slots -/
def regPage (q : ℕ) : ℕ :=
  match Ap105ThreshRegs.storage q with
  | (v, k, w) => scan 64 1 k w (Nat.mul 64 q) (decR v)

/-- storage pages q .. q+n-1 concatenated (12288 bits each) -/
def tabCat : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, q => Nat.add (regPage q) (Nat.shiftLeft (tabCat n (Nat.add q 1)) 12288)

/-- node cell with a register table covering storage pages qa .. qa+n-1 -/
def cellT (tab qa n i : ℕ) : ℕ :=
  bif Nat.blt i 55171 then
    let x := edgeT i
    let t := Nat.div x 1000000000
    let o := Nat.sub t (Nat.mul 64 qa)
    match unpackS (Nat.mod (Nat.shiftRight tab (Nat.mul 192 o)) (Nat.shiftLeft 1 192)) with
    | (il, iu, ma, ll, lu, nz, ok) =>
      st1 (bif Nat.ble (Nat.mul 64 qa) t && Nat.blt t (Nat.mul 64 (Nat.add qa n)) then ok else 0)
        t (Nat.add 3621653 (Nat.mul 8 i)) x il iu ma ll lu nz
  else Nat.shiftLeft 1 192

/-- 2^d cells from s with a shared register table, 256-bit stride -/
def pageT (tab qa n : ℕ) : ℕ → ℕ → ℕ
  | 0, s => cellT tab qa n s
  | d+1, s => Nat.add (pageT tab qa n d s)
      (Nat.shiftLeft (pageT tab qa n d (Nat.add s (Nat.shiftLeft 1 d))) (Nat.mul 256 (Nat.shiftLeft 1 d)))

/-- node page p (nodes 2048 p .. 2048 p + 2047): the register table spans the storage pages of its t range -/
def nodePage (p : ℕ) : ℕ :=
  let s := Nat.mul 2048 p
  let qa := Nat.div (Nat.div (edgeT s) 1000000000) 64
  let qb := Nat.div (Nat.div (edgeT (Nat.min (Nat.add s 2047) 55170)) 1000000000) 64
  let n := Nat.add (Nat.sub qb qa) 1
  pageT (tabCat n qa) qa n 11 s

end Ap105ThreshCells
end


/-!
Workstream W5, cached data: the 27 node pages (2048 nodes each, 256-bit cells), their flag checks,
and the two threshold tables in 96-bit lanes extracted from the pages.
-/

section
namespace Ap105ThreshPages
open Ap105ThreshCells

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def page0 : {v : ℕ // v = nodePage 0 ^^^ 0} := by
  refine ⟨?v, ?h⟩
  case h =>
    reduce
    rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def page1 : {v : ℕ // v = nodePage 1 ^^^ 0} := by
  refine ⟨?v, ?h⟩
  case h =>
    reduce
    rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def page2 : {v : ℕ // v = nodePage 2 ^^^ 0} := by
  refine ⟨?v, ?h⟩
  case h =>
    reduce
    rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def page3 : {v : ℕ // v = nodePage 3 ^^^ 0} := by
  refine ⟨?v, ?h⟩
  case h =>
    reduce
    rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def page4 : {v : ℕ // v = nodePage 4 ^^^ 0} := by
  refine ⟨?v, ?h⟩
  case h =>
    reduce
    rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def page5 : {v : ℕ // v = nodePage 5 ^^^ 0} := by
  refine ⟨?v, ?h⟩
  case h =>
    reduce
    rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def page6 : {v : ℕ // v = nodePage 6 ^^^ 0} := by
  refine ⟨?v, ?h⟩
  case h =>
    reduce
    rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def page7 : {v : ℕ // v = nodePage 7 ^^^ 0} := by
  refine ⟨?v, ?h⟩
  case h =>
    reduce
    rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def page8 : {v : ℕ // v = nodePage 8 ^^^ 0} := by
  refine ⟨?v, ?h⟩
  case h =>
    reduce
    rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def page9 : {v : ℕ // v = nodePage 9 ^^^ 0} := by
  refine ⟨?v, ?h⟩
  case h =>
    reduce
    rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def page10 : {v : ℕ // v = nodePage 10 ^^^ 0} := by
  refine ⟨?v, ?h⟩
  case h =>
    reduce
    rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def page11 : {v : ℕ // v = nodePage 11 ^^^ 0} := by
  refine ⟨?v, ?h⟩
  case h =>
    reduce
    rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def page12 : {v : ℕ // v = nodePage 12 ^^^ 0} := by
  refine ⟨?v, ?h⟩
  case h =>
    reduce
    rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def page13 : {v : ℕ // v = nodePage 13 ^^^ 0} := by
  refine ⟨?v, ?h⟩
  case h =>
    reduce
    rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def page14 : {v : ℕ // v = nodePage 14 ^^^ 0} := by
  refine ⟨?v, ?h⟩
  case h =>
    reduce
    rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def page15 : {v : ℕ // v = nodePage 15 ^^^ 0} := by
  refine ⟨?v, ?h⟩
  case h =>
    reduce
    rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def page16 : {v : ℕ // v = nodePage 16 ^^^ 0} := by
  refine ⟨?v, ?h⟩
  case h =>
    reduce
    rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def page17 : {v : ℕ // v = nodePage 17 ^^^ 0} := by
  refine ⟨?v, ?h⟩
  case h =>
    reduce
    rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def page18 : {v : ℕ // v = nodePage 18 ^^^ 0} := by
  refine ⟨?v, ?h⟩
  case h =>
    reduce
    rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def page19 : {v : ℕ // v = nodePage 19 ^^^ 0} := by
  refine ⟨?v, ?h⟩
  case h =>
    reduce
    rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def page20 : {v : ℕ // v = nodePage 20 ^^^ 0} := by
  refine ⟨?v, ?h⟩
  case h =>
    reduce
    rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def page21 : {v : ℕ // v = nodePage 21 ^^^ 0} := by
  refine ⟨?v, ?h⟩
  case h =>
    reduce
    rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def page22 : {v : ℕ // v = nodePage 22 ^^^ 0} := by
  refine ⟨?v, ?h⟩
  case h =>
    reduce
    rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def page23 : {v : ℕ // v = nodePage 23 ^^^ 0} := by
  refine ⟨?v, ?h⟩
  case h =>
    reduce
    rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def page24 : {v : ℕ // v = nodePage 24 ^^^ 0} := by
  refine ⟨?v, ?h⟩
  case h =>
    reduce
    rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def page25 : {v : ℕ // v = nodePage 25 ^^^ 0} := by
  refine ⟨?v, ?h⟩
  case h =>
    reduce
    rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def page26 : {v : ℕ // v = nodePage 26 ^^^ 0} := by
  refine ⟨?v, ?h⟩
  case h =>
    reduce
    rfl

/-- flag bits of a 2048-cell page: bit 192 of every 256-bit cell -/
def flagMask : ℕ := Nat.shiftLeft (Nat.div (Nat.sub (Nat.shiftLeft 1 524288) 1) (Nat.sub (Nat.shiftLeft 1 256) 1)) 192

theorem flags0 : Nat.land (page0.val) flagMask = flagMask := by decide +kernel

theorem flags1 : Nat.land (page1.val) flagMask = flagMask := by decide +kernel

theorem flags2 : Nat.land (page2.val) flagMask = flagMask := by decide +kernel

theorem flags3 : Nat.land (page3.val) flagMask = flagMask := by decide +kernel

theorem flags4 : Nat.land (page4.val) flagMask = flagMask := by decide +kernel

theorem flags5 : Nat.land (page5.val) flagMask = flagMask := by decide +kernel

theorem flags6 : Nat.land (page6.val) flagMask = flagMask := by decide +kernel

theorem flags7 : Nat.land (page7.val) flagMask = flagMask := by decide +kernel

theorem flags8 : Nat.land (page8.val) flagMask = flagMask := by decide +kernel

theorem flags9 : Nat.land (page9.val) flagMask = flagMask := by decide +kernel

theorem flags10 : Nat.land (page10.val) flagMask = flagMask := by decide +kernel

theorem flags11 : Nat.land (page11.val) flagMask = flagMask := by decide +kernel

theorem flags12 : Nat.land (page12.val) flagMask = flagMask := by decide +kernel

theorem flags13 : Nat.land (page13.val) flagMask = flagMask := by decide +kernel

theorem flags14 : Nat.land (page14.val) flagMask = flagMask := by decide +kernel

theorem flags15 : Nat.land (page15.val) flagMask = flagMask := by decide +kernel

theorem flags16 : Nat.land (page16.val) flagMask = flagMask := by decide +kernel

theorem flags17 : Nat.land (page17.val) flagMask = flagMask := by decide +kernel

theorem flags18 : Nat.land (page18.val) flagMask = flagMask := by decide +kernel

theorem flags19 : Nat.land (page19.val) flagMask = flagMask := by decide +kernel

theorem flags20 : Nat.land (page20.val) flagMask = flagMask := by decide +kernel

theorem flags21 : Nat.land (page21.val) flagMask = flagMask := by decide +kernel

theorem flags22 : Nat.land (page22.val) flagMask = flagMask := by decide +kernel

theorem flags23 : Nat.land (page23.val) flagMask = flagMask := by decide +kernel

theorem flags24 : Nat.land (page24.val) flagMask = flagMask := by decide +kernel

theorem flags25 : Nat.land (page25.val) flagMask = flagMask := by decide +kernel

theorem flags26 : Nat.land (page26.val) flagMask = flagMask := by decide +kernel

/-- lanes [off, off+96) of each 256-bit cell of a 2^d-cell block, repacked in 96-bit lanes -/
def compact (off : ℕ) : ℕ → ℕ → ℕ
  | 0, v => Nat.mod (Nat.shiftRight v off) (Nat.shiftLeft 1 96)
  | d+1, v => Nat.add (compact off d (Nat.mod v (Nat.shiftLeft 1 (Nat.mul 256 (Nat.shiftLeft 1 d)))))
      (Nat.shiftLeft (compact off d (Nat.shiftRight v (Nat.mul 256 (Nat.shiftLeft 1 d)))) (Nat.mul 96 (Nat.shiftLeft 1 d)))

/-- the 27 page values -/
noncomputable def pageVal (p : ℕ) : ℕ :=
  (bif Nat.blt p 13 then (bif Nat.blt p 6 then (bif Nat.blt p 3 then (bif Nat.blt p 1 then page0.val else (bif Nat.blt p 2 then page1.val else page2.val)) else (bif Nat.blt p 4 then page3.val else (bif Nat.blt p 5 then page4.val else page5.val))) else (bif Nat.blt p 9 then (bif Nat.blt p 7 then page6.val else (bif Nat.blt p 8 then page7.val else page8.val)) else (bif Nat.blt p 11 then (bif Nat.blt p 10 then page9.val else page10.val) else (bif Nat.blt p 12 then page11.val else page12.val)))) else (bif Nat.blt p 20 then (bif Nat.blt p 16 then (bif Nat.blt p 14 then page13.val else (bif Nat.blt p 15 then page14.val else page15.val)) else (bif Nat.blt p 18 then (bif Nat.blt p 17 then page16.val else page17.val) else (bif Nat.blt p 19 then page18.val else page19.val))) else (bif Nat.blt p 23 then (bif Nat.blt p 21 then page20.val else (bif Nat.blt p 22 then page21.val else page22.val)) else (bif Nat.blt p 25 then (bif Nat.blt p 24 then page23.val else page24.val) else (bif Nat.blt p 26 then page25.val else page26.val)))))

/-- table of a lane offset over all 27 pages: Σ_p compact(page p) · 2^(96·2048·p) -/
noncomputable def tableOf (off : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => Nat.add (tableOf off n) (Nat.shiftLeft (compact off 11 (pageVal n)) (Nat.mul 196608 n))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def loTab : {v : ℕ // v = tableOf 0 27 ^^^ 0} := by
  refine ⟨?v, ?h⟩
  case h =>
    reduce
    rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def hiTab : {v : ℕ // v = tableOf 96 27 ^^^ 0} := by
  refine ⟨?v, ?h⟩
  case h =>
    reduce
    rfl

end Ap105ThreshPages
end


/-!
Workstream W5, proof of the threshold tables. Group E: the computed edges are the node edges.
Group R: the register tables hold `record t`. Group A: a flagged cell holds the two reference
thresholds. Group W: pages, flags and the 96-bit repacking. `tables_spec` assembles them.
-/

section
namespace Ap105ThreshProof
open Ap105Words Ap105Edges Ap105Spec Ap105ResolvedCoarse Ap105Boxes Ap105ThreshCells Ap105ThreshPages
open Ap105Registers Ap105BudgetMesh

/-! ### Group E: edges -/

theorem w5e_low_all :
    (List.range 32).all (fun k => lowAt k == (atIndex ((21 + 8*k) % 256)).1) = true := by
  decide +kernel

theorem lowAt_eq {k : ℕ} (hk : k < 32) : lowAt k = (atIndex ((21 + 8*k) % 256)).1 :=
  beq_iff_eq.mp (List.all_eq_true.mp w5e_low_all k (List.mem_range.mpr hk))

theorem seedR_eq {b : ℕ} (hb : b < 15872) : seedR b = (Ap105Seeds.seed b).1 := by
  have h : Nat.blt b 15872 = true := Nat.blt_eq.mpr hb
  unfold Ap105Seeds.seed
  rw [h]
  rfl

theorem edgeT_eq {i : ℕ} (hi : i ≤ 55170) : edgeT i = xAt i := by
  have hb : (3621653 + 8*i)/256 < 15872 := by omega
  have hr : (21 + 8*(i % 32)) % 256 = (3621653 + 8*i) % 256 := by omega
  have hs := seedR_eq hb
  have hl := lowAt_eq (k := i % 32) (Nat.mod_lt _ (by decide))
  rw [hr] at hl
  show ((seedR ((3621653 + 8*i)/256)) * lowAt (i % 32) +
      26959946667150639794667015087019630673637144422540572481103610249215) /
      26959946667150639794667015087019630673637144422540572481103610249216 =
    Ap105Tiles.ceilProd (Ap105Tiles.seedAt ((3621653 + 8*i)/256)).1 (atIndex ((3621653 + 8*i) % 256)).1
  rw [hs, hl]
  rfl

/-! ### Group R: register tables -/

/-- register of an offset state -/
def regOf (s : St) : Reg :=
  ⟨(s.1:ℤ), (s.2.1:ℤ), (s.2.2.1:ℤ) - 1879, (s.2.2.2.1:ℤ) - 2185769255, (s.2.2.2.2.1:ℤ) - 2185769255,
    s.2.2.2.2.2.1⟩

/-- 192-bit slot r of a packed table -/
def slot (v r : ℕ) : ℕ := Nat.mod (Nat.shiftRight v (Nat.mul 192 r)) (Nat.shiftLeft 1 192)

theorem w5r_ad (a b : ℕ) : Nat.add a b = a + b := rfl
theorem w5r_sb (a b : ℕ) : Nat.sub a b = a - b := rfl
theorem w5r_md (a b : ℕ) : Nat.mod a b = a % b := rfl
theorem w5r_dv (a b : ℕ) : Nat.div a b = a / b := rfl
theorem w5r_sr (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
theorem w5r_sl (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl

theorem w5r_packS_eq (il iu ma ll lu nz ok : ℕ) : packS (il, iu, ma, ll, lu, nz, ok) =
    il % 562949953421312 + ((iu % 562949953421312) <<< 49 + ((ma % 2048) <<< 98 +
      ((ll % 4294967296) <<< 109 + ((lu % 4294967296) <<< 141 + ((nz % 8192) <<< 173 +
        (bif Nat.beq ok 1 && Nat.blt il 562949953421312 && Nat.blt iu 562949953421312 &&
          Nat.blt ma 2048 && Nat.blt ll 4294967296 && Nat.blt lu 4294967296 && Nat.blt nz 8192
          then 1 else 0) <<< 186))))) := rfl

theorem w5r_unpackS_eq (v : ℕ) : unpackS v = (v % 562949953421312, (v >>> 49) % 562949953421312,
    (v >>> 98) % 2048, (v >>> 109) % 4294967296, (v >>> 141) % 4294967296, (v >>> 173) % 8192,
    (v >>> 186) % 2) := rfl

theorem w5r_scan_succ (n r k w base : ℕ) (s : St) : scan (n+1) r k w base s =
    packS (adv k w r base s).2.2 + scan n (r+1) (adv k w r base s).1 (adv k w r base s).2.1 base
      (adv k w r base s).2.2 <<< 192 := rfl

theorem w5r_scan_zero (r k w base : ℕ) (s : St) : scan 0 r k w base s = 0 := rfl

theorem w5r_tabCat_succ (n q : ℕ) : tabCat (n+1) q = regPage q + tabCat n (q+1) <<< 12288 := rfl

theorem w5r_regPage_eq (q : ℕ) : regPage q = scan 64 1 (Ap105ThreshRegs.storage q).2.1
    (Ap105ThreshRegs.storage q).2.2 (64*q) (decR (Ap105ThreshRegs.storage q).1) := rfl

theorem w5r_cond_le (b : Bool) : (bif b then 1 else 0 : ℕ) ≤ 1 := by
  cases b
  · exact Nat.zero_le 1
  · exact Nat.le_refl 1

theorem w5r_packS_lt (s : St) : packS s < 2^192 := by
  obtain ⟨il, iu, ma, ll, lu, nz, ok⟩ := s
  rw [w5r_packS_eq]
  have hf := w5r_cond_le (Nat.beq ok 1 && Nat.blt il 562949953421312 && Nat.blt iu 562949953421312 &&
    Nat.blt ma 2048 && Nat.blt ll 4294967296 && Nat.blt lu 4294967296 && Nat.blt nz 8192)
  generalize (bif Nat.beq ok 1 && Nat.blt il 562949953421312 && Nat.blt iu 562949953421312 &&
    Nat.blt ma 2048 && Nat.blt ll 4294967296 && Nat.blt lu 4294967296 && Nat.blt nz 8192
    then 1 else 0) = f at hf ⊢
  simp only [Nat.shiftLeft_eq]
  omega

theorem w5r_unpack_pack {il iu ma ll lu nz ok : ℕ}
    (h : (unpackS (packS (il, iu, ma, ll, lu, nz, ok))).2.2.2.2.2.2 = 1) :
    unpackS (packS (il, iu, ma, ll, lu, nz, ok)) = (il, iu, ma, ll, lu, nz, ok) ∧ ok = 1 := by
  rw [w5r_packS_eq, w5r_unpackS_eq] at h ⊢
  generalize hc : (Nat.beq ok 1 && Nat.blt il 562949953421312 && Nat.blt iu 562949953421312 &&
    Nat.blt ma 2048 && Nat.blt ll 4294967296 && Nat.blt lu 4294967296 && Nat.blt nz 8192) = c at h ⊢
  cases c with
  | false =>
    simp only [Bool.cond_false, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow] at h
    omega
  | true =>
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hc
    subst h1
    refine ⟨?_, rfl⟩
    simp only [Bool.cond_true, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem w5r_slot_eq (v r : ℕ) : slot v r = v / 2^(192*r) % 2^192 := by
  show (v >>> (192*r)) % (1 <<< 192) = _
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.one_mul]

theorem w5r_slot_lo {P : ℕ} (X : ℕ) (hP : P < 2^192) : slot (P + X <<< 192) 0 = P := by
  rw [w5r_slot_eq, Nat.shiftLeft_eq, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt hP]

theorem w5r_slot_hi {P : ℕ} (X i : ℕ) (hP : P < 2^192) : slot (P + X <<< 192) (i+1) = slot X i := by
  rw [w5r_slot_eq, w5r_slot_eq, Nat.shiftLeft_eq, show 192 * (i+1) = 192 + 192 * i by ring, pow_add,
    ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hP, Nat.zero_add]

theorem w5r_slot_low (A X o m : ℕ) (hm : 192 * o + 192 ≤ m) : slot (A + X <<< m) o = slot A o := by
  rw [w5r_slot_eq, w5r_slot_eq, Nat.shiftLeft_eq]
  have e : X * 2^m = (X * 2^(m - 192*o - 192) * 2^192) * 2^(192*o) := by
    rw [Nat.mul_assoc, Nat.mul_assoc, ← pow_add, ← pow_add]
    congr 2
    omega
  rw [e, Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_mod_self_right]

theorem w5r_slot_high {A : ℕ} (X o p : ℕ) (hA : A < 2^(192*p)) :
    slot (A + X <<< (192*p)) (p + o) = slot X o := by
  rw [w5r_slot_eq, w5r_slot_eq, Nat.shiftLeft_eq, show 192 * (p + o) = 192 * p + 192 * o by ring, pow_add,
    ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hA, Nat.zero_add]

theorem w5r_scan_lt (n : ℕ) : ∀ (r k w base : ℕ) (s : St), scan n r k w base s < 2^(192*n) := by
  induction n with
  | zero => intro r k w base s; rw [w5r_scan_zero]; positivity
  | succ n ih =>
    intro r k w base s
    rw [w5r_scan_succ, Nat.shiftLeft_eq]
    have h1 := w5r_packS_lt (adv k w r base s).2.2
    have h2 := ih (r+1) (adv k w r base s).1 (adv k w r base s).2.1 base (adv k w r base s).2.2
    generalize packS (adv k w r base s).2.2 = P at h1 ⊢
    generalize scan n (r+1) (adv k w r base s).1 (adv k w r base s).2.1 base (adv k w r base s).2.2 = X at h2 ⊢
    calc P + X * 2^192 < 2^192 + X * 2^192 := by omega
      _ = (X + 1) * 2^192 := by ring
      _ ≤ 2^(192*n) * 2^192 := Nat.mul_le_mul_right _ h2
      _ = 2^(192*(n+1)) := by rw [← pow_add, Nat.mul_succ]

theorem w5r_regPage_lt (q : ℕ) : regPage q < 2^(192*64) := by
  rw [w5r_regPage_eq]
  exact w5r_scan_lt 64 _ _ _ _ _

theorem w5r_ceil (n d : ℕ) : -((-((n:ℤ) * 1)) / (d:ℤ)) = (((n + (d - 1)) / d : ℕ) : ℤ) := by
  rw [mul_one]
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    rw [Nat.cast_zero, Int.ediv_zero, neg_zero, Nat.div_zero, Nat.cast_zero]
  · have hd' : (0:ℤ) < d := by exact_mod_cast hd
    have key := Nat.div_add_mod (n + (d - 1)) d
    have hm := Nat.mod_lt (n + (d - 1)) hd
    generalize (n + (d - 1)) / d = b at key ⊢
    generalize (n + (d - 1)) % d = m at key hm
    have h1 : n ≤ d * b := by omega
    have h2 : d * b < n + d := by omega
    have h1' : (n:ℤ) ≤ (d:ℤ) * (b:ℤ) := by exact_mod_cast h1
    have h2' : (d:ℤ) * (b:ℤ) < (n:ℤ) + (d:ℤ) := by exact_mod_cast h2
    have e := ((Int.ediv_emod_unique hd' (a := -(n:ℤ)) (q := -(b:ℤ)) (r := (d:ℤ) * b - n)).mpr
      ⟨by ring, by linarith, by linarith⟩).1
    rw [e, neg_neg]

theorem w5r_recip_pos' (n d : ℕ) : reciprocal ((n:ℤ) * 1) d =
    ⟨((n / d : ℕ) : ℤ), (((n + (d - 1)) / d : ℕ) : ℤ)⟩ := by
  have e := w5r_ceil n d
  unfold reciprocal
  rw [e, mul_one, Int.natCast_div n d]

theorem w5r_recip_neg' (n d : ℕ) : reciprocal ((n:ℤ) * (-1)) d =
    ⟨-(((n + (d - 1)) / d : ℕ) : ℤ), -((n / d : ℕ) : ℤ)⟩ := by
  have e := w5r_ceil n d
  rw [mul_one] at e
  unfold reciprocal
  rw [← e, mul_neg_one, neg_neg, neg_neg, Int.natCast_div]

theorem w5r_recip_pos (d : ℕ) : reciprocal ((Ap105Center.F:ℤ) * 1) d =
    ⟨((281474976710656 / d : ℕ) : ℤ), (((281474976710656 + (d - 1)) / d : ℕ) : ℤ)⟩ :=
  w5r_recip_pos' 281474976710656 d

theorem w5r_recip_neg (d : ℕ) : reciprocal ((Ap105Center.F:ℤ) * (-1)) d =
    ⟨-(((281474976710656 + (d - 1)) / d : ℕ) : ℤ), -((281474976710656 / d : ℕ) : ℤ)⟩ :=
  w5r_recip_neg' 281474976710656 d

theorem w5r_times_pos (j : ℤ) : times 1 ⟨j, j+1⟩ = ⟨j, j+1⟩ := by
  simp only [times, zero_le_one, ite_true, one_mul]

theorem w5r_times_neg (j : ℤ) : times (-1) ⟨j, j+1⟩ = ⟨-(j+1), -j⟩ := by
  simp only [times, show ¬ ((0:ℤ) ≤ -1) by decide, ite_false, neg_one_mul]

theorem w5r_applyC {c base il iu ma ll lu nz ok : ℕ}
    (h : (applyC c base (il, iu, ma, ll, lu, nz, ok)).2.2.2.2.2.2 = 1) :
    ok = 1 ∧ regOf (applyC c base (il, iu, ma, ll, lu, nz, ok)) =
      update (regOf (il, iu, ma, ll, lu, nz, ok)) (Ap105ThreshRegs.sgnOf c) (Ap105ThreshRegs.binOf c)
        (base + Ap105ThreshRegs.offOf c - 1) := by
  simp only [applyC, w5r_ad, w5r_sb, w5r_md, w5r_dv, w5r_sr] at h ⊢
  unfold Ap105ThreshRegs.sgnOf Ap105ThreshRegs.binOf Ap105ThreshRegs.offOf
  generalize base + c % 128 - 1 = d at h ⊢
  generalize c >>> 8 = j at h ⊢
  cases hb : Nat.beq (c >>> 7 % 2) 0 with
  | true =>
    have he := Nat.eq_of_beq_eq_true hb
    simp only [hb, Bool.cond_true] at h ⊢
    refine ⟨h, ?_⟩
    simp only [he, ite_true, update, w5r_recip_pos, w5r_times_pos, regOf, Reg.mk.injEq]
    generalize 281474976710656 / d = fl
    generalize (281474976710656 + (d - 1)) / d = fc
    refine ⟨by omega, by omega, by omega, by omega, by omega, by rw [ite_eq_right one_ne_zero]⟩
  | false =>
    have he := Nat.ne_of_beq_eq_false hb
    simp only [hb, Bool.cond_false] at h ⊢
    simp only [he, ite_false, update, w5r_recip_neg, w5r_times_neg, regOf, Reg.mk.injEq]
    generalize 281474976710656 / d = fl at h ⊢
    generalize (281474976710656 + (d - 1)) / d = fc at h ⊢
    generalize hcb : (Nat.ble fc il && Nat.ble fl iu && Nat.ble 1 ma && Nat.ble (j + 1) ll &&
      Nat.ble j lu) = cb at h
    cases cb with
    | false => exact absurd h Nat.zero_ne_one
    | true =>
      simp only [Bool.cond_true] at h
      simp only [Bool.and_eq_true, Nat.ble_eq] at hcb
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hcb
      refine ⟨h, by omega, by omega, by omega, by omega, by omega,
        by rw [ite_eq_right (neg_ne_zero.mpr one_ne_zero)]⟩

theorem w5r_adv_comp (k : ℕ) : ∀ (w r r' base : ℕ) (s : St), r ≤ r' →
    adv (adv k w r base s).1 (adv k w r base s).2.1 r' base (adv k w r base s).2.2 = adv k w r' base s := by
  induction k with
  | zero => intro w r r' base s _; rfl
  | succ k ih =>
    intro w r r' base s hr
    cases hb : Nat.ble (Nat.mod (Nat.mod w 1073741824) 128) r with
    | true =>
      have hb' : Nat.ble (Nat.mod (Nat.mod w 1073741824) 128) r' = true := by
        simp only [Nat.ble_eq] at hb ⊢; omega
      have e1 : adv (k+1) w r base s =
          adv k (Nat.shiftRight w 30) r base (applyC (Nat.mod w 1073741824) base s) := by
        simp only [adv, hb, Bool.cond_true]
      have e2 : adv (k+1) w r' base s =
          adv k (Nat.shiftRight w 30) r' base (applyC (Nat.mod w 1073741824) base s) := by
        simp only [adv, hb', Bool.cond_true]
      rw [e1, e2]
      exact ih _ _ _ _ _ hr
    | false =>
      have e1 : adv (k+1) w r base s = (k+1, w, s) := by simp only [adv, hb, Bool.cond_false]
      rw [e1]

theorem w5r_adv (k : ℕ) : ∀ (w r base : ℕ) (s : St), (adv k w r base s).2.2.2.2.2.2.2.2 = 1 →
    s.2.2.2.2.2.2 = 1 ∧ regOf (adv k w r base s).2.2 = Ap105ThreshRegs.replay k w r base (regOf s) := by
  induction k with
  | zero => intro w r base s h; exact ⟨h, rfl⟩
  | succ k ih =>
    intro w r base s h
    cases hb : Nat.ble (Nat.mod (Nat.mod w 1073741824) 128) r with
    | true =>
      have e1 : adv (k+1) w r base s =
          adv k (Nat.shiftRight w 30) r base (applyC (Nat.mod w 1073741824) base s) := by
        simp only [adv, hb, Bool.cond_true]
      rw [e1] at h ⊢
      obtain ⟨h1, h2⟩ := ih _ _ _ _ h
      obtain ⟨il, iu, ma, ll, lu, nz, ok⟩ := s
      obtain ⟨h3, h4⟩ := w5r_applyC h1
      refine ⟨h3, ?_⟩
      have hle : Ap105ThreshRegs.offOf (w % 1073741824) ≤ r := by
        simp only [Nat.ble_eq] at hb; exact hb
      rw [h2, h4]
      simp only [Ap105ThreshRegs.replay, hle, ite_true]
      rfl
    | false =>
      have e1 : adv (k+1) w r base s = (k+1, w, s) := by simp only [adv, hb, Bool.cond_false]
      rw [e1] at h ⊢
      refine ⟨h, ?_⟩
      have hle : ¬ Ap105ThreshRegs.offOf (w % 1073741824) ≤ r := by
        rw [← Bool.not_eq_true, Nat.ble_eq] at hb; exact hb
      simp only [Ap105ThreshRegs.replay, hle, ite_false]

theorem w5r_decR (v : ℕ) : regOf (decR v) = Ap105ThreshRegs.decode v := by
  simp only [decR, regOf, Ap105ThreshRegs.decode, Ap105ThreshRegs.digit, w5r_md, w5r_ad, w5r_sr, w5r_sl,
    Nat.shiftRight_zero, Reg.mk.injEq]
  refine ⟨?_, ?_, trivial, trivial, ?_, trivial⟩ <;> push_cast <;> ring

theorem w5r_scan_slot (n : ℕ) : ∀ (r k w base : ℕ) (s : St) (i : ℕ), i < n →
    slot (scan n r k w base s) i = packS (adv k w (r + i) base s).2.2 := by
  induction n with
  | zero => intro r k w base s i hi; omega
  | succ n ih =>
    intro r k w base s i hi
    rw [w5r_scan_succ]
    cases i with
    | zero => rw [w5r_slot_lo _ (w5r_packS_lt _), Nat.add_zero]
    | succ i =>
      rw [w5r_slot_hi _ _ (w5r_packS_lt _), ih _ _ _ _ _ _ (by omega), w5r_adv_comp _ _ _ _ _ _ (by omega),
        show r + 1 + i = r + (i + 1) by omega]

theorem w5r_regPage_slot (q r : ℕ) (hr : r < 64) :
    slot (regPage q) r = packS (adv (Ap105ThreshRegs.storage q).2.1 (Ap105ThreshRegs.storage q).2.2 (r+1)
      (64*q) (decR (Ap105ThreshRegs.storage q).1)).2.2 := by
  rw [w5r_regPage_eq, w5r_scan_slot 64 _ _ _ _ _ r hr, Nat.add_comm 1 r]

theorem slot_reg {q r : ℕ} (hn : 64*q + r ≤ 29000) (hr : r < 64)
    (hok : (unpackS (slot (regPage q) r)).2.2.2.2.2.2 = 1) :
    regOf (unpackS (slot (regPage q) r)) = record (64*q + r) := by
  rw [w5r_regPage_slot q r hr] at hok ⊢
  generalize hs : (adv (Ap105ThreshRegs.storage q).2.1 (Ap105ThreshRegs.storage q).2.2 (r+1) (64*q)
    (decR (Ap105ThreshRegs.storage q).1)).2.2 = s at hok ⊢
  obtain ⟨il, iu, ma, ll, lu, nz, ok⟩ := s
  obtain ⟨h1, h2⟩ := w5r_unpack_pack hok
  rw [h1]
  subst h2
  have ha := w5r_adv (Ap105ThreshRegs.storage q).2.1 (Ap105ThreshRegs.storage q).2.2 (r+1) (64*q)
    (decR (Ap105ThreshRegs.storage q).1) (by rw [hs])
  rw [hs] at ha
  rw [ha.2, w5r_decR, ← Ap105ThreshRegs.read_correct hn]
  have e1 : (64*q+r)/64 = q := by omega
  have e2 : (64*q+r) % 64 = r := by omega
  simp only [Ap105ThreshRegs.data, e1, e2]

theorem tabCat_slot (n qa t : ℕ) (h1 : 64*qa ≤ t) (h2 : t < 64*(qa+n)) :
    slot (tabCat n qa) (t - 64*qa) = slot (regPage (t/64)) (t % 64) := by
  induction n generalizing qa with
  | zero => omega
  | succ n ih =>
    rw [w5r_tabCat_succ]
    by_cases ht : t < 64*(qa+1)
    · have e1 : t / 64 = qa := by omega
      have e2 : t - 64*qa = t % 64 := by omega
      rw [w5r_slot_low _ _ _ _ (by omega), e1, e2]
    · have e3 : t - 64*qa = 64 + (t - 64*(qa+1)) := by omega
      have hh := w5r_slot_high (tabCat n (qa+1)) (t - 64*(qa+1)) 64 (w5r_regPage_lt qa)
      rw [show (192 * 64 : ℕ) = 12288 from rfl] at hh
      rw [e3, hh]
      exact ih (qa+1) (by omega) (by omega)

/-! ### Group A: arithmetic of a cell -/

def lowLane (v : ℕ) : ℕ := Nat.mod v (2^96)
def highLane (v : ℕ) : ℕ := Nat.mod (Nat.shiftRight v 96) (2^96)
def flagBit (v : ℕ) : ℕ := Nat.mod (Nat.shiftRight v 192) 2

theorem w5a_mod (a b : ℕ) : Nat.mod a b = a % b := rfl

theorem w5a_div (a b : ℕ) : Nat.div a b = a / b := rfl

theorem w5a_bif (b : Bool) : (bif b then 1 else 0) ≤ 1 := by cases b <;> decide

theorem w5a_bif1 {b : Bool} (h : (bif b then 1 else 0) = 1) : b = true := by
  cases b
  · exact absurd h (by decide)
  · rfl

theorem w5a_bif2 {b : Bool} {a : ℕ} (h : (bif b then a else 0) = 1) : b = true ∧ a = 1 := by
  cases b
  · exact absurd h (by decide : (0:ℕ) ≠ 1)
  · exact ⟨rfl, h⟩

theorem w5a_bits (A B c : ℕ) (hc : c ≤ 1) :
    flagBit (Nat.add (Nat.mod A 79228162514264337593543950336)
      (Nat.add (Nat.shiftLeft (Nat.mod B 79228162514264337593543950336) 96) (Nat.shiftLeft c 192))) = c ∧
    lowLane (Nat.add (Nat.mod A 79228162514264337593543950336)
      (Nat.add (Nat.shiftLeft (Nat.mod B 79228162514264337593543950336) 96) (Nat.shiftLeft c 192))) = A % 2^96 ∧
    highLane (Nat.add (Nat.mod A 79228162514264337593543950336)
      (Nat.add (Nat.shiftLeft (Nat.mod B 79228162514264337593543950336) 96) (Nat.shiftLeft c 192))) = B % 2^96 := by
  simp only [flagBit, lowLane, highLane, w5a_mod, Nat.add_eq, Nat.shiftLeft_eq', Nat.shiftRight_eq',
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  norm_num
  omega

theorem w5a_st3 (fl a3 b3 a4 b4 : ℕ) (h : flagBit (st3 fl a3 b3 a4 b4) = 1) :
    fl = 1 ∧ b3 ≤ a3 ∧ b4 ≤ a4 ∧
    1 ≤ (a3 - b3 + 15868193202863261133849640304639999) / 15868193202863261133849640304640000 +
      4834522686837799287521280 ∧
    (a3 - b3 + 15868193202863261133849640304639999) / 15868193202863261133849640304640000 +
      4834522686837799287521280 < 2^83 ∧
    1 ≤ (a4 - b4) / 15868193202863261133849640304640000 + 4834522686837799287521280 ∧
    (a4 - b4) / 15868193202863261133849640304640000 + 4834522686837799287521280 < 2^83 ∧
    lowLane (st3 fl a3 b3 a4 b4) = (a3 - b3 + 15868193202863261133849640304639999) /
      15868193202863261133849640304640000 + 4834522686837799287521280 ∧
    highLane (st3 fl a3 b3 a4 b4) = (a4 - b4) / 15868193202863261133849640304640000 +
      4834522686837799287521280 := by
  unfold st3 at h ⊢
  dsimp only at h ⊢
  rw [(w5a_bits _ _ _ (w5a_bif _)).1] at h
  rw [(w5a_bits _ _ _ (w5a_bif _)).2.1, (w5a_bits _ _ _ (w5a_bif _)).2.2]
  have hb := w5a_bif1 h
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at hb
  simp only [Nat.add_eq, w5a_div, Nat.sub_eq] at hb ⊢
  norm_num at hb ⊢
  omega

theorem w5a_lo (N : ℕ) (l : ℤ) (hN : (N:ℤ) = l + 2^70 * 15868193202863261133849640304640000) :
    (((N + 15868193202863261133849640304639999) / 15868193202863261133849640304640000 +
      4834522686837799287521280 : ℕ) : ℤ) = 2^82 + -((-l) / 15868193202863261133849640304640000) := by
  omega

theorem w5a_hi (N : ℕ) (u : ℤ) (hN : (N:ℤ) = u + 2^70 * 15868193202863261133849640304640000) :
    ((N / 15868193202863261133849640304640000 + 4834522686837799287521280 : ℕ) : ℤ) =
      2^82 + u / 15868193202863261133849640304640000 := by
  omega

theorem w5a_fin {V W : ℕ} {lo hi : ℤ} (hV1 : 1 ≤ V) (hV2 : V < 2^83) (hW1 : 1 ≤ W) (hW2 : W < 2^83)
    (hL : (V:ℤ) = 2^82 + lo) (hU : (W:ℤ) = 2^82 + hi) :
    V = (((2^82:ℕ):ℤ) + lo).toNat ∧ W = (((2^82:ℕ):ℤ) + hi).toNat ∧ |lo| < 2^82 ∧ |hi| < 2^82 := by
  have e : (((2^82:ℕ):ℤ)) = 2^82 := by norm_num
  rw [e, ← hL, ← hU, Int.toNat_natCast, Int.toNat_natCast]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · rw [abs_lt]; constructor <;> omega
  · rw [abs_lt]; constructor <;> omega

theorem w5a_ref (x j nz : ℕ) (c : Box) :
    (reference x j c nz).lo = -((-(121952 * ((x:ℤ) * 298342842959013392281794679878451200) -
        5856000 * (25751126016000 * c.lo - 2276175254509074342970235289600 * ((nz:ℤ) * 135) * ((j:ℤ) + 1)))) /
        15868193202863261133849640304640000) ∧
    (reference x j c nz).hi = (122048 * ((x:ℤ) * 298342842959013392281794679878451200) -
        5856000 * (25751126016000 * c.hi + 2276175254509074342970235289600 * ((nz:ℤ) * 135 + 11) * ((j:ℤ) + 1))) /
        15868193202863261133849640304640000 := by
  have phi : Nat.totient 105 = 48 := by decide
  have hf : fac 105 = 2709732445844136122583613440 := by
    rw [fac, phi]; norm_num [Ap105Center.F, Ap105LogShort.wheel]
  have hd : den 105 = 298342842959013392281794679878451200 := by
    rw [den, hf]; norm_num [Ap105Center.R]
  unfold reference limits
  simp only [hf, hd, budget, phiWheel, allowance]
  push_cast
  constructor
  · congr 1
    congr 1
    ring
  · congr 1
    ring

theorem w5a_cu0 (x j il iu ma ll lu nz : ℕ) (hm : ma < 1879) :
    (centerUse 1000000000 x j 2716239
        ⟨(il:ℤ), (iu:ℤ), (ma:ℤ) - 1879, (ll:ℤ) - 2185769255, (lu:ℤ) - 2185769255, nz⟩).lo =
      (x:ℤ) * ((il:ℤ) * ((j:ℤ) - 131072)) -
        281474976710656000000000 * (((ma:ℤ) - 1879) * 2585167 + ((lu:ℤ) - 2185769255)) ∧
    (centerUse 1000000000 x j 2716239
        ⟨(il:ℤ), (iu:ℤ), (ma:ℤ) - 1879, (ll:ℤ) - 2185769255, (lu:ℤ) - 2185769255, nz⟩).hi =
      (x:ℤ) * ((iu:ℤ) * ((j:ℤ) + 1 - 131072)) -
        281474976710656000000000 * (((ma:ℤ) - 1879) * 2585168 + ((ll:ℤ) - 2185769255)) := by
  have h1 : ¬ (0:ℤ) ≤ (ma:ℤ) - 1879 := by omega
  have h2 : (0:ℤ) ≤ ((1000000000:ℕ):ℤ) * ((Ap105Center.F:ℕ):ℤ) := by positivity
  unfold centerUse
  simp only [sub, add, neg, times, posProd, point, h1, h2, ite_false, ite_true, Nat.cast_nonneg, Ap105Center.R]
  push_cast
  constructor <;> ring

theorem w5a_cu1 (x j il iu ma ll lu nz : ℕ) (hm : 1879 ≤ ma) :
    (centerUse 1000000000 x j 2716239
        ⟨(il:ℤ), (iu:ℤ), (ma:ℤ) - 1879, (ll:ℤ) - 2185769255, (lu:ℤ) - 2185769255, nz⟩).lo =
      (x:ℤ) * ((il:ℤ) * ((j:ℤ) - 131072)) -
        281474976710656000000000 * (((ma:ℤ) - 1879) * 2585168 + ((lu:ℤ) - 2185769255)) ∧
    (centerUse 1000000000 x j 2716239
        ⟨(il:ℤ), (iu:ℤ), (ma:ℤ) - 1879, (ll:ℤ) - 2185769255, (lu:ℤ) - 2185769255, nz⟩).hi =
      (x:ℤ) * ((iu:ℤ) * ((j:ℤ) + 1 - 131072)) -
        281474976710656000000000 * (((ma:ℤ) - 1879) * 2585167 + ((ll:ℤ) - 2185769255)) := by
  have h1 : (0:ℤ) ≤ (ma:ℤ) - 1879 := by omega
  have h2 : (0:ℤ) ≤ ((1000000000:ℕ):ℤ) * ((Ap105Center.F:ℕ):ℤ) := by positivity
  unfold centerUse
  simp only [sub, add, neg, times, posProd, point, h1, h2, ite_true, Nat.cast_nonneg, Ap105Center.R]
  push_cast
  constructor <;> ring

theorem w5a_st1 (ok t j x il iu ma ll lu nz : ℕ) (hj : 131072 ≤ j)
    (hfl : flagBit (st1 ok t j x il iu ma ll lu nz) = 1) :
    ok = 1 ∧ t ≤ 29000 ∧
    lowLane (st1 ok t j x il iu ma ll lu nz) =
      (((2^82:ℕ):ℤ) + (reference x j (centerUse 1000000000 x j 2716239
        ⟨(il:ℤ), (iu:ℤ), (ma:ℤ) - 1879, (ll:ℤ) - 2185769255, (lu:ℤ) - 2185769255, nz⟩) nz).lo).toNat ∧
    highLane (st1 ok t j x il iu ma ll lu nz) =
      (((2^82:ℕ):ℤ) + (reference x j (centerUse 1000000000 x j 2716239
        ⟨(il:ℤ), (iu:ℤ), (ma:ℤ) - 1879, (ll:ℤ) - 2185769255, (lu:ℤ) - 2185769255, nz⟩) nz).hi).toNat ∧
    |(reference x j (centerUse 1000000000 x j 2716239
        ⟨(il:ℤ), (iu:ℤ), (ma:ℤ) - 1879, (ll:ℤ) - 2185769255, (lu:ℤ) - 2185769255, nz⟩) nz).lo| < 2^82 ∧
    |(reference x j (centerUse 1000000000 x j 2716239
        ⟨(il:ℤ), (iu:ℤ), (ma:ℤ) - 1879, (ll:ℤ) - 2185769255, (lu:ℤ) - 2185769255, nz⟩) nz).hi| < 2^82 := by
  have hj1 : 131072 ≤ j + 1 := by omega
  rcases Nat.lt_or_ge ma 1879 with hm | hm
  · have hc : Nat.ble 1879 ma = false := by
      cases h : Nat.ble 1879 ma
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true h) (by omega)
    unfold st1 st2 at hfl ⊢
    simp only [hc, Bool.cond_false, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at hfl ⊢
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, e1, e2⟩ := w5a_st3 _ _ _ _ _ hfl
    rw [e1, e2]
    have g1 := w5a_bif1 f1
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at g1
    obtain ⟨g2, g3⟩ := g1
    have g4 := w5a_bif1 g2
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at g4
    obtain ⟨⟨⟨hok, ht⟩, hb1⟩, hb2⟩ := g4
    refine ⟨hok, ht, w5a_fin f4 f5 f6 f7 ?_ ?_⟩
    · rw [(w5a_ref _ _ _ _).1, (w5a_cu0 x j il iu ma ll lu nz hm).1]
      apply w5a_lo
      simp only [Nat.cast_sub f2, Nat.cast_sub g3, Nat.cast_sub hb1, Nat.cast_sub hj, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_one]
      ring
    · rw [(w5a_ref _ _ _ _).2, (w5a_cu0 x j il iu ma ll lu nz hm).2]
      apply w5a_hi
      simp only [Nat.cast_sub f3, Nat.cast_sub hb2, Nat.cast_sub hj1, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_one]
      ring
  · have hc : Nat.ble 1879 ma = true := Nat.ble_eq_true_of_le hm
    unfold st1 st2 at hfl ⊢
    simp only [hc, Bool.cond_true, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at hfl ⊢
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, e1, e2⟩ := w5a_st3 _ _ _ _ _ hfl
    rw [e1, e2]
    have g1 := w5a_bif1 f1
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at g1
    obtain ⟨g2, g3⟩ := g1
    have g4 := w5a_bif1 g2
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at g4
    obtain ⟨⟨⟨hok, ht⟩, hb1⟩, hb2⟩ := g4
    refine ⟨hok, ht, w5a_fin f4 f5 f6 f7 ?_ ?_⟩
    · rw [(w5a_ref _ _ _ _).1, (w5a_cu1 x j il iu ma ll lu nz hm).1]
      apply w5a_lo
      simp only [Nat.cast_sub f2, Nat.cast_sub g3, Nat.cast_sub hb1, Nat.cast_sub hj, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_one]
      ring
    · rw [(w5a_ref _ _ _ _).2, (w5a_cu1 x j il iu ma ll lu nz hm).2]
      apply w5a_hi
      simp only [Nat.cast_sub f3, Nat.cast_sub hb2, Nat.cast_sub hj1, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_one]
      ring

theorem w5a_st1r (ok t j x : ℕ) (s : St) (hj : 131072 ≤ j)
    (hfl : flagBit (st1 ok t j x s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1) = 1) :
    ok = 1 ∧ t ≤ 29000 ∧
    lowLane (st1 ok t j x s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1) =
      (((2^82:ℕ):ℤ) + (reference x j (centerUse 1000000000 x j 2716239 (regOf s)) (regOf s).nz).lo).toNat ∧
    highLane (st1 ok t j x s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1) =
      (((2^82:ℕ):ℤ) + (reference x j (centerUse 1000000000 x j 2716239 (regOf s)) (regOf s).nz).hi).toNat ∧
    |(reference x j (centerUse 1000000000 x j 2716239 (regOf s)) (regOf s).nz).lo| < 2^82 ∧
    |(reference x j (centerUse 1000000000 x j 2716239 (regOf s)) (regOf s).nz).hi| < 2^82 :=
  w5a_st1 ok t j x _ _ _ _ _ _ hj hfl

theorem w5a_cellT (tab qa n i : ℕ) (hi : i < 55171) :
    cellT tab qa n i =
      st1 (bif Nat.ble (64*qa) (edgeT i / 1000000000) && Nat.blt (edgeT i / 1000000000) (64*(qa+n))
            then (unpackS (slot tab (edgeT i / 1000000000 - 64*qa))).2.2.2.2.2.2 else 0)
        (edgeT i / 1000000000) (3621653 + 8*i) (edgeT i)
        (unpackS (slot tab (edgeT i / 1000000000 - 64*qa))).1
        (unpackS (slot tab (edgeT i / 1000000000 - 64*qa))).2.1
        (unpackS (slot tab (edgeT i / 1000000000 - 64*qa))).2.2.1
        (unpackS (slot tab (edgeT i / 1000000000 - 64*qa))).2.2.2.1
        (unpackS (slot tab (edgeT i / 1000000000 - 64*qa))).2.2.2.2.1
        (unpackS (slot tab (edgeT i / 1000000000 - 64*qa))).2.2.2.2.2.1 := by
  have hb : Nat.blt i 55171 = true := by rw [Nat.blt_eq]; exact hi
  unfold cellT
  rw [hb, Bool.cond_true]
  dsimp only [unpackS, slot]
  rfl

theorem w5a_refBox {i : ℕ} (hi : i ≤ 55170) :
    refBox i = reference (xAt i) (3621653 + 8*i)
      (centerUse 1000000000 (xAt i) (3621653 + 8*i) 2716239 (record (xAt i / 1000000000)))
      (record (xAt i / 1000000000)).nz := by
  unfold refBox
  rw [← center_use, ← nz_use, node_bin hi, logBin_capB]
  rfl

theorem st1_spec (ok t j x il iu ma ll lu nz : ℕ) (hj : 131072 ≤ j)
    (hfl : flagBit (st1 ok t j x il iu ma ll lu nz) = 1) :
    ok = 1 ∧ t ≤ 29000 ∧
    lowLane (st1 ok t j x il iu ma ll lu nz) =
      (((2^82:ℕ):ℤ) + (reference x j (centerUse 1000000000 x j 2716239
        ⟨(il:ℤ), (iu:ℤ), (ma:ℤ) - 1879, (ll:ℤ) - 2185769255, (lu:ℤ) - 2185769255, nz⟩) nz).lo).toNat ∧
    highLane (st1 ok t j x il iu ma ll lu nz) =
      (((2^82:ℕ):ℤ) + (reference x j (centerUse 1000000000 x j 2716239
        ⟨(il:ℤ), (iu:ℤ), (ma:ℤ) - 1879, (ll:ℤ) - 2185769255, (lu:ℤ) - 2185769255, nz⟩) nz).hi).toNat ∧
    |(reference x j (centerUse 1000000000 x j 2716239
        ⟨(il:ℤ), (iu:ℤ), (ma:ℤ) - 1879, (ll:ℤ) - 2185769255, (lu:ℤ) - 2185769255, nz⟩) nz).lo| < 2^82 ∧
    |(reference x j (centerUse 1000000000 x j 2716239
        ⟨(il:ℤ), (iu:ℤ), (ma:ℤ) - 1879, (ll:ℤ) - 2185769255, (lu:ℤ) - 2185769255, nz⟩) nz).hi| < 2^82 :=
  w5a_st1 ok t j x il iu ma ll lu nz hj hfl

theorem cell_spec {i : ℕ} (hi : i < 55171) {tab qa n : ℕ} (hq : qa + n ≤ 454)
    (htab : ∀ t, 64*qa ≤ t → t < 64*(qa+n) → slot tab (t - 64*qa) = slot (regPage (t/64)) (t % 64))
    (hfl : flagBit (cellT tab qa n i) = 1) :
    lowLane (cellT tab qa n i) = (((2^82:ℕ):ℤ) + (refBox i).lo).toNat ∧
    highLane (cellT tab qa n i) = (((2^82:ℕ):ℤ) + (refBox i).hi).toNat ∧
    |(refBox i).lo| < 2^82 ∧ |(refBox i).hi| < 2^82 := by
  have _ := hq
  have hi' : i ≤ 55170 := by omega
  rw [w5a_cellT tab qa n i hi, edgeT_eq hi'] at hfl ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := w5a_st1r _ _ _ _ _ (by omega) hfl
  obtain ⟨hr, hok⟩ := w5a_bif2 h1
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hr
  have hs := htab _ hr.1 hr.2
  rw [hs] at hok
  have hreg := slot_reg (q := xAt i / 1000000000 / 64) (r := xAt i / 1000000000 % 64) (by omega) (by omega) hok
  rw [Nat.div_add_mod] at hreg
  have key : reference (xAt i) (3621653 + 8*i)
      (centerUse 1000000000 (xAt i) (3621653 + 8*i) 2716239 (regOf (unpackS (slot tab (xAt i / 1000000000 - 64*qa)))))
      (regOf (unpackS (slot tab (xAt i / 1000000000 - 64*qa)))).nz = refBox i := by
    rw [hs, hreg, w5a_refBox hi']
  rw [key] at h3 h4 h5 h6
  exact ⟨h3, h4, h5, h6⟩

/-! ### Group W1: cell bounds and word shapes -/

theorem w5w1_add (a b : ℕ) : Nat.add a b = a + b := rfl

theorem w5w1_mul (a b : ℕ) : Nat.mul a b = a * b := rfl

theorem w5w1_mod (a b : ℕ) : Nat.mod a b = a % b := rfl

theorem w5w1_shl (a b : ℕ) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b

theorem w5w1_shr (a b : ℕ) : Nat.shiftRight a b = a / 2 ^ b := Nat.shiftRight_eq_div_pow a b

theorem w5w1_bif (c : Bool) : (bif c then 1 else 0 : ℕ) ≤ 1 := by
  cases c <;> decide

theorem w5w1_pack (a b c : ℕ) (hc : c ≤ 1) :
    Nat.add (Nat.mod a 79228162514264337593543950336)
      (Nat.add (Nat.shiftLeft (Nat.mod b 79228162514264337593543950336) 96) (Nat.shiftLeft c 192)) < 2 ^ 256 := by
  simp only [w5w1_add, w5w1_mod, w5w1_shl, Nat.reducePow]
  omega

theorem w5w1_st3 (fl a3 b3 a4 b4 : ℕ) : st3 fl a3 b3 a4 b4 < 2 ^ 256 := by
  unfold st3
  exact w5w1_pack _ _ _ (w5w1_bif _)

theorem w5w1_st2 (fl j x nz clo chi : ℕ) : st2 fl j x nz clo chi < 2 ^ 256 := by
  unfold st2
  exact w5w1_st3 _ _ _ _ _

theorem w5w1_st1 (ok t j x il iu ma ll lu nz : ℕ) : st1 ok t j x il iu ma ll lu nz < 2 ^ 256 := by
  unfold st1
  exact w5w1_st2 _ _ _ _ _ _

theorem cellT_lt (tab qa n i : ℕ) : cellT tab qa n i < 2^256 := by
  rw [cellT]
  cases Nat.blt i 55171
  · rw [Bool.cond_false, w5w1_shl, one_mul]
    decide
  · rw [Bool.cond_true]
    extract_lets x t o
    split
    exact w5w1_st1 _ _ _ _ _ _ _ _ _ _

theorem cellT_past (tab qa n i : ℕ) (hi : 55171 ≤ i) : cellT tab qa n i = 2^192 := by
  have h : Nat.blt i 55171 = false := by
    cases h1 : Nat.blt i 55171
    · rfl
    · rw [Nat.blt_eq] at h1
      omega
  rw [cellT, h, Bool.cond_false, w5w1_shl, one_mul]

theorem pageT_word (tab qa n d s : ℕ) :
    pageT tab qa n d s = word (2^256) (2^d) (fun k => cellT tab qa n (s+k)) := by
  induction d generalizing s with
  | zero =>
    rw [pageT, pow_zero]
    simp only [word, Finset.sum_range_one, pow_zero, mul_one, add_zero]
  | succ d ih =>
    have e1 : (2:ℕ) ^ (d+1) = 2 ^ d + 2 ^ d := by rw [pow_succ, mul_two]
    have e3 : ((2:ℕ) ^ 256) ^ (2 ^ d) = 2 ^ (256 * 2 ^ d) := by rw [← pow_mul]
    have hs : Nat.mul 256 (Nat.shiftLeft 1 d) = 256 * 2 ^ d := by
      rw [w5w1_mul, w5w1_shl, one_mul]
    have hs1 : Nat.add s (Nat.shiftLeft 1 d) = s + 2 ^ d := by
      rw [w5w1_add, w5w1_shl, one_mul]
    have e5 : (fun k => cellT tab qa n (s + 2 ^ d + k)) = (fun j => cellT tab qa n (s + (2 ^ d + j))) := by
      funext k
      rw [Nat.add_assoc]
    rw [pageT, hs, hs1, ih, ih, e1, Ap105Words.split, e3, w5w1_add, w5w1_shl, e5, Nat.mul_comm]

theorem compact_word (off d : ℕ) (f : ℕ → ℕ) (hf : ∀ k, f k < 2^256) (hoff : off + 96 ≤ 256) :
    compact off d (word (2^256) (2^d) f) = word (2^96) (2^d) (fun k => Nat.mod (Nat.shiftRight (f k) off) (2^96)) := by
  have _ : off + 96 ≤ 256 := hoff
  induction d generalizing f with
  | zero =>
    rw [compact, pow_zero]
    simp only [word, Finset.sum_range_one, pow_zero, mul_one]
    rw [w5w1_shl 1 96, one_mul]
  | succ d ih =>
    have e1 : (2:ℕ) ^ (d+1) = 2 ^ d + 2 ^ d := by rw [pow_succ, mul_two]
    have e3 : ((2:ℕ) ^ 256) ^ (2 ^ d) = 2 ^ (256 * 2 ^ d) := by rw [← pow_mul]
    have e4 : ((2:ℕ) ^ 96) ^ (2 ^ d) = 2 ^ (96 * 2 ^ d) := by rw [← pow_mul]
    have hP : 0 < (2:ℕ) ^ (256 * 2 ^ d) := Nat.two_pow_pos _
    have hL : word (2^256) (2^d) f < 2 ^ (256 * 2 ^ d) := by
      rw [← e3]
      exact Ap105Words.word_bound _ _ _ (Nat.two_pow_pos _) (fun i _ => hf i)
    have hm : Nat.shiftLeft 1 (Nat.mul 256 (Nat.shiftLeft 1 d)) = 2 ^ (256 * 2 ^ d) := by
      rw [w5w1_shl 1 d, one_mul, w5w1_mul, w5w1_shl, one_mul]
    have hs : Nat.mul 256 (Nat.shiftLeft 1 d) = 256 * 2 ^ d := by
      rw [w5w1_mul, w5w1_shl, one_mul]
    have hs2 : Nat.mul 96 (Nat.shiftLeft 1 d) = 96 * 2 ^ d := by
      rw [w5w1_mul, w5w1_shl, one_mul]
    have hA : Nat.mod (word (2^256) (2^d) f + 2 ^ (256 * 2 ^ d) * word (2^256) (2^d) (fun j => f (2^d + j)))
        (2 ^ (256 * 2 ^ d)) = word (2^256) (2^d) f := by
      rw [w5w1_mod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hL]
    have hB : Nat.shiftRight (word (2^256) (2^d) f + 2 ^ (256 * 2 ^ d) * word (2^256) (2^d) (fun j => f (2^d + j)))
        (256 * 2 ^ d) = word (2^256) (2^d) (fun j => f (2^d + j)) := by
      rw [w5w1_shr, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt hL, zero_add]
    rw [compact, e1, Ap105Words.split, Ap105Words.split, e3, e4, hm, hs, hs2, hA, hB, ih f hf,
      ih _ (fun k => hf _), w5w1_add, w5w1_shl, Nat.mul_comm]

/-! ### Group W2: pages, flags and assembly -/

def w5w2_qa (p : ℕ) : ℕ := Nat.div (Nat.div (edgeT (Nat.mul 2048 p)) 1000000000) 64

def w5w2_n (p : ℕ) : ℕ :=
  Nat.add (Nat.sub (Nat.div (Nat.div (edgeT (Nat.min (Nat.add (Nat.mul 2048 p) 2047) 55170)) 1000000000) 64)
    (w5w2_qa p)) 1

theorem w5w2_bound : ∀ p < 27, w5w2_qa p + w5w2_n p ≤ 454 := by decide +kernel

theorem w5w2_shape {p : ℕ} (hp : p < 27) : ∃ tab qa n, qa + n ≤ 454 ∧
    (∀ t, 64*qa ≤ t → t < 64*(qa+n) → slot tab (t - 64*qa) = slot (regPage (t/64)) (t % 64)) ∧
    nodePage p = pageT tab qa n 11 (2048*p) :=
  ⟨tabCat (w5w2_n p) (w5w2_qa p), w5w2_qa p, w5w2_n p, w5w2_bound p hp,
    fun t h1 h2 => tabCat_slot _ _ t h1 h2, rfl⟩

theorem w5w2_pv {p : ℕ} (hp : p < 27) : pageVal p = nodePage p := by
  interval_cases p
  · exact page0.2.trans (Nat.xor_zero _)
  · exact page1.2.trans (Nat.xor_zero _)
  · exact page2.2.trans (Nat.xor_zero _)
  · exact page3.2.trans (Nat.xor_zero _)
  · exact page4.2.trans (Nat.xor_zero _)
  · exact page5.2.trans (Nat.xor_zero _)
  · exact page6.2.trans (Nat.xor_zero _)
  · exact page7.2.trans (Nat.xor_zero _)
  · exact page8.2.trans (Nat.xor_zero _)
  · exact page9.2.trans (Nat.xor_zero _)
  · exact page10.2.trans (Nat.xor_zero _)
  · exact page11.2.trans (Nat.xor_zero _)
  · exact page12.2.trans (Nat.xor_zero _)
  · exact page13.2.trans (Nat.xor_zero _)
  · exact page14.2.trans (Nat.xor_zero _)
  · exact page15.2.trans (Nat.xor_zero _)
  · exact page16.2.trans (Nat.xor_zero _)
  · exact page17.2.trans (Nat.xor_zero _)
  · exact page18.2.trans (Nat.xor_zero _)
  · exact page19.2.trans (Nat.xor_zero _)
  · exact page20.2.trans (Nat.xor_zero _)
  · exact page21.2.trans (Nat.xor_zero _)
  · exact page22.2.trans (Nat.xor_zero _)
  · exact page23.2.trans (Nat.xor_zero _)
  · exact page24.2.trans (Nat.xor_zero _)
  · exact page25.2.trans (Nat.xor_zero _)
  · exact page26.2.trans (Nat.xor_zero _)

theorem w5w2_land {p : ℕ} (hp : p < 27) : Nat.land (pageVal p) flagMask = flagMask := by
  interval_cases p
  · exact flags0
  · exact flags1
  · exact flags2
  · exact flags3
  · exact flags4
  · exact flags5
  · exact flags6
  · exact flags7
  · exact flags8
  · exact flags9
  · exact flags10
  · exact flags11
  · exact flags12
  · exact flags13
  · exact flags14
  · exact flags15
  · exact flags16
  · exact flags17
  · exact flags18
  · exact flags19
  · exact flags20
  · exact flags21
  · exact flags22
  · exact flags23
  · exact flags24
  · exact flags25
  · exact flags26

theorem w5w2_geom (w n s : ℕ) (hw : 0 < w) :
    Nat.shiftLeft (Nat.div (Nat.sub (Nat.shiftLeft 1 (w*n)) 1) (Nat.sub (Nat.shiftLeft 1 w) 1)) s =
      word (2^w) n (fun _ => 2^s) := by
  have hb : 2 ≤ 2^w := by
    calc 2 = 2^1 := rfl
      _ ≤ 2^w := Nat.pow_le_pow_right (by decide) hw
  show (((1 <<< (w*n)) - 1) / ((1 <<< w) - 1)) <<< s = _
  rw [Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.shiftLeft_eq, pow_mul, ← Nat.geomSum_eq hb n]
  unfold word
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => Nat.mul_comm _ _)

theorem w5w2_mask_word : flagMask = word (2^256) 2048 (fun _ => 2^192) :=
  w5w2_geom 256 2048 192 (by decide)

theorem w5w2_mask_bit {k : ℕ} (hk : k < 2048) : Nat.testBit flagMask (256*k+192) = true := by
  have h : lane 256 k flagMask = 2^192 := by
    rw [w5w2_mask_word, Ap105Words.lane_word 256 2048 _ (fun _ _ => by decide) hk]
  have e : Nat.testBit (lane 256 k flagMask) 192 = true := by
    rw [h]
    exact Nat.testBit_two_pow_self
  rw [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight] at e
  exact (Bool.and_eq_true_iff.mp e).2

theorem w5w2_flag_of_bit {v k : ℕ} (h : Nat.testBit v (256*k+192) = true) :
    flagBit (lane 256 k v) = 1 := by
  have e : Nat.testBit (lane 256 k v) 192 = true := by
    rw [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, h]
    rfl
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at e
  show (lane 256 k v >>> 192) % 2 = 1
  rw [Nat.shiftRight_eq_div_pow]
  exact e

theorem w5w2_flags {p : ℕ} (hp : p < 27) {k : ℕ} (hk : k < 2048) :
    flagBit (lane 256 k (pageVal p)) = 1 := by
  apply w5w2_flag_of_bit
  have h1 := congrArg (fun z => Nat.testBit z (256*k+192)) (w5w2_land hp)
  have h2 := w5w2_mask_bit hk
  simp only [Nat.land_eq, Nat.testBit_and, h2, Bool.and_true] at h1
  exact h1

theorem w5w2_word_congr (b n : ℕ) (f g : ℕ → ℕ) (h : ∀ i < n, f i = g i) :
    word b n f = word b n g := by
  unfold word
  exact Finset.sum_congr rfl (fun i hi => by rw [h i (Finset.mem_range.mp hi)])

theorem w5w2_word_zero (b n : ℕ) : word b n (fun _ => 0) = 0 := by
  unfold word
  exact Finset.sum_eq_zero (fun i _ => Nat.zero_mul _)

theorem w5w2_lane {p tab qa n : ℕ} (hp : p < 27) (he : nodePage p = pageT tab qa n 11 (2048*p))
    {k : ℕ} (hk : k < 2048) : lane 256 k (pageVal p) = cellT tab qa n (2048*p+k) := by
  rw [w5w2_pv hp, he, pageT_word,
    Ap105Words.lane_word 256 (2^11) _ (fun j _ => cellT_lt tab qa n _) (by rw [show (2:ℕ)^11 = 2048 from rfl]; exact hk)]

theorem w5w2_cell {i : ℕ} (hi : i < 55296) : ∃ tab qa n, qa + n ≤ 454 ∧
    (∀ t, 64*qa ≤ t → t < 64*(qa+n) → slot tab (t - 64*qa) = slot (regPage (t/64)) (t % 64)) ∧
    lane 256 (i % 2048) (pageVal (i / 2048)) = cellT tab qa n i := by
  have hp : i / 2048 < 27 := by omega
  obtain ⟨tab, qa, n, hq, htab, he⟩ := w5w2_shape hp
  refine ⟨tab, qa, n, hq, htab, ?_⟩
  rw [w5w2_lane hp he (Nat.mod_lt _ (by decide)), Nat.div_add_mod]

theorem w5w2_page (off : ℕ) (hoff : off + 96 ≤ 256) {m : ℕ} (hm : m < 27) :
    compact off 11 (pageVal m) = word (2^96) 2048
      (fun j => Nat.mod (Nat.shiftRight (lane 256 ((2048*m+j) % 2048) (pageVal ((2048*m+j) / 2048))) off)
        (2^96)) := by
  obtain ⟨tab, qa, n, -, -, he⟩ := w5w2_shape hm
  rw [w5w2_pv hm, he, pageT_word, compact_word off 11 _ (fun k => cellT_lt tab qa n _) hoff,
    show (2:ℕ)^11 = 2048 from rfl]
  apply w5w2_word_congr
  intro j hj
  rw [show (2048*m+j) % 2048 = j by omega, show (2048*m+j) / 2048 = m by omega, w5w2_lane hm he hj]

theorem w5w2_table (off : ℕ) (hoff : off + 96 ≤ 256) :
    tableOf off 27 = word (2^96) 55296
      (fun i => Nat.mod (Nat.shiftRight (lane 256 (i % 2048) (pageVal (i / 2048))) off) (2^96)) := by
  have key : ∀ m, m ≤ 27 → tableOf off m = word (2^96) (2048*m)
      (fun i => Nat.mod (Nat.shiftRight (lane 256 (i % 2048) (pageVal (i / 2048))) off) (2^96)) := by
    intro m
    induction m with
    | zero =>
      intro _
      show 0 = word (2^96) (2048*0) _
      unfold word
      rw [Nat.mul_zero, Finset.sum_range_zero]
    | succ m ih =>
      intro hm
      show tableOf off m + (compact off 11 (pageVal m)) <<< (196608 * m) = _
      rw [ih (by omega), w5w2_page off hoff (by omega), show 2048*(m+1) = 2048*m + 2048 by ring,
        Ap105Words.split, Nat.shiftLeft_eq, ← pow_mul, show 96*(2048*m) = 196608*m by ring,
        Nat.mul_comm (2^(196608*m))]
  exact key 27 le_rfl

theorem w5w2_half (off : ℕ) (hoff : off + 96 ≤ 256) (g : ℕ → ℕ)
    (hz : Nat.mod (Nat.shiftRight (2^192) off) (2^96) = 0)
    (hg : ∀ i < 55171, Nat.mod (Nat.shiftRight (lane 256 (i % 2048) (pageVal (i / 2048))) off) (2^96) = g i) :
    tableOf off 27 = word (2^96) 55171 g := by
  rw [w5w2_table off hoff, show (55296:ℕ) = 55171 + 125 from rfl, Ap105Words.split]
  have tail : word (2^96) 125 (fun j => Nat.mod (Nat.shiftRight
      (lane 256 ((55171+j) % 2048) (pageVal ((55171+j) / 2048))) off) (2^96)) = 0 := by
    rw [← w5w2_word_zero (2^96) 125]
    apply w5w2_word_congr
    intro j hj
    obtain ⟨tab, qa, n, -, -, he⟩ := w5w2_cell (i := 55171 + j) (by omega)
    rw [he, cellT_past tab qa n _ (by omega)]
    exact hz
  rw [tail, Nat.mul_zero, Nat.add_zero]
  exact w5w2_word_congr _ _ _ _ hg

theorem w5w2_node {i : ℕ} (hi : i < 55171) :
    lowLane (lane 256 (i % 2048) (pageVal (i / 2048))) = (((2^82:ℕ):ℤ) + (refBox i).lo).toNat ∧
    highLane (lane 256 (i % 2048) (pageVal (i / 2048))) = (((2^82:ℕ):ℤ) + (refBox i).hi).toNat ∧
    |(refBox i).lo| < 2^82 ∧ |(refBox i).hi| < 2^82 := by
  obtain ⟨tab, qa, n, hq, htab, he⟩ := w5w2_cell (i := i) (by omega)
  have hfl : flagBit (cellT tab qa n i) = 1 := by
    rw [← he]
    exact w5w2_flags (by omega) (Nat.mod_lt _ (by decide))
  rw [he]
  exact cell_spec hi hq htab hfl

theorem nodePage_shape {p : ℕ} (hp : p < 27) : ∃ tab qa n, qa + n ≤ 454 ∧
    (∀ t, 64*qa ≤ t → t < 64*(qa+n) → slot tab (t - 64*qa) = slot (regPage (t/64)) (t % 64)) ∧
    nodePage p = pageT tab qa n 11 (2048*p) :=
  w5w2_shape hp

theorem pageVal_eq {p : ℕ} (hp : p < 27) : pageVal p = nodePage p :=
  w5w2_pv hp

theorem page_flags {p : ℕ} (hp : p < 27) {k : ℕ} (hk : k < 2048) : flagBit (lane 256 k (pageVal p)) = 1 :=
  w5w2_flags hp hk

/-- the cell of node i in its page -/
noncomputable def cellOf (i : ℕ) : ℕ := lane 256 (i % 2048) (pageVal (i / 2048))

theorem table_word (off : ℕ) (hoff : off + 96 ≤ 256) :
    tableOf off 27 = word (2^96) 55296 (fun i => Nat.mod (Nat.shiftRight (cellOf i) off) (2^96)) :=
  w5w2_table off hoff

/-- assembly: the two cached tables are the reference thresholds, and the thresholds are small -/
theorem tables_spec :
    (∀ i < nodeCount, |(refBox i).lo| < 2^82 ∧ |(refBox i).hi| < 2^82) ∧
    loTab.val = word (2^96) nodeCount (fun i => (((2^82:ℕ):ℤ) + (refBox i).lo).toNat) ∧
    hiTab.val = word (2^96) nodeCount (fun i => (((2^82:ℕ):ℤ) + (refBox i).hi).toNat) := by
  refine ⟨fun i hi => (w5w2_node hi).2.2, ?_, ?_⟩
  · exact loTab.2.trans ((Nat.xor_zero _).trans
      (w5w2_half 0 (by decide) _ (by decide) (fun i hi => (w5w2_node hi).1)))
  · exact hiTab.2.trans ((Nat.xor_zero _).trans
      (w5w2_half 96 (by decide) _ (by decide) (fun i hi => (w5w2_node hi).2.1)))

end Ap105ThreshProof
end


/-!
INTERFACE (workstream W5, threshold tables). Two packed tables of the per-node reference box
`Ap105Spec.refBox i` (55171 nodes), lanes of 96 bits, values offset by bias = 2^82.

The tables are the cached values `Ap105ThreshPages.loTab` and `hiTab`: 27 node pages computed by
`Ap105ThreshCells.nodePage` (edges from the tile seeds, registers from the ported page storage,
center box and reference thresholds in checked Nat arithmetic), repacked into 96-bit lanes.
`Ap105ThreshProof.tables_spec` proves they are the reference thresholds.
-/

section
namespace Ap105Thresholds
open Ap105Words Ap105Edges Ap105Spec Ap105ResolvedCoarse Ap105Boxes

/-- offset of the signed table values -/
abbrev bias : ℕ := 2^82

/-- table of (bias + refBox lo) per node -/
noncomputable def tLo : ℕ := Ap105ThreshPages.loTab.val
/-- table of (bias + refBox hi) per node -/
noncomputable def tHi : ℕ := Ap105ThreshPages.hiTab.val

theorem thresholds_correct :
    (∀ i < nodeCount, |(refBox i).lo| < 2^82 ∧ |(refBox i).hi| < 2^82) ∧
    tLo = word (2^96) nodeCount (fun i => ((bias:ℤ) + (refBox i).lo).toNat) ∧
    tHi = word (2^96) nodeCount (fun i => ((bias:ℤ) + (refBox i).hi).toNat) :=
  Ap105ThreshProof.tables_spec

end Ap105Thresholds
end


/-!
Generic word toolkit for the node moments (workstreams W6/W7): packed lanes, masks, slices,
pair compaction and widening, zero padding, lane moves (ported from the template's Lanes,
Compact, Spread, Sized, FourData), running-sum words of any width and the lane index multiplier.
Nothing here is specific to q = 105 or to the mesh.
-/

section
namespace Ap105MomentLaw
open Finset Ap105Words

abbrev packed (w n : ℕ) (f : ℕ → ℕ) := word (2^w) n f
abbrev Fits (w n : ℕ) (f : ℕ → ℕ) := ∀ i < n, f i < 2^w
def ones (w n : ℕ) := ((1 <<< (w*n))-1)/((1 <<< w)-1)
def mask (w n k : ℕ) := ones w n*((1 <<< k)-1)
def slice (w n s k x : ℕ) := (x >>> s) &&& mask w n k

theorem pack_scale (w n : ℕ) (f : ℕ → ℕ) (a : ℕ) :
    packed w n f * a = packed w n (fun i => f i*a) := by
  simp only [packed,word,Finset.sum_mul,mul_right_comm (f _) _ a]

theorem scale_pack (w n : ℕ) (f : ℕ → ℕ) (a : ℕ) :
    a * packed w n f = packed w n (fun i => a*f i) := by
  rw [Nat.mul_comm,pack_scale]; simp only [Nat.mul_comm]

theorem pack_add (w n : ℕ) (f g : ℕ → ℕ) :
    packed w n f + packed w n g = packed w n (fun i => f i+g i) := by
  simp [packed,word,add_mul,Finset.sum_add_distrib]

theorem pack_sub (w n : ℕ) (f g : ℕ → ℕ) (le : ∀ i < n, g i ≤ f i) :
    packed w n f - packed w n g = packed w n (fun i => f i-g i) := by
  apply Nat.sub_eq_of_eq_add
  rw [pack_add]
  exact sum_congr rfl fun i hi => by simp only [Nat.sub_add_cancel (le i (mem_range.mp hi))]

theorem pack_congr (w n : ℕ) {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) : packed w n f = packed w n g :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

theorem ones_eq (w n : ℕ) (wp : 0 < w) : ones w n = packed w n (fun _ => 1) := by
  have pos : 0 < 2^w-1 := by have := Nat.one_lt_two_pow_iff.mpr wp.ne'; omega
  have step (j : ℕ) : packed w j (fun _ => 1)*(2^w-1)=(2^w)^j-1 := by
    induction j with
    | zero => simp [packed,word]
    | succ j ih =>
      change (∑ i ∈ range (j+1), 1*(2^w)^i)*(2^w-1) = _
      rw [sum_range_succ,Nat.add_mul,one_mul]
      change packed w j (fun _ => 1)*(2^w-1) + _ = _
      rw [ih,pow_succ,Nat.mul_sub,Nat.mul_one]
      have h : 0 < (2^w)^j := Nat.pow_pos (Nat.two_pow_pos w)
      have b := Nat.le_mul_of_pos_right ((2^w)^j) (Nat.two_pow_pos w)
      omega
  rw [ones,Nat.one_shiftLeft,Nat.one_shiftLeft,pow_mul,← step,Nat.mul_div_cancel _ pos]

theorem constant_eq (w n v : ℕ) (wp : 0 < w) : ones w n*v=packed w n (fun _=>v) := by
  rw [ones_eq w n wp,pack_scale]; simp only [one_mul]

theorem mask_eq (w n k : ℕ) (wp : 0 < w) : mask w n k=packed w n (fun _=>2^k-1) := by
  rw [mask,Nat.one_shiftLeft,constant_eq _ _ _ wp]

theorem packed_lt (w n : ℕ) (f : ℕ → ℕ) (fit : Fits w n f) : packed w n f < 2^(w*n) := by
  rw [pow_mul]; exact word_bound _ _ _ (Nat.two_pow_pos w) fit

theorem extWord {w n x : ℕ} {f : ℕ → ℕ} (wp : 0 < w) (whole : x < (2^w)^n)
    (fit : Fits w n f) (he : ∀ i < n, lane w i x = f i) : x = packed w n f := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases live : j/w < n
  · have bit := congrArg (fun z : ℕ => z.testBit (j % w)) ((he _ live).trans (lane_word w n f fit live).symm)
    have hb : j % w < w := Nat.mod_lt _ wp
    simpa only [lane,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,hb,decide_true,Bool.true_and,
      Nat.div_add_mod] using bit
  · have jb : w*n ≤ j := Nat.mul_comm n w ▸ (Nat.le_div_iff_mul_le wp).mp (Nat.le_of_not_lt live)
    have cap : (2^w)^n ≤ 2^j := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) jb
    rw [Nat.testBit_lt_two_pow (whole.trans_le cap),Nat.testBit_lt_two_pow ((word_bound _ n f (Nat.two_pow_pos w) fit).trans_le cap)]

theorem slice_eq {w n : ℕ} (wp : 0 < w) (s k : ℕ) (f : ℕ → ℕ) (fit : Fits w n f) (hks : k+s ≤ w) :
    slice w n s k (packed w n f) = packed w n (fun i => ((f i) >>> s) % (2^k)) := by
  have subrad : 2^k ≤ 2^w := Nat.pow_le_pow_right (by decide) (by omega)
  have mf (i : ℕ) (_ : i < n) : 2^k-1 < 2^w := by have := Nat.two_pow_pos k; omega
  apply extWord wp
  · unfold slice
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by rw [mask_eq _ _ _ wp]; exact word_bound _ _ _ (Nat.two_pow_pos w) mf)
  · intro i _; exact (Nat.mod_lt _ (Nat.two_pow_pos k)).trans_le subrad
  · intro i hi
    rw [slice,lane_shift_mask hks (by rw [mask_eq _ _ _ wp]; exact lane_word w n _ mf hi),lane_word w n _ fit hi]

/-- every number agrees with the packed word of its own lanes below the cut -/
theorem low_lanes (w m x : ℕ) (wp : 0 < w) :
    x % (1 <<< (w*m)) = packed w m (fun t => lane w t x) := by
  apply extWord wp
  · rw [Nat.one_shiftLeft,← pow_mul]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · exact fun i _ => Nat.mod_lt _ (Nat.two_pow_pos _)
  · intro i hi
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [lane,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.one_shiftLeft]
    by_cases hj : j < w
    · have hb : w*i+j < w*m := by
        have := Nat.mul_le_mul_left w (Nat.succ_le_of_lt hi)
        rw [Nat.mul_succ] at this; omega
      simp [hj,hb]
    · simp [hj]

theorem lane_shr (w t c x : ℕ) : lane w t (x >>> (w*c)) = lane w (t+c) x := by
  simp only [lane,← Nat.shiftRight_add,Nat.mul_add,Nat.add_comm]

theorem lane_shl (w a j value : ℕ) (hw : 0 < w) :
    lane w j (value <<< (w*a)) = if a ≤ j then lane w (j-a) value else 0 := by
  split <;> rename_i h
  · have addr : w*j = w*a+w*(j-a) := by rw [← Nat.mul_add,Nat.add_sub_of_le h]
    simp only [lane,addr,Nat.shiftRight_add,Nat.shiftLeft_shiftRight]
  · apply Nat.eq_of_testBit_eq
    intro b
    simp only [lane,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,Nat.zero_testBit]
    by_cases live : b < w
    · have hstep := Nat.mul_le_mul_left w (Nat.lt_of_not_ge h)
      have below : ¬w*a ≤ w*j+b := by rw [Nat.mul_succ] at hstep; omega
      simp [live,below]
    · simp [live]

/-- lane t of a packed word (zero beyond its length) -/
theorem lane_packed (w n : ℕ) (f : ℕ → ℕ) (fit : Fits w n f) (t : ℕ) :
    lane w t (packed w n f) = if t < n then f t else 0 := by
  split <;> rename_i h
  · exact lane_word w n f fit h
  · have big : packed w n f < 2^(w*t) :=
      (packed_lt w n f fit).trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left w (by omega)))
    simp only [lane,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt big,Nat.zero_mod]

theorem padded (w n l : ℕ) (f : ℕ → ℕ) (hn : n ≤ l) :
    packed w l (fun i => if i < n then f i else 0) = packed w n f := by
  let z := fun i => if i < n then f i else 0
  have low : packed w n z = packed w n f := by
    apply sum_congr rfl
    intro i hi
    simp only [z,mem_range.mp hi,ite_true]
  have high : packed w (l-n) (fun j=>z (n+j))=0 := by
    apply sum_eq_zero
    intro j _
    simp only [z,show ¬n+j < n by omega,ite_false,zero_mul]
  change word (2^w) n z = _ at low
  change word (2^w) (l-n) (fun j => z (n+j))=0 at high
  calc
    packed w l z = packed w (n+(l-n)) z := congrArg (fun k=>packed w k z) (by omega)
    _ = _ := (Ap105Words.split _ _ _ _).trans (by rw [low,high,Nat.mul_zero,Nat.add_zero])

theorem pairs (w m : ℕ) (f : ℕ → ℕ) : packed w (2*m) f =
    packed (2*w) m (fun i => f (2*i)+f (2*i+1)*2^w) := by
  induction m with
  | zero => simp [packed,word]
  | succ m ih =>
    rw [Nat.mul_succ]
    simp only [packed,word,Finset.sum_range_succ] at ih ⊢
    rw [ih]
    have sq : (2^w)^(2*m) = (2^(2*w))^m := by simp only [← pow_mul]; congr 1; ring
    rw [pow_succ,sq]; ring

theorem pair_bound {h w : ℕ} (hw : h ≤ w) {x y : ℕ} (hx : x < 2^h) (hy : y < 2^h) :
    x+y*2^w < 2^(2*w) := by
  have he : 2^h ≤ 2^w := Nat.pow_le_pow_right (by decide) hw
  have low := hx.trans_le he
  have high := Nat.mul_le_mul_right (2^w) (Nat.succ_le_of_lt (hy.trans_le he))
  rw [Nat.succ_mul] at high
  rw [two_mul,pow_add]; omega

theorem read_pair {h w x y : ℕ} (hw : h ≤ w) (hx : x < 2^h) (hy : y < 2^h) :
    ((x+y*2^w) >>> 0) % (2^h) = x ∧ ((x+y*2^w) >>> w) % (2^h) = y := by
  have hi : x < 2^w := hx.trans_le (Nat.pow_le_pow_right (by decide) hw)
  have dvd := pow_dvd_pow (2:ℕ) hw
  have m : (x+y*2^w) % (2^h) = x := by
    calc
      _ = ((x+y*2^w) % (2^w)) % (2^h) := (Nat.mod_mod_of_dvd _ dvd).symm
      _ = x := by rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hx]
  simp only [Nat.shiftRight_eq_div_pow,pow_zero,Nat.div_one,Nat.add_mul_div_right _ _ (Nat.two_pow_pos w),
    Nat.div_eq_of_lt hi,Nat.zero_add,Nat.mod_eq_of_lt hy,m,true_and]

/-- even lanes of a word of 2m lanes of width w, as m lanes of width 2w -/
def evens (w m x : ℕ) := x &&& mask (2*w) m w
/-- odd lanes of a word of 2m lanes of width w, as m lanes of width 2w -/
def odds (w m x : ℕ) := (x >>> w) &&& mask (2*w) m w

theorem evens_eq {w m : ℕ} (wp : 0 < w) (f : ℕ → ℕ) (fit : Fits w (2*m) f) :
    evens w m (packed w (2*m) f) = packed (2*w) m (fun i => f (2*i)) := by
  let g := fun i => f (2*i)+f (2*i+1)*2^w
  have lo (i : ℕ) (hi : i < m) := fit (2*i) (by omega)
  have up (i : ℕ) (hi : i < m) := fit (2*i+1) (by omega)
  have cap : Fits (2*w) m g := fun i hi => pair_bound le_rfl (lo i hi) (up i hi)
  have e := slice_eq (w:=2*w) (n:=m) (by omega) 0 w g cap (by omega)
  rw [slice,Nat.shiftRight_zero] at e
  rw [evens,pairs,e]
  exact pack_congr _ _ fun i hi => (read_pair le_rfl (lo i hi) (up i hi)).1

theorem odds_eq {w m : ℕ} (wp : 0 < w) (f : ℕ → ℕ) (fit : Fits w (2*m) f) :
    odds w m (packed w (2*m) f) = packed (2*w) m (fun i => f (2*i+1)) := by
  let g := fun i => f (2*i)+f (2*i+1)*2^w
  have lo (i : ℕ) (hi : i < m) := fit (2*i) (by omega)
  have up (i : ℕ) (hi : i < m) := fit (2*i+1) (by omega)
  have cap : Fits (2*w) m g := fun i hi => pair_bound le_rfl (lo i hi) (up i hi)
  have e := slice_eq (w:=2*w) (n:=m) (by omega) w w g cap (by omega)
  rw [odds,pairs]
  exact e.trans (pack_congr _ _ fun i hi => (read_pair le_rfl (lo i hi) (up i hi)).2)


/-! ### running-sum words of any lane width -/

def total (f : ℕ → ℕ) (n : ℕ) := ∑ j ∈ range n, f j
def cumulative (f : ℕ → ℕ) (i : ℕ) := total f (i+1)

theorem word_mod (w n : ℕ) (f : ℕ → ℕ) :
    packed w n f ≡ total f n [MOD 2^w-1] := by
  have b : 2^w ≡ 1 [MOD 2^w-1] := by
    rcases Nat.eq_zero_or_pos (2^w-1) with h|h
    · rw [h]; exact Nat.modEq_zero_iff.mpr (by have := Nat.two_pow_pos w; omega)
    · exact (Nat.modEq_iff_dvd' (Nat.one_le_two_pow)).mpr (dvd_refl _) |>.symm
  induction n with
  | zero => simp only [packed,word,total,Finset.range_zero,Finset.sum_empty]; rfl
  | succ n ih =>
    simp only [packed,word,total,sum_range_succ] at ih ⊢
    have e := (b.pow n).mul_left (f n)
    simpa only [one_pow,mul_one] using ih.add e

theorem telescope (w n : ℕ) (f : ℕ → ℕ) :
    packed w n (cumulative f)*(2^w-1) + packed w n f = (2^w)^n * total f n := by
  induction n with
  | zero => simp [packed,word,total]
  | succ n ih =>
    have hb : 2^w = (2^w-1)+1 := by have := Nat.two_pow_pos w; omega
    have hz : cumulative f n = total f n + f n := by simp [cumulative,total,sum_range_succ]
    simp only [packed,word,sum_range_succ,Nat.add_mul] at ih ⊢
    change _ = (2^w)^(n+1) * cumulative f n
    rw [pow_succ]
    calc
      _ = (∑ j ∈ range n, cumulative f j*(2^w)^j)*(2^w-1) +
          (∑ j ∈ range n, f j*(2^w)^j) + cumulative f n*(2^w)^n*(2^w-1) + f n*(2^w)^n := by ring
      _ = (2^w)^n * cumulative f n + cumulative f n*(2^w)^n*(2^w-1) := by rw [ih,hz]; ring
      _ = (2^w)^n * 2^w * cumulative f n := by
        obtain ⟨m, hm⟩ : ∃ m, 2^w = m+1 := ⟨2^w-1, hb⟩
        rw [hm, Nat.add_sub_cancel]; ring

def prefixW (w n x : ℕ) :=
  (((x % ((1 <<< w)-1)) <<< (w*n)) - x) / ((1 <<< w)-1)

theorem prefix_eq {w : ℕ} (wp : 0 < w) (f : ℕ → ℕ) (n : ℕ) (small : total f n < 2^w-1) :
    prefixW w n (packed w n f) = packed w n (cumulative f) := by
  have mod := word_mod w n f
  change _ % _ = _ % _ at mod
  rw [Nat.mod_eq_of_lt small] at mod
  have pos : 0 < 2^w-1 := by have := Nat.one_lt_two_pow_iff.mpr wp.ne'; omega
  rw [prefixW,Nat.one_shiftLeft,mod,Nat.shiftLeft_eq,pow_mul,Nat.mul_comm (total f n),← telescope,
    Nat.add_sub_cancel,Nat.mul_div_cancel _ pos]

theorem total_cap {f : ℕ → ℕ} {n L : ℕ} (h : ∀ i < n, f i ≤ L) : total f n ≤ n*L := by
  exact (sum_le_sum (g:=fun _ => L) fun i hi => h i (mem_range.mp hi)).trans_eq (by simp)

/-! ### lane index multiplier (template Indexed) -/

def weighted : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | d+1, w, x =>
    2 * weighted d (2*w) x + ((slice (2*w) (1 <<< d) w w x) <<< w)

theorem weighted_ok (d w : ℕ) (hw : 0 < w) (f : ℕ → ℕ) (hf : Fits w (2^d) f) :
    weighted d w (packed w (2^d) f) = packed w (2^d) (fun i => i * f i) := by
  induction d generalizing w f with
  | zero => simp [weighted, packed, word]
  | succ d ih =>
    let n := 2^d
    let g := fun i => f (2*i) + f (2*i+1)*2^w
    have sz : 2^(d+1) = 2*n := pow_succ' ..
    have lo (i : ℕ) (hi : i < n) : f (2*i) < 2^w := hf _ (sz ▸ (by omega : 2*i < 2*n))
    have up (i : ℕ) (hi : i < n) : f (2*i+1) < 2^w := hf _ (sz ▸ (by omega : 2*i+1 < 2*n))
    have hfit : Fits (2*w) n g := fun i hi => pair_bound le_rfl (lo i hi) (up i hi)
    have high (i : ℕ) (hi : i < n) : (g i >>> w) % (2^w) = f (2*i+1) := (read_pair le_rfl (lo i hi) (up i hi)).2
    rw [sz, pairs w n f, weighted, Nat.one_shiftLeft]
    change 2 * weighted d (2*w) (packed (2*w) n g) +
      (slice (2*w) n w w (packed (2*w) n g) <<< w) = _
    rw [ih (2*w) (by omega) g hfit, slice_eq (by omega) _ _ g hfit (by omega)]
    rw [Nat.mul_comm 2, Nat.shiftLeft_eq, pack_scale, pack_scale, pack_add, pairs]
    apply sum_congr rfl
    intro i hi
    dsimp only
    rw [high i (mem_range.mp hi)]
    dsimp only [g]
    ring

def repetitions (w : ℕ) : ℕ → ℕ
  | 0 => 1
  | d+1 =>
    let h := repetitions w d
    h + (h <<< (w * (1 <<< d)))

theorem repetitions_ok (w d : ℕ) (hw : 0 < w) :
    repetitions w d = ones w (2^d) := by
  rw [ones_eq w _ hw]
  induction d with
  | zero => simp [repetitions, packed, word]
  | succ d ih =>
    rw [repetitions, Nat.one_shiftLeft, Nat.shiftLeft_eq, ih,
      show 2^(d+1) = 2^d + 2^d by rw [pow_succ]; omega]
    unfold packed
    rw [Ap105Words.split (2^w) (2^d) (2^d) (fun _ => 1)]
    simp only [← pow_mul, Nat.mul_comm]

def upperDigits (d w x : ℕ) :=
  let stripe := repetitions (2*w) d
  ((x >>> w) &&& ((stripe <<< w) - stripe)) <<< w

theorem upperDigits_ok (d w x : ℕ) (hw : 0 < w) :
    upperDigits d w x = (slice (2*w) (1 <<< d) w w x) <<< w := by
  rw [upperDigits,repetitions_ok _ d (by omega),slice,mask,Nat.one_shiftLeft,
    Nat.one_shiftLeft,Nat.mul_sub,Nat.mul_one]
  simp only [Nat.shiftLeft_eq]

/-- lane i is multiplied by i (words of at most 2^d lanes) -/
def fast : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | d+1, w, x => 2 * fast d (2*w) x + upperDigits d w x

theorem fast_eq (d w x : ℕ) (hw : 0 < w) : fast d w x = weighted d w x := by
  induction d generalizing w with
  | zero => rfl
  | succ d ih => rw [fast, weighted, ih _ (by omega), upperDigits_ok _ _ _ hw]

theorem fast_ok {d w n : ℕ} (hw : 0 < w) (hn : n ≤ 2^d) (f : ℕ → ℕ) (h : Fits w n f) :
    fast d w (packed w n f) = packed w n (fun i => i*f i) := by
  let g := fun i => if i < n then f i else 0
  have pad := padded w n (2^d) f hn
  have fit : Fits w (2^d) g := by
    intro i hi
    dsimp only [g]
    split
    · exact h i (by assumption)
    · exact Nat.two_pow_pos _
  rw [← pad,fast_eq _ _ _ hw,weighted_ok _ _ hw _ fit]
  have z : (fun i => i*g i) = (fun i => if i < n then i*f i else 0) := by
    funext i; dsimp only [g]; split <;> simp_all
  rw [z,padded _ _ _ _ hn]


/-! ### the 8-lane block fold (30-bit stream lanes, 240-bit block lanes) -/

def cnt8 (g : ℕ → ℕ) (b : ℕ) := g (8*b) + g (8*b+1) + g (8*b+2) + g (8*b+3) + g (8*b+4) +
  g (8*b+5) + g (8*b+6) + g (8*b+7)
def delta8 (g : ℕ → ℕ) (b : ℕ) := g (8*b+1) + 2*g (8*b+2) + 3*g (8*b+3) + 4*g (8*b+4) +
  5*g (8*b+5) + 6*g (8*b+6) + 7*g (8*b+7)

/-- block counts and in-block offsets of a stream of 8*nb lanes of 30 bits -/
def fold (nb z : ℕ) : ℕ × ℕ :=
  let o1 := odds 30 (2*(2*nb)) z
  let y1 := evens 30 (2*(2*nb)) z + o1
  let h2 := odds 60 (2*nb) y1
  let y2 := evens 60 (2*nb) y1 + h2
  let d2 := evens 60 (2*nb) o1 + odds 60 (2*nb) o1 + 2*h2
  let h3 := odds 120 nb y2
  (evens 120 nb y2 + h3, evens 120 nb d2 + odds 120 nb d2 + 4*h3)

theorem fold_eq (nb : ℕ) (g : ℕ → ℕ) (fit : Fits 30 (2*(2*(2*nb))) g) :
    fold nb (packed 30 (2*(2*(2*nb))) g) = (packed 240 nb (cnt8 g), packed 240 nb (delta8 g)) := by
  have c30 : (2:ℕ)^30 = 1073741824 := by norm_num
  have c60 : (2:ℕ)^60 = 1152921504606846976 := by norm_num
  have e1 : odds 30 (2*(2*nb)) (packed 30 (2*(2*(2*nb))) g) =
      packed 60 (2*(2*nb)) (fun i => g (2*i+1)) := odds_eq (by decide) g fit
  have e0 : evens 30 (2*(2*nb)) (packed 30 (2*(2*(2*nb))) g) =
      packed 60 (2*(2*nb)) (fun i => g (2*i)) := evens_eq (by decide) g fit
  have fo1 : Fits 60 (2*(2*nb)) (fun i => g (2*i+1)) := fun i hi => by
    have := fit (2*i+1) (by omega); dsimp only; rw [c60]; rw [c30] at this; omega
  have fy1 : Fits 60 (2*(2*nb)) (fun i => g (2*i) + g (2*i+1)) := fun i hi => by
    have := fit (2*i+1) (by omega); have := fit (2*i) (by omega); dsimp only; rw [c60]; rw [c30] at *; omega
  have y1 : evens 30 (2*(2*nb)) (packed 30 (2*(2*(2*nb))) g) + odds 30 (2*(2*nb)) (packed 30 (2*(2*(2*nb))) g)
      = packed 60 (2*(2*nb)) (fun i => g (2*i) + g (2*i+1)) := by rw [e0,e1,pack_add]
  have h2 : odds 60 (2*nb) (packed 60 (2*(2*nb)) (fun i => g (2*i) + g (2*i+1))) =
      packed 120 (2*nb) (fun j => g (2*(2*j+1)) + g (2*(2*j+1)+1)) := odds_eq (by decide) _ fy1
  have l2 : evens 60 (2*nb) (packed 60 (2*(2*nb)) (fun i => g (2*i) + g (2*i+1))) =
      packed 120 (2*nb) (fun j => g (2*(2*j)) + g (2*(2*j)+1)) := evens_eq (by decide) _ fy1
  have o2 : odds 60 (2*nb) (packed 60 (2*(2*nb)) (fun i => g (2*i+1))) =
      packed 120 (2*nb) (fun j => g (2*(2*j+1)+1)) := odds_eq (by decide) _ fo1
  have p2 : evens 60 (2*nb) (packed 60 (2*(2*nb)) (fun i => g (2*i+1))) =
      packed 120 (2*nb) (fun j => g (2*(2*j)+1)) := evens_eq (by decide) _ fo1
  let y2f := fun j => g (2*(2*j)) + g (2*(2*j)+1) + (g (2*(2*j+1)) + g (2*(2*j+1)+1))
  let d2f := fun j => g (2*(2*j)+1) + g (2*(2*j+1)+1) + 2*(g (2*(2*j+1)) + g (2*(2*j+1)+1))
  have fy2 : Fits 120 (2*nb) y2f := fun j hj => by
    have := fit (2*(2*j)) (by omega); have := fit (2*(2*j)+1) (by omega)
    have := fit (2*(2*j+1)) (by omega); have := fit (2*(2*j+1)+1) (by omega)
    have c120 : (2:ℕ)^120 = 1329227995784915872903807060280344576 := by norm_num
    simp only [y2f]; rw [c120]; rw [c30] at *; omega
  have fd2 : Fits 120 (2*nb) d2f := fun j hj => by
    have := fit (2*(2*j)) (by omega); have := fit (2*(2*j)+1) (by omega)
    have := fit (2*(2*j+1)) (by omega); have := fit (2*(2*j+1)+1) (by omega)
    have c120 : (2:ℕ)^120 = 1329227995784915872903807060280344576 := by norm_num
    simp only [d2f]; rw [c120]; rw [c30] at *; omega
  have y2 : packed 120 (2*nb) (fun j => g (2*(2*j)) + g (2*(2*j)+1)) +
      packed 120 (2*nb) (fun j => g (2*(2*j+1)) + g (2*(2*j+1)+1)) = packed 120 (2*nb) y2f := pack_add ..
  have d2 : packed 120 (2*nb) (fun j => g (2*(2*j)+1)) + packed 120 (2*nb) (fun j => g (2*(2*j+1)+1)) +
      2*packed 120 (2*nb) (fun j => g (2*(2*j+1)) + g (2*(2*j+1)+1)) = packed 120 (2*nb) d2f := by
    rw [scale_pack,pack_add,pack_add]
  have h3 : odds 120 nb (packed 120 (2*nb) y2f) = packed 240 nb (fun b => y2f (2*b+1)) := odds_eq (by decide) _ fy2
  have l3 : evens 120 nb (packed 120 (2*nb) y2f) = packed 240 nb (fun b => y2f (2*b)) := evens_eq (by decide) _ fy2
  have o3 : odds 120 nb (packed 120 (2*nb) d2f) = packed 240 nb (fun b => d2f (2*b+1)) := odds_eq (by decide) _ fd2
  have p3 : evens 120 nb (packed 120 (2*nb) d2f) = packed 240 nb (fun b => d2f (2*b)) := evens_eq (by decide) _ fd2
  simp only [fold]
  rw [y1,e1,h2,l2,o2,p2,y2,d2,h3,l3,o3,p3,pack_add,scale_pack,pack_add,pack_add]
  congr 1
  · exact pack_congr _ _ fun b _ => by simp only [y2f,cnt8]; ring_nf
  · exact pack_congr _ _ fun b _ => by simp only [y2f,d2f,delta8]; ring_nf

theorem cnt8_lt {g : ℕ → ℕ} (h : ∀ p, g p < 2^30) (b : ℕ) : cnt8 g b < 2^33 := by
  have c30 : (2:ℕ)^30 = 1073741824 := by norm_num
  have c33 : (2:ℕ)^33 = 8589934592 := by norm_num
  have := h (8*b); have := h (8*b+1); have := h (8*b+2); have := h (8*b+3)
  have := h (8*b+4); have := h (8*b+5); have := h (8*b+6); have := h (8*b+7)
  simp only [cnt8]; rw [c33]; rw [c30] at *; omega

theorem delta8_lt {g : ℕ → ℕ} (h : ∀ p, g p < 2^30) (b : ℕ) : delta8 g b < 2^35 := by
  have c30 : (2:ℕ)^30 = 1073741824 := by norm_num
  have c35 : (2:ℕ)^35 = 34359738368 := by norm_num
  have := h (8*b); have := h (8*b+1); have := h (8*b+2); have := h (8*b+3)
  have := h (8*b+4); have := h (8*b+5); have := h (8*b+6); have := h (8*b+7)
  simp only [delta8]; rw [c35]; rw [c30] at *; omega

/-- the absolute-weight moment of a stream, regrouped by blocks -/
theorem block_moment (W : ℕ) (g : ℕ → ℕ) (β : ℕ) :
    ∑ p ∈ range (8*β), (W+p)*g p =
      total (fun b => W*cnt8 g b + delta8 g b + 8*(b*cnt8 g b)) β := by
  induction β with
  | zero => simp [total]
  | succ β ih =>
    rw [show 8*(β+1) = 8*β+8 by ring,Finset.sum_range_add,ih]
    simp only [total,Finset.sum_range_succ,Finset.sum_range_zero,cnt8,delta8]
    ring


/-! ### running-sum over blocks, read at the node lanes -/

theorem shr_one (w n : ℕ) (h : ℕ → ℕ) (fit : Fits w (n+1) h) :
    packed w (n+1) h >>> w = packed w n (fun i => h (i+1)) := by
  have sp := Ap105Words.split (2^w) 1 n h
  rw [Nat.add_comm 1 n] at sp
  have h0 : word (2^w) 1 h < 2^w := by
    simp only [word,Finset.sum_range_one,pow_zero,Nat.mul_one]; exact fit 0 (by omega)
  change word (2^w) (n+1) h >>> w = word (2^w) n _
  rw [sp,Nat.shiftRight_eq_div_pow,pow_one,Nat.add_mul_div_left _ _ (Nat.two_pow_pos w),
    Nat.div_eq_of_lt h0,Nat.zero_add]
  exact pack_congr _ _ fun i _ => by rw [Nat.add_comm 1 i]

/-- node word: a constant plus the running-sum (through block i+1) of y + 8 * (index * c) -/
def combine (N D low Y C : ℕ) :=
  low * ones 240 N + (prefixW 240 (N+1) (Y + 8 * fast D 240 C) >>> 240)

theorem combine_eq (N D low : ℕ) (yv cv : ℕ → ℕ) (hD : N+1 ≤ 2^D) (fy : Fits 240 (N+1) yv)
    (fc : Fits 240 (N+1) cv) (small : total (fun b => yv b + 8*(b*cv b)) (N+1) < 2^240-1) :
    combine N D low (packed 240 (N+1) yv) (packed 240 (N+1) cv) =
      packed 240 N (fun i => low + total (fun b => yv b + 8*(b*cv b)) (i+2)) := by
  rw [combine,fast_ok (by decide) hD cv fc,scale_pack,pack_add,prefix_eq (by decide) _ _ small,
    shr_one,Nat.mul_comm low,constant_eq _ _ _ (by decide),pack_add]
  · rfl
  · intro i hi
    have := (Finset.sum_le_sum_of_subset (f := fun b => yv b + 8*(b*cv b))
      (Finset.range_mono (show i+1 ≤ N+1 by omega)))
    exact this.trans_lt (small.trans (Nat.sub_lt (Nat.two_pow_pos _) (by decide)))

/-! ### sums of the first lanes of a 30-bit word, by three residue words modulo (2^90-1)^2 -/

theorem lane_sub (w k m r x : ℕ) (hr : r < k) :
    (lane (k*w) m x >>> (w*r)) % 2^w = lane w (k*m+r) x := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [lane,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases hj : j < w
  · have h1 : w*r+j < k*w := by
      have := Nat.mul_le_mul_left w (Nat.succ_le_of_lt hr); rw [Nat.mul_succ] at this
      rw [Nat.mul_comm k w]; omega
    have h2 : k*w*m+(w*r+j) = w*(k*m+r)+j := by ring
    simp [hj,h1,h2]
  · simp [hj]

theorem residue_word (L r x : ℕ) (hr : r < 3) :
    ((x >>> (30*r)) &&& mask 90 L 30) = packed 90 L (fun m => lane 30 (3*m+r) x) := by
  have ml : ∀ i < L, (2:ℕ)^30-1 < 2^90 := fun _ _ => by norm_num
  apply extWord (by decide)
  · exact Nat.lt_of_le_of_lt Nat.and_le_right (by rw [mask_eq _ _ _ (by decide)]; exact word_bound _ _ _ (Nat.two_pow_pos 90) ml)
  · exact fun i _ => (Nat.mod_lt _ (Nat.two_pow_pos 30)).trans (by norm_num)
  · intro i hi
    rw [lane_shift_mask (k:=30) (s:=30*r) (by omega) (by rw [mask_eq _ _ _ (by decide)]; exact lane_word 90 L _ ml hi)]
    exact lane_sub 30 3 i r x hr

theorem pow_expand (u m : ℕ) : ∃ c, (u+1)^m = 1 + m*u + u*u*c := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨m + c*u + c, by rw [pow_succ,hc]; ring⟩

theorem mod_square (w L : ℕ) (h : ℕ → ℕ)
    (small : total h L + (2^w-1)*total (fun m => m*h m) L < (2^w-1)*(2^w-1)) :
    packed w L h % ((2^w-1)*(2^w-1)) = total h L + (2^w-1)*total (fun m => m*h m) L := by
  have e : 2^w = (2^w-1)+1 := by have := Nat.two_pow_pos w; omega
  choose c hc using pow_expand (2^w-1)
  have eq : packed w L h = total h L + (2^w-1)*total (fun m => m*h m) L +
      (2^w-1)*(2^w-1)*(∑ m ∈ range L, h m * c m) := by
    simp only [packed,word,total,Finset.mul_sum,← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro m _
    rw [e,Nat.add_sub_cancel,hc m]; ring
  rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]

theorem regroup3 (F : ℕ → ℕ) (L : ℕ) :
    ∑ t ∈ range (3*L), F t = ∑ m ∈ range L, (F (3*m) + F (3*m+1) + F (3*m+2)) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [show 3*(L+1) = 3*L+3 by ring,Finset.sum_range_add,ih,Finset.sum_range_succ (n:=L)]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.zero_add,Nat.add_zero]

theorem sum_cut (F : ℕ → ℕ) {c l : ℕ} (hc : c ≤ l) :
    ∑ t ∈ range l, (if t < c then F t else 0) = ∑ t ∈ range c, F t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hc
  rw [Finset.sum_range_add]
  have z : ∑ t ∈ range d, (if c+t < c then F (c+t) else 0) = 0 :=
    Finset.sum_eq_zero fun t _ => by simp
  rw [z,Nat.add_zero]
  exact sum_congr rfl fun t ht => by simp [mem_range.mp ht]

/-- (sum, index-weighted sum) of the first cut lanes of x, for cut ≤ 3L -/
def lowSums (L cut x : ℕ) : ℕ × ℕ :=
  let xl := x % (1 <<< (30*cut))
  let u := (1 <<< 90)-1
  let a0 := ((xl >>> (30*0)) &&& mask 90 L 30) % (u*u)
  let a1 := ((xl >>> (30*1)) &&& mask 90 L 30) % (u*u)
  let a2 := ((xl >>> (30*2)) &&& mask 90 L 30) % (u*u)
  (a0 % u + a1 % u + a2 % u, 3*(a0/u + a1/u + a2/u) + a1 % u + 2*(a2 % u))

theorem lowSums_eq (L cut x : ℕ) (hc : cut ≤ 3*L) (hL : L ≤ 2^25) :
    lowSums L cut x = (∑ t ∈ range cut, lane 30 t x, ∑ t ∈ range cut, t * lane 30 t x) := by
  have c30 : (2:ℕ)^30 = 1073741824 := by norm_num
  have c25 : (2:ℕ)^25 = 33554432 := by norm_num
  have cu : (2:ℕ)^90-1 = 1237940039285380274899124223 := by norm_num
  have u_eq : (1 <<< 90)-1 = 2^90-1 := by rw [Nat.one_shiftLeft]
  have hxl : ∀ t, lane 30 t (x % (1 <<< (30*cut))) = if t < cut then lane 30 t x else 0 := by
    intro t
    rw [low_lanes 30 cut x (by decide),
      lane_packed 30 cut (fun t => lane 30 t x) (fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos _))]
  have hb : ∀ t, lane 30 t (x % (1 <<< (30*cut))) < 2^30 := fun t => Nat.mod_lt _ (Nat.two_pow_pos _)
  have q1 : L*1073741824 ≤ 33554432*1073741824 := Nat.mul_le_mul_right _ (c25 ▸ hL)
  have q2 : L*(L*1073741824) ≤ 33554432*(33554432*1073741824) :=
    Nat.mul_le_mul (c25 ▸ hL) (Nat.mul_le_mul_right _ (c25 ▸ hL))
  have lt0 (r : ℕ) : total (fun m => lane 30 (3*m+r) (x % (1 <<< (30*cut)))) L < 2^90-1 := by
    have t0 := total_cap (n:=L) (f:=fun m => lane 30 (3*m+r) (x % (1 <<< (30*cut)))) fun m _ => (hb _).le
    rw [cu]; rw [c30] at t0; omega
  have key (r : ℕ) (hr : r < 3) :
      (((x % (1 <<< (30*cut))) >>> (30*r)) &&& mask 90 L 30) % ((2^90-1)*(2^90-1)) =
        total (fun m => lane 30 (3*m+r) (x % (1 <<< (30*cut)))) L +
          (2^90-1)*total (fun m => m*lane 30 (3*m+r) (x % (1 <<< (30*cut)))) L := by
    rw [residue_word L r _ hr]
    apply mod_square
    have t0 := lt0 r
    have t1 := total_cap (n:=L) (f:=fun m => m*lane 30 (3*m+r) (x % (1 <<< (30*cut))))
      (L:=L*2^30) fun m hm => Nat.mul_le_mul hm.le (hb _).le
    rw [cu] at t0 ⊢; rw [c30] at t1
    have : (1237940039285380274899124223:ℕ) * total (fun m => m*lane 30 (3*m+r) (x % (1 <<< (30*cut)))) L
        ≤ 1237940039285380274899124223 * (33554432*(33554432*1073741824)) :=
      Nat.mul_le_mul_left _ (t1.trans q2)
    omega
  have split (S0 S1 : ℕ) (hs : S0 < 2^90-1) :
      (S0 + (2^90-1)*S1) % (2^90-1) = S0 ∧ (S0 + (2^90-1)*S1) / (2^90-1) = S1 := by
    have pos : 0 < 2^90-1 := by norm_num
    exact ⟨by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hs],
      by rw [Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt hs,Nat.zero_add]⟩
  simp only [lowSums]
  rw [u_eq,key 0 (by decide),key 1 (by decide),key 2 (by decide)]
  obtain ⟨m0,d0⟩ := split _ _ (lt0 0)
  obtain ⟨m1,d1⟩ := split _ _ (lt0 1)
  obtain ⟨m2,d2⟩ := split _ _ (lt0 2)
  rw [m0,d0,m1,d1,m2,d2]
  have full : ∀ G : ℕ → ℕ, ∑ t ∈ range cut, G t * lane 30 t x =
      ∑ t ∈ range (3*L), G t * lane 30 t (x % (1 <<< (30*cut))) := by
    intro G
    rw [← sum_cut (fun t => G t * lane 30 t x) hc]
    exact sum_congr rfl fun t _ => by rw [hxl]; split <;> simp
  have f1 := full (fun _ => 1)
  have f2 := full (fun t => t)
  simp only [one_mul] at f1
  rw [f1,f2,regroup3,regroup3]
  refine Prod.ext ?_ ?_
  · simp only [total,← Finset.sum_add_distrib,Nat.add_zero]
  · simp only [total,Finset.mul_sum,← Finset.sum_add_distrib,Nat.add_zero]
    exact sum_congr rfl fun m _ => by ring


/-! ### one moment pipeline: stream, fold, running-sum, low part -/

/-- lane p of the stream word: lane p - a + cut of x for p ≥ a, else 0 -/
def zl (cut a x p : ℕ) := if a ≤ p then lane 30 (p-a+cut) x else 0

theorem zl_lt (cut a x : ℕ) : ∀ p, zl cut a x p < 2^30 := by
  intro p; unfold zl; split
  · exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · exact Nat.two_pow_pos _

/-- drop cut lanes, insert a zero lanes, keep 8*nb lanes -/
def streamZ (nb cut a x : ℕ) := ((x >>> (30*cut)) <<< (30*a)) % (1 <<< (30*(2*(2*(2*nb)))))

theorem streamZ_eq (nb cut a x : ℕ) :
    streamZ nb cut a x = packed 30 (2*(2*(2*nb))) (zl cut a x) := by
  rw [streamZ,low_lanes 30 _ _ (by decide)]
  exact pack_congr _ _ fun p _ => by rw [lane_shl _ _ _ _ (by decide),zl]; split <;> simp [lane_shr]

/-- (y word without the index term, block count word) -/
def part (nb W cut a x : ℕ) : ℕ × ℕ :=
  let p := fold nb (streamZ nb cut a x)
  (W*p.1 + p.2, p.1)

theorem part_eq (nb W cut a x : ℕ) :
    part nb W cut a x = (packed 240 nb (fun b => W*cnt8 (zl cut a x) b + delta8 (zl cut a x) b),
      packed 240 nb (cnt8 (zl cut a x))) := by
  simp only [part]
  rw [streamZ_eq,fold_eq _ _ (fun p _ => zl_lt cut a x p),scale_pack,pack_add]

/-- the level stream read at absolute bins: lane b - base of x for b ≥ base -/
def Fx (base x b : ℕ) := if base ≤ b then lane 30 (b-base) x else 0

def lowOf (L base cut e x : ℕ) : ℕ :=
  let l := lowSums L cut x
  (base+e)*l.1 + l.2

theorem stream_sum (Q base s e x β : ℕ) (hs : s ≤ 8*β) (hsQ : s ≤ Q) :
    (∑ t ∈ range (Q-base), (base+e+t)*lane 30 t x) +
      ∑ p ∈ range (8*β), (Q-s+e+p)*zl (Q-base) (base-Q+s) x p =
    ∑ b ∈ range (Q+8*β-s), (b+e)*Fx base x b := by
  rw [show Q+8*β-s = Q+(8*β-s) by omega,Finset.sum_range_add]
  congr 1
  · by_cases hb : base ≤ Q
    · obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hb
      rw [hc,Finset.sum_range_add,show base+c-base = c by omega]
      have z : ∑ b ∈ range base, (b+e)*Fx base x b = 0 :=
        Finset.sum_eq_zero fun b hb' => by simp [Fx,show ¬ base ≤ b by simp at hb'; omega]
      rw [z,Nat.zero_add]
      exact sum_congr rfl fun t _ => by simp only [Fx,show base ≤ base+t by omega,ite_true,
        show base+t-base = t by omega]; ring
    · rw [show Q-base = 0 by omega]
      simp only [Finset.range_zero,Finset.sum_empty]
      exact (Finset.sum_eq_zero fun b hb' => by simp [Fx,show ¬ base ≤ b by simp at hb'; omega]).symm
  · rw [show 8*β = s+(8*β-s) by omega,Finset.sum_range_add]
    have z : ∑ p ∈ range s, (Q-s+e+p)*zl (Q-base) (base-Q+s) x p = 0 :=
      Finset.sum_eq_zero fun p hp => by simp [zl,show ¬ base-Q+s ≤ p by simp at hp; omega]
    rw [z,Nat.zero_add,show s+(8*β-s)-s = 8*β-s by omega]
    refine sum_congr rfl fun j _ => ?_
    simp only [zl,Fx]
    by_cases hj : base ≤ Q+j
    · rw [if_pos (by omega),if_pos hj,show s+j-(base-Q+s)+(Q-base) = Q+j-base by omega]
      congr 1; omega
    · rw [if_neg (by omega),if_neg hj]; simp

/-- the moment word of one pipeline: lane i is the sum of (b+e) F(b) over b < Q + 8(i+2) - s -/
def momW (N D L Q base s e x : ℕ) : ℕ :=
  let p := part (N+1) (Q-s+e) (Q-base) (base-Q+s) x
  combine N D (lowOf L base (Q-base) e x) p.1 p.2

theorem part_bounds (N W : ℕ) (g : ℕ → ℕ) (hg : ∀ p, g p < 2^30) (hW : W ≤ 2^60) (hN : N ≤ 2^60) :
    Fits 240 (N+1) (fun b => W*cnt8 g b + delta8 g b) ∧ Fits 240 (N+1) (cnt8 g) ∧
    total (fun b => (W*cnt8 g b + delta8 g b) + 8*(b*cnt8 g b)) (N+1) < 2^240-1 := by
  have c33 (b : ℕ) := cnt8_lt hg b
  have c35 (b : ℕ) := delta8_lt hg b
  have m1 (b : ℕ) : W*cnt8 g b ≤ 2^60*2^33 := Nat.mul_le_mul hW (c33 b).le
  have t (b : ℕ) (hb : b < N+1) : (W*cnt8 g b + delta8 g b) + 8*(b*cnt8 g b) ≤ 2^60*2^33 + 2^35 + 8*(2^60*2^33) := by
    have m2 : b*cnt8 g b ≤ 2^60*2^33 := Nat.mul_le_mul (by omega) (c33 b).le
    have := c35 b; have := m1 b; omega
  refine ⟨fun b _ => ?_, fun b _ => (c33 b).trans (by norm_num), ?_⟩
  · have := m1 b; have := c35 b
    calc W*cnt8 g b + delta8 g b < 2^60*2^33 + 2^35 := by omega
      _ < 2^240 := by norm_num
  · have tc := total_cap t
    have nb : (N+1)*(2^60*2^33 + 2^35 + 8*(2^60*2^33)) ≤ (2^60+1)*(2^60*2^33 + 2^35 + 8*(2^60*2^33)) :=
      Nat.mul_le_mul_right _ (by omega)
    calc _ ≤ _ := tc
      _ ≤ _ := nb
      _ < 2^240-1 := by norm_num

theorem momW_eq (N D L Q base s e x : ℕ) (hD : N+1 ≤ 2^D) (hL : Q-base ≤ 3*L) (hL2 : L ≤ 2^25)
    (hs : s ≤ 16) (hsQ : s ≤ Q) (hQ : Q+e ≤ 2^60) (hN : N ≤ 2^60) :
    momW N D L Q base s e x =
      packed 240 N (fun i => ∑ b ∈ range (Q+8*(i+2)-s), (b+e)*Fx base x b) := by
  obtain ⟨fy,fc,sm⟩ := part_bounds N (Q-s+e) (zl (Q-base) (base-Q+s) x) (zl_lt _ _ _) (by omega) hN
  simp only [momW]
  rw [part_eq,combine_eq N D _ _ _ hD fy fc sm]
  refine pack_congr _ _ fun i _ => ?_
  rw [← stream_sum Q base s e x (i+2) (by omega) hsQ,lowOf,lowSums_eq L _ x hL hL2]
  dsimp only
  rw [block_moment]
  have hlow : ∑ t ∈ range (Q-base), (base+e+t)*lane 30 t x =
      (base+e)*∑ t ∈ range (Q-base), lane 30 t x + ∑ t ∈ range (Q-base), t*lane 30 t x := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
  rw [hlow]


/-- block lanes of one pipeline: y without the index term, and the block counts -/
def yv (Q base s e x b : ℕ) :=
  (Q-s+e)*cnt8 (zl (Q-base) (base-Q+s) x) b + delta8 (zl (Q-base) (base-Q+s) x) b
def cv (Q base s x b : ℕ) := cnt8 (zl (Q-base) (base-Q+s) x) b

theorem yv_lt (Q base s e x b : ℕ) (hQ : Q+e ≤ 2^60) : yv Q base s e x b < 2^94 := by
  have c := cnt8_lt (zl_lt (Q-base) (base-Q+s) x) b
  have d := delta8_lt (zl_lt (Q-base) (base-Q+s) x) b
  have m : (Q-s+e)*cnt8 (zl (Q-base) (base-Q+s) x) b ≤ 2^60*2^33 := Nat.mul_le_mul (by omega) c.le
  unfold yv
  calc _ < 2^60*2^33 + 2^35 := by omega
    _ ≤ 2^94 := by norm_num

theorem cv_lt (Q base s x b : ℕ) : cv Q base s x b < 2^33 := cnt8_lt (zl_lt _ _ x) b

/-- low part plus the block running-sum through block i+1 is the moment through bin Q + 8(i+2) - s - 1 -/
theorem pipe_value (L Q base s e x i : ℕ) (hL : Q-base ≤ 3*L) (hL2 : L ≤ 2^25) (hs : s ≤ 16)
    (hsQ : s ≤ Q) :
    lowOf L base (Q-base) e x + total (fun b => yv Q base s e x b + 8*(b*cv Q base s x b)) (i+2) =
      ∑ b ∈ range (Q+8*(i+2)-s), (b+e)*Fx base x b := by
  rw [← stream_sum Q base s e x (i+2) (by omega) hsQ,lowOf,lowSums_eq L _ x hL hL2]
  dsimp only
  rw [block_moment]
  have hlow : ∑ t ∈ range (Q-base), (base+e+t)*lane 30 t x =
      (base+e)*∑ t ∈ range (Q-base), lane 30 t x + ∑ t ∈ range (Q-base), t*lane 30 t x := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
  rw [hlow]; rfl

/-! ### lane width conversion (template Compact / Spread) -/

def one (w h m x : ℕ) := slice (2*w) m 0 h x + slice (2*w) m w h x*(1 <<< h)

theorem one_eq {w h m : ℕ} (wp : 0 < w) (hw : h ≤ w) (f : ℕ → ℕ) (fit : Fits h (2*m) f) :
    one w h m (packed w (2*m) f) = packed (2*w) m (fun i => f (2*i)+f (2*i+1)*2^h) := by
  let paired := fun i => f (2*i)+f (2*i+1)*2^w
  have lo (i : ℕ) (hi : i < m) := fit (2*i) (by omega)
  have up (i : ℕ) (hi : i < m) := fit (2*i+1) (by omega)
  have cap : Fits (2*w) m paired := fun i hi => pair_bound hw (lo i hi) (up i hi)
  rw [one,pairs w m f,Nat.one_shiftLeft]
  rw [slice_eq (by omega) 0 h paired cap (by omega),slice_eq (by omega) w h paired cap (by omega),pack_scale,pack_add]
  apply sum_congr rfl
  intro i hi
  obtain ⟨a,b⟩ := read_pair hw (lo i (mem_range.mp hi)) (up i (mem_range.mp hi))
  simp only [paired,a,b]

/-- narrow 2^d lanes of width w to width h ≤ w -/
def compact : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, x => x
  | d+1, w, h, x => compact d (2*w) (2*h) (one w h (2^d) x)

theorem compact_eq (d w h : ℕ) (wp : 0 < w) (hw : h ≤ w) (f : ℕ → ℕ) (fit : Fits h (2^d) f) :
    compact d w h (packed w (2^d) f) = packed h (2^d) f := by
  induction d generalizing w h f with
  | zero => simp [compact,packed,word]
  | succ d ih =>
    rw [pow_succ'] at fit ⊢
    rw [compact,one_eq wp hw f fit,pairs h (2^d) f]
    apply ih (2*w) (2*h) (by omega) (by omega)
    intro i hi
    exact pair_bound (le_rfl (a:=h)) (fit (2*i) (by omega)) (fit (2*i+1) (by omega))

/-- widen 2^d lanes of width w to width h ≥ w -/
def spread : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,x => x
  | d+1,w,h,x =>
    let m := 1 <<< d
    let r := spread d (2*w) (2*h) x
    slice (2*h) m 0 w r + ((slice (2*h) m w w r) <<< h)

theorem widen (d w h : ℕ) (hp : 0 < h) (hw : w ≤ h) (f : ℕ → ℕ) (fit : Fits w (2^d) f) :
    spread d w h (packed w (2^d) f) = packed h (2^d) f := by
  induction d generalizing w h f with
  | zero => simp [spread,packed,word]
  | succ d ih =>
    let n := 2^d
    let pair := fun i => f (2*i)+f (2*i+1)*2^w
    have sz : 2^(d+1)=2*n := pow_succ' ..
    have lo (i : ℕ) (hi : i < n) : f (2*i) < 2^w := fit _ (sz ▸ (by omega : 2*i < 2*n))
    have up (i : ℕ) (hi : i < n) : f (2*i+1) < 2^w := fit _ (sz ▸ (by omega : 2*i+1 < 2*n))
    have pairsFit : Fits (2*w) n pair := fun i hi => pair_bound le_rfl (lo i hi) (up i hi)
    have inH : Fits (2*h) n pair := fun i hi =>
      (pairsFit i hi).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have lowest (i : ℕ) (hi : i < n) : (pair i >>> 0) % 2^w = f (2*i) := (read_pair le_rfl (lo i hi) (up i hi)).1
    have highest (i : ℕ) (hi : i < n) : (pair i >>> w) % 2^w = f (2*i+1) := (read_pair le_rfl (lo i hi) (up i hi)).2
    rw [sz,pairs w n f,spread,Nat.one_shiftLeft]
    rw [ih (2*w) (2*h) (by omega) (by omega) pair pairsFit]
    rw [slice_eq (by omega) _ _ pair inH (by omega),slice_eq (by omega) _ _ pair inH (by omega)]
    rw [Nat.shiftLeft_eq,pack_scale,pack_add,pairs h n f]
    apply sum_congr rfl
    intro i hi
    dsimp only
    rw [lowest i (mem_range.mp hi),highest i (mem_range.mp hi)]

theorem fits_pad {w n l : ℕ} {f : ℕ → ℕ} (fit : Fits w n f) : Fits w l (fun i => if i < n then f i else 0) := by
  intro i _; dsimp only; split
  · exact fit i (by assumption)
  · exact Nat.two_pow_pos _

theorem compact_n {d w h n : ℕ} (wp : 0 < w) (hw : h ≤ w) (hn : n ≤ 2^d) (f : ℕ → ℕ) (fit : Fits h n f) :
    compact d w h (packed w n f) = packed h n f := by
  rw [← padded w n (2^d) f hn,compact_eq d w h wp hw _ (fits_pad fit),padded h n _ f hn]

theorem spread_n {d w h n : ℕ} (hp : 0 < h) (hw : w ≤ h) (hn : n ≤ 2^d) (f : ℕ → ℕ) (fit : Fits w n f) :
    spread d w h (packed w n f) = packed h n f := by
  rw [← padded w n (2^d) f hn,widen d w h hp hw _ (fits_pad fit),padded h n _ f hn]


/-! ### widening with doubling masks (template ShiftPacking.expand) -/

def repeatSlots : ℕ → ℕ → ℕ → ℕ
  | 0,_,v => v
  | d+1,w,v => repeatSlots d (2*w) (v+(v <<< w))

theorem repeat_ok (d w v : ℕ) : repeatSlots d w v = packed w (2^d) (fun _ => v) := by
  induction d generalizing w v with
  | zero => simp [repeatSlots,packed,word]
  | succ d ih =>
    rw [repeatSlots,ih,pow_succ',pairs]
    simp only [Nat.shiftLeft_eq]

def blockMask (d w k : ℕ) := repeatSlots d w ((1 <<< k)-1)

theorem blockMask_ok {w : ℕ} (wp : 0 < w) (d k : ℕ) : blockMask d w k = mask w (2^d) k := by
  rw [blockMask,repeat_ok,mask_eq _ _ _ wp,Nat.one_shiftLeft]

/-- the same widening as `spread`, with masks built by doubling -/
def expand : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,x => x
  | d+1,w,h,x =>
    let r := expand d (2*w) (2*h) x
    let m := blockMask d (2*h) w
    (r &&& m) + (((r >>> w) &&& m) <<< h)

theorem expand_agrees (d w h x : ℕ) (hp : 0 < h) : expand d w h x = spread d w h x := by
  induction d generalizing w h x with
  | zero => rfl
  | succ d ih =>
    rw [expand,spread,ih _ _ _ (by omega),blockMask_ok (by omega : 0 < 2*h)]
    simp only [slice,Nat.shiftRight_zero,Nat.one_shiftLeft]

theorem expand_n {d w h n : ℕ} (hp : 0 < h) (hw : w ≤ h) (hn : n ≤ 2^d) (f : ℕ → ℕ) (fit : Fits w n f) :
    expand d w h (packed w n f) = packed h n f := by
  rw [expand_agrees _ _ _ _ hp,spread_n hp hw hn f fit]

end Ap105MomentLaw
end


/-!
Generic class check (workstream W7): the SWAR comparison of 240-bit node words with half 2^239
(template Compare.allLe), the combination of four moment pipelines with one running-sum word and one
lane index multiplier, the packed low sums of the eight levels, and the soundness of the two
side checks at the lane level. The thresholds enter offset by 2^82 (template Aggregate.check).
-/

section
namespace Ap105CheckLaw
open Finset Ap105Words Ap105MomentLaw

/-! ### lane comparison -/

def allLe (n a b : ℕ) : Bool :=
  let o := ones 240 n
  slice 240 n 239 1 (o*2^239 + b - a) == o

theorem of_allLe {n : ℕ} {f g : ℕ → ℕ}
    (fsmall : ∀ i < n, f i < 2^239) (gsmall : ∀ i < n, g i < 2^239)
    (h : allLe n (packed 240 n f) (packed 240 n g) = true)
    {i : ℕ} (hi : i < n) : f i ≤ g i := by
  let values := fun j => 2^239 + g j - f j
  have large (j : ℕ) (hj : j < n) : f j ≤ 2^239 + g j :=
    (fsmall j hj).le.trans (Nat.le_add_right ..)
  have fit : Fits 240 n values := by
    intro j hj
    have v := gsmall j hj
    have two : (2:ℕ)^240 = 2^239+2^239 := by norm_num
    dsimp only [values]; omega
  change (slice 240 n 239 1 (ones 240 n*2^239 + packed 240 n g - packed 240 n f) == ones 240 n) = true at h
  have z := beq_iff_eq.mp h
  rw [constant_eq 240 n _ (by decide),pack_add,pack_sub 240 n _ _ large] at z
  change slice 240 n 239 1 (packed 240 n values) = ones 240 n at z
  rw [slice_eq (by decide) 239 1 values fit (by decide),ones_eq 240 n (by decide)] at z
  have e := congrArg (lane 240 i) z
  have onefit : Fits 240 n (fun _ => 1) := fun _ _ => (by norm_num : 1 < 2^240)
  rw [lane_word 240 n _ (fun j _ => (Nat.mod_lt _ (by decide : 0 < 2^1)).trans_le (by norm_num : 2^1 ≤ 2^240)) hi,
    lane_word 240 n _ onefit hi] at e
  by_contra! bad
  have short : values i < 2^239 := by dsimp only [values]; have := fsmall i hi; omega
  simp only [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt short, Nat.zero_mod, Nat.zero_ne_one] at e

/-! ### pipelines and their combinations -/

/-- (y word without the index term, block count word) of one pipeline, N+1 blocks -/
def pipe (N Q base s e x : ℕ) : ℕ × ℕ := part (N+1) (Q-s+e) (Q-base) (base-Q+s) x

theorem pipe_eq (N Q base s e x : ℕ) :
    pipe N Q base s e x = (packed 240 (N+1) (yv Q base s e x), packed 240 (N+1) (cv Q base s x)) :=
  part_eq ..

def comb4 (N D low a1 a2 a3 a4 : ℕ) (p1 p2 p3 p4 : ℕ × ℕ) : ℕ :=
  combine N D low (a1*p1.1 + a2*p2.1 + a3*p3.1 + a4*p4.1) (a1*p1.2 + a2*p2.2 + a3*p3.2 + a4*p4.2)

/-- the block-running-sum moment of one pipeline at node i -/
def hm (y c : ℕ → ℕ) (i : ℕ) := total (fun b => y b + 8*(b*c b)) (i+2)

theorem comb4_eq (N D low a1 a2 a3 a4 : ℕ) (y1 y2 y3 y4 c1 c2 c3 c4 : ℕ → ℕ) (hD : N+1 ≤ 2^D)
    (hN : N ≤ 2^60) (ha : a1 ≤ 1024 ∧ a2 ≤ 1024 ∧ a3 ≤ 1024 ∧ a4 ≤ 1024)
    (hy : ∀ b, y1 b < 2^94 ∧ y2 b < 2^94 ∧ y3 b < 2^94 ∧ y4 b < 2^94)
    (hc : ∀ b, c1 b < 2^33 ∧ c2 b < 2^33 ∧ c3 b < 2^33 ∧ c4 b < 2^33) :
    comb4 N D low a1 a2 a3 a4 (packed 240 (N+1) y1, packed 240 (N+1) c1) (packed 240 (N+1) y2, packed 240 (N+1) c2)
      (packed 240 (N+1) y3, packed 240 (N+1) c3) (packed 240 (N+1) y4, packed 240 (N+1) c4) =
    packed 240 N (fun i => low + (a1*hm y1 c1 i + a2*hm y2 c2 i + a3*hm y3 c3 i + a4*hm y4 c4 i)) := by
  obtain ⟨h1,h2,h3,h4⟩ := ha
  let Y := fun b => a1*y1 b + a2*y2 b + a3*y3 b + a4*y4 b
  let C := fun b => a1*c1 b + a2*c2 b + a3*c3 b + a4*c4 b
  have bY (b : ℕ) : Y b ≤ 4*(1024*2^94) := by
    obtain ⟨q1,q2,q3,q4⟩ := hy b
    have := Nat.mul_le_mul h1 q1.le; have := Nat.mul_le_mul h2 q2.le
    have := Nat.mul_le_mul h3 q3.le; have := Nat.mul_le_mul h4 q4.le
    dsimp only [Y]; omega
  have bC (b : ℕ) : C b ≤ 4*(1024*2^33) := by
    obtain ⟨q1,q2,q3,q4⟩ := hc b
    have := Nat.mul_le_mul h1 q1.le; have := Nat.mul_le_mul h2 q2.le
    have := Nat.mul_le_mul h3 q3.le; have := Nat.mul_le_mul h4 q4.le
    dsimp only [C]; omega
  have fy : Fits 240 (N+1) Y := fun b _ => (bY b).trans_lt (by norm_num)
  have fc : Fits 240 (N+1) C := fun b _ => (bC b).trans_lt (by norm_num)
  have sm : total (fun b => Y b + 8*(b*C b)) (N+1) < 2^240-1 := by
    have t : ∀ b < N+1, Y b + 8*(b*C b) ≤ 4*(1024*2^94) + 8*(2^60*(4*(1024*2^33))) := fun b hb => by
      have := Nat.mul_le_mul (show b ≤ 2^60 by omega) (bC b); have := bY b; omega
    have tc := total_cap t
    have : (N+1)*(4*(1024*2^94) + 8*(2^60*(4*(1024*2^33)))) ≤
        (2^60+1)*(4*(1024*2^94) + 8*(2^60*(4*(1024*2^33)))) := Nat.mul_le_mul_right _ (by omega)
    calc _ ≤ _ := tc
      _ ≤ _ := this
      _ < 2^240-1 := by norm_num
  have eY : a1*packed 240 (N+1) y1 + a2*packed 240 (N+1) y2 + a3*packed 240 (N+1) y3 +
      a4*packed 240 (N+1) y4 = packed 240 (N+1) Y := by
    simp only [scale_pack,pack_add]; rfl
  have eC : a1*packed 240 (N+1) c1 + a2*packed 240 (N+1) c2 + a3*packed 240 (N+1) c3 +
      a4*packed 240 (N+1) c4 = packed 240 (N+1) C := by
    simp only [scale_pack,pack_add]; rfl
  simp only [comb4]
  rw [eY,eC,combine_eq N D low Y C hD fy fc sm]
  refine pack_congr _ _ fun i _ => ?_
  congr 1
  simp only [hm,total,Y,C,Finset.mul_sum,← Finset.sum_add_distrib]
  exact sum_congr rfl fun b _ => by ring

/-! ### the packed low sums of the eight levels -/

/-- an efficient packing of f 0 .. f (n-1) in lanes of width w -/
def packWord (w : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + (packWord w n (fun j => f (j+1)) <<< w)

theorem packWord_eq (w n : ℕ) (f : ℕ → ℕ) : packWord w n f = packed w n f := by
  induction n generalizing f with
  | zero => simp [packWord,packed,word]
  | succ n ih =>
    rw [packWord,ih,Nat.shiftLeft_eq]
    show _ = word (2^w) (n+1) f
    rw [Nat.add_comm n 1,Ap105Words.split]
    simp only [word,Finset.sum_range_one,pow_zero,Nat.mul_one,pow_one]
    rw [Nat.mul_comm (2^w)]
    exact congrArg _ (congrArg (· * 2^w) (sum_congr rfl fun j _ => by rw [Nat.add_comm 1 j]))

/-- the low sums of level k + 1 (sum in bits 0..127, index-weighted sum in bits 128..255) -/
def lowCell (L Q o : ℕ) (lv : ℕ → ℕ) (i : ℕ) : ℕ :=
  let l := lowSums L (Q-(i+1)*o) (lv (i+1))
  l.1 + (l.2 <<< 128)

def lowPack (L Q o : ℕ) (lv : ℕ → ℕ) : ℕ := packWord 256 8 (lowCell L Q o lv)

def T0of (lit k : ℕ) := (lit >>> (256*(k-1))) % 2^128
def T1of (lit k : ℕ) := ((lit >>> (256*(k-1))) % 2^256) >>> 128

theorem cell_read (w a b : ℕ) (ha : a < 2^w) (hb : b < 2^w) :
    a + (b <<< w) < 2^(2*w) ∧ (a + (b <<< w)) % 2^w = a ∧ (a + (b <<< w)) >>> w = b := by
  rw [Nat.shiftLeft_eq]
  refine ⟨pair_bound le_rfl ha hb,?_,?_⟩
  · rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt ha]
  · rw [Nat.shiftRight_eq_div_pow,Nat.add_mul_div_right _ _ (Nat.two_pow_pos w),Nat.div_eq_of_lt ha,Nat.zero_add]

theorem lowPack_read {L Q o : ℕ} {lv : ℕ → ℕ} {lit : ℕ} (hlit : lowPack L Q o lv = lit)
    (small : ∀ k, 1 ≤ k → k ≤ 8 → (lowSums L (Q-k*o) (lv k)).1 < 2^128 ∧ (lowSums L (Q-k*o) (lv k)).2 < 2^128)
    {k : ℕ} (h1 : 1 ≤ k) (h8 : k ≤ 8) :
    T0of lit k = (lowSums L (Q-k*o) (lv k)).1 ∧ T1of lit k = (lowSums L (Q-k*o) (lv k)).2 := by
  have cell (i : ℕ) (hi : i < 8) : lowCell L Q o lv i < 2^(2*128) ∧
      lowCell L Q o lv i % 2^128 = (lowSums L (Q-(i+1)*o) (lv (i+1))).1 ∧
      lowCell L Q o lv i >>> 128 = (lowSums L (Q-(i+1)*o) (lv (i+1))).2 := by
    obtain ⟨a,b⟩ := small (i+1) (by omega) (by omega)
    exact cell_read 128 _ _ a b
  have fit : Fits 256 8 (lowCell L Q o lv) := fun i hi => (cell i hi).1
  have ln := lane_word 256 8 _ fit (show k-1 < 8 by omega)
  rw [← hlit,lowPack,packWord_eq]
  obtain ⟨_,c1,c2⟩ := cell (k-1) (by omega)
  rw [show k-1+1 = k by omega] at c1 c2
  constructor
  · rw [T0of,← c1,← ln,lane]
    exact (Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (show 128 ≤ 256 by norm_num))).symm
  · rw [T1of,← c2,← ln,lane]

/-! ### the two side checks -/

def lowF (o lit k : ℕ) := (k*o)*T0of lit k + T1of lit k
def lowS (o lit k : ℕ) := (k*o+k)*T0of lit k + T1of lit k

/-- lower end: thresholds + neg(second) ≤ 2^82 + pos(first), lane by lane -/
def sideLo (N D Q o : ℕ) (lv : ℕ → ℕ) (lit tl : ℕ) : Bool :=
  allLe N
    (tl + comb4 N D (420*lowS o lit 2 + 210*lowS o lit 4 + 140*lowS o lit 6 + 105*lowS o lit 8)
      420 210 140 105 (pipe N Q (2*o) 0 2 (lv 2)) (pipe N Q (4*o) 0 4 (lv 4))
      (pipe N Q (6*o) 0 6 (lv 6)) (pipe N Q (8*o) 0 8 (lv 8)))
    (ones 240 N * 2^82 + comb4 N D (840*lowF o lit 1 + 280*lowF o lit 3 + 168*lowF o lit 5 + 120*lowF o lit 7)
      840 280 168 120 (pipe N Q (1*o) 1 0 (lv 1)) (pipe N Q (3*o) 3 0 (lv 3))
      (pipe N Q (5*o) 5 0 (lv 5)) (pipe N Q (7*o) 7 0 (lv 7)))

/-- upper end: 2^82 + pos(second) ≤ thresholds + neg(first), lane by lane -/
def sideHi (N D Q o : ℕ) (lv : ℕ → ℕ) (lit th : ℕ) : Bool :=
  allLe N
    (ones 240 N * 2^82 + comb4 N D (840*lowS o lit 1 + 280*lowS o lit 3 + 168*lowS o lit 5 + 120*lowS o lit 7)
      840 280 168 120 (pipe N Q (1*o) 0 1 (lv 1)) (pipe N Q (3*o) 0 3 (lv 3))
      (pipe N Q (5*o) 0 5 (lv 5)) (pipe N Q (7*o) 0 7 (lv 7)))
    (th + comb4 N D (420*lowF o lit 2 + 210*lowF o lit 4 + 140*lowF o lit 6 + 105*lowF o lit 8)
      420 210 140 105 (pipe N Q (2*o) 2 0 (lv 2)) (pipe N Q (4*o) 4 0 (lv 4))
      (pipe N Q (6*o) 6 0 (lv 6)) (pipe N Q (8*o) 8 0 (lv 8)))

/-- the exact moment of level k at node i (s, e = k, 0: lower; 0, k: upper) -/
def M (Q o : ℕ) (lv : ℕ → ℕ) (k s e i : ℕ) := ∑ b ∈ range (Q+8*(i+2)-s), (b+e)*Fx (k*o) (lv k) b


theorem M_lt (Q o : ℕ) (lv : ℕ → ℕ) (k s e i : ℕ) (hQ : Q+8*(i+2)+e ≤ 2^62) : M Q o lv k s e i < 2^155 := by
  have t : ∀ b < Q+8*(i+2)-s, (b+e)*Fx (k*o) (lv k) b ≤ 2^62*2^30 := fun b hb => by
    refine Nat.mul_le_mul (by omega) ?_
    unfold Fx; split
    · exact (Nat.mod_lt _ (Nat.two_pow_pos _)).le
    · exact Nat.zero_le _
  have tc := total_cap t
  have : (Q+8*(i+2)-s)*(2^62*2^30) ≤ 2^62*(2^62*2^30) := Nat.mul_le_mul_right _ (by omega)
  calc M Q o lv k s e i ≤ _ := tc
    _ ≤ _ := this
    _ < 2^155 := by norm_num

/-- a combination of four pipelines reads the combination of their exact moments -/
theorem comb4_M {N D L Q o : ℕ} {lv : ℕ → ℕ} (hD : N+1 ≤ 2^D) (hN : N ≤ 2^60) (hQ : Q+8 ≤ 2^60)
    (hs : ∀ k, 1 ≤ k → k ≤ 8 → Q-k*o ≤ 3*L) (hL2 : L ≤ 2^25) (hQ16 : 16 ≤ Q)
    (a1 a2 a3 a4 k1 k2 k3 k4 s1 s2 s3 s4 e1 e2 e3 e4 l1 l2 l3 l4 : ℕ)
    (ha : a1 ≤ 1024 ∧ a2 ≤ 1024 ∧ a3 ≤ 1024 ∧ a4 ≤ 1024)
    (he : e1 ≤ 8 ∧ e2 ≤ 8 ∧ e3 ≤ 8 ∧ e4 ≤ 8) (hss : s1 ≤ 8 ∧ s2 ≤ 8 ∧ s3 ≤ 8 ∧ s4 ≤ 8)
    (hk : (1 ≤ k1 ∧ k1 ≤ 8) ∧ (1 ≤ k2 ∧ k2 ≤ 8) ∧ (1 ≤ k3 ∧ k3 ≤ 8) ∧ (1 ≤ k4 ∧ k4 ≤ 8))
    (hl1 : l1 = lowOf L (k1*o) (Q-k1*o) e1 (lv k1)) (hl2 : l2 = lowOf L (k2*o) (Q-k2*o) e2 (lv k2))
    (hl3 : l3 = lowOf L (k3*o) (Q-k3*o) e3 (lv k3)) (hl4 : l4 = lowOf L (k4*o) (Q-k4*o) e4 (lv k4)) :
    comb4 N D (a1*l1 + a2*l2 + a3*l3 + a4*l4) a1 a2 a3 a4 (pipe N Q (k1*o) s1 e1 (lv k1))
      (pipe N Q (k2*o) s2 e2 (lv k2)) (pipe N Q (k3*o) s3 e3 (lv k3)) (pipe N Q (k4*o) s4 e4 (lv k4)) =
    packed 240 N (fun i => a1*M Q o lv k1 s1 e1 i + a2*M Q o lv k2 s2 e2 i + a3*M Q o lv k3 s3 e3 i +
      a4*M Q o lv k4 s4 e4 i) := by
  obtain ⟨he1,he2,he3,he4⟩ := he
  obtain ⟨hs1,hs2,hs3,hs4⟩ := hss
  obtain ⟨hk1,hk2,hk3,hk4⟩ := hk
  simp only [pipe_eq]
  rw [comb4_eq N D _ a1 a2 a3 a4 _ _ _ _ _ _ _ _ hD hN ha
    (fun b => ⟨yv_lt _ _ _ _ _ b (by omega),yv_lt _ _ _ _ _ b (by omega),yv_lt _ _ _ _ _ b (by omega),
      yv_lt _ _ _ _ _ b (by omega)⟩)
    (fun b => ⟨cv_lt _ _ _ _ b,cv_lt _ _ _ _ b,cv_lt _ _ _ _ b,cv_lt _ _ _ _ b⟩)]
  refine pack_congr _ _ fun i _ => ?_
  have v (k s e l : ℕ) (h1 : 1 ≤ k ∧ k ≤ 8) (hs' : s ≤ 8) (hl : l = lowOf L (k*o) (Q-k*o) e (lv k)) :
      l + hm (yv Q (k*o) s e (lv k)) (cv Q (k*o) s (lv k)) i = M Q o lv k s e i := by
    rw [hl,hm,M]
    exact pipe_value L Q (k*o) s e (lv k) i (hs k h1.1 h1.2) hL2 (by omega) (by omega)
  rw [← v k1 s1 e1 l1 hk1 hs1 hl1,← v k2 s2 e2 l2 hk2 hs2 hl2,← v k3 s3 e3 l3 hk3 hs3 hl3,
    ← v k4 s4 e4 l4 hk4 hs4 hl4]
  ring

theorem lowF_eq {L Q o : ℕ} {lv : ℕ → ℕ} {lit : ℕ} (hlit : lowPack L Q o lv = lit)
    (small : ∀ k, 1 ≤ k → k ≤ 8 → (lowSums L (Q-k*o) (lv k)).1 < 2^128 ∧ (lowSums L (Q-k*o) (lv k)).2 < 2^128)
    {k : ℕ} (h1 : 1 ≤ k) (h8 : k ≤ 8) :
    lowF o lit k = lowOf L (k*o) (Q-k*o) 0 (lv k) ∧ lowS o lit k = lowOf L (k*o) (Q-k*o) k (lv k) := by
  obtain ⟨r0,r1⟩ := lowPack_read hlit small h1 h8
  constructor <;> simp only [lowF,lowS,lowOf,r0,r1,Nat.add_zero]

/-- the hypotheses shared by the two side checks -/
structure Setup (N D L Q o : ℕ) (lv : ℕ → ℕ) (lit : ℕ) : Prop where
  hD : N+1 ≤ 2^D
  hN : N ≤ 2^60
  hQ : Q+8 ≤ 2^60
  hs : ∀ k, 1 ≤ k → k ≤ 8 → Q-k*o ≤ 3*L
  hL2 : L ≤ 2^25
  hQ16 : 16 ≤ Q
  hQN : Q+8*(N+1)+8 ≤ 2^62
  hlit : lowPack L Q o lv = lit
  small : ∀ k, 1 ≤ k → k ≤ 8 → (lowSums L (Q-k*o) (lv k)).1 < 2^128 ∧ (lowSums L (Q-k*o) (lv k)).2 < 2^128

theorem sideLo_sound {N D L Q o : ℕ} {lv : ℕ → ℕ} {lit : ℕ} (S : Setup N D L Q o lv lit)
    {tf : ℕ → ℕ} (ht : ∀ i < N, tf i < 2^100) (h : sideLo N D Q o lv lit (packed 240 N tf) = true)
    {i : ℕ} (hi : i < N) :
    tf i + (420*M Q o lv 2 0 2 i + 210*M Q o lv 4 0 4 i + 140*M Q o lv 6 0 6 i + 105*M Q o lv 8 0 8 i) ≤
      2^82 + (840*M Q o lv 1 1 0 i + 280*M Q o lv 3 3 0 i + 168*M Q o lv 5 5 0 i + 120*M Q o lv 7 7 0 i) := by
  have lw (k : ℕ) (h1 : 1 ≤ k) (h8 : k ≤ 8) := lowF_eq S.hlit S.small h1 h8
  unfold sideLo at h
  rw [comb4_M S.hD S.hN S.hQ S.hs S.hL2 S.hQ16 420 210 140 105 2 4 6 8 0 0 0 0 2 4 6 8 _ _ _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (lw 2 (by norm_num) (by norm_num)).2
      (lw 4 (by norm_num) (by norm_num)).2 (lw 6 (by norm_num) (by norm_num)).2 (lw 8 (by norm_num) (by norm_num)).2,
    comb4_M S.hD S.hN S.hQ S.hs S.hL2 S.hQ16 840 280 168 120 1 3 5 7 1 3 5 7 0 0 0 0 _ _ _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (lw 1 (by norm_num) (by norm_num)).1
      (lw 3 (by norm_num) (by norm_num)).1 (lw 5 (by norm_num) (by norm_num)).1 (lw 7 (by norm_num) (by norm_num)).1,
    constant_eq _ _ _ (by decide),pack_add,pack_add] at h
  have mb (k s e j : ℕ) (hj : j < N) (he : e ≤ 8) := M_lt Q o lv k s e j (by have := S.hQN; omega)
  refine of_allLe (fun j hj => ?_) (fun j hj => ?_) h hi
  · have := ht j hj
    have := mb 2 0 2 j hj (by norm_num); have := mb 4 0 4 j hj (by norm_num)
    have := mb 6 0 6 j hj (by norm_num); have := mb 8 0 8 j hj (by norm_num)
    have c : (2:ℕ)^239 = 2^100 + (420+210+140+105)*2^155 + (2^239 - 2^100 - (420+210+140+105)*2^155) := by norm_num
    rw [c]; omega
  · have := mb 1 1 0 j hj (by norm_num); have := mb 3 3 0 j hj (by norm_num)
    have := mb 5 5 0 j hj (by norm_num); have := mb 7 7 0 j hj (by norm_num)
    have c : (2:ℕ)^239 = 2^82 + (840+280+168+120)*2^155 + (2^239 - 2^82 - (840+280+168+120)*2^155) := by norm_num
    rw [c]; omega

theorem sideHi_sound {N D L Q o : ℕ} {lv : ℕ → ℕ} {lit : ℕ} (S : Setup N D L Q o lv lit)
    {tf : ℕ → ℕ} (ht : ∀ i < N, tf i < 2^100) (h : sideHi N D Q o lv lit (packed 240 N tf) = true)
    {i : ℕ} (hi : i < N) :
    2^82 + (840*M Q o lv 1 0 1 i + 280*M Q o lv 3 0 3 i + 168*M Q o lv 5 0 5 i + 120*M Q o lv 7 0 7 i) ≤
      tf i + (420*M Q o lv 2 2 0 i + 210*M Q o lv 4 4 0 i + 140*M Q o lv 6 6 0 i + 105*M Q o lv 8 8 0 i) := by
  have lw (k : ℕ) (h1 : 1 ≤ k) (h8 : k ≤ 8) := lowF_eq S.hlit S.small h1 h8
  unfold sideHi at h
  rw [comb4_M S.hD S.hN S.hQ S.hs S.hL2 S.hQ16 840 280 168 120 1 3 5 7 0 0 0 0 1 3 5 7 _ _ _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (lw 1 (by norm_num) (by norm_num)).2
      (lw 3 (by norm_num) (by norm_num)).2 (lw 5 (by norm_num) (by norm_num)).2 (lw 7 (by norm_num) (by norm_num)).2,
    comb4_M S.hD S.hN S.hQ S.hs S.hL2 S.hQ16 420 210 140 105 2 4 6 8 2 4 6 8 0 0 0 0 _ _ _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (lw 2 (by norm_num) (by norm_num)).1
      (lw 4 (by norm_num) (by norm_num)).1 (lw 6 (by norm_num) (by norm_num)).1 (lw 8 (by norm_num) (by norm_num)).1,
    constant_eq _ _ _ (by decide),pack_add,pack_add] at h
  have mb (k s e j : ℕ) (hj : j < N) (he : e ≤ 8) := M_lt Q o lv k s e j (by have := S.hQN; omega)
  refine of_allLe (fun j hj => ?_) (fun j hj => ?_) h hi
  · have := mb 1 0 1 j hj (by norm_num); have := mb 3 0 3 j hj (by norm_num)
    have := mb 5 0 5 j hj (by norm_num); have := mb 7 0 7 j hj (by norm_num)
    have c : (2:ℕ)^239 = 2^82 + (840+280+168+120)*2^155 + (2^239 - 2^82 - (840+280+168+120)*2^155) := by norm_num
    rw [c]; omega
  · have := ht j hj
    have := mb 2 2 0 j hj (by norm_num); have := mb 4 4 0 j hj (by norm_num)
    have := mb 6 6 0 j hj (by norm_num); have := mb 8 8 0 j hj (by norm_num)
    have c : (2:ℕ)^239 = 2^100 + (420+210+140+105)*2^155 + (2^239 - 2^100 - (420+210+140+105)*2^155) := by norm_num
    rw [c]; omega

end Ap105CheckLaw
end


/-!
Redesign R3 (moved unchanged from the retired module Ap105ChecksDefs): the two threshold tables
of `Ap105Thresholds` widened to 240-bit lanes and cached once (2 x 1.65 MB), with their lanes.
-/

section
namespace Ap105ThreshWide
open Finset Ap105Words Ap105Edges Ap105Spec Ap105ResolvedCoarse Ap105MomentLaw

-- the threshold tables in 240-bit lanes, cached once (2 x 1.65 MB)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def tLoCache : {v : ℕ // v = (expand 16 96 240 Ap105Thresholds.tLo) ^^^ 0} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def tHiCache : {v : ℕ // v = (expand 16 96 240 Ap105Thresholds.tHi) ^^^ 0} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl
noncomputable def tLoW : ℕ := tLoCache.val
noncomputable def tHiW : ℕ := tHiCache.val

theorem tLoW_eq : tLoW = expand 16 96 240 Ap105Thresholds.tLo := by
  rw [tLoW,tLoCache.property,Nat.xor_zero]
theorem tHiW_eq : tHiW = expand 16 96 240 Ap105Thresholds.tHi := by
  rw [tHiW,tHiCache.property,Nat.xor_zero]

/-- the widened threshold tables -/
theorem tables :
    tLoW = packed 240 nodeCount (fun i => ((Ap105Thresholds.bias:ℤ) + (refBox i).lo).toNat) ∧
    tHiW = packed 240 nodeCount (fun i => ((Ap105Thresholds.bias:ℤ) + (refBox i).hi).toNat) ∧
    (∀ i < nodeCount, ((Ap105Thresholds.bias:ℤ) + (refBox i).lo).toNat < 2^83 ∧
      ((Ap105Thresholds.bias:ℤ) + (refBox i).hi).toNat < 2^83 ∧
      0 ≤ (Ap105Thresholds.bias:ℤ) + (refBox i).lo ∧ 0 ≤ (Ap105Thresholds.bias:ℤ) + (refBox i).hi) := by
  obtain ⟨hb,hlo,hhi⟩ := Ap105Thresholds.thresholds_correct
  have bd : ∀ i < nodeCount, ((Ap105Thresholds.bias:ℤ) + (refBox i).lo).toNat < 2^83 ∧
      ((Ap105Thresholds.bias:ℤ) + (refBox i).hi).toNat < 2^83 ∧
      0 ≤ (Ap105Thresholds.bias:ℤ) + (refBox i).lo ∧ 0 ≤ (Ap105Thresholds.bias:ℤ) + (refBox i).hi := by
    intro i hi
    obtain ⟨a,b⟩ := hb i hi
    rw [abs_lt] at a b
    have e : ((Ap105Thresholds.bias:ℕ):ℤ) = 2^82 := by norm_num
    rw [e]
    refine ⟨?_,?_,by linarith,by linarith⟩
    · have : (2:ℤ)^82 + (refBox i).lo < 2^83 := by linarith
      omega
    · have : (2:ℤ)^82 + (refBox i).hi < 2^83 := by linarith
      omega
  refine ⟨?_,?_,bd⟩
  · rw [tLoW_eq,hlo]
    exact expand_n (by norm_num) (by norm_num) (by norm_num) _
      fun i hi => (bd i hi).1.trans (by norm_num)
  · rw [tHiW_eq,hhi]
    exact expand_n (by norm_num) (by norm_num) (by norm_num) _
      fun i hi => (bd i hi).2.1.trans (by norm_num)

end Ap105ThreshWide
end


/-!
INTERFACE (workstream W4', redesign R3: transform-domain levels, nothing cached).

`cint k a` (k = 1 .. 8, a < 48) is integer coordinate a of the k-th power of the transform of the
histogram, computed modulo 2^(prec k) by the engine schedule `Ap105CoordRing.lev` from the
level-one engine value `T1` assembled from the cached coordinates `Ap105FwdHist.comp1`. It is
congruent modulo 2^(30 len k) to the signed lane polynomial of `Ek k a` (`cint_spec`), and every
lane of `Ek k a` lies in [-2^29, 2^29) (`Ek_bound`), so the signed lanes are read exactly after
adding the bias 2^29 per lane (`Ap105CoordMoments.dec`).

A kernel evaluation of `cint k a` computes only the transform coordinate that contains a
(1, 2 or 4 integer components, 1, 3 or 9 big products per product). Measured with cached class
words in place of `comp1` (tests/r3/R3Coord*.lean, levels 1 .. 8 plus all 16 moment pipelines per
component, 1 thread, load about 1000): rational 2.4 s / 3.6 GB, Eisenstein 5.6 s / 6.0 GB,
order-12 cyclotomic 15.2 s / 12.0 GB (user CPU / peak RSS above the same-header baseline).

Proof route for `cint_spec`: `intCoord_build` and `comp1_spec` give the level-one value; `lev_cast`
and `fwd_gpow` turn level k into the transform of `gpow` of the cast class words; `coord_fwd`
turns coordinate a into the eps combination of `gpow`; `Ap105CountLayer.count_layer` and
`Ap105Hist.hist_words_correct` give the class counts (the fullWord of level k); truncation modulo
2^(30 len k). Route for `Ek_bound`: `epsZ_abs`, `Ap105CountLayer.scalar_split`, `lanes_exact29`.
-/

section
namespace Ap105Coords
open Finset Ap105Words Ap105Edges Ap105Spec Ap105ResolvedCoarse Ap105Fourier Ap105CoordRing
  Ap105FwdHist Ap105MomentLaw
open Ap105BinTransfer (count)

/-- bits of level k: 30 len k for k ≥ 2; level one at the precision of level two -/
def prec (k : ℕ) : ℕ := if k ≤ 2 then 30 * len 2 else 30 * len k

theorem prec_dec : Dec prec := by
  intro j k h1 h2 h3
  unfold prec len
  split_ifs <;> simp only [n1, topBin, o] at * <;> omega

/-- level-one engine value: coordinate a is `comp1 a` minus its bias, modulo 2^(prec 2) -/
noncomputable def T1 : X5 :=
  build (fun a => sb (prec 2) (comp1 a) ((beta1 a).toNat * ones 30 n1))

/-- coordinate a of level k, modulo 2^(prec k) -/
noncomputable def cint (k a : ℕ) : ℕ := intCoord a (lev prec T1 k)

/-! ### R3b helpers: precisions, the level-one value, truncation -/

/-- the lane counts and precisions of the eight levels (nine small cases) -/
private theorem r3b_arith : ∀ k < 9, 1 ≤ k →
    len k ≤ k * n1 ∧ 30 * len k ≤ prec k ∧ prec k ≤ prec 2 ∧ k * o + len k ≤ topBin + 1 := by
  decide

private theorem r3b_lv {k : ℕ} (hk1 : 1 ≤ k) (hk8 : k ≤ 8) :
    len k ≤ k * n1 ∧ 30 * len k ≤ prec k ∧ prec k ≤ prec 2 ∧ k * o + len k ≤ topBin + 1 :=
  r3b_arith k (Nat.lt_succ_of_le hk8) hk1

/-- the power of two in the statements (stated here so that every closed power below uses the same
instance path; the kernel must never unfold a closed power such as 2 ^ prec 2) -/
private theorem r3b_pow_dvd {m n : ℕ} (h : m ≤ n) : 2 ^ m ∣ 2 ^ n := Nat.pow_dvd_pow 2 h

/-- two transform ring elements with the same 48 integer coordinates are equal -/
private theorem r3b_ext {S : Type} [CommRing S] {x y : Out S}
    (h : ∀ a < 48, intCoordR a x = intCoordR a y) : x = y := by
  ext
  exacts [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
    h 5 (by decide), h 6 (by decide), h 7 (by decide), h 8 (by decide), h 9 (by decide),
    h 10 (by decide), h 11 (by decide), h 12 (by decide), h 13 (by decide), h 14 (by decide),
    h 15 (by decide), h 16 (by decide), h 17 (by decide), h 18 (by decide), h 19 (by decide),
    h 20 (by decide), h 21 (by decide), h 22 (by decide), h 23 (by decide), h 24 (by decide),
    h 25 (by decide), h 26 (by decide), h 27 (by decide), h 28 (by decide), h 29 (by decide),
    h 30 (by decide), h 31 (by decide), h 32 (by decide), h 33 (by decide), h 34 (by decide),
    h 35 (by decide), h 36 (by decide), h 37 (by decide), h 38 (by decide), h 39 (by decide),
    h 40 (by decide), h 41 (by decide), h 42 (by decide), h 43 (by decide), h 44 (by decide),
    h 45 (by decide), h 46 (by decide), h 47 (by decide)]

/-- the eps combination of the untruncated level-k class words, lane by lane -/
private theorem r3b_eps_full (k a : ℕ) :
    ∑ c ∈ range 48, epsZ a c * ((Ap105CountLayer.fullWord k (Ap105Fourier.res c) : ℕ) : ℤ) =
      ∑ b ∈ range (k * n1), Ek k a b * 2 ^ (30 * b) := by
  simp only [pow_mul]
  simp only [Ap105CountLayer.fullWord, Ap105Words.word, Ek, EkAbs, Nat.cast_sum, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun c _ => ?_))
  ring

/-- the unbiased level-one coordinate -/
private theorem r3b_lvl1 (a : ℕ) (ha : a < 48) :
    ((comp1 a : ℕ) : ℤ) - (((beta1 a).toNat * ones 30 n1 : ℕ) : ℤ) =
      ∑ c ∈ range 48, epsZ a c * ((Ap105CountLayer.fullWord 1 (Ap105Fourier.res c) : ℕ) : ℤ) := by
  obtain ⟨h1, h2⟩ := Ap105FwdHist.comp1_spec a ha
  have hb : 0 ≤ beta1 a := by unfold beta1; split_ifs <;> norm_num
  rw [r3b_eps_full 1 a, one_mul, h1, Ap105MomentLaw.ones_eq 30 n1 (by norm_num)]
  simp only [pow_mul]
  simp only [Ap105MomentLaw.packed, Ap105Words.word, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, one_mul, Int.toNat_of_nonneg hb, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun b hb' => ?_)
  rw [Int.toNat_of_nonneg (h2 b (Finset.mem_range.mp hb')).1]
  ring

/-- the cast of the level-one engine value is the transform of the cast class words -/
private theorem r3b_T1_cast (M : ℕ) (hM : M ∣ 2 ^ prec 2) :
    c5 M T1 = (tf48 (ZMod M)).fwd
      (fun c => ((Ap105CountLayer.fullWord 1 (Ap105Fourier.res c) : ℕ) : ZMod M)) := by
  apply r3b_ext
  intro a ha
  rw [← intCoord_cast, coord_fwd _ a ha, T1, intCoord_build _ a ha, sb_cast hM]
  have e := congrArg (Int.cast : ℤ → ZMod M) (r3b_lvl1 a ha)
  push_cast at e
  exact_mod_cast e

/-- coordinate a of level k modulo M, for M dividing 2^(prec k) -/
private theorem r3b_main (k : ℕ) (hk1 : 1 ≤ k) (hk8 : k ≤ 8) (a : ℕ) (ha : a < 48) (M : ℕ)
    (hM : M ∣ 2 ^ prec k) :
    ((cint k a : ℕ) : ZMod M) = ((∑ b ∈ range (k * n1), Ek k a b * 2 ^ (30 * b) : ℤ) : ZMod M) := by
  have hM2 : M ∣ 2 ^ prec 2 := hM.trans (r3b_pow_dvd (r3b_lv hk1 hk8).2.2.1)
  have hg := fwd_gpow
    (fun c => ((Ap105CountLayer.fullWord 1 (Ap105Fourier.res c) : ℕ) : ZMod M)) (k - 1)
  rw [Nat.sub_add_cancel hk1] at hg
  have hc : (tf48 (ZMod M)).fwd
      (gpow (fun c => ((Ap105CountLayer.fullWord 1 (Ap105Fourier.res c) : ℕ) : ZMod M)) (k - 1)) =
      (tf48 (ZMod M)).fwd
        (fun c => ((Ap105CountLayer.fullWord k (Ap105Fourier.res c) : ℕ) : ZMod M)) :=
    fwd48_congr _ (fun c hc =>
      (gpow_cast (M := M) (fun d => Ap105CountLayer.fullWord 1 (Ap105Fourier.res d))
        (k - 1) c).trans
        (congrArg (Nat.cast : ℕ → ZMod M) (Ap105CountLayer.count_layer k hk1 c hc)))
  rw [cint, intCoord_cast, lev_cast prec prec_dec T1 k hk1 hk8 hM, r3b_T1_cast M hM2, ← hg, hc,
    coord_fwd _ a ha, ← r3b_eps_full k a]
  push_cast
  rfl

/-- truncation of a signed lane polynomial modulo 2^(30 L) -/
private theorem r3b_trunc (L m : ℕ) (f : ℕ → ℤ) :
    ∑ b ∈ range (L + m), f b * 2 ^ (30 * b) ≡
      ∑ b ∈ range L, f b * 2 ^ (30 * b) [ZMOD 2 ^ (30 * L)] := by
  rw [Finset.sum_range_add]
  have e : ∑ j ∈ range m, f (L + j) * 2 ^ (30 * (L + j)) =
      2 ^ (30 * L) * ∑ j ∈ range m, f (L + j) * 2 ^ (30 * j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [mul_add, pow_add]
    exact mul_left_comm _ _ _
  rw [e]
  exact Int.modEq_add_fac_self

theorem cint_spec : ∀ k, 1 ≤ k → k ≤ 8 → ∀ a < 48,
    ((cint k a : ℕ) : ℤ) ≡ ∑ b ∈ range (len k), Ek k a b * 2^(30*b) [ZMOD 2^(30 * len k)] := by
  intro k hk1 hk8 a ha
  have hM : 2 ^ (30 * len k) ∣ 2 ^ prec k := r3b_pow_dvd (r3b_lv hk1 hk8).2.1
  have e : (((cint k a : ℕ) : ℤ) : ZMod (2 ^ (30 * len k))) =
      ((∑ b ∈ range (k * n1), Ek k a b * 2 ^ (30 * b) : ℤ) : ZMod (2 ^ (30 * len k))) := by
    rw [Int.cast_natCast]
    exact r3b_main k hk1 hk8 a ha _ hM
  have e' := (ZMod.intCast_eq_intCast_iff _ _ _).mp e
  rw [Nat.cast_pow, Nat.cast_ofNat] at e'
  rw [← Nat.add_sub_of_le (r3b_lv hk1 hk8).1] at e'
  exact e'.trans (r3b_trunc (len k) _ (Ek k a))

theorem Ek_bound : ∀ k, 1 ≤ k → k ≤ 8 → ∀ a < 48, ∀ b < len k,
    -(2:ℤ)^29 ≤ Ek k a b ∧ Ek k a b < 2^29 := by
  intro k hk1 hk8 a ha b hb
  have htop : k * o + b ≤ topBin := Nat.le_of_lt_succ
    (lt_of_lt_of_le (Nat.add_lt_add_left hb _) (r3b_lv hk1 hk8).2.2.2)
  have hS : (count 1 capB logBin k 0 (k * o + b) : ℤ) < 2 ^ 29 := by
    exact_mod_cast Ap105Lanes.lanes_exact29 k hk1 hk8 (k * o + b) htop
  have habs : |Ek k a b| ≤ (count 1 capB logBin k 0 (k * o + b) : ℤ) := by
    rw [Ap105CountLayer.scalar_split k (k * o + b) hk1, Nat.cast_sum]
    unfold Ek EkAbs
    refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun c hc => ?_))
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) (epsZ_abs a ha c (Finset.mem_range.mp hc))
  have h := abs_lt.mp (habs.trans_lt hS)
  exact ⟨h.1.le, h.2⟩

/-- below the support of level k every coordinate vanishes -/
theorem EkAbs_low : ∀ k, 1 ≤ k → ∀ a b, b < k*o → EkAbs k a b = 0 := by
  intro k hk a b hb
  unfold EkAbs
  refine Finset.sum_eq_zero (fun c _ => ?_)
  have h0 : count 105 capB logBin k (Ap105Fourier.res c) b = 0 := by
    by_contra hne
    exact absurd (Ap105CountLayer.count_support 105 k (Ap105Fourier.res c) b hk hne).1
      (not_le.mpr hb)
  rw [h0, Nat.cast_zero, mul_zero]

end Ap105Coords
end


/-!
INTERFACE (workstream W6', redesign R3: node moments of the transform coordinates).

For a transform coordinate a < 48 the decoded level words `dec a k` carry the signed lanes
`Ek k a b` plus the bias 2^29 (`Ap105Coords.cint_spec`, `Ek_bound`); the bias-only words are
`decB k`. The four combination words of the check (same pipelines as `Ap105CheckLaw.sideLo` /
`sideHi`: stride-8 decimated running-sum moments, 240-bit node lanes, the low part below
Q = J 0 - 15 from `lowOf`)

* `posLoW lv` = 840 f1 + 280 f3 + 168 f5 + 120 f7,  `negLoW lv` = 420 s2 + 210 s4 + 140 s6 + 105 s8,
* `posHiW lv` = 840 s1 + 280 s3 + 168 s5 + 120 s7,  `negHiW lv` = 420 f2 + 210 f4 + 140 f6 + 105 f8

(f = lower moment, s = upper moment of the level word `lv k` at the node bins) are Z-linear in
the lanes, so for the decoded words they read the signed combination of the coordinate plus a
bias part that does not depend on a. `combo_lo` / `combo_hi`: after removing the bias part
(`bPL` ... `bNH`, the same pipelines on `decB`), lane i is

  `Dlo a i = sum_c epsZ a c * (shortBox (res c) (J i)).lo`   (and `Dhi` with `.hi`),

the transform coordinate a of the 48 short boxes at node i (`Ap105Spec.shortBox_lo/hi`).
-/

section
namespace Ap105CoordMoments
open Finset Ap105Words Ap105Edges Ap105Spec Ap105ResolvedCoarse Ap105MomentLaw Ap105CheckLaw
  Ap105CoordRing Ap105FwdHist Ap105Coords
open Ap105BinTransfer (count)

/-- first bin of the high part: J 0 - 15 -/
abbrev Q : ℕ := 3621638
/-- residue-word length for the low part -/
abbrev L3 : ℕ := 1100000

/-- bias word of level k: 2^29 in each of the len k lanes -/
def decB (k : ℕ) : ℕ := 2^29 * ones 30 (len k)

/-- decoded level-k coordinate a: lane b is Ek k a b + 2^29 -/
noncomputable def dec (a k : ℕ) : ℕ := Ap105Fourier.md (30 * len k) (cint k a + decB k)

def lowF (lv : ℕ → ℕ) (k : ℕ) : ℕ := lowOf L3 (k*o) (Q - k*o) 0 (lv k)
def lowS (lv : ℕ → ℕ) (k : ℕ) : ℕ := lowOf L3 (k*o) (Q - k*o) k (lv k)

def posLoW (lv : ℕ → ℕ) : ℕ :=
  comb4 nodeCount 16 (840*lowF lv 1 + 280*lowF lv 3 + 168*lowF lv 5 + 120*lowF lv 7) 840 280 168 120
    (pipe nodeCount Q (1*o) 1 0 (lv 1)) (pipe nodeCount Q (3*o) 3 0 (lv 3))
    (pipe nodeCount Q (5*o) 5 0 (lv 5)) (pipe nodeCount Q (7*o) 7 0 (lv 7))
def negLoW (lv : ℕ → ℕ) : ℕ :=
  comb4 nodeCount 16 (420*lowS lv 2 + 210*lowS lv 4 + 140*lowS lv 6 + 105*lowS lv 8) 420 210 140 105
    (pipe nodeCount Q (2*o) 0 2 (lv 2)) (pipe nodeCount Q (4*o) 0 4 (lv 4))
    (pipe nodeCount Q (6*o) 0 6 (lv 6)) (pipe nodeCount Q (8*o) 0 8 (lv 8))
def posHiW (lv : ℕ → ℕ) : ℕ :=
  comb4 nodeCount 16 (840*lowS lv 1 + 280*lowS lv 3 + 168*lowS lv 5 + 120*lowS lv 7) 840 280 168 120
    (pipe nodeCount Q (1*o) 0 1 (lv 1)) (pipe nodeCount Q (3*o) 0 3 (lv 3))
    (pipe nodeCount Q (5*o) 0 5 (lv 5)) (pipe nodeCount Q (7*o) 0 7 (lv 7))
def negHiW (lv : ℕ → ℕ) : ℕ :=
  comb4 nodeCount 16 (420*lowF lv 2 + 210*lowF lv 4 + 140*lowF lv 6 + 105*lowF lv 8) 420 210 140 105
    (pipe nodeCount Q (2*o) 2 0 (lv 2)) (pipe nodeCount Q (4*o) 4 0 (lv 4))
    (pipe nodeCount Q (6*o) 6 0 (lv 6)) (pipe nodeCount Q (8*o) 8 0 (lv 8))

/-- bias parts (independent of the coordinate; may be cached once with the rooted reduce recipe) -/
def bPL : ℕ := posLoW decB
def bNL : ℕ := negLoW decB
def bPH : ℕ := posHiW decB
def bNH : ℕ := negHiW decB

/-- transform coordinate a of the 48 short boxes at node i -/
noncomputable def Dlo (a i : ℕ) : ℤ :=
  ∑ c ∈ range 48, epsZ a c * (Ap105ShortInt.shortBox 105 capB (Ap105Fourier.res c) (J i)).lo
noncomputable def Dhi (a i : ℕ) : ℤ :=
  ∑ c ∈ range 48, epsZ a c * (Ap105ShortInt.shortBox 105 capB (Ap105Fourier.res c) (J i)).hi

/-! ### the combination words as packed node lanes (generic, from `Ap105CheckLaw.comb4_M`) -/

theorem posLoW_eq (lv : ℕ → ℕ) : posLoW lv = packed 240 nodeCount (fun i =>
    840*M Q o lv 1 1 0 i + 280*M Q o lv 3 3 0 i + 168*M Q o lv 5 5 0 i + 120*M Q o lv 7 7 0 i) := by
  exact comb4_M (L := L3) (by norm_num) (by norm_num) (by norm_num)
    (fun k h1 _ => by simp only [Q, L3, o]; omega) (by norm_num) (by norm_num)
    840 280 168 120 1 3 5 7 1 3 5 7 0 0 0 0 _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl rfl
theorem negLoW_eq (lv : ℕ → ℕ) : negLoW lv = packed 240 nodeCount (fun i =>
    420*M Q o lv 2 0 2 i + 210*M Q o lv 4 0 4 i + 140*M Q o lv 6 0 6 i + 105*M Q o lv 8 0 8 i) := by
  exact comb4_M (L := L3) (by norm_num) (by norm_num) (by norm_num)
    (fun k h1 _ => by simp only [Q, L3, o]; omega) (by norm_num) (by norm_num)
    420 210 140 105 2 4 6 8 0 0 0 0 2 4 6 8 _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl rfl
theorem posHiW_eq (lv : ℕ → ℕ) : posHiW lv = packed 240 nodeCount (fun i =>
    840*M Q o lv 1 0 1 i + 280*M Q o lv 3 0 3 i + 168*M Q o lv 5 0 5 i + 120*M Q o lv 7 0 7 i) := by
  exact comb4_M (L := L3) (by norm_num) (by norm_num) (by norm_num)
    (fun k h1 _ => by simp only [Q, L3, o]; omega) (by norm_num) (by norm_num)
    840 280 168 120 1 3 5 7 0 0 0 0 1 3 5 7 _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl rfl
theorem negHiW_eq (lv : ℕ → ℕ) : negHiW lv = packed 240 nodeCount (fun i =>
    420*M Q o lv 2 2 0 i + 210*M Q o lv 4 4 0 i + 140*M Q o lv 6 6 0 i + 105*M Q o lv 8 8 0 i) := by
  exact comb4_M (L := L3) (by norm_num) (by norm_num) (by norm_num)
    (fun k h1 _ => by simp only [Q, L3, o]; omega) (by norm_num) (by norm_num)
    420 210 140 105 2 4 6 8 2 4 6 8 0 0 0 0 _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl rfl

/-! ### bias decoding (moved from the R3 commuting experiment) -/

/-- every lane of a word whose signed lanes `e b` lie in `[-2^(w-1), 2^(w-1))` is read exactly as
`e b + 2^(w-1)` from `(y + 2^(w-1) * ones w L) mod 2^(w L)`, for any `y` congruent to
`Σ e b 2^(w b)` modulo `2^(w L)` -/
theorem biasDecode (w L : ℕ) (hw : 0 < w) (e : ℕ → ℤ)
    (he : ∀ b < L, -(2:ℤ)^(w-1) ≤ e b ∧ e b < 2^(w-1)) (y : ℕ)
    (hy : (y : ℤ) ≡ ∑ b ∈ range L, e b * 2^(w*b) [ZMOD 2^(w*L)]) :
    ∀ b < L, ((lane w b ((y + 2^(w-1) * ones w L) % 2^(w*L)) : ℕ) : ℤ) = e b + 2^(w-1) := by
  set g : ℕ → ℕ := fun b => (e b + 2^(w-1)).toNat with hg
  have hw2 : (2:ℤ)^w = 2^(w-1) + 2^(w-1) := by
    rw [show w = (w-1)+1 by omega, pow_succ]; simp; ring
  have gval : ∀ b < L, ((g b : ℕ) : ℤ) = e b + 2^(w-1) := fun b hb => by
    simp only [hg]; rw [Int.toNat_of_nonneg (by linarith [(he b hb).1])]
  have fit : Fits w L g := fun b hb => by
    have := gval b hb; have h2 := (he b hb).2
    have : ((g b : ℕ) : ℤ) < 2^w := by rw [this, hw2]; linarith
    exact_mod_cast this
  have hones : ones w L = packed w L (fun _ => 1) := ones_eq w L hw
  have hpk : ((packed w L g : ℕ) : ℤ) =
      ∑ b ∈ range L, e b * 2^(w*b) + 2^(w-1) * ((ones w L : ℕ) : ℤ) := by
    rw [hones]
    simp only [packed, word]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [gval b (Finset.mem_range.mp hb), ← pow_mul]; ring
  have hmod : ((y + 2^(w-1) * ones w L : ℕ) : ℤ) ≡ ((packed w L g : ℕ) : ℤ) [ZMOD 2^(w*L)] := by
    rw [hpk]; push_cast
    exact Int.ModEq.add_right _ hy
  have key : (y + 2^(w-1) * ones w L) % 2^(w*L) = packed w L g := by
    have hp := packed_lt w L g fit
    have e1 : (y + 2^(w-1) * ones w L) % 2^(w*L) = (packed w L g) % 2^(w*L) := by
      have h := hmod
      unfold Int.ModEq at h
      exact_mod_cast h
    rw [e1, Nat.mod_eq_of_lt hp]
  intro b hb
  rw [key, lane_packed w L g fit]
  simp only [hb, ↓reduceIte]
  exact gval b hb

/-- the moment of a biased window: signed moment plus the bias moment -/
theorem biasMoment (M e0 base β : ℕ) (F : ℕ → ℕ) (E : ℕ → ℤ)
    (hF : ∀ b < M, (F b : ℤ) = E b + (if base ≤ b then (β : ℤ) else 0)) :
    ((∑ b ∈ range M, (b + e0) * F b : ℕ) : ℤ) =
      ∑ b ∈ range M, ((b + e0 : ℕ) : ℤ) * E b +
        (β : ℤ) * ∑ b ∈ range M, (if base ≤ b then ((b + e0 : ℕ) : ℤ) else 0) := by
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [hF b (Finset.mem_range.mp hb)]
  split_ifs <;> ring

/-! ### lanes of the decoded words -/

theorem decB_eq (k : ℕ) : decB k = packed 30 (len k) (fun _ => 2^29) := by
  rw [decB, Nat.mul_comm, constant_eq 30 _ _ (by norm_num)]

theorem decB_lane (k t : ℕ) : lane 30 t (decB k) = if t < len k then 2^29 else 0 := by
  rw [decB_eq, lane_packed _ _ _ (fun _ _ => by norm_num)]

theorem dec_lane {a k : ℕ} (ha : a < 48) (h1 : 1 ≤ k) (h8 : k ≤ 8) (t : ℕ) :
    ((lane 30 t (dec a k) : ℕ) : ℤ) = if t < len k then Ek k a t + 2^29 else 0 := by
  split_ifs with ht
  · have h := biasDecode 30 (len k) (by norm_num) (Ek k a) (fun b hb => Ek_bound k h1 h8 a ha b hb)
      (cint k a) (cint_spec k h1 h8 a ha) t ht
    rw [dec, Ap105Fourier.md_eq, decB]
    exact h
  · have hlt : dec a k < 2^(30 * len k) := by rw [dec]; exact Ap105Fourier.md_lt _ _
    have big : dec a k < 2^(30*t) := hlt.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
    simp only [lane, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt big, Nat.zero_mod, Nat.cast_zero]

/-- above the decoded range of level k (only reachable for k = 1) the coordinate vanishes -/
theorem EkAbs_high {k : ℕ} (h1 : 1 ≤ k) (h8 : k ≤ 8) (a : ℕ) {b : ℕ} (hb : b ≤ topBin)
    (hlo : k*o ≤ b) (ht : len k ≤ b - k*o) : EkAbs k a b = 0 := by
  unfold EkAbs
  refine Finset.sum_eq_zero fun c _ => ?_
  have hz : count 105 capB logBin k (Ap105Fourier.res c) b = 0 := by
    by_contra hne
    have s := Ap105CountLayer.count_support 105 k _ b h1 hne
    unfold len at ht; simp only [n1, topBin, o] at ht hb s hlo; split at ht <;> omega
  simp [hz]

/-- decoded stream minus bias stream, read at an absolute bin -/
theorem Fx_dec {a k : ℕ} (ha : a < 48) (h1 : 1 ≤ k) (h8 : k ≤ 8) {b : ℕ} (hb : b ≤ topBin) :
    ((Fx (k*o) (dec a k) b : ℕ) : ℤ) - (Fx (k*o) (decB k) b : ℕ) = EkAbs k a b := by
  unfold Fx
  by_cases hlo : k*o ≤ b
  · simp only [hlo, ↓reduceIte]
    rw [dec_lane ha h1 h8, decB_lane]
    by_cases ht : b - k*o < len k
    · simp only [ht, ↓reduceIte]
      rw [Ek, Nat.add_sub_cancel' hlo]; push_cast; ring
    · simp only [ht, ↓reduceIte]
      rw [EkAbs_high h1 h8 a hb hlo (by omega)]; simp
  · simp only [hlo, ↓reduceIte]
    rw [EkAbs_low k h1 a b (by omega)]; simp

/-! ### decoded moments -/

/-- INTERFACE (W6'): the moment of the decoded word minus the moment of the bias word is the signed
moment of coordinate a (lanes from `cint_spec` and `Ek_bound` through the bias decoding, moments
through `Ap105MomentLaw.momW_eq`; bins below k o vanish by `EkAbs_low`) -/
theorem moment_dec : ∀ a < 48, ∀ k, 1 ≤ k → k ≤ 8 → ∀ s e, s ≤ 8 → e ≤ 8 → ∀ i < nodeCount,
    ((M Q o (dec a) k s e i : ℕ) : ℤ) - (M Q o decB k s e i : ℕ) =
      ∑ b ∈ range (J i + 1 - s), ((b + e : ℕ) : ℤ) * EkAbs k a b := by
  intro a ha k h1 h8 s e _ _ i hi
  unfold M
  rw [show Q + 8*(i+2) - s = J i + 1 - s by rw [J_eq]; simp only [Q]; omega]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hb' : b ≤ topBin := by
    have := Finset.mem_range.mp hb; rw [J_eq] at this; change i < 55171 at hi
    simp only [topBin]; omega
  rw [← mul_sub, ← Fx_dec ha h1 h8 hb']

/-- signed coordinate moment as the eps combination of the class moments -/
theorem eps_moment (a k s e j : ℕ) :
    ∑ b ∈ range (j+1-s), ((b + e : ℕ) : ℤ) * EkAbs k a b =
      ∑ c ∈ range 48, epsZ a c *
        ((∑ b ∈ range (j+1-s), (b+e) * count 105 capB logBin k (Ap105Fourier.res c) b : ℕ) : ℤ) := by
  unfold EkAbs
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

theorem lowerSum (k r j : ℕ) :
    Ap105Coarse.lower 105 capB logBin k r j = ∑ b ∈ range (j+1-k), (b+0)*count 105 capB logBin k r b := by
  unfold Ap105Coarse.lower
  have : (range (j+1)).filter (fun i => i+k ≤ j) = range (j+1-k) := by
    ext b; simp only [mem_filter,mem_range]; omega
  rw [this]; simp only [Nat.add_zero]

theorem upperSum (k r j : ℕ) :
    Ap105Coarse.upper 105 capB logBin k r j = ∑ b ∈ range (j+1-0), (b+k)*count 105 capB logBin k r b := by
  unfold Ap105Coarse.upper; rfl

/-- the signed moment of coordinate a at node i -/
noncomputable def X (a k s e i : ℕ) : ℤ := ∑ b ∈ range (J i + 1 - s), ((b + e : ℕ) : ℤ) * EkAbs k a b

/-- class lower/upper moments in the eps combination -/
noncomputable def cm (k s e i c : ℕ) : ℤ :=
  ((∑ b ∈ range (J i+1-s), (b+e) * count 105 capB logBin k (Ap105Fourier.res c) b : ℕ) : ℤ)

theorem X_eq (a k s e i : ℕ) : X a k s e i = ∑ c ∈ range 48, epsZ a c * cm k s e i c :=
  eps_moment a k s e (J i)

theorem eps_lin (a : ℕ) (f1 f2 f3 f4 f5 f6 f7 f8 : ℕ → ℤ) :
    ∑ c ∈ range 48, epsZ a c * (840*f1 c - 420*f2 c + 280*f3 c - 210*f4 c + 168*f5 c - 140*f6 c
      + 120*f7 c - 105*f8 c) =
    840*(∑ c ∈ range 48, epsZ a c * f1 c) - 420*(∑ c ∈ range 48, epsZ a c * f2 c)
      + 280*(∑ c ∈ range 48, epsZ a c * f3 c) - 210*(∑ c ∈ range 48, epsZ a c * f4 c)
      + 168*(∑ c ∈ range 48, epsZ a c * f5 c) - 140*(∑ c ∈ range 48, epsZ a c * f6 c)
      + 120*(∑ c ∈ range 48, epsZ a c * f7 c) - 105*(∑ c ∈ range 48, epsZ a c * f8 c) := by
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => by ring

theorem Dlo_X (a i : ℕ) : Dlo a i = 840*X a 1 1 0 i - 420*X a 2 0 2 i + 280*X a 3 3 0 i
    - 210*X a 4 0 4 i + 168*X a 5 5 0 i - 140*X a 6 0 6 i + 120*X a 7 7 0 i - 105*X a 8 0 8 i := by
  simp only [X_eq]
  rw [← eps_lin]
  unfold Dlo
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [shortBox_lo]
  simp only [lowerSum, upperSum, cm]

theorem Dhi_X (a i : ℕ) : Dhi a i = 840*X a 1 0 1 i - 420*X a 2 2 0 i + 280*X a 3 0 3 i
    - 210*X a 4 4 0 i + 168*X a 5 0 5 i - 140*X a 6 6 0 i + 120*X a 7 0 7 i - 105*X a 8 8 0 i := by
  simp only [X_eq]
  rw [← eps_lin]
  unfold Dhi
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [shortBox_hi]
  simp only [lowerSum, upperSum, cm]

/-- lane i of a packed combination of four node moments -/
theorem lane_four (lv : ℕ → ℕ) (a1 a2 a3 a4 k1 k2 k3 k4 s1 s2 s3 s4 e1 e2 e3 e4 : ℕ)
    (ha : a1 + a2 + a3 + a4 ≤ 2047)
    (he : e1 ≤ 8 ∧ e2 ≤ 8 ∧ e3 ≤ 8 ∧ e4 ≤ 8) {i : ℕ} (hi : i < nodeCount) :
    lane 240 i (packed 240 nodeCount (fun j => a1*M Q o lv k1 s1 e1 j + a2*M Q o lv k2 s2 e2 j +
        a3*M Q o lv k3 s3 e3 j + a4*M Q o lv k4 s4 e4 j)) =
      a1*M Q o lv k1 s1 e1 i + a2*M Q o lv k2 s2 e2 i + a3*M Q o lv k3 s3 e3 i + a4*M Q o lv k4 s4 e4 i ∧
    a1*M Q o lv k1 s1 e1 i + a2*M Q o lv k2 s2 e2 i + a3*M Q o lv k3 s3 e3 i +
      a4*M Q o lv k4 s4 e4 i < 2^166 := by
  have bound : ∀ j < nodeCount, a1*M Q o lv k1 s1 e1 j + a2*M Q o lv k2 s2 e2 j +
      a3*M Q o lv k3 s3 e3 j + a4*M Q o lv k4 s4 e4 j < 2^166 := fun j hj => by
    change j < 55171 at hj
    have m1 := M_lt Q o lv k1 s1 e1 j (by simp only [Q]; omega)
    have m2 := M_lt Q o lv k2 s2 e2 j (by simp only [Q]; omega)
    have m3 := M_lt Q o lv k3 s3 e3 j (by simp only [Q]; omega)
    have m4 := M_lt Q o lv k4 s4 e4 j (by simp only [Q]; omega)
    rw [show (2:ℕ)^166 = 2048 * 2^155 by norm_num]
    generalize (2:ℕ)^155 = B at *
    have t1 := Nat.mul_le_mul_left a1 m1.le
    have t2 := Nat.mul_le_mul_left a2 m2.le
    have t3 := Nat.mul_le_mul_left a3 m3.le
    have t4 := Nat.mul_le_mul_left a4 m4.le
    have ts : (a1+a2+a3+a4)*B ≤ 2047*B := Nat.mul_le_mul_right _ ha
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul] at ts
    omega
  have fit : Fits 240 nodeCount (fun j => a1*M Q o lv k1 s1 e1 j + a2*M Q o lv k2 s2 e2 j +
      a3*M Q o lv k3 s3 e3 j + a4*M Q o lv k4 s4 e4 j) :=
    fun j hj => (bound j hj).trans (by norm_num)
  rw [lane_packed _ _ _ fit]
  exact ⟨by simp only [hi, ↓reduceIte], bound i hi⟩

/-- INTERFACE (W6'): lower side of coordinate a at node i -/
theorem combo_lo : ∀ a < 48, ∀ i < nodeCount,
    ((lane 240 i (posLoW (dec a)) : ℕ) : ℤ) - (lane 240 i (negLoW (dec a)) : ℕ) -
      (((lane 240 i bPL : ℕ) : ℤ) - (lane 240 i bNL : ℕ)) = Dlo a i := by
  intro a ha i hi
  have hp := (lane_four (dec a) 840 280 168 120 1 3 5 7 1 3 5 7 0 0 0 0 (by norm_num) (by norm_num) hi).1
  have hn := (lane_four (dec a) 420 210 140 105 2 4 6 8 0 0 0 0 2 4 6 8 (by norm_num) (by norm_num) hi).1
  have bp := (lane_four decB 840 280 168 120 1 3 5 7 1 3 5 7 0 0 0 0 (by norm_num) (by norm_num) hi).1
  have bn := (lane_four decB 420 210 140 105 2 4 6 8 0 0 0 0 2 4 6 8 (by norm_num) (by norm_num) hi).1
  rw [bPL, bNL, posLoW_eq, negLoW_eq, posLoW_eq, negLoW_eq, hp, hn, bp, bn, Dlo_X]
  have m := fun k s e (h1 : 1 ≤ k) (h8 : k ≤ 8) (hs : s ≤ 8) (he : e ≤ 8) =>
    moment_dec a ha k h1 h8 s e hs he i hi
  have m1 := m 1 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have m2 := m 2 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have m3 := m 3 3 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have m4 := m 4 0 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have m5 := m 5 5 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have m6 := m 6 0 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have m7 := m 7 7 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have m8 := m 8 0 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only [X]
  push_cast at m1 m2 m3 m4 m5 m6 m7 m8 ⊢
  linear_combination 840*m1 - 420*m2 + 280*m3 - 210*m4 + 168*m5 - 140*m6 + 120*m7 - 105*m8

/-- INTERFACE (W6'): upper side of coordinate a at node i -/
theorem combo_hi : ∀ a < 48, ∀ i < nodeCount,
    ((lane 240 i (posHiW (dec a)) : ℕ) : ℤ) - (lane 240 i (negHiW (dec a)) : ℕ) -
      (((lane 240 i bPH : ℕ) : ℤ) - (lane 240 i bNH : ℕ)) = Dhi a i := by
  intro a ha i hi
  have hp := (lane_four (dec a) 840 280 168 120 1 3 5 7 0 0 0 0 1 3 5 7 (by norm_num) (by norm_num) hi).1
  have hn := (lane_four (dec a) 420 210 140 105 2 4 6 8 2 4 6 8 0 0 0 0 (by norm_num) (by norm_num) hi).1
  have bp := (lane_four decB 840 280 168 120 1 3 5 7 0 0 0 0 1 3 5 7 (by norm_num) (by norm_num) hi).1
  have bn := (lane_four decB 420 210 140 105 2 4 6 8 2 4 6 8 0 0 0 0 (by norm_num) (by norm_num) hi).1
  rw [bPH, bNH, posHiW_eq, negHiW_eq, posHiW_eq, negHiW_eq, hp, hn, bp, bn, Dhi_X]
  have m := fun k s e (h1 : 1 ≤ k) (h8 : k ≤ 8) (hs : s ≤ 8) (he : e ≤ 8) =>
    moment_dec a ha k h1 h8 s e hs he i hi
  have m1 := m 1 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have m2 := m 2 2 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have m3 := m 3 0 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have m4 := m 4 4 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have m5 := m 5 0 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have m6 := m 6 6 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have m7 := m 7 0 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have m8 := m 8 8 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only [X]
  push_cast at m1 m2 m3 m4 m5 m6 m7 m8 ⊢
  linear_combination 840*m1 - 420*m2 + 280*m3 - 210*m4 + 168*m5 - 140*m6 + 120*m7 - 105*m8

/-- lane sizes for the comparisons (from `Ap105CheckLaw.M_lt`) -/
theorem combo_small : ∀ lv : ℕ → ℕ, ∀ i < nodeCount,
    lane 240 i (posLoW lv) < 2^166 ∧ lane 240 i (negLoW lv) < 2^166 ∧
      lane 240 i (posHiW lv) < 2^166 ∧ lane 240 i (negHiW lv) < 2^166 := by
  intro lv i hi
  rw [posLoW_eq, negLoW_eq, posHiW_eq, negHiW_eq]
  have h1 := lane_four lv 840 280 168 120 1 3 5 7 1 3 5 7 0 0 0 0 (by norm_num) (by norm_num) hi
  have h2 := lane_four lv 420 210 140 105 2 4 6 8 0 0 0 0 2 4 6 8 (by norm_num) (by norm_num) hi
  have h3 := lane_four lv 840 280 168 120 1 3 5 7 0 0 0 0 1 3 5 7 (by norm_num) (by norm_num) hi
  have h4 := lane_four lv 420 210 140 105 2 4 6 8 2 4 6 8 0 0 0 0 (by norm_num) (by norm_num) hi
  rw [h1.1, h2.1, h3.1, h4.1]
  exact ⟨h1.2, h2.2, h3.2, h4.2⟩

end Ap105CoordMoments
end


/-!
INTERFACE (workstream W7a, redesign R3: from transform coordinates back to the 48 classes).

The inverse of the forward coefficient matrix `epsZ` is `coefZ / 48`, with `coefZ` the separable
product of the inverse stage matrices of `Ap105Fourier` (entries 0, 1, 2, 4 in absolute value,
`coefZ c 0 = 1`): `coef_eps`. Hence for any class vector v,

  48 v c = sum_a coefZ c a * (sum_d epsZ a d * v d).

Envelope split (no class combination word is ever stored): coordinate 0 (the class mean times 48)
is compared with 48 times the reference threshold with a reserve of rho W, and every other
coordinate is bounded by theta_a W, where W is the width of the reference box; since
sum_a |coefZ c a| theta_a <= rho for every class (`budget_ok`), every class value passes
(`env_lower`, `env_upper`). Constants in units of 1/1024 (`thetaT`, `rhoT`), generated by
gen/r3/envelope.py from the replica: theta +5 percent, rho -2 percent, budget headroom 3.8 percent.
-/

section
namespace Ap105Envelope
open Finset Ap105CoordRing

/-- inverse `C2` stage: class digit c, coordinate a -/
def i2 (c a : ℕ) : ℤ := if a = 0 then 1 else if c = 0 then 1 else -1
/-- inverse `C4` stage -/
def i4 (c a : ℕ) : ℤ :=
  if a = 0 then 1 else if a = 1 then (if c % 2 = 0 then 1 else -1)
  else if a = 2 then (if c = 0 then 2 else if c = 2 then -2 else 0)
  else (if c = 1 then 2 else if c = 3 then -2 else 0)
/-- inverse `C3` stage -/
def i3 (c a : ℕ) : ℤ :=
  if a = 0 then 1 else if a = 1 then (if c = 0 then 2 else -1)
  else (if c = 1 then 2 else -1)

/-- coefficient of transform coordinate a in 48 times class c -/
def coefZ (c a : ℕ) : ℤ :=
  i2 (c % 2) (a % 2) * i2 (c / 2 % 2) (a / 2 % 2) * i4 (c / 4 % 4) (a / 4 % 4) * i3 (c / 16) (a / 16)

/-- stage identity, `C2`: inverse times forward is 2 times the identity -/
private theorem r5_st2 : ∀ x < 2, ∀ y < 2,
    ∑ j ∈ range 2, i2 x j * e2 j y = if x = y then 2 else 0 := by decide

/-- stage identity, `C4`: inverse times forward is 4 times the identity -/
private theorem r5_st4 : ∀ x < 4, ∀ y < 4,
    ∑ j ∈ range 4, i4 x j * e4 j y = if x = y then 4 else 0 := by decide

/-- stage identity, `C3`: inverse times forward is 3 times the identity -/
private theorem r5_st3 : ∀ x < 3, ∀ y < 3,
    ∑ j ∈ range 3, i3 x j * e3 j y = if x = y then 3 else 0 := by decide

/-- a separable sum over the 48 coordinates is the product of the four stage sums -/
private theorem r5_sep (A B C D : ℕ → ℤ) :
    ∑ a ∈ range 48, A (a % 2) * B (a / 2 % 2) * C (a / 4 % 4) * D (a / 16)
      = (∑ j ∈ range 2, A j) * (∑ j ∈ range 2, B j) * (∑ j ∈ range 4, C j)
        * (∑ j ∈ range 3, D j) := by
  have dig : ∀ m < 3, ∀ j < 4, ∀ k < 2, ∀ l < 2,
      (l + 2 * (k + 2 * (j + 4 * m))) % 2 = l ∧ (l + 2 * (k + 2 * (j + 4 * m))) / 2 % 2 = k ∧
        (l + 2 * (k + 2 * (j + 4 * m))) / 4 % 4 = j ∧ (l + 2 * (k + 2 * (j + 4 * m))) / 16 = m := by
    decide
  rw [show (48 : ℕ) = 2 * (2 * (4 * 3)) from rfl, Ap105Fourier.sum_range_mul 2,
    Ap105Fourier.sum_range_mul 2, Ap105Fourier.sum_range_mul 4]
  trans ∑ m ∈ range 3, ∑ j ∈ range 4, ∑ k ∈ range 2, ∑ l ∈ range 2, A l * B k * C j * D m
  · refine Finset.sum_congr rfl (fun m hm => Finset.sum_congr rfl (fun j hj =>
      Finset.sum_congr rfl (fun k hk => Finset.sum_congr rfl (fun l hl => ?_))))
    obtain ⟨h1, h2, h3, h4⟩ := dig m (mem_range.mp hm) j (mem_range.mp hj) k (mem_range.mp hk)
      l (mem_range.mp hl)
    rw [h1, h2, h3, h4]
  · simp only [← Finset.sum_mul, ← Finset.mul_sum]

/-- INTERFACE (W7a): the inverse identity (one kernel decision costs about 14 s and 2.4 GB,
tests/r3/R3CoefEps.lean; a separable proof stage by stage is cheaper) -/
theorem coef_eps : ∀ c < 48, ∀ d < 48,
    ∑ a ∈ range 48, coefZ c a * epsZ a d = if c = d then 48 else 0 := by
  intro c hc d hd
  have h1 : ∀ a ∈ range 48, coefZ c a * epsZ a d
      = (i2 (c % 2) (a % 2) * e2 (a % 2) (d % 2))
        * (i2 (c / 2 % 2) (a / 2 % 2) * e2 (a / 2 % 2) (d / 2 % 2))
        * (i4 (c / 4 % 4) (a / 4 % 4) * e4 (a / 4 % 4) (d / 4 % 4))
        * (i3 (c / 16) (a / 16) * e3 (a / 16) (d / 16)) := by
    intro a _
    simp only [coefZ, epsZ]
    ring
  rw [Finset.sum_congr rfl h1, r5_sep (fun j => i2 (c % 2) j * e2 j (d % 2))
    (fun j => i2 (c / 2 % 2) j * e2 j (d / 2 % 2)) (fun j => i4 (c / 4 % 4) j * e4 j (d / 4 % 4))
    (fun j => i3 (c / 16) j * e3 j (d / 16))]
  rw [r5_st2 (c % 2) (Nat.mod_lt _ (by norm_num)) (d % 2) (Nat.mod_lt _ (by norm_num)),
    r5_st2 (c / 2 % 2) (Nat.mod_lt _ (by norm_num)) (d / 2 % 2) (Nat.mod_lt _ (by norm_num)),
    r5_st4 (c / 4 % 4) (Nat.mod_lt _ (by norm_num)) (d / 4 % 4) (Nat.mod_lt _ (by norm_num)),
    r5_st3 (c / 16) (Nat.div_lt_of_lt_mul hc) (d / 16) (Nat.div_lt_of_lt_mul hd)]
  by_cases hcd : c = d
  · subst hcd
    norm_num
  · have rc : ∀ x < 48, x = x % 2 + 2 * (x / 2 % 2) + 4 * (x / 4 % 4) + 16 * (x / 16) := by
      decide
    have hne : ¬ (c % 2 = d % 2 ∧ c / 2 % 2 = d / 2 % 2 ∧ c / 4 % 4 = d / 4 % 4 ∧
        c / 16 = d / 16) := by
      rintro ⟨g1, g2, g3, g4⟩
      exact hcd (by rw [rc c hc, rc d hd, g1, g2, g3, g4])
    simp only [not_and_or] at hne
    rcases hne with h | h | h | h <;> rw [ite_eq_right h, ite_eq_right hcd] <;> simp

theorem inv_class (v : ℕ → ℤ) : ∀ c < 48,
    48 * v c = ∑ a ∈ range 48, coefZ c a * ∑ d ∈ range 48, epsZ a d * v d := by
  intro c hc
  have h : ∀ d ∈ range 48, ∑ a ∈ range 48, coefZ c a * (epsZ a d * v d)
      = if c = d then 48 * v d else 0 := by
    intro d hd
    have e : ∑ a ∈ range 48, coefZ c a * (epsZ a d * v d)
        = (∑ a ∈ range 48, coefZ c a * epsZ a d) * v d := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun a _ => (mul_assoc _ _ _).symm)
    rw [e, coef_eps c hc d (mem_range.mp hd)]
    split_ifs <;> ring
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl h, Finset.sum_ite_eq, ite_eq_left (mem_range.mpr hc)]

/-- 1024 theta_a for a ≥ 1 (bound of coordinate a in units of the box width) -/
def thetaT (a : ℕ) : ℕ := ([0, 81, 96, 114, 102, 143, 156, 145, 69, 84, 126, 178, 68, 110, 90, 126, 107, 144, 103, 97, 110, 168, 158, 140, 80, 148, 68, 98, 113, 106, 83, 202, 74, 92, 84, 107, 111, 207, 132, 164, 95, 85, 102, 82, 113, 105, 59, 133] : List ℕ).getD a 0
/-- 1024 rho (reserve of coordinate 0 in units of the box width) -/
def rhoT : ℕ := 7783

theorem budget_ok : ∀ c < 48,
    ∑ a ∈ range 47, (coefZ c (a+1)).natAbs * thetaT (a+1) ≤ rhoT := by
  decide

theorem thetaT_pos : ∀ a, 1 ≤ a → a < 48 → 0 < thetaT a := by decide

/-- the coefficient of coordinate 0 is 1 for every class -/
private theorem r5_c0 (c : ℕ) : coefZ c 0 = 1 := by
  simp [coefZ, i2, i4, i3]

/-- the coordinates a ≥ 1 contribute at most rho W (in units of 1/1024) to 48 times a class -/
private theorem r5_rest (v : ℕ → ℤ) (W : ℤ)
    (hj : ∀ a, 1 ≤ a → a < 48 → 1024 * |∑ d ∈ range 48, epsZ a d * v d| ≤ (thetaT a : ℤ) * W)
    (c : ℕ) (hc : c < 48) :
    |1024 * ∑ a ∈ range 47, coefZ c (a + 1) * ∑ d ∈ range 48, epsZ (a + 1) d * v d|
      ≤ (rhoT : ℤ) * W := by
  have hW : 0 ≤ W := by
    have h1 := hj 1 le_rfl (by norm_num)
    have hθ : (0 : ℤ) < (thetaT 1 : ℤ) := by exact_mod_cast thetaT_pos 1 le_rfl (by norm_num)
    have h2 : (0 : ℤ) ≤ 1024 * |∑ d ∈ range 48, epsZ 1 d * v d| := by positivity
    exact nonneg_of_mul_nonneg_right (h2.trans h1) hθ
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 1024)]
  calc 1024 * |∑ a ∈ range 47, coefZ c (a + 1) * ∑ d ∈ range 48, epsZ (a + 1) d * v d|
      ≤ 1024 * ∑ a ∈ range 47, |coefZ c (a + 1) * ∑ d ∈ range 48, epsZ (a + 1) d * v d| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ = ∑ a ∈ range 47, |coefZ c (a + 1)| * (1024 * |∑ d ∈ range 48, epsZ (a + 1) d * v d|) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [abs_mul]
        ring
    _ ≤ ∑ a ∈ range 47, |coefZ c (a + 1)| * ((thetaT (a + 1) : ℤ) * W) := by
        refine Finset.sum_le_sum (fun a ha => ?_)
        have ha' : a < 47 := mem_range.mp ha
        exact mul_le_mul_of_nonneg_left
          (hj (a + 1) (Nat.le_add_left 1 a) (Nat.add_lt_add_right ha' 1)) (abs_nonneg _)
    _ = ((∑ a ∈ range 47, (coefZ c (a + 1)).natAbs * thetaT (a + 1) : ℕ) : ℤ) * W := by
        rw [Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Nat.cast_mul, Int.natCast_natAbs]
        ring
    _ ≤ (rhoT : ℤ) * W := by
        apply mul_le_mul_of_nonneg_right _ hW
        exact_mod_cast budget_ok c hc

/-- INTERFACE (W7a): lower end for every class -/
theorem env_lower (v : ℕ → ℤ) (T W : ℤ)
    (h0 : 1024 * (48 * T) + (rhoT : ℤ) * W ≤ 1024 * ∑ d ∈ range 48, epsZ 0 d * v d)
    (hj : ∀ a, 1 ≤ a → a < 48 → 1024 * |∑ d ∈ range 48, epsZ a d * v d| ≤ (thetaT a : ℤ) * W) :
    ∀ c < 48, T ≤ v c := by
  intro c hc
  have hinv := inv_class v c hc
  rw [Finset.sum_range_succ', r5_c0 c, one_mul] at hinv
  have hr := neg_abs_le
    (1024 * ∑ a ∈ range 47, coefZ c (a + 1) * ∑ d ∈ range 48, epsZ (a + 1) d * v d)
  have hb := r5_rest v W hj c hc
  linarith

/-- INTERFACE (W7a): upper end for every class -/
theorem env_upper (v : ℕ → ℤ) (T W : ℤ)
    (h0 : 1024 * ∑ d ∈ range 48, epsZ 0 d * v d + (rhoT : ℤ) * W ≤ 1024 * (48 * T))
    (hj : ∀ a, 1 ≤ a → a < 48 → 1024 * |∑ d ∈ range 48, epsZ a d * v d| ≤ (thetaT a : ℤ) * W) :
    ∀ c < 48, v c ≤ T := by
  intro c hc
  have hinv := inv_class v c hc
  rw [Finset.sum_range_succ', r5_c0 c, one_mul] at hinv
  have hr := le_abs_self
    (1024 * ∑ a ∈ range 47, coefZ c (a + 1) * ∑ d ∈ range 48, epsZ (a + 1) d * v d)
  have hb := r5_rest v W hj c hc
  linarith

end Ap105Envelope
end


/-!
Generated by gen/r3/r6/gen_run.py (redesign R3, W7b): the four bias parts `bPL` .. `bNH` of
`Ap105CoordMoments`, cached once by `reduce` (rooted recipe), for the decisions of
`Ap105CoordRun`. A sub-module of its own, so that computing them is not part of the decision module.
-/

section
namespace Ap105CoordRunBias
open Ap105CoordMoments

-- the four bias parts, cached once (4 x 1.65 MB)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def cPLc : {v : ℕ // v = posLoW decB ^^^ 0} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl
noncomputable def cPL : ℕ := cPLc.val
theorem cPL_eq : cPL = bPL := by
  rw [cPL, cPLc.property, Nat.xor_zero]; rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def cNLc : {v : ℕ // v = negLoW decB ^^^ 0} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl
noncomputable def cNL : ℕ := cNLc.val
theorem cNL_eq : cNL = bNL := by
  rw [cNL, cNLc.property, Nat.xor_zero]; rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def cPHc : {v : ℕ // v = posHiW decB ^^^ 0} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl
noncomputable def cPH : ℕ := cPHc.val
theorem cPH_eq : cPH = bPH := by
  rw [cPH, cPHc.property, Nat.xor_zero]; rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def cNHc : {v : ℕ // v = negHiW decB ^^^ 0} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl
noncomputable def cNH : ℕ := cNHc.val
theorem cNH_eq : cNH = bNH := by
  rw [cNH, cNHc.property, Nat.xor_zero]; rfl

end Ap105CoordRunBias
end


/-!
Generated by gen/r3/r6/gen_run.py (redesign R3, W7b): the 24 kernel decisions of the transform
coordinates. Each decision evaluates, for every integer component of its coordinate, the levels
1 .. 8, the decoded words, the four combination words and the comparisons of the envelope split
(see `Ap105CoordChecks.intOK`, of which `runInt` is a copy reading the bias parts from caches).
They are `PLift` definitions, not theorems, so that the kernel checks them one after another and
drops the work of each before the next. A cyclotomic coordinate (κ = 20 .. 23) is checked by four
decisions of one integer component each (`okκa` .. `okκd`, joined by `ckκ`): in one decision it needs
18.5 GB, which with the plateau of the single file exceeds the 40 GB target even when split in two
halves. `Ap105CoordChecks.coord_all` is `run_all` through
`run_int` / `run_coord`.
-/

section
namespace Ap105CoordRun
open Finset Ap105Words Ap105Edges Ap105Spec Ap105ResolvedCoarse Ap105MomentLaw Ap105CheckLaw
  Ap105CoordRing Ap105CoordMoments Ap105Envelope Ap105ThreshWide Ap105CoordRunBias

/-- copy of `Ap105CoordChecks.coordInts` -/
def runInts (κ : ℕ) : List ℕ :=
  if κ < 8 then [κ]
  else if κ < 12 then [κ, κ + 4]
  else if κ < 20 then [κ + 4, κ + 20]
  else [κ + 4, κ + 8, κ + 20, κ + 24]

/-- copy of `Ap105CoordChecks.intOK` with the bias parts read from the caches -/
noncomputable def runInt (a : ℕ) : Bool :=
  let pL := posLoW (dec a)
  let nL := negLoW (dec a)
  let pH := posHiW (dec a)
  let nH := negHiW (dec a)
  let base := (49152 * 2^82) * ones 240 nodeCount
  if a = 0 then
    allLe nodeCount (49152 * tLoW + rhoT * tHiW + 1024 * (nL + cPL)) (1024 * (pL + cNL) + base + rhoT * tLoW) &&
    allLe nodeCount (1024 * (pH + cNH) + rhoT * tHiW + base) (1024 * (nH + cPH) + rhoT * tLoW + 49152 * tHiW)
  else
    allLe nodeCount (1024 * (pL + cNL) + thetaT a * tLoW) (1024 * (nL + cPL) + thetaT a * tHiW) &&
    allLe nodeCount (1024 * (nL + cPL) + thetaT a * tLoW) (1024 * (pL + cNL) + thetaT a * tHiW) &&
    allLe nodeCount (1024 * (pH + cNH) + thetaT a * tLoW) (1024 * (nH + cPH) + thetaT a * tHiW) &&
    allLe nodeCount (1024 * (nH + cPH) + thetaT a * tLoW) (1024 * (pH + cNH) + thetaT a * tHiW)

/-- copy of `Ap105CoordChecks.coordOK` -/
noncomputable def runCoord (κ : ℕ) : Bool := (runInts κ).all runInt

-- the kernel decisions, one per transform coordinate (PLift definitions: checked one after another)
-- coordinate 0 (rational), components [0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def ok0 : PLift (runCoord 0 = true) := ⟨by decide +kernel⟩
-- coordinate 1 (rational), components [1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def ok1 : PLift (runCoord 1 = true) := ⟨by decide +kernel⟩
-- coordinate 2 (rational), components [2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def ok2 : PLift (runCoord 2 = true) := ⟨by decide +kernel⟩
-- coordinate 3 (rational), components [3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def ok3 : PLift (runCoord 3 = true) := ⟨by decide +kernel⟩
-- coordinate 4 (rational), components [4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def ok4 : PLift (runCoord 4 = true) := ⟨by decide +kernel⟩
-- coordinate 5 (rational), components [5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def ok5 : PLift (runCoord 5 = true) := ⟨by decide +kernel⟩
-- coordinate 6 (rational), components [6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def ok6 : PLift (runCoord 6 = true) := ⟨by decide +kernel⟩
-- coordinate 7 (rational), components [7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def ok7 : PLift (runCoord 7 = true) := ⟨by decide +kernel⟩
-- coordinate 8 (Gaussian), components [8, 12]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def ok8 : PLift (runCoord 8 = true) := ⟨by decide +kernel⟩
-- coordinate 9 (Gaussian), components [9, 13]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def ok9 : PLift (runCoord 9 = true) := ⟨by decide +kernel⟩
-- coordinate 10 (Gaussian), components [10, 14]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def ok10 : PLift (runCoord 10 = true) := ⟨by decide +kernel⟩
-- coordinate 11 (Gaussian), components [11, 15]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def ok11 : PLift (runCoord 11 = true) := ⟨by decide +kernel⟩
-- coordinate 12 (Eisenstein), components [16, 32]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def ok12 : PLift (runCoord 12 = true) := ⟨by decide +kernel⟩
-- coordinate 13 (Eisenstein), components [17, 33]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def ok13 : PLift (runCoord 13 = true) := ⟨by decide +kernel⟩
-- coordinate 14 (Eisenstein), components [18, 34]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def ok14 : PLift (runCoord 14 = true) := ⟨by decide +kernel⟩
-- coordinate 15 (Eisenstein), components [19, 35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def ok15 : PLift (runCoord 15 = true) := ⟨by decide +kernel⟩
-- coordinate 16 (Eisenstein), components [20, 36]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def ok16 : PLift (runCoord 16 = true) := ⟨by decide +kernel⟩
-- coordinate 17 (Eisenstein), components [21, 37]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def ok17 : PLift (runCoord 17 = true) := ⟨by decide +kernel⟩
-- coordinate 18 (Eisenstein), components [22, 38]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def ok18 : PLift (runCoord 18 = true) := ⟨by decide +kernel⟩
-- coordinate 19 (Eisenstein), components [23, 39]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def ok19 : PLift (runCoord 19 = true) := ⟨by decide +kernel⟩
-- coordinate 20 (cyclotomic), components [24, 28, 40, 44], one decision per integer component
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def ok20a : PLift (runInt 24 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def ok20b : PLift (runInt 28 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def ok20c : PLift (runInt 40 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def ok20d : PLift (runInt 44 = true) := ⟨by decide +kernel⟩
theorem ck20 : runCoord 20 = true := by
  rw [runCoord, show runInts 20 = [24, 28, 40, 44] from rfl]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨ok20a.down, ok20b.down, ok20c.down, ok20d.down⟩

-- coordinate 21 (cyclotomic), components [25, 29, 41, 45], one decision per integer component
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def ok21a : PLift (runInt 25 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def ok21b : PLift (runInt 29 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def ok21c : PLift (runInt 41 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def ok21d : PLift (runInt 45 = true) := ⟨by decide +kernel⟩
theorem ck21 : runCoord 21 = true := by
  rw [runCoord, show runInts 21 = [25, 29, 41, 45] from rfl]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨ok21a.down, ok21b.down, ok21c.down, ok21d.down⟩

-- coordinate 22 (cyclotomic), components [26, 30, 42, 46], one decision per integer component
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def ok22a : PLift (runInt 26 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def ok22b : PLift (runInt 30 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def ok22c : PLift (runInt 42 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def ok22d : PLift (runInt 46 = true) := ⟨by decide +kernel⟩
theorem ck22 : runCoord 22 = true := by
  rw [runCoord, show runInts 22 = [26, 30, 42, 46] from rfl]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨ok22a.down, ok22b.down, ok22c.down, ok22d.down⟩

-- coordinate 23 (cyclotomic), components [27, 31, 43, 47], one decision per integer component
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def ok23a : PLift (runInt 27 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def ok23b : PLift (runInt 31 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def ok23c : PLift (runInt 43 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def ok23d : PLift (runInt 47 = true) := ⟨by decide +kernel⟩
theorem ck23 : runCoord 23 = true := by
  rw [runCoord, show runInts 23 = [27, 31, 43, 47] from rfl]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨ok23a.down, ok23b.down, ok23c.down, ok23d.down⟩


theorem run_all : ∀ κ < 24, runCoord κ = true := by
  intro κ hκ
  interval_cases κ
  exacts [ok0.down, ok1.down, ok2.down, ok3.down, ok4.down, ok5.down, ok6.down, ok7.down, ok8.down, ok9.down, ok10.down, ok11.down, ok12.down, ok13.down, ok14.down, ok15.down, ok16.down, ok17.down, ok18.down, ok19.down, ck20, ck21, ck22, ck23]

end Ap105CoordRun
end


/-!
INTERFACE (workstream W7b, redesign R3: one kernel decision per transform coordinate).

`coordOK κ` (κ < 24) evaluates, for each integer component a of transform coordinate κ, the
levels 1 .. 8 (`Ap105Coords.cint`), the decoded words, the four combination words and the
comparisons of the envelope split against the widened threshold tables (240-bit lanes, SWAR
`Ap105CheckLaw.allLe`, everything scaled by 1024):

* a = 0:  1024 (48 refLo) + rho W ≤ 1024 Dlo 0   and   1024 Dhi 0 + rho W ≤ 1024 (48 refHi);
* a ≥ 1:  1024 |Dlo a| ≤ theta_a W   and   1024 |Dhi a| ≤ theta_a W,

with W = refHi - refLo, written without subtraction (thresholds enter as `tLoW`, `tHiW`, offset
2^82; the bias parts `bPL` ... `bNH` move to the other side). Coordinates: κ < 8 rational
(component κ), 8 ≤ κ < 12 Gaussian, 12 ≤ κ < 20 Eisenstein, 20 ≤ κ < 24 order-12 cyclotomic.
The 24 decisions are generated PLift definitions (sub-module Ap105CoordRun, before this module's
consumer `Ap105Checks`), so they are checked one after another, each at most about 13 GB.
-/

section
namespace Ap105CoordChecks
open Finset Ap105Words Ap105Edges Ap105Spec Ap105ResolvedCoarse Ap105MomentLaw Ap105CheckLaw
  Ap105CoordRing Ap105CoordMoments Ap105Envelope Ap105ThreshWide

/-- the integer components of transform coordinate κ -/
def coordInts (κ : ℕ) : List ℕ :=
  if κ < 8 then [κ]
  else if κ < 12 then [κ, κ + 4]
  else if κ < 20 then [κ + 4, κ + 20]
  else [κ + 4, κ + 8, κ + 20, κ + 24]

theorem ints_cover : ∀ a < 48, ∃ κ < 24, a ∈ coordInts κ := by decide

theorem ints_lt : ∀ κ < 24, ∀ a ∈ coordInts κ, a < 48 := by decide

/-- 1024 * 48 -/
abbrev s48 : ℕ := 49152

/-- the comparisons of one integer component -/
noncomputable def intOK (a : ℕ) : Bool :=
  let pL := posLoW (dec a)
  let nL := negLoW (dec a)
  let pH := posHiW (dec a)
  let nH := negHiW (dec a)
  let base := (s48 * 2^82) * ones 240 nodeCount
  if a = 0 then
    allLe nodeCount (s48 * tLoW + rhoT * tHiW + 1024 * (nL + bPL)) (1024 * (pL + bNL) + base + rhoT * tLoW) &&
    allLe nodeCount (1024 * (pH + bNH) + rhoT * tHiW + base) (1024 * (nH + bPH) + rhoT * tLoW + s48 * tHiW)
  else
    allLe nodeCount (1024 * (pL + bNL) + thetaT a * tLoW) (1024 * (nL + bPL) + thetaT a * tHiW) &&
    allLe nodeCount (1024 * (nL + bPL) + thetaT a * tLoW) (1024 * (pL + bNL) + thetaT a * tHiW) &&
    allLe nodeCount (1024 * (pH + bNH) + thetaT a * tLoW) (1024 * (nH + bPH) + thetaT a * tHiW) &&
    allLe nodeCount (1024 * (nH + bPH) + thetaT a * tLoW) (1024 * (pH + bNH) + thetaT a * tHiW)

/-- the decision of transform coordinate κ -/
noncomputable def coordOK (κ : ℕ) : Bool := (coordInts κ).all intOK

/-- width of the reference box at node i -/
noncomputable def Wd (i : ℕ) : ℤ := (refBox i).hi - (refBox i).lo

/-- what the decision of component a gives at node i -/
def EnvFacts (a i : ℕ) : Prop :=
  (a = 0 → 1024 * (48 * (refBox i).lo) + (rhoT : ℤ) * Wd i ≤ 1024 * Dlo 0 i ∧
      1024 * Dhi 0 i + (rhoT : ℤ) * Wd i ≤ 1024 * (48 * (refBox i).hi)) ∧
  (a ≠ 0 → 1024 * |Dlo a i| ≤ (thetaT a : ℤ) * Wd i ∧ 1024 * |Dhi a i| ≤ (thetaT a : ℤ) * Wd i)

/-! ### soundness of the comparisons (W7b)

Every compared word is a sum of scaled packed node words: the four combination words of a
component and the four bias parts (lanes below 2^166 by `M_lt`), the widened threshold tables
(lanes below 2^83) and the constant word `base`. So each `allLe` gives a lane inequality in the
naturals (`of_allLe`, all lanes below 2^239), which `combo_lo/hi` and `tables` turn into the
integer facts of `EnvFacts`. -/

theorem r6_lanes {x : ℕ} {F : ℕ → ℕ} (hx : x = packed 240 nodeCount F)
    (hF : ∀ i < nodeCount, F i < 2^166) :
    x = packed 240 nodeCount (fun i => lane 240 i x) ∧ ∀ i < nodeCount, lane 240 i x < 2^166 := by
  have fit : Fits 240 nodeCount F := fun i hi => (hF i hi).trans (by norm_num)
  have e : ∀ i < nodeCount, lane 240 i x = F i := fun i hi => by
    rw [hx, lane_packed 240 nodeCount F fit]; simp [hi]
  refine ⟨hx.trans (pack_congr 240 nodeCount fun i hi => (e i hi).symm), fun i hi => ?_⟩
  rw [e i hi]; exact hF i hi

theorem r6_M (lv : ℕ → ℕ) (k s e i : ℕ) (he : e ≤ 8) (hi : i < nodeCount) :
    M Q o lv k s e i < 2^155 := M_lt Q o lv k s e i (by simp only [Q, nodeCount] at hi ⊢; omega)

theorem r6_comb {m1 m2 m3 m4 : ℕ} (c1 c2 c3 c4 : ℕ) (hc : c1 + c2 + c3 + c4 ≤ 2047)
    (h1 : m1 < 2^155) (h2 : m2 < 2^155) (h3 : m3 < 2^155) (h4 : m4 < 2^155) :
    c1*m1 + c2*m2 + c3*m3 + c4*m4 < 2^166 := by
  have := Nat.mul_le_mul_left c1 h1.le
  have := Nat.mul_le_mul_left c2 h2.le
  have := Nat.mul_le_mul_left c3 h3.le
  have := Nat.mul_le_mul_left c4 h4.le
  norm_num at *; omega

theorem r6_pL (lv : ℕ → ℕ) : posLoW lv = packed 240 nodeCount (fun i => lane 240 i (posLoW lv)) ∧
    ∀ i < nodeCount, lane 240 i (posLoW lv) < 2^166 :=
  r6_lanes (posLoW_eq lv) fun i hi => r6_comb _ _ _ _ (by norm_num)
    (r6_M _ _ _ _ _ (by norm_num) hi) (r6_M _ _ _ _ _ (by norm_num) hi)
    (r6_M _ _ _ _ _ (by norm_num) hi) (r6_M _ _ _ _ _ (by norm_num) hi)
theorem r6_nL (lv : ℕ → ℕ) : negLoW lv = packed 240 nodeCount (fun i => lane 240 i (negLoW lv)) ∧
    ∀ i < nodeCount, lane 240 i (negLoW lv) < 2^166 :=
  r6_lanes (negLoW_eq lv) fun i hi => r6_comb _ _ _ _ (by norm_num)
    (r6_M _ _ _ _ _ (by norm_num) hi) (r6_M _ _ _ _ _ (by norm_num) hi)
    (r6_M _ _ _ _ _ (by norm_num) hi) (r6_M _ _ _ _ _ (by norm_num) hi)
theorem r6_pH (lv : ℕ → ℕ) : posHiW lv = packed 240 nodeCount (fun i => lane 240 i (posHiW lv)) ∧
    ∀ i < nodeCount, lane 240 i (posHiW lv) < 2^166 :=
  r6_lanes (posHiW_eq lv) fun i hi => r6_comb _ _ _ _ (by norm_num)
    (r6_M _ _ _ _ _ (by norm_num) hi) (r6_M _ _ _ _ _ (by norm_num) hi)
    (r6_M _ _ _ _ _ (by norm_num) hi) (r6_M _ _ _ _ _ (by norm_num) hi)
theorem r6_nH (lv : ℕ → ℕ) : negHiW lv = packed 240 nodeCount (fun i => lane 240 i (negHiW lv)) ∧
    ∀ i < nodeCount, lane 240 i (negHiW lv) < 2^166 :=
  r6_lanes (negHiW_eq lv) fun i hi => r6_comb _ _ _ _ (by norm_num)
    (r6_M _ _ _ _ _ (by norm_num) hi) (r6_M _ _ _ _ _ (by norm_num) hi)
    (r6_M _ _ _ _ _ (by norm_num) hi) (r6_M _ _ _ _ _ (by norm_num) hi)

/-- the a = 0 lower comparison, lane by lane, in the integers -/
theorem r6_ar0lo {pl nl bp bn tl th r : ℕ} {lo hi D : ℤ} (htl : (tl:ℤ) = 2^82 + lo)
    (hth : (th:ℤ) = 2^82 + hi) (hD : (pl:ℤ) - nl - ((bp:ℤ) - bn) = D)
    (h : s48 * tl + r * th + 1024 * (nl + bp) ≤ 1024 * (pl + bn) + s48 * 2^82 + r * tl) :
    1024 * (48 * lo) + (r:ℤ) * (hi - lo) ≤ 1024 * D := by
  have h' := (Nat.cast_le (α := ℤ)).mpr h
  push_cast at h'
  rw [htl, hth] at h'
  linarith

theorem r6_ar0hi {ph nh bp bn tl th r : ℕ} {lo hi D : ℤ} (htl : (tl:ℤ) = 2^82 + lo)
    (hth : (th:ℤ) = 2^82 + hi) (hD : (ph:ℤ) - nh - ((bp:ℤ) - bn) = D)
    (h : 1024 * (ph + bn) + r * th + s48 * 2^82 ≤ 1024 * (nh + bp) + r * tl + s48 * th) :
    1024 * D + (r:ℤ) * (hi - lo) ≤ 1024 * (48 * hi) := by
  have h' := (Nat.cast_le (α := ℤ)).mpr h
  push_cast at h'
  rw [htl, hth] at h'
  linarith

theorem r6_arAbs {pl nl bp bn tl th t : ℕ} {lo hi D : ℤ} (htl : (tl:ℤ) = 2^82 + lo)
    (hth : (th:ℤ) = 2^82 + hi) (hD : (pl:ℤ) - nl - ((bp:ℤ) - bn) = D)
    (h1 : 1024 * (pl + bn) + t * tl ≤ 1024 * (nl + bp) + t * th)
    (h2 : 1024 * (nl + bp) + t * tl ≤ 1024 * (pl + bn) + t * th) :
    1024 * |D| ≤ (t:ℤ) * (hi - lo) := by
  have h1' := (Nat.cast_le (α := ℤ)).mpr h1
  have h2' := (Nat.cast_le (α := ℤ)).mpr h2
  push_cast at h1' h2'
  rw [htl, hth] at h1' h2'
  rw [show (1024:ℤ) * |D| = |1024 * D| by rw [abs_mul]; norm_num]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem r6_mul {r x : ℕ} (hr : r < 2^16) (hx : x < 2^83) : r * x < 2^100 :=
  (Nat.mul_lt_mul'' hr hx).trans (by norm_num)

theorem r6_F1 {u v p q : ℕ} (hu : u < 2^100) (hv : v < 2^100) (hp : p < 2^166) (hq : q < 2^166) :
    u + v + 1024 * (p + q) < 2^239 := by omega
theorem r6_F2 {u v p q : ℕ} (hu : u < 2^100) (hv : v < 2^100) (hp : p < 2^166) (hq : q < 2^166) :
    1024 * (p + q) + u + v < 2^239 := by omega
theorem r6_F3 {u p q : ℕ} (hu : u < 2^100) (hp : p < 2^166) (hq : q < 2^166) :
    1024 * (p + q) + u < 2^239 := by omega
theorem r6_s48 : s48 < 2^16 := by decide
theorem r6_sb : s48 * 2^82 < 2^100 := by norm_num

theorem r6_base : (s48 * 2^82) * ones 240 nodeCount = packed 240 nodeCount (fun _ => s48 * 2^82) := by
  rw [Nat.mul_comm, constant_eq _ _ _ (by norm_num)]

theorem r6_theta : ∀ a < 48, thetaT a < 2^16 := by decide
theorem r6_rho : rhoT < 2^16 := by decide

/-- INTERFACE (W7b): soundness of the comparisons of one component (`of_allLe`, `combo_lo/hi`,
`combo_small`, `posLoW_eq` ..., `Ap105ThreshWide.tables`) -/
theorem intOK_sound {a : ℕ} (ha : a < 48) (h : intOK a = true) : ∀ i < nodeCount, EnvFacts a i := by
  intro i hi
  obtain ⟨epL, bpL⟩ := r6_pL (dec a)
  obtain ⟨enL, bnL⟩ := r6_nL (dec a)
  obtain ⟨epH, bpH⟩ := r6_pH (dec a)
  obtain ⟨enH, bnH⟩ := r6_nH (dec a)
  obtain ⟨eBPL, bBPL⟩ := r6_pL decB
  obtain ⟨eBNL, bBNL⟩ := r6_nL decB
  obtain ⟨eBPH, bBPH⟩ := r6_pH decB
  obtain ⟨eBNH, bBNH⟩ := r6_nH decB
  obtain ⟨etL, etH, tb⟩ := tables
  have cL := combo_lo a ha i hi
  have cH := combo_hi a ha i hi
  simp only [bPL, bNL, bPH, bNH] at cL cH
  obtain ⟨tl83, th83, tl0, th0⟩ := tb i hi
  have htl : ((((Ap105Thresholds.bias:ℤ) + (refBox i).lo).toNat : ℕ) : ℤ) = 2^82 + (refBox i).lo := by
    rw [Int.toNat_of_nonneg tl0]; norm_num
  have hth : ((((Ap105Thresholds.bias:ℤ) + (refBox i).hi).toNat : ℕ) : ℤ) = 2^82 + (refBox i).hi := by
    rw [Int.toNat_of_nonneg th0]; norm_num
  simp only [intOK, bPL, bNL, bPH, bNH] at h
  rw [epL, enL, epH, enH, eBPL, eBNL, eBPH, eBNH, etL, etH] at h
  have hW : Wd i = (refBox i).hi - (refBox i).lo := rfl
  by_cases a0 : a = 0
  · subst a0
    simp only [↓reduceIte] at h
    rw [r6_base] at h
    simp only [scale_pack, pack_add, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have r16 := r6_rho
    have l1 := of_allLe (fun j hj => by
        exact r6_F1 (r6_mul r6_s48 (tb j hj).1) (r6_mul r16 (tb j hj).2.1) (bnL j hj) (bBPL j hj))
      (fun j hj => by exact r6_F2 r6_sb (r6_mul r16 (tb j hj).1) (bpL j hj) (bBNL j hj)) h1 hi
    have l2 := of_allLe (fun j hj => by
        exact r6_F2 (r6_mul r16 (tb j hj).2.1) r6_sb (bpH j hj) (bBNH j hj))
      (fun j hj => by
        exact r6_F2 (r6_mul r16 (tb j hj).1) (r6_mul r6_s48 (tb j hj).2.1) (bnH j hj) (bBPH j hj)) h2 hi
    refine ⟨fun _ => ⟨?_, ?_⟩, fun h0 => absurd rfl h0⟩
    · rw [hW]; exact r6_ar0lo htl hth cL l1
    · rw [hW]; exact r6_ar0hi htl hth cH l2
  · simp only [a0, ↓reduceIte] at h
    simp only [scale_pack, pack_add, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have t16 := r6_theta a ha
    have l1 := of_allLe (fun j hj => by exact r6_F3 (r6_mul t16 (tb j hj).1) (bpL j hj) (bBNL j hj))
      (fun j hj => by exact r6_F3 (r6_mul t16 (tb j hj).2.1) (bnL j hj) (bBPL j hj)) h1 hi
    have l2 := of_allLe (fun j hj => by exact r6_F3 (r6_mul t16 (tb j hj).1) (bnL j hj) (bBPL j hj))
      (fun j hj => by exact r6_F3 (r6_mul t16 (tb j hj).2.1) (bpL j hj) (bBNL j hj)) h2 hi
    have l3 := of_allLe (fun j hj => by exact r6_F3 (r6_mul t16 (tb j hj).1) (bpH j hj) (bBNH j hj))
      (fun j hj => by exact r6_F3 (r6_mul t16 (tb j hj).2.1) (bnH j hj) (bBPH j hj)) h3 hi
    have l4 := of_allLe (fun j hj => by exact r6_F3 (r6_mul t16 (tb j hj).1) (bnH j hj) (bBPH j hj))
      (fun j hj => by exact r6_F3 (r6_mul t16 (tb j hj).2.1) (bpH j hj) (bBNH j hj)) h4 hi
    refine ⟨fun h0 => absurd h0 a0, fun _ => ⟨?_, ?_⟩⟩
    · rw [hW]; exact r6_arAbs htl hth cL l1 l2
    · rw [hW]; exact r6_arAbs htl hth cH l3 l4


theorem coordOK_sound {κ : ℕ} (h : coordOK κ = true) :
    ∀ a ∈ coordInts κ, a < 48 → ∀ i < nodeCount, EnvFacts a i := by
  intro a ha ha48 i hi
  exact intOK_sound ha48 ((List.all_eq_true.mp h) a ha) i hi

/-- the decision copy of `Ap105CoordRun` is `intOK` (the bias caches are the bias parts) -/
theorem run_int (a : ℕ) : Ap105CoordRun.runInt a = intOK a := by
  simp only [Ap105CoordRun.runInt, intOK, s48, Ap105CoordRunBias.cPL_eq, Ap105CoordRunBias.cNL_eq,
    Ap105CoordRunBias.cPH_eq, Ap105CoordRunBias.cNH_eq]

theorem run_coord (κ : ℕ) : Ap105CoordRun.runCoord κ = coordOK κ := by
  rw [Ap105CoordRun.runCoord, coordOK, show Ap105CoordRun.runInts κ = coordInts κ from rfl,
    show Ap105CoordRun.runInt = intOK from funext run_int]

/-- INTERFACE (W7b): the 24 kernel decisions (generated module Ap105CoordRun) -/
theorem coord_all : ∀ κ < 24, coordOK κ = true := by
  intro κ hκ
  rw [← run_coord]
  exact Ap105CoordRun.run_all κ hκ

end Ap105CoordChecks
end


/-!
INTERFACE (workstream W7, the 48 class checks). For every class c and node i the exact short
box of Core lies inside the reference box.

Redesign R3: no class word, level word or class moment is ever computed. The 24 transform
coordinate decisions (`Ap105CoordChecks.coord_all`) bound the 48 integer transform coordinates
of the short boxes at every node (`EnvFacts`), and the envelope split (`Ap105Envelope.env_lower`,
`env_upper`, through the inverse identity `coef_eps`) turns these bounds into the check of every
class.
-/

section
namespace Ap105Checks
open Ap105Words Ap105Edges Ap105Spec Ap105ResolvedCoarse Ap105CoordChecks Ap105CoordMoments
  Ap105Envelope

theorem check_ref : ∀ c < 48, ∀ i ≤ lastNode,
    (refBox i).lo ≤ (Ap105ShortInt.shortBox 105 capB (Ap105Fourier.res c) (J i)).lo ∧
      (Ap105ShortInt.shortBox 105 capB (Ap105Fourier.res c) (J i)).hi ≤ (refBox i).hi := by
  intro c hc i hi
  have hn : i < nodeCount := by change i < 55171; change i ≤ 55170 at hi; omega
  have F : ∀ a < 48, EnvFacts a i := by
    intro a ha
    obtain ⟨κ, hκ, hm⟩ := ints_cover a ha
    exact coordOK_sound (coord_all κ hκ) a hm ha i hn
  have h0 := (F 0 (by norm_num)).1 rfl
  constructor
  · exact env_lower (fun d => (Ap105ShortInt.shortBox 105 capB (Ap105Fourier.res d) (J i)).lo)
      (refBox i).lo (Wd i) h0.1 (fun a h1 h2 => ((F a h2).2 (by omega)).1) c hc
  · exact env_upper (fun d => (Ap105ShortInt.shortBox 105 capB (Ap105Fourier.res d) (J i)).hi)
      (refBox i).hi (Wd i) h0.2 (fun a h1 h2 => ((F a h2).2 (by omega)).2) c hc

end Ap105Checks
end


noncomputable section


section
-- Analytic estimates adapted from dao111-max (8e37576b) and kennymcsimpson (da667fd7).
-- The shared rational budget and lower-versus-upper comparison are specific to this interval.

namespace Ap105Budget

-- Lower majorant of kennymcsimpson (da667fd7) versus the upper majorant
-- of dao111-max (8e37576b), at the same smoothing parameter and conductor average.
theorem lower_le_upper {φ s L u D t extra p : ℝ} (hφ : 4 ≤ φ) (hs : 0 < s)
    (hL : 0 ≤ L) (hLmax : L ≤ 33) (hu : 9 ≤ u) (hD : 0 ≤ D)
    (ht : t ≤ 7) (hp : 0 < p) (hp4 : p ≤ 4) (hδmax : 4 * φ / s ≤ 1) :
    let δ := 4 * φ / s
    let lead := (1 / p) * (u^2 / 2 + D * u)
    let lo := lead - 0.4257 * u + 1.9119 * D + 11.049
    let hi := lead - 0.425 * u + 1.913 * D + 11.052
    (φ - 1) / φ * ((1 + δ^2 / 8) * lo + extra / s) +
      (1 / φ) * L^2 / (8*p) + (1 / φ) * t * L / s + (4*φ)/φ ≤
    (φ - 1) / φ * ((1 + 0.55*δ) * hi + extra / s) +
      (1 / φ) * (1 + 1.1*δ) * (L + 2*δ)^2 / (8*p) + (4*φ)/φ * (1+1.2*δ) := by
  intro δ lead lo hi
  have hφp : 0 < φ := by linarith only [hφ]
  have hd : 0 ≤ δ := div_nonneg (by linarith only [hφ]) hs.le
  have hu0 : 0 ≤ u := by linarith only [hu]
  have hbase : u^2/8 ≤ lead := by
    have hnum : 0 ≤ u^2/2 := by positivity
    have hinv : (1/4:ℝ) ≤ 1/p := one_div_le_one_div_of_le hp hp4
    calc u^2/8 = (1/4:ℝ)*(u^2/2) := by ring
         _ ≤ 1/p*(u^2/2) := mul_le_mul_of_nonneg_right hinv hnum
         _ ≤ lead := by dsimp [lead]; gcongr; exact le_add_of_nonneg_right (mul_nonneg hD hu0)
  have hhi : 0 ≤ hi := by
    dsimp [hi]
    nlinarith only [hbase, mul_nonneg hu0 (sub_nonneg.mpr hu), hD, hu0]
  have hcmp : lo ≤ hi := by dsimp [lo,hi]; linarith only [hu0,hD]
  have hδsq : 1 + δ^2/8 ≤ 1+0.55*δ := by
    change δ ≤ 1 at hδmax
    nlinarith only [hd, mul_nonneg hd (sub_nonneg.mpr hδmax)]
  have hnp : (φ-1)/φ * ((1+δ^2/8)*lo + extra/s) ≤ (φ-1)/φ * ((1+0.55*δ)*hi + extra/s) := by
    apply mul_le_mul_of_nonneg_left _ (div_nonneg (by linarith only [hφ]) hφp.le)
    apply add_le_add_left
    exact (mul_le_mul_of_nonneg_left hcmp (by positivity)).trans (mul_le_mul_of_nonneg_right hδsq hhi)
  have hquad : L^2 ≤ (1+1.1*δ)*(L+2*δ)^2 := by
    calc L^2 ≤ (L+2*δ)^2 := pow_le_pow_left₀ hL (by linarith only [hd]) 2
         _ ≤ _ := le_mul_of_one_le_left (sq_nonneg _) (by linarith only [hd])
  have hpri : (1/φ)*L^2/(8*p) ≤ (1/φ)*(1+1.1*δ)*(L+2*δ)^2/(8*p) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [mul_assoc (1/φ)]
    exact mul_le_mul_of_nonneg_left hquad (by positivity)
  have tL : t*L ≤ 231 := (mul_le_mul_of_nonneg_right ht hL).trans (by linarith only [hLmax])
  have enough : t*L ≤ 19.2*φ^2 := by nlinarith only [tL, hφ, sq_nonneg (φ-4)]
  have hrest : (1/φ)*t*L/s + (4*φ)/φ ≤ (4*φ)/φ*(1+1.2*δ) := by
    dsimp [δ]
    field_simp [hφp.ne',hs.ne']
    nlinarith only [enough]
  linarith only [hnp,hpri,hrest]

end Ap105Budget

namespace Ap105Lower

open Real Complex Finset ArithmeticFunction
open Conjectures.Goldbach.GmUnsmoothPsiApAux

private lemma zeroSum_bound_10000 {q : ℕ} (hq2 : 2 ≤ q) {U : ℝ} (hU : 10000 ≤ U) :
    zeroSumPart12 q U + zeroSumPart3 q U ≤
      (1 / Real.pi) * ((Real.log U) ^ 2 / 2 + Real.log (q : ℝ) * Real.log U) -
        0.4257 * Real.log U + 1.9119 * Real.log (q : ℝ) + 11.047 := by
  have hpi_lo : (3.1415 : ℝ) ≤ Real.pi := Real.pi_gt_d4.le
  have hpi_hi : Real.pi ≤ (3.1416 : ℝ) := Real.pi_lt_d4.le
  have hinv_pi_lo : 1 / (3.1416 : ℝ) ≤ 1 / Real.pi := one_div_le_one_div_of_le Real.pi_pos hpi_hi
  have hinv_pi_hi : 1 / Real.pi ≤ 1 / (3.1415 : ℝ) := one_div_le_one_div_of_le (by norm_num) hpi_lo
  have hl2_lo : (0.693147 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 ≤ (0.693148 : ℝ) := by linarith [Real.log_two_lt_d9]
  obtain ⟨hK_lo, hK_hi⟩ := log_two_pi_e_bounds
  set K := Real.log (2 * Real.pi * Real.exp 1)
  have hU_pos : 0 < U := by linarith
  have hlogU_nn : 0 ≤ Real.log U := Real.log_nonneg (by linarith)
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hDq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hdiv_10k : ∀ a : ℝ, 0 ≤ a → a / U ≤ a / 10000 := fun a ha =>
    div_le_div_of_nonneg_left ha (by norm_num) hU
  have hlog_div1 : Real.log ((q : ℝ) * 2 / (2 * Real.pi * Real.exp 1)) =
      Real.log (q : ℝ) + Real.log 2 - K := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul hq0.ne' (by norm_num)]
  have hlog_div2 : Real.log ((q : ℝ) / (2 * Real.pi * Real.exp 1)) = Real.log (q : ℝ) - K :=
    Real.log_div hq0.ne' (by positivity)
  have hlog_mul2 : Real.log ((q : ℝ) * 2) = Real.log (q : ℝ) + Real.log 2 :=
    Real.log_mul hq0.ne' (by norm_num)
  have hp12 : zeroSumPart12 q U =
      1.5 * ((2 / Real.pi) * (Real.log (q : ℝ) + Real.log 2 - K) + 0.35 * (Real.log (q : ℝ) + Real.log 2) + 6.5) +
      (1 / Real.pi) * ((Real.log (q : ℝ) - K) * (Real.log U - Real.log 2) + ((Real.log U) ^ 2 - (Real.log 2) ^ 2) / 2) +
      (0.35 * Real.log (q : ℝ) + 6.5) / 2 + 0.35 * (1 + Real.log 2) / 2 := by
    unfold zeroSumPart12 nUpper
    rw [hlog_div1, hlog_div2, hlog_mul2]
  have hp3 : zeroSumPart3 q U =
      (3 / (2 * Real.pi)) * (Real.log (q : ℝ) - K + Real.log U + 1 / 2) +
      (0.35 * Real.log (q : ℝ) + 6.5 + 0.35 * (Real.log U + 1 / 3)) / U := by
    unfold zeroSumPart3
    rw [hlog_div2]
  have hpart3_div : (0.35 * Real.log (q : ℝ) + 6.5 + 0.35 * (Real.log U + 1 / 3)) / U ≤
      (0.35 * Real.log (q : ℝ) + 6.5 + 0.35 / 3) / 10000 + (0.35 / 10000) * Real.log U := by
    have ha : 0 ≤ 0.35 * Real.log (q : ℝ) + 6.5 + 0.35 / 3 := by linarith
    have hb : 0 ≤ 0.35 * Real.log U := by linarith
    calc (0.35 * Real.log (q : ℝ) + 6.5 + 0.35 * (Real.log U + 1 / 3)) / U
        = (0.35 * Real.log (q : ℝ) + 6.5 + 0.35 / 3) / U + (0.35 * Real.log U) / U := by ring
      _ ≤ (0.35 * Real.log (q : ℝ) + 6.5 + 0.35 / 3) / 10000 + (0.35 * Real.log U) / 10000 :=
          (add_le_add (hdiv_10k _ ha) (hdiv_10k _ hb))
      _ = _ := by ring
  have hpi_alg :
      1.5 * ((2 / Real.pi) * (Real.log (q : ℝ) + Real.log 2 - K)) +
      (1 / Real.pi) * ((Real.log (q : ℝ) - K) * (Real.log U - Real.log 2) + ((Real.log U) ^ 2 - (Real.log 2) ^ 2) / 2) +
      (3 / (2 * Real.pi)) * (Real.log (q : ℝ) - K + Real.log U + 1 / 2) =
      (1 / Real.pi) * ((Real.log U) ^ 2 / 2 + Real.log (q : ℝ) * Real.log U) +
        (1 / Real.pi) * (-(K - 1.5) * Real.log U) +
        (1 / Real.pi) * ((4.5 - Real.log 2) * Real.log (q : ℝ)) +
        (1 / Real.pi) * (3 * (Real.log 2 - K) + K * Real.log 2 - (Real.log 2) ^ 2 / 2 + 1.5 * (0.5 - K)) := by
    ring
  have hlinU : (1 / Real.pi) * (-(K - 1.5) * Real.log U) + (0.35 / 10000) * Real.log U ≤ -0.4257 * Real.log U := by
    have hK15 : 1.3377 ≤ K - 1.5 := by linarith
    have h1 : (1.3377 : ℝ) / 3.1416 ≤ (K - 1.5) / Real.pi := by
      calc (1.3377 : ℝ) / 3.1416 ≤ (K - 1.5) / 3.1416 := by gcongr
        _ ≤ (K - 1.5) / Real.pi := div_le_div_of_nonneg_left (by linarith) Real.pi_pos hpi_hi
    have h2 : (1 / Real.pi) * (-(K - 1.5)) + 0.35 / 10000 ≤ -0.4257 := by
      have : (K - 1.5) / Real.pi = (1 / Real.pi) * (K - 1.5) := by ring
      linarith
    calc (1 / Real.pi) * (-(K - 1.5) * Real.log U) + (0.35 / 10000) * Real.log U
        = ((1 / Real.pi) * (-(K - 1.5)) + 0.35 / 10000) * Real.log U := by ring
      _ ≤ -0.4257 * Real.log U := mul_le_mul_of_nonneg_right h2 hlogU_nn
  have hlinD : (1 / Real.pi) * ((4.5 - Real.log 2) * Real.log (q : ℝ)) +
      (1.5 * 0.35 + 0.35 / 2 + 0.35 / 10000) * Real.log (q : ℝ) ≤ 1.9119 * Real.log (q : ℝ) := by
    have hnum : 4.5 - Real.log 2 ≤ 4.5 - 0.693147 := by linarith
    have h1 : (1 / Real.pi) * (4.5 - Real.log 2) ≤ (4.5 - 0.693147) / 3.1415 := by
      calc (1 / Real.pi) * (4.5 - Real.log 2) ≤ (1 / Real.pi) * (4.5 - 0.693147) :=
            mul_le_mul_of_nonneg_left hnum (by positivity)
        _ ≤ (1 / 3.1415) * (4.5 - 0.693147) := mul_le_mul_of_nonneg_right hinv_pi_hi (by norm_num)
        _ = (4.5 - 0.693147) / 3.1415 := by ring
    have h2 : (1 / Real.pi) * (4.5 - Real.log 2) + (1.5 * 0.35 + 0.35 / 2 + 0.35 / 10000) ≤ 1.9119 := by linarith
    calc (1 / Real.pi) * ((4.5 - Real.log 2) * Real.log (q : ℝ)) +
          (1.5 * 0.35 + 0.35 / 2 + 0.35 / 10000) * Real.log (q : ℝ)
        = ((1 / Real.pi) * (4.5 - Real.log 2) + (1.5 * 0.35 + 0.35 / 2 + 0.35 / 10000)) * Real.log (q : ℝ) := by ring
      _ ≤ 1.9119 * Real.log (q : ℝ) := mul_le_mul_of_nonneg_right h2 hDq_nn
  have hconst_bnd :
      (1 / Real.pi) * (3 * (Real.log 2 - K) + K * Real.log 2 - (Real.log 2) ^ 2 / 2 + 1.5 * (0.5 - K)) +
      (1.5 * (0.35 * Real.log 2 + 6.5) + 6.5 / 2 + 0.35 * (1 + Real.log 2) / 2 + (6.5 + 0.35 / 3) / 10000) ≤ 11.047 := by
    change 2.8377 ≤ K at hK_lo
    change K ≤ 2.8380 at hK_hi
    have hl2_sq : (0.693147 : ℝ) ^ 2 ≤ (Real.log 2) ^ 2 := by nlinarith only [hl2_lo]
    have hKmul : K * Real.log 2 ≤ 2.8380 * 0.693148 := by nlinarith only [hK_lo, hK_hi, hl2_lo, hl2_hi]
    have hneg_val : 3 * (Real.log 2 - K) + K * Real.log 2 - (Real.log 2) ^ 2 / 2 + 1.5 * (0.5 - K) ≤ -8.213 := by
      linarith only [hl2_lo, hl2_hi, hK_lo, hK_hi, hl2_sq, hKmul]
    have hdiv_pi : (1 / Real.pi) * (3 * (Real.log 2 - K) + K * Real.log 2 - (Real.log 2) ^ 2 / 2 + 1.5 * (0.5 - K)) ≤
        -8.213 / 3.1416 := by
      calc _ ≤ (1 / Real.pi) * (-8.213) := mul_le_mul_of_nonneg_left hneg_val (by positivity)
        _ ≤ (1 / 3.1416) * (-8.213) := by nlinarith only [hinv_pi_lo]
        _ = -8.213 / 3.1416 := by ring
    linarith only [hdiv_pi, hl2_hi]
  linarith only [hp12, hp3, hpart3_div, hpi_alg, hlinU, hlinD, hconst_bnd]

private lemma primitiveCharacter_smooth_bound_10000 (hGRH : GRHHyp) {q d : ℕ} [NeZero q] (hq2 : 2 ≤ q)
    (hqm : q ≤ qmaxNat d) (hqm2 : 2 ≤ qmaxNat d) (hqm_le_d : qmaxNat d ≤ d)
    (χq : DirichletCharacter ℂ q) (hχq : χq.IsPrimitive) {x y δ : ℝ}
    (hx : 340000 ≤ x) (hd_lt : (d : ℝ) < Real.sqrt x)
    (hδ_lo : 2 / Real.sqrt x ≤ δ) (hδ18 : δ ≤ 1 / 18) (hU10k : 10000 ≤ 2 / δ)
    (hy_lo : x * Real.exp (-δ) ≤ y) (hy_hi : y ≤ x * Real.exp δ) :
    ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χq (n : ZMod q)‖ ≤
      Real.sqrt y * (1 + δ ^ 2 / 8) *
        ((1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (q : ℝ) * Real.log (2 / δ)) -
          0.4257 * Real.log (2 / δ) + 1.9119 * Real.log (q : ℝ) + 11.049) +
      ((3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.012 +
        5 * (Real.log x + 2 * δ)) := by
  have hx0 : 0 < x := by linarith only [hx]
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδ_lo
  have hδ12 : δ ≤ 1 / 2 := hδ18.trans (by norm_num)
  have hU36 : 36 ≤ 2 / δ := by linarith only [hU10k]
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_lo
  have hexp_neg : 1 - δ ≤ Real.exp (-δ) := by linarith only [Real.add_one_le_exp (-δ)]
  have hy2 : 2 ≤ y := by
    have : 17 / 18 ≤ Real.exp (-δ) := by linarith only [hexp_neg, hδ18]
    nlinarith only [this, hy_lo, hx]
  let T : ℝ := x ^ 2
  have hT2 : 2 ≤ T := by dsimp [T]; nlinarith only [hx]
  obtain ⟨Z, hZ_mem, hZ_bnd⟩ := smoothed_explicit_sharp hGRH hq2 hqm χq hχq hy2 hδ0 hδ12 hT2
  have hlog_y_ub : Real.log y + δ - 1 / 8 ≤ Real.log x + 2 * δ := by
    have : Real.log y ≤ Real.log x + δ := by
      calc Real.log y ≤ Real.log (x * Real.exp δ) := Real.log_le_log hy_pos hy_hi
        _ = Real.log x + δ := by rw [Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp]
    linarith only [this, hδ0]
  have hlow_ub := zeroSum_bound_8 hqm2
  have hq_le_x : (q : ℝ) ≤ x := by
    have hqd : (q : ℝ) ≤ (d : ℝ) := by exact_mod_cast (hqm.trans hqm_le_d)
    have hsx_le_x : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr ⟨hx0.le, by nlinarith only [hx]⟩
    linarith only [hqd, hd_lt, hsx_le_x]
  have hgm_tail := primitiveCharacter_gm_tail (by omega : 1 ≤ q) hx hq_le_x hδ0 hδ_lo hδ18 hy_pos hy_hi
  let U := 2 / δ
  have hU_le_sx : U ≤ Real.sqrt x := by
    dsimp [U]; rw [div_le_iff₀ hδ0]
    have := (div_le_iff₀ (Real.sqrt_pos.mpr hx0)).mp hδ_lo
    linarith only [this]
  have hUT : U ≤ T := by
    have hsx_le_x : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr ⟨hx0.le, by nlinarith only [hx]⟩
    have hx_le_T : x ≤ T := by dsimp [T]; nlinarith only [hx]
    exact hU_le_sx.trans (hsx_le_x.trans hx_le_T)
  let w : ℂ → ℝ := fun z =>
    ‖((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z‖
  have hre_Z : ∀ ρ ∈ Z, ρ.re = 1 / 2 := fun ρ hρ => by
    rcases (hZ_mem ρ).mp hρ with ⟨h0, h1, _, hzero⟩
    exact zero_re_eq_half hGRH χq hχq h0 h1 hzero
  have hw_eq : ∀ ρ ∈ Z, w ρ =
      Real.sqrt y * ((analyticOrderNatAt χq.LFunction ρ : ℝ) * ‖mellinKernel δ ρ‖ / ‖ρ‖) := by
    intro ρ hρ
    have hyz := norm_cpow_of_re_eq_half hy_pos (hre_Z ρ hρ)
    dsimp [w]; rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast, hyz]; ring
  let w0 : ℂ → ℝ := fun ρ => (analyticOrderNatAt χq.LFunction ρ : ℝ) * ‖mellinKernel δ ρ‖ / ‖ρ‖
  have hw1 : ∀ ρ ∈ Z, |ρ.im| ≤ 2 →
      w0 ρ ≤ (1 + δ ^ 2 / 32) * (2 * (analyticOrderNatAt χq.LFunction ρ : ℝ)) := by
    intro ρ hρ _
    have hre := hre_Z ρ hρ
    have hm := (mellinKernel_bound_half hδ0 hδ12 hre).1
    have hnorm := half_le_norm_of_re_eq_half hre
    have hinv : 1 / ‖ρ‖ ≤ 2 := by rw [div_le_iff₀ (by linarith only [hnorm])]; linarith only [hnorm]
    dsimp [w0]
    calc (analyticOrderNatAt χq.LFunction ρ : ℝ) * ‖mellinKernel δ ρ‖ / ‖ρ‖
        = ‖mellinKernel δ ρ‖ * ((analyticOrderNatAt χq.LFunction ρ : ℝ) * (1 / ‖ρ‖)) := by ring
      _ ≤ (1 + δ ^ 2 / 32) * ((analyticOrderNatAt χq.LFunction ρ : ℝ) * 2) := by gcongr
      _ = (1 + δ ^ 2 / 32) * (2 * (analyticOrderNatAt χq.LFunction ρ : ℝ)) := by ring
  have hw2 : ∀ ρ ∈ Z, 2 < |ρ.im| → |ρ.im| ≤ U →
      w0 ρ ≤ (1 + δ ^ 2 / 32) * ((analyticOrderNatAt χq.LFunction ρ : ℝ) / |ρ.im|) := by
    intro ρ hρ h2 _
    have hre := hre_Z ρ hρ
    have hm := (mellinKernel_bound_half hδ0 hδ12 hre).1
    have hnorm : |ρ.im| ≤ ‖ρ‖ := Complex.abs_im_le_norm ρ
    have hinv : 1 / ‖ρ‖ ≤ 1 / |ρ.im| := one_div_le_one_div_of_le (by linarith only [h2]) hnorm
    dsimp [w0]
    calc (analyticOrderNatAt χq.LFunction ρ : ℝ) * ‖mellinKernel δ ρ‖ / ‖ρ‖
        = ‖mellinKernel δ ρ‖ * ((analyticOrderNatAt χq.LFunction ρ : ℝ) * (1 / ‖ρ‖)) := by ring
      _ ≤ (1 + δ ^ 2 / 32) * ((analyticOrderNatAt χq.LFunction ρ : ℝ) * (1 / |ρ.im|)) := by gcongr
      _ = (1 + δ ^ 2 / 32) * ((analyticOrderNatAt χq.LFunction ρ : ℝ) / |ρ.im|) := by ring
  have hw3 : ∀ ρ ∈ Z, U < |ρ.im| → |ρ.im| ≤ T →
      w0 ρ ≤ (1 + δ ^ 2 / 8) * (U ^ 2 * (analyticOrderNatAt χq.LFunction ρ : ℝ) / |ρ.im| ^ 3) := by
    intro ρ hρ hU' _
    have hre := hre_Z ρ hρ
    have him : 0 < |ρ.im| := by linarith only [hU', hU36]
    have hm := (mellinKernel_bound_half hδ0 hδ12 hre).2 him
    have hnorm : |ρ.im| ≤ ‖ρ‖ := Complex.abs_im_le_norm ρ
    have hUeq : 4 / δ ^ 2 = U ^ 2 := by dsimp [U]; ring
    have h_ub : 4 * (1 + δ ^ 2 / 8) / (δ ^ 2 * ‖ρ‖ ^ 2) ≤ (1 + δ ^ 2 / 8) * U ^ 2 / |ρ.im| ^ 2 := by
      have h1 : 4 * (1 + δ ^ 2 / 8) / (δ ^ 2 * ‖ρ‖ ^ 2) = (1 + δ ^ 2 / 8) * U ^ 2 / ‖ρ‖ ^ 2 := by rw [← hUeq]; ring
      rw [h1]; gcongr
    have hm' : ‖mellinKernel δ ρ‖ ≤ (1 + δ ^ 2 / 8) * U ^ 2 / |ρ.im| ^ 2 := hm.trans h_ub
    have hinv : 1 / ‖ρ‖ ≤ 1 / |ρ.im| := one_div_le_one_div_of_le him hnorm
    dsimp [w0]
    calc (analyticOrderNatAt χq.LFunction ρ : ℝ) * ‖mellinKernel δ ρ‖ / ‖ρ‖
        = ‖mellinKernel δ ρ‖ * (1 / ‖ρ‖) * (analyticOrderNatAt χq.LFunction ρ : ℝ) := by ring
      _ ≤ ((1 + δ ^ 2 / 8) * U ^ 2 / |ρ.im| ^ 2) * (1 / |ρ.im|) * (analyticOrderNatAt χq.LFunction ρ : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hm' hinv (by positivity) (by positivity)) (Nat.cast_nonneg _)
      _ = (1 + δ ^ 2 / 8) * (U ^ 2 * (analyticOrderNatAt χq.LFunction ρ : ℝ) / |ρ.im| ^ 3) := by ring
  have hCmCt : 1 + δ ^ 2 / 32 ≤ 1 + δ ^ 2 / 8 := by linarith only [sq_nonneg δ]
  have hzsum := zero_sum_weight_bound hq2 le_rfl χq hχq (U := U) (T := T)
    (Cm := 1 + δ ^ 2 / 32) (Ct := 1 + δ ^ 2 / 8) (by linarith only [hU36]) hUT (by positivity) hCmCt Z hZ_mem w0 hw1 hw2 hw3
  have hztail_qm := primitiveCharacter_zero_tail (by omega : 1 ≤ qmaxNat d) hqm_le_d hx hd_lt hδ0 hδ_lo
  have hnq_le : nUpper q T ≤ nUpper (qmaxNat d) T := by
    unfold nUpper
    have hq0' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hqmR' : (q : ℝ) ≤ (qmaxNat d : ℝ) := by exact_mod_cast hqm
    have hTpos : 0 < T := by positivity
    have h1 : Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1)) ≤
        Real.log ((qmaxNat d : ℝ) * T / (2 * Real.pi * Real.exp 1)) :=
      Real.log_le_log (by positivity) (by gcongr)
    have h2 : Real.log ((q : ℝ) * T) ≤ Real.log ((qmaxNat d : ℝ) * T) :=
      Real.log_le_log (by positivity) (by gcongr)
    gcongr
  have hztail : U ^ 2 * nUpper q T / T ^ 3 ≤ 0.002 :=
    (show U ^ 2 * nUpper q T / T ^ 3 ≤ U ^ 2 * nUpper (qmaxNat d) T / T ^ 3 by gcongr).trans hztail_qm
  have h12_nn : 0 ≤ zeroSumPart12 q U := zeroSumPart12_nonneg hq2 hU36
  have hzb := zeroSum_bound_10000 hq2 hU10k
  have hzs_ub : (1 + δ ^ 2 / 32) * zeroSumPart12 q U +
      (1 + δ ^ 2 / 8) * (zeroSumPart3 q U + U ^ 2 * nUpper q T / T ^ 3) ≤
      (1 + δ ^ 2 / 8) * ((1 / Real.pi) * ((Real.log U) ^ 2 / 2 + Real.log (q : ℝ) * Real.log U) -
        0.4257 * Real.log U + 1.9119 * Real.log (q : ℝ) + 11.049) := by
    have h1 : (1 + δ ^ 2 / 32) * zeroSumPart12 q U ≤ (1 + δ ^ 2 / 8) * zeroSumPart12 q U :=
      mul_le_mul_of_nonneg_right hCmCt h12_nn
    have h2 : (1 + δ ^ 2 / 8) * (zeroSumPart3 q U + U ^ 2 * nUpper q T / T ^ 3) ≤
        (1 + δ ^ 2 / 8) * (zeroSumPart3 q U + 0.002) := by
      gcongr
    calc (1 + δ ^ 2 / 32) * zeroSumPart12 q U + (1 + δ ^ 2 / 8) * (zeroSumPart3 q U + U ^ 2 * nUpper q T / T ^ 3)
        ≤ (1 + δ ^ 2 / 8) * (zeroSumPart12 q U + zeroSumPart3 q U + 0.002) := by linarith only [h1, h2]
      _ ≤ (1 + δ ^ 2 / 8) * ((1 / Real.pi) * ((Real.log U) ^ 2 / 2 + Real.log (q : ℝ) * Real.log U) -
            0.4257 * Real.log U + 1.9119 * Real.log (q : ℝ) + 11.049) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith only [hzb]
  have hzero_le : ‖∑ z ∈ Z, ((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z‖ ≤
      Real.sqrt y * (1 + δ ^ 2 / 8) *
        ((1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (q : ℝ) * Real.log (2 / δ)) -
          0.4257 * Real.log (2 / δ) + 1.9119 * Real.log (q : ℝ) + 11.049) := by
    calc ‖∑ z ∈ Z, ((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z‖
        ≤ ∑ z ∈ Z, w z := norm_sum_le _ _
      _ = Real.sqrt y * ∑ z ∈ Z, w0 z := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ρ hρ => hw_eq ρ hρ
      _ ≤ Real.sqrt y * ((1 + δ ^ 2 / 32) * zeroSumPart12 q U +
            (1 + δ ^ 2 / 8) * (zeroSumPart3 q U + U ^ 2 * nUpper q T / T ^ 3)) :=
          mul_le_mul_of_nonneg_left hzsum (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt y * ((1 + δ ^ 2 / 8) * ((1 / Real.pi) * ((Real.log U) ^ 2 / 2 + Real.log (q : ℝ) * Real.log U) -
            0.4257 * Real.log U + 1.9119 * Real.log (q : ℝ) + 11.049)) :=
          mul_le_mul_of_nonneg_left hzs_ub (Real.sqrt_nonneg _)
      _ = _ := by ring
  let S_prim := ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
    ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χq (n : ZMod q)
  let Zs := ∑ z ∈ Z, ((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z
  calc ‖S_prim‖
      = ‖(S_prim + Zs) - Zs‖ := by congr 1; ring
    _ ≤ ‖S_prim + Zs‖ + ‖Zs‖ := norm_sub_le _ _
    _ ≤ (0.002 + ((3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.01 + 5 * (Real.log x + 2 * δ))) +
          Real.sqrt y * (1 + δ ^ 2 / 8) *
            ((1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (q : ℝ) * Real.log (2 / δ)) -
              0.4257 * Real.log (2 / δ) + 1.9119 * Real.log (q : ℝ) + 11.049) := by
        have h2 : ‖S_prim + Zs‖ ≤ 0.002 + ((3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) +
            0.01 + 5 * (Real.log x + 2 * δ)) := by
          linarith only [hZ_bnd, hgm_tail, hlow_ub, hlog_y_ub]
        linarith only [h2, hzero_le]
    _ = _ := by ring

private lemma nonprincipal_smooth_bound_10000 (hGRH : GRHHyp) {d : ℕ} [NeZero d] (hd : 3 ≤ d)
    (χ : DirichletCharacter ℂ d) (hχ1 : χ ≠ 1) {x y δ : ℝ}
    (hx : 340000 ≤ x) (hd_lt : (d : ℝ) < Real.sqrt x)
    (hδ_lo : 2 / Real.sqrt x ≤ δ) (hδ18 : δ ≤ 1 / 18) (hU10k : 10000 ≤ 2 / δ)
    (hy_lo : x * Real.exp (-δ) ≤ y) (hy_hi : y ≤ x * Real.exp δ) :
    ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)‖ ≤
      Real.sqrt y * (1 + δ ^ 2 / 8) *
        (((1 / Real.pi) * Real.log (2 / δ) + 1.9119) * Real.log (χ.conductor : ℝ) +
          ((1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2) - 0.4257 * Real.log (2 / δ) + 11.049)) +
      ((3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.012 +
        5 * (Real.log x + 2 * δ) + (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ)) := by
  have hx0 : 0 < x := by linarith
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδ_lo
  have hexp_neg : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
  have hy2 : 2 ≤ y := by
    have : 17 / 18 ≤ Real.exp (-δ) := by linarith
    nlinarith
  set q := χ.conductor
  have hq2 : 2 ≤ q := two_le_conductor_of_ne_one χ hχ1
  have : NeZero q := ⟨by omega⟩
  have hqm : q ≤ qmaxNat d := conductor_le_qmaxNat hd χ
  have hqm2 : 2 ≤ qmaxNat d := hq2.trans hqm
  have hqm_le_d : qmaxNat d ≤ d := by
    unfold qmaxNat
    split_ifs <;> omega
  let χq := χ.primitiveCharacter
  have hχq : χq.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hagree : ∀ n : ℕ, Nat.Coprime n d → χ (n : ZMod d) = χq (n : ZMod q) := fun n hn => by
    dsimp [χq]; simpa using (χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime).symm
  have heuler := smoothed_euler_loss χ χq hagree hy2 hδ0
  have heuler_ub : (d.primeFactors.card : ℝ) * Real.log (Real.exp δ * y) ≤
      (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ) := by
    have hcard := card_primeFactors_le_log_div_log2 d (by omega)
    have hlog_y : Real.log (Real.exp δ * y) ≤ Real.log x + 2 * δ := by
      have hle : Real.exp δ * y ≤ x * Real.exp (2 * δ) := by
        calc Real.exp δ * y ≤ Real.exp δ * (x * Real.exp δ) := mul_le_mul_of_nonneg_left hy_hi (Real.exp_pos _).le
          _ = x * (Real.exp δ * Real.exp δ) := by ring
          _ = x * Real.exp (2 * δ) := by rw [← Real.exp_add, two_mul]
      calc Real.log (Real.exp δ * y) ≤ Real.log (x * Real.exp (2 * δ)) := Real.log_le_log (by positivity) hle
        _ = Real.log x + 2 * δ := by rw [Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp]
    have hlog_nn : 0 ≤ Real.log (Real.exp δ * y) := Real.log_nonneg (by
      have : 1 ≤ Real.exp δ := Real.one_le_exp hδ0.le
      nlinarith)
    exact mul_le_mul hcard hlog_y hlog_nn (div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d)))
      (Real.log_pos (by norm_num)).le)
  have hprim := primitiveCharacter_smooth_bound_10000 hGRH hq2 hqm hqm2 hqm_le_d χq hχq hx hd_lt hδ_lo hδ18 hU10k hy_lo hy_hi
  let S_χ := ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)
  let S_prim := ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χq (n : ZMod q)
  have htri : ‖S_χ‖ ≤ ‖S_χ - S_prim‖ + ‖S_prim‖ := by
    calc ‖S_χ‖ = ‖(S_χ - S_prim) + S_prim‖ := by ring_nf
      _ ≤ ‖S_χ - S_prim‖ + ‖S_prim‖ := norm_add_le _ _
  have h1 : ‖S_χ - S_prim‖ ≤ (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ) := heuler.trans heuler_ub
  have hring :
      (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (q : ℝ) * Real.log (2 / δ)) -
        0.4257 * Real.log (2 / δ) + 1.9119 * Real.log (q : ℝ) + 11.049 =
      ((1 / Real.pi) * Real.log (2 / δ) + 1.9119) * Real.log (q : ℝ) +
        ((1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2) - 0.4257 * Real.log (2 / δ) + 11.049) := by ring
  rw [hring] at hprim
  linarith only [htri, h1, hprim]

theorem lower_of_conductor (hGRH : GRHHyp) {d a : ℕ} (hd : 3 ≤ d) (ha : Nat.Coprime a d)
    {x c D_hi : ℝ} (hx : 25000000000000 ≤ x) (hd_lt : (d : ℝ) < Real.sqrt x)
    (hc_lo : 2 ≤ c) (hc_hi : c ≤ 200) (hD_nn : 0 ≤ D_hi)
    (hD_avg : ∀ [NeZero d],
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
        Real.log (χ.conductor : ℝ) ≤ ((d.totient : ℝ) - 1) * D_hi) :
    let δ : ℝ := c / Real.sqrt x
    let p123 : ℝ := (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + D_hi * Real.log (2 / δ)) -
      0.4257 * Real.log (2 / δ) + 1.9119 * D_hi + 11.049
    let extra : ℝ := (3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.012 +
      5 * (Real.log x + 2 * δ) + (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ)
    let φ : ℝ := (d.totient : ℝ)
    let err_lo : ℝ := ((φ - 1) / φ) * ((1 + δ ^ 2 / 8) * p123 + extra / Real.sqrt x) +
      (1 / φ) * (Real.log x) ^ 2 / (8 * Real.pi) +
      (1 / φ) * (Real.log (d : ℝ) / Real.log 2) * Real.log x / Real.sqrt x +
      c / φ
    x / φ - psiAP x d a ≤ Real.sqrt x * err_lo := by
  have : NeZero d := ⟨by omega⟩
  intro δ p123 extra φ err_lo
  have hx340 : 340000 ≤ x := by linarith only [hx]
  have hx0 : 0 < x := by linarith only [hx]
  have hsx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsx_ge : (5000000 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith only [hx])
  have hφ2 : (2 : ℝ) ≤ φ := by dsimp [φ]; exact_mod_cast totient_ge_two_of_three_le hd
  have hφpos : 0 < φ := by linarith only [hφ2]
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ_lo : 2 / Real.sqrt x ≤ δ := by dsimp [δ]; gcongr
  have hδ_ub : δ ≤ 200 / 5000000 := by
    dsimp [δ]
    calc c / Real.sqrt x ≤ 200 / Real.sqrt x := by gcongr
      _ ≤ 200 / 5000000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsx_ge
  have hδ18 : δ ≤ 1 / 18 := hδ_ub.trans (by norm_num)
  have hU10k : 10000 ≤ 2 / δ := by rw [le_div_iff₀ hδ0]; linarith only [hδ_ub]
  have hsw_lo := (smoothPhi_ap_sandwich (by linarith only [hx] : 2 ≤ x) hδ0 d a).1
  obtain ⟨y, hy_def⟩ : ∃ y : ℝ, y = x * Real.exp (-δ) := ⟨_, rfl⟩
  have hy_pos : 0 < y := by rw [hy_def]; positivity
  have hyl : x * Real.exp (-δ) ≤ y := hy_def.symm.le
  have hyh : y ≤ x * Real.exp δ := by rw [hy_def]; gcongr; linarith only [hδ0]
  have hsy_sq : Real.sqrt y = Real.sqrt x * Real.exp (-δ / 2) := by
    rw [hy_def, Real.sqrt_mul hx0.le]
    congr 1
    refine (Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le).mpr ?_
    rw [← Real.exp_add]; ring_nf
  have hsy_le : Real.sqrt y ≤ Real.sqrt x := by
    rw [hsy_sq]
    exact mul_le_of_le_one_right hsx_pos.le (Real.exp_le_one_iff.mpr (by linarith only [hδ0]))
  have hcards : ((Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1)).card : ℝ) = φ - 1 := by
    classical
    have hc1 := Finset.card_filter_add_card_filter_not (fun χ : DirichletCharacter ℂ d => χ ≠ 1) (s := Finset.univ)
    have heq1 : (Finset.univ.filter (fun χ : DirichletCharacter ℂ d => ¬ χ ≠ 1)) = {1} := by ext χ; simp
    rw [heq1, Finset.card_singleton] at hc1
    have hcard_univ : (Finset.univ : Finset (DirichletCharacter ℂ d)).card = d.totient := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    have hsub : ((Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1)).card : ℕ) + 1 = d.totient := by omega
    have hsubR : ((Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1)).card : ℝ) + 1 = φ := by
      dsimp [φ]; exact_mod_cast hsub
    linarith only [hsubR]
  let S_ap := ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
    if Nat.ModEq d n a then ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) else (0 : ℝ)
  let S_princ := (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
    ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) *
      (1 : DirichletCharacter ℂ d) (n : ZMod d)).re
  have horth := smooth_orthogonality (d := d) ha y δ
  have hS_ap_re : (φ * S_ap : ℝ) = ((d.totient : ℂ) *
      (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        if Nat.ModEq d n a then
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ)
        else 0)).re := by
    rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, Complex.re_sum]
    congr 1; refine Finset.sum_congr rfl fun n _ => ?_; split_ifs <;> simp
  have hsplit_char :
      ∑ χ : DirichletCharacter ℂ d, χ (a : ZMod d)⁻¹ *
        ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d) =
      (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) *
          (1 : DirichletCharacter ℂ d) (n : ZMod d)) +
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1), χ (a : ZMod d)⁻¹ *
        ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d) := by
    classical
    have ha1 : (1 : DirichletCharacter ℂ d) (a : ZMod d)⁻¹ = 1 := by
      have hu : IsUnit (a : ZMod d)⁻¹ := by
        obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime a d).mpr ha
        rw [← hu, ZMod.inv_coe_unit]; exact (u⁻¹).isUnit
      exact MulChar.one_apply hu
    have h1 := Finset.add_sum_erase Finset.univ (fun χ : DirichletCharacter ℂ d => χ (a : ZMod d)⁻¹ *
      ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d))
      (Finset.mem_univ 1)
    have heq_f : Finset.univ.erase (1 : DirichletCharacter ℂ d) =
        Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1) := by ext χ; simp
    rw [← h1, ha1, one_mul, heq_f]
  have hdiff_eq : S_princ - φ * S_ap =
      -(∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1), χ (a : ZMod d)⁻¹ *
        ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)).re := by
    rw [hS_ap_re, horth, hsplit_char, Complex.add_re]; dsimp [S_princ]; ring
  have hlogU_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by linarith only [hU10k])
  have hcoeff_nn : 0 ≤ Real.sqrt y * (1 + δ ^ 2 / 8) * ((1 / Real.pi) * Real.log (2 / δ) + 1.9119) := by
    positivity
  let K0 : ℝ := Real.sqrt y * (1 + δ ^ 2 / 8) *
    ((1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2) - 0.4257 * Real.log (2 / δ) + 11.049) + extra
  let K1 : ℝ := Real.sqrt y * (1 + δ ^ 2 / 8) * ((1 / Real.pi) * Real.log (2 / δ) + 1.9119)
  have ho : S_princ - φ * S_ap ≤ (φ - 1) * (Real.sqrt y * (1 + δ ^ 2 / 8) * p123 + extra) := by
    rw [hdiff_eq]
    calc -(∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1), χ (a : ZMod d)⁻¹ *
          ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
            ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)).re
        ≤ |(∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1), χ (a : ZMod d)⁻¹ *
            ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
              ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)).re| :=
          neg_le_abs _
      _ ≤ ‖∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1), χ (a : ZMod d)⁻¹ *
            ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
              ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)‖ :=
          Complex.abs_re_le_norm _
      _ ≤ ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
            ‖χ (a : ZMod d)⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
              ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
            (K1 * Real.log (χ.conductor : ℝ) + K0) := by
          refine Finset.sum_le_sum fun χ hχ => ?_
          have hχ1 : χ ≠ 1 := (Finset.mem_filter.mp hχ).2
          rw [norm_mul]
          have h1 : ‖χ (a : ZMod d)⁻¹‖ *
              ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
                ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)‖ ≤
              ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
                ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)‖ :=
            mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one (a : ZMod d)⁻¹)
          have h2 := nonprincipal_smooth_bound_10000 hGRH hd χ hχ1 hx340 hd_lt hδ_lo hδ18 hU10k hyl hyh
          exact h1.trans (h2.trans_eq (by dsimp [K0, K1]; ring))
      _ = K1 * (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
            Real.log (χ.conductor : ℝ)) + (φ - 1) * K0 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hcards]
      _ ≤ K1 * ((φ - 1) * D_hi) + (φ - 1) * K0 :=
          (add_le_add (mul_le_mul_of_nonneg_left hD_avg hcoeff_nn) le_rfl)
      _ = (φ - 1) * (Real.sqrt y * (1 + δ ^ 2 / 8) * p123 + extra) := by
          dsimp [K0, K1, p123]; ring
  have hp123_nn : 0 ≤ p123 := by
    dsimp [p123]
    have hpi4 : Real.pi ≤ 4 := Real.pi_lt_d4.le.trans (by norm_num)
    have hinv4 : (1 / 4 : ℝ) ≤ 1 / Real.pi := one_div_le_one_div_of_le Real.pi_pos hpi4
    have hquad : (Real.log (2 / δ)) ^ 2 / 8 ≤
        (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + D_hi * Real.log (2 / δ)) := by
      have h1 : (Real.log (2 / δ)) ^ 2 / 2 ≤ (Real.log (2 / δ)) ^ 2 / 2 + D_hi * Real.log (2 / δ) := by
        linarith only [mul_nonneg hD_nn hlogU_nn]
      calc (Real.log (2 / δ)) ^ 2 / 8 = (1 / 4 : ℝ) * ((Real.log (2 / δ)) ^ 2 / 2) := by ring
        _ ≤ (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + D_hi * Real.log (2 / δ)) :=
            mul_le_mul hinv4 h1 (by positivity) (by positivity)
    have hsq : 0 ≤ (Real.log (2 / δ) - 1.7028) ^ 2 := sq_nonneg _
    nlinarith only [hquad, hsq, hD_nn]
  have hnonp_le : Real.sqrt y * (1 + δ ^ 2 / 8) * p123 ≤ Real.sqrt x * (1 + δ ^ 2 / 8) * p123 := by
    have hfac_nn : 0 ≤ (1 + δ ^ 2 / 8) * p123 := mul_nonneg (by positivity) hp123_nn
    calc Real.sqrt y * (1 + δ ^ 2 / 8) * p123 = Real.sqrt y * ((1 + δ ^ 2 / 8) * p123) := by ring
      _ ≤ Real.sqrt x * ((1 + δ ^ 2 / 8) * p123) := mul_le_mul_of_nonneg_right hsy_le hfac_nn
      _ = Real.sqrt x * (1 + δ ^ 2 / 8) * p123 := by ring
  have hylo : 73.2 ≤ y * Real.exp (-δ) := by
    have heq : y * Real.exp (-δ) = x * Real.exp (-2 * δ) := by
      rw [hy_def, mul_assoc, ← Real.exp_add]; ring_nf
    have h1 : 1 - 2 * δ ≤ Real.exp (-2 * δ) := by linarith only [Real.add_one_le_exp (-2 * δ)]
    rw [heq]; nlinarith only [h1, hδ0, hδ18, hx]
  have hprinc := (smooth_principal_avg_bounds hGRH hd hylo hδ0).1
  have hyexp_x : y * Real.exp δ = x := by
    rw [hy_def, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hlog_ey : Real.log (Real.exp δ * y) = Real.log x := by rw [mul_comm, hyexp_x]
  conv at hprinc => lhs; rw [hyexp_x, hlog_ey]
  have hsinh1 : 1 ≤ ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 := by
    have heq : (Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ =
        (Real.exp (δ / 2) - Real.exp (-(δ / 2))) / (2 * (δ / 2)) := by ring
    rw [heq]; exact sinh_div_sq_ge_one (by positivity)
  have hmain_lo : y ≤ y * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 :=
    le_mul_of_one_le_right hy_pos.le hsinh1
  have hx_sub_y : x - y ≤ Real.sqrt x * c := by
    have h1 : 1 - Real.exp (-δ) ≤ δ := one_sub_exp_neg_le_of_nonneg
    calc x - y = x * (1 - Real.exp (-δ)) := by rw [hy_def]; ring
      _ ≤ x * δ := mul_le_mul_of_nonneg_left h1 hx0.le
      _ = (Real.sqrt x * Real.sqrt x) * (c / Real.sqrt x) := by rw [Real.mul_self_sqrt hx0.le]
      _ = Real.sqrt x * c := by field_simp [hsx_pos.ne']
  have hcard_le : (d.primeFactors.card : ℝ) * Real.log x ≤ (Real.log (d : ℝ) / Real.log 2) * Real.log x :=
    mul_le_mul_of_nonneg_right (card_primeFactors_le_log_div_log2 d (by omega))
      (Real.log_nonneg (by linarith only [hx]))
  have hsw' : S_ap ≤ psiAP x d a := by
    simpa only [S_ap, ← hy_def] using hsw_lo
  have hnonp_mul : (φ - 1) * (Real.sqrt y * (1 + δ ^ 2 / 8) * p123 + extra) ≤
      (φ - 1) * (Real.sqrt x * (1 + δ ^ 2 / 8) * p123 + extra) :=
    mul_le_mul_of_nonneg_left (by linarith only [hnonp_le]) (by linarith only [hφ2])
  have h1 : x - φ * psiAP x d a ≤
      Real.sqrt x * c +
      Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) +
      (Real.log (d : ℝ) / Real.log 2) * Real.log x +
      (φ - 1) * (Real.sqrt x * (1 + δ ^ 2 / 8) * p123 + extra) := by
    have hmul_phi := mul_le_mul_of_nonneg_left hsw' hφpos.le
    linarith only [hmul_phi, ho, hnonp_mul, hprinc, hmain_lo, hx_sub_y, hcard_le]
  have halg : Real.sqrt x * err_lo * φ =
      (φ - 1) * (Real.sqrt x * (1 + δ ^ 2 / 8) * p123 + extra) +
      Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) +
      (Real.log (d : ℝ) / Real.log 2) * Real.log x +
      Real.sqrt x * c := by
    dsimp [err_lo]; field_simp [hφpos.ne', hsx_pos.ne']
  have hsub_eq : x / φ - psiAP x d a = (x - φ * psiAP x d a) / φ := by
    field_simp [hφpos.ne']
  rw [hsub_eq, div_le_iff₀ hφpos]
  linarith only [h1, halg]

end Ap105Lower

noncomputable section

namespace Ap105Upper

open Real Complex Finset ArithmeticFunction
open Conjectures.Goldbach.GmUnsmoothPsiApAux

private lemma sum_range_modEq_eq_psiAP (n d a : ℕ) :
    (∑ k ∈ (Finset.range (n + 1)).filter (fun k => Nat.ModEq d k a),
      ArithmeticFunction.vonMangoldt k) = psiAP (n : ℝ) d a := by
  unfold psiAP
  rw [Nat.floor_natCast]
  have hsub : (Finset.Icc 1 n).filter (fun k => Nat.ModEq d k a) ⊆
      (Finset.range (n + 1)).filter (fun k => Nat.ModEq d k a) := by
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hmem, hmod⟩
    rcases Finset.mem_Icc.mp hmem with ⟨_, hle⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hmod⟩
  symm
  refine Finset.sum_subset hsub ?_
  intro k hk hnot
  rcases Finset.mem_filter.mp hk with ⟨hmem, hmod⟩
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem)
  have hk0 : k = 0 := by
    by_contra hne
    have h1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hne
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, hle⟩, hmod⟩)
  subst hk0
  simp
private lemma zeroSum_bound_10000 {q : ℕ} (hq2 : 2 ≤ q) {U : ℝ} (hU : 10000 ≤ U) :
    zeroSumPart12 q U + zeroSumPart3 q U ≤
      (1 / Real.pi) * ((Real.log U) ^ 2 / 2 + Real.log (q : ℝ) * Real.log U) -
        0.425 * Real.log U + 1.913 * Real.log (q : ℝ) + 11.050 := by
  have hpi_lo : (3.1415 : ℝ) ≤ Real.pi := Real.pi_gt_d4.le
  have hpi_hi : Real.pi ≤ (3.1416 : ℝ) := Real.pi_lt_d4.le
  have hinv_pi_lo : 1 / (3.1416 : ℝ) ≤ 1 / Real.pi := one_div_le_one_div_of_le Real.pi_pos hpi_hi
  have hinv_pi_hi : 1 / Real.pi ≤ 1 / (3.1415 : ℝ) := one_div_le_one_div_of_le (by norm_num) hpi_lo
  have hl2_lo : (0.693147 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 ≤ (0.693148 : ℝ) := by linarith [Real.log_two_lt_d9]
  obtain ⟨hK_lo, hK_hi⟩ := log_two_pi_e_bounds
  set K := Real.log (2 * Real.pi * Real.exp 1)
  have hU_pos : 0 < U := by linarith only [hU]
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hDq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hlogU_nn : 0 ≤ Real.log U := Real.log_nonneg (by linarith only [hU])
  have hdiv_10000 : ∀ a : ℝ, 0 ≤ a → a / U ≤ a / 10000 := fun a ha =>
    div_le_div_of_nonneg_left ha (by norm_num) hU
  have hlog_div1 : Real.log ((q : ℝ) * 2 / (2 * Real.pi * Real.exp 1)) =
      Real.log (q : ℝ) + Real.log 2 - K := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul hq0.ne' (by norm_num)]
  have hlog_div2 : Real.log ((q : ℝ) / (2 * Real.pi * Real.exp 1)) = Real.log (q : ℝ) - K :=
    Real.log_div hq0.ne' (by positivity)
  have hlog_mul2 : Real.log ((q : ℝ) * 2) = Real.log (q : ℝ) + Real.log 2 :=
    Real.log_mul hq0.ne' (by norm_num)
  have hp12 : zeroSumPart12 q U =
      1.5 * ((2 / Real.pi) * (Real.log (q : ℝ) + Real.log 2 - K) + 0.35 * (Real.log (q : ℝ) + Real.log 2) + 6.5) +
      (1 / Real.pi) * ((Real.log (q : ℝ) - K) * (Real.log U - Real.log 2) + ((Real.log U) ^ 2 - (Real.log 2) ^ 2) / 2) +
      (0.35 * Real.log (q : ℝ) + 6.5) / 2 + 0.35 * (1 + Real.log 2) / 2 := by
    unfold zeroSumPart12 nUpper
    rw [hlog_div1, hlog_div2, hlog_mul2]
  have hp3 : zeroSumPart3 q U =
      (3 / (2 * Real.pi)) * (Real.log (q : ℝ) - K + Real.log U + 1 / 2) +
      (0.35 * Real.log (q : ℝ) + 6.5 + 0.35 * (Real.log U + 1 / 3)) / U := by
    unfold zeroSumPart3
    rw [hlog_div2]
  have hpart3_div : (0.35 * Real.log (q : ℝ) + 6.5 + 0.35 * (Real.log U + 1 / 3)) / U ≤
      (0.35 * Real.log (q : ℝ) + 6.5 + 0.35 / 3) / 10000 + (0.35 / 10000) * Real.log U := by
    have ha : 0 ≤ 0.35 * Real.log (q : ℝ) + 6.5 + 0.35 / 3 := by linarith only [hDq_nn]
    have hb : 0 ≤ 0.35 * Real.log U := by linarith only [hlogU_nn]
    calc (0.35 * Real.log (q : ℝ) + 6.5 + 0.35 * (Real.log U + 1 / 3)) / U
        = (0.35 * Real.log (q : ℝ) + 6.5 + 0.35 / 3) / U + (0.35 * Real.log U) / U := by ring
      _ ≤ (0.35 * Real.log (q : ℝ) + 6.5 + 0.35 / 3) / 10000 + (0.35 * Real.log U) / 10000 :=
          (add_le_add (hdiv_10000 _ ha) (hdiv_10000 _ hb))
      _ = _ := by ring
  have hpi_alg :
      1.5 * ((2 / Real.pi) * (Real.log (q : ℝ) + Real.log 2 - K)) +
      (1 / Real.pi) * ((Real.log (q : ℝ) - K) * (Real.log U - Real.log 2) + ((Real.log U) ^ 2 - (Real.log 2) ^ 2) / 2) +
      (3 / (2 * Real.pi)) * (Real.log (q : ℝ) - K + Real.log U + 1 / 2) =
      (1 / Real.pi) * ((Real.log U) ^ 2 / 2 + Real.log (q : ℝ) * Real.log U) +
        (1 / Real.pi) * (-(K - 1.5) * Real.log U) +
        (1 / Real.pi) * ((4.5 - Real.log 2) * Real.log (q : ℝ)) +
        (1 / Real.pi) * (3 * (Real.log 2 - K) + K * Real.log 2 - (Real.log 2) ^ 2 / 2 + 1.5 * (0.5 - K)) := by
    ring
  have hlinU : (1 / Real.pi) * (-(K - 1.5) * Real.log U) + (0.35 / 10000) * Real.log U ≤ -0.425 * Real.log U := by
    have hK15 : 1.3377 ≤ K - 1.5 := by change 2.8377 ≤ K at hK_lo; linarith only [hK_lo]
    have h1 : (1.3377 : ℝ) / 3.1416 ≤ (K - 1.5) / Real.pi := by
      calc (1.3377 : ℝ) / 3.1416 ≤ (K - 1.5) / 3.1416 := by gcongr
        _ ≤ (K - 1.5) / Real.pi := div_le_div_of_nonneg_left (by linarith only [hK15]) Real.pi_pos hpi_hi
    have h2 : (1 / Real.pi) * (-(K - 1.5)) + 0.35 / 10000 ≤ -0.425 := by
      have : (K - 1.5) / Real.pi = (1 / Real.pi) * (K - 1.5) := by ring
      linarith only [h1, this]
    calc (1 / Real.pi) * (-(K - 1.5) * Real.log U) + (0.35 / 10000) * Real.log U
        = ((1 / Real.pi) * (-(K - 1.5)) + 0.35 / 10000) * Real.log U := by ring
      _ ≤ -0.425 * Real.log U := mul_le_mul_of_nonneg_right h2 hlogU_nn
  have hlinD : (1 / Real.pi) * ((4.5 - Real.log 2) * Real.log (q : ℝ)) +
      (1.5 * 0.35 + 0.35 / 2 + 0.35 / 10000) * Real.log (q : ℝ) ≤ 1.913 * Real.log (q : ℝ) := by
    have hnum : 4.5 - Real.log 2 ≤ 4.5 - 0.693147 := by linarith only [hl2_lo]
    have h1 : (1 / Real.pi) * (4.5 - Real.log 2) ≤ (4.5 - 0.693147) / 3.1415 := by
      calc (1 / Real.pi) * (4.5 - Real.log 2) ≤ (1 / Real.pi) * (4.5 - 0.693147) :=
            mul_le_mul_of_nonneg_left hnum (by positivity)
        _ ≤ (1 / 3.1415) * (4.5 - 0.693147) := mul_le_mul_of_nonneg_right hinv_pi_hi (by norm_num)
        _ = (4.5 - 0.693147) / 3.1415 := by ring
    have h2 : (1 / Real.pi) * (4.5 - Real.log 2) + (1.5 * 0.35 + 0.35 / 2 + 0.35 / 10000) ≤ 1.913 := by
      linarith only [h1]
    calc (1 / Real.pi) * ((4.5 - Real.log 2) * Real.log (q : ℝ)) +
          (1.5 * 0.35 + 0.35 / 2 + 0.35 / 10000) * Real.log (q : ℝ)
        = ((1 / Real.pi) * (4.5 - Real.log 2) + (1.5 * 0.35 + 0.35 / 2 + 0.35 / 10000)) * Real.log (q : ℝ) := by ring
      _ ≤ 1.913 * Real.log (q : ℝ) := mul_le_mul_of_nonneg_right h2 hDq_nn
  have hconst_bnd :
      (1 / Real.pi) * (3 * (Real.log 2 - K) + K * Real.log 2 - (Real.log 2) ^ 2 / 2 + 1.5 * (0.5 - K)) +
      (1.5 * (0.35 * Real.log 2 + 6.5) + 6.5 / 2 + 0.35 * (1 + Real.log 2) / 2 + (6.5 + 0.35 / 3) / 10000) ≤ 11.050 := by
    change 2.8377 ≤ K at hK_lo
    change K ≤ 2.8380 at hK_hi
    have hl2_sq : (0.693147 : ℝ) ^ 2 ≤ (Real.log 2) ^ 2 := by nlinarith only [hl2_lo]
    have hKmul : K * Real.log 2 ≤ 2.8380 * 0.693148 := by nlinarith only [hK_lo, hK_hi, hl2_lo, hl2_hi]
    have hneg_val : 3 * (Real.log 2 - K) + K * Real.log 2 - (Real.log 2) ^ 2 / 2 + 1.5 * (0.5 - K) ≤ -8.213 := by
      linarith only [hl2_lo, hl2_hi, hK_lo, hK_hi, hl2_sq, hKmul]
    have hdiv_pi : (1 / Real.pi) * (3 * (Real.log 2 - K) + K * Real.log 2 - (Real.log 2) ^ 2 / 2 + 1.5 * (0.5 - K)) ≤
        -8.213 / 3.1416 := by
      calc _ ≤ (1 / Real.pi) * (-8.213) := mul_le_mul_of_nonneg_left hneg_val (by positivity)
        _ ≤ (1 / 3.1416) * (-8.213) := by nlinarith only [hinv_pi_lo]
        _ = -8.213 / 3.1416 := by ring
    linarith only [hdiv_pi, hl2_hi]
  linarith only [hp12, hp3, hpart3_div, hpi_alg, hlinU, hlinD, hconst_bnd]

private lemma nonprincipal_smooth_bound_q (hGRH : GRHHyp) {d : ℕ} [NeZero d] (hd : 3 ≤ d)
    (χ : DirichletCharacter ℂ d) (hχ1 : χ ≠ 1) {x y δ : ℝ}
    (hx : 340000 ≤ x) (hd_lt : (d : ℝ) < Real.sqrt x)
    (hδ_lo : 2 / Real.sqrt x ≤ δ) (hδ18 : δ ≤ 1 / 18) (hU10000 : 10000 ≤ 2 / δ)
    (hy_lo : x * Real.exp (-δ) ≤ y) (hy_hi : y ≤ x * Real.exp δ) :
    ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)‖ ≤
      Real.sqrt y * (1 + δ ^ 2 / 8) *
        ((1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (χ.conductor : ℝ) * Real.log (2 / δ)) -
          0.425 * Real.log (2 / δ) + 1.913 * Real.log (χ.conductor : ℝ) + 11.052) +
      ((3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.012 +
        5 * (Real.log x + 2 * δ) + (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ)) := by
  have hx0 : 0 < x := by linarith only [hx]
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδ_lo
  have hδ12 : δ ≤ 1 / 2 := hδ18.trans (by norm_num)
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_lo
  have hexp_neg : 1 - δ ≤ Real.exp (-δ) := by linarith only [Real.add_one_le_exp (-δ)]
  have hy2 : 2 ≤ y := by
    have : 17 / 18 ≤ Real.exp (-δ) := by linarith only [hexp_neg, hδ18]
    nlinarith only [this, hy_lo, hx]
  set q := χ.conductor
  have hq2 : 2 ≤ q := two_le_conductor_of_ne_one χ hχ1
  have : NeZero q := ⟨by omega⟩
  have hqm : q ≤ qmaxNat d := conductor_le_qmaxNat hd χ
  have hqm2 : 2 ≤ qmaxNat d := hq2.trans hqm
  have hqm_le_d : qmaxNat d ≤ d := by
    unfold qmaxNat
    split_ifs <;> omega
  let χq := χ.primitiveCharacter
  have hχq : χq.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hagree : ∀ n : ℕ, Nat.Coprime n d → χ (n : ZMod d) = χq (n : ZMod q) := fun n hn => by
    dsimp [χq]; simpa using (χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime).symm
  have heuler := smoothed_euler_loss χ χq hagree hy2 hδ0
  have heuler_ub : (d.primeFactors.card : ℝ) * Real.log (Real.exp δ * y) ≤
      (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ) := by
    have hcard := card_primeFactors_le_log_div_log2 d (by omega)
    have hlog_y : Real.log (Real.exp δ * y) ≤ Real.log x + 2 * δ := by
      have hle : Real.exp δ * y ≤ x * Real.exp (2 * δ) := by
        calc Real.exp δ * y ≤ Real.exp δ * (x * Real.exp δ) := mul_le_mul_of_nonneg_left hy_hi (Real.exp_pos _).le
          _ = x * (Real.exp δ * Real.exp δ) := by ring
          _ = x * Real.exp (2 * δ) := by rw [← Real.exp_add, two_mul]
      calc Real.log (Real.exp δ * y) ≤ Real.log (x * Real.exp (2 * δ)) := Real.log_le_log (by positivity) hle
        _ = Real.log x + 2 * δ := by rw [Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp]
    have hlog_nn : 0 ≤ Real.log (Real.exp δ * y) := Real.log_nonneg (by
      have : 1 ≤ Real.exp δ := Real.one_le_exp hδ0.le
      nlinarith only [this, hy2])
    exact mul_le_mul hcard hlog_y hlog_nn (div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d)))
      (Real.log_pos (by norm_num)).le)
  let T : ℝ := x ^ 2
  have hT2 : 2 ≤ T := by dsimp [T]; nlinarith only [hx]
  obtain ⟨Z, hZ_mem, hZ_bnd⟩ := smoothed_explicit_sharp hGRH hq2 hqm χq hχq hy2 hδ0 hδ12 hT2
  have hlog_y_ub : Real.log y + δ - 1 / 8 ≤ Real.log x + 2 * δ := by
    have : Real.log y ≤ Real.log x + δ := by
      calc Real.log y ≤ Real.log (x * Real.exp δ) := Real.log_le_log hy_pos hy_hi
        _ = Real.log x + δ := by rw [Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp]
    linarith only [this, hδ0]
  have hlow_ub := zeroSum_bound_8 hqm2
  have hq_le_x : (q : ℝ) ≤ x := by
    have hqd : (q : ℝ) ≤ (d : ℝ) := by exact_mod_cast (hqm.trans hqm_le_d)
    have hsx_le_x : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr ⟨hx0.le, by nlinarith only [hx]⟩
    linarith only [hqd, hd_lt, hsx_le_x]
  have hgm_tail := primitiveCharacter_gm_tail (by omega : 1 ≤ q) hx hq_le_x hδ0 hδ_lo hδ18 hy_pos hy_hi
  let U := 2 / δ
  have hU_le_sx : U ≤ Real.sqrt x := by
    dsimp [U]; rw [div_le_iff₀ hδ0]
    have := (div_le_iff₀ (Real.sqrt_pos.mpr hx0)).mp hδ_lo
    linarith only [this]
  have hUT : U ≤ T := by
    have hsx_le_x : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr ⟨hx0.le, by nlinarith only [hx]⟩
    have hx_le_T : x ≤ T := by dsimp [T]; nlinarith only [hx]
    exact hU_le_sx.trans (hsx_le_x.trans hx_le_T)
  let w : ℂ → ℝ := fun z =>
    ‖((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z‖
  have hre_Z : ∀ ρ ∈ Z, ρ.re = 1 / 2 := fun ρ hρ => by
    rcases (hZ_mem ρ).mp hρ with ⟨h0, h1, _, hzero⟩
    exact zero_re_eq_half hGRH χq hχq h0 h1 hzero
  have hw_eq : ∀ ρ ∈ Z, w ρ =
      Real.sqrt y * ((analyticOrderNatAt χq.LFunction ρ : ℝ) * ‖mellinKernel δ ρ‖ / ‖ρ‖) := by
    intro ρ hρ
    have hyz := norm_cpow_of_re_eq_half hy_pos (hre_Z ρ hρ)
    dsimp [w]; rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast, hyz]; ring
  let w0 : ℂ → ℝ := fun ρ => (analyticOrderNatAt χq.LFunction ρ : ℝ) * ‖mellinKernel δ ρ‖ / ‖ρ‖
  have hw1 : ∀ ρ ∈ Z, |ρ.im| ≤ 2 →
      w0 ρ ≤ (1 + δ ^ 2 / 32) * (2 * (analyticOrderNatAt χq.LFunction ρ : ℝ)) := by
    intro ρ hρ _
    have hre := hre_Z ρ hρ
    have hm := (mellinKernel_bound_half hδ0 hδ12 hre).1
    have hnorm := half_le_norm_of_re_eq_half hre
    have hinv : 1 / ‖ρ‖ ≤ 2 := by rw [div_le_iff₀ (by linarith only [hnorm])]; linarith only [hnorm]
    dsimp [w0]
    calc (analyticOrderNatAt χq.LFunction ρ : ℝ) * ‖mellinKernel δ ρ‖ / ‖ρ‖
        = ‖mellinKernel δ ρ‖ * ((analyticOrderNatAt χq.LFunction ρ : ℝ) * (1 / ‖ρ‖)) := by ring
      _ ≤ (1 + δ ^ 2 / 32) * ((analyticOrderNatAt χq.LFunction ρ : ℝ) * 2) := by gcongr
      _ = (1 + δ ^ 2 / 32) * (2 * (analyticOrderNatAt χq.LFunction ρ : ℝ)) := by ring
  have hw2 : ∀ ρ ∈ Z, 2 < |ρ.im| → |ρ.im| ≤ U →
      w0 ρ ≤ (1 + δ ^ 2 / 32) * ((analyticOrderNatAt χq.LFunction ρ : ℝ) / |ρ.im|) := by
    intro ρ hρ h2 _
    have hre := hre_Z ρ hρ
    have hm := (mellinKernel_bound_half hδ0 hδ12 hre).1
    have hnorm : |ρ.im| ≤ ‖ρ‖ := Complex.abs_im_le_norm ρ
    have hinv : 1 / ‖ρ‖ ≤ 1 / |ρ.im| := one_div_le_one_div_of_le (by linarith only [h2]) hnorm
    dsimp [w0]
    calc (analyticOrderNatAt χq.LFunction ρ : ℝ) * ‖mellinKernel δ ρ‖ / ‖ρ‖
        = ‖mellinKernel δ ρ‖ * ((analyticOrderNatAt χq.LFunction ρ : ℝ) * (1 / ‖ρ‖)) := by ring
      _ ≤ (1 + δ ^ 2 / 32) * ((analyticOrderNatAt χq.LFunction ρ : ℝ) * (1 / |ρ.im|)) := by gcongr
      _ = (1 + δ ^ 2 / 32) * ((analyticOrderNatAt χq.LFunction ρ : ℝ) / |ρ.im|) := by ring
  have hw3 : ∀ ρ ∈ Z, U < |ρ.im| → |ρ.im| ≤ T →
      w0 ρ ≤ (1 + δ ^ 2 / 8) * (U ^ 2 * (analyticOrderNatAt χq.LFunction ρ : ℝ) / |ρ.im| ^ 3) := by
    intro ρ hρ hU' _
    have hre := hre_Z ρ hρ
    have him : 0 < |ρ.im| := by linarith only [hU', hU10000]
    have hm := (mellinKernel_bound_half hδ0 hδ12 hre).2 him
    have hnorm : |ρ.im| ≤ ‖ρ‖ := Complex.abs_im_le_norm ρ
    have hUeq : 4 / δ ^ 2 = U ^ 2 := by dsimp [U]; ring
    have h_ub : 4 * (1 + δ ^ 2 / 8) / (δ ^ 2 * ‖ρ‖ ^ 2) ≤ (1 + δ ^ 2 / 8) * U ^ 2 / |ρ.im| ^ 2 := by
      have h1 : 4 * (1 + δ ^ 2 / 8) / (δ ^ 2 * ‖ρ‖ ^ 2) = (1 + δ ^ 2 / 8) * U ^ 2 / ‖ρ‖ ^ 2 := by rw [← hUeq]; ring
      rw [h1]; gcongr
    have hm' : ‖mellinKernel δ ρ‖ ≤ (1 + δ ^ 2 / 8) * U ^ 2 / |ρ.im| ^ 2 := hm.trans h_ub
    have hinv : 1 / ‖ρ‖ ≤ 1 / |ρ.im| := one_div_le_one_div_of_le him hnorm
    dsimp [w0]
    calc (analyticOrderNatAt χq.LFunction ρ : ℝ) * ‖mellinKernel δ ρ‖ / ‖ρ‖
        = ‖mellinKernel δ ρ‖ * (1 / ‖ρ‖) * (analyticOrderNatAt χq.LFunction ρ : ℝ) := by ring
      _ ≤ ((1 + δ ^ 2 / 8) * U ^ 2 / |ρ.im| ^ 2) * (1 / |ρ.im|) * (analyticOrderNatAt χq.LFunction ρ : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hm' hinv (by positivity) (by positivity)) (Nat.cast_nonneg _)
      _ = (1 + δ ^ 2 / 8) * (U ^ 2 * (analyticOrderNatAt χq.LFunction ρ : ℝ) / |ρ.im| ^ 3) := by ring
  have hCmCt : 1 + δ ^ 2 / 32 ≤ 1 + δ ^ 2 / 8 := by linarith only [sq_nonneg δ]
  have hzsum := zero_sum_weight_bound hq2 le_rfl χq hχq (U := U) (T := T)
    (Cm := 1 + δ ^ 2 / 32) (Ct := 1 + δ ^ 2 / 8) (by linarith only [hU10000]) hUT (by positivity) hCmCt Z hZ_mem w0 hw1 hw2 hw3
  have hztail_qm := primitiveCharacter_zero_tail (by omega : 1 ≤ qmaxNat d) hqm_le_d hx hd_lt hδ0 hδ_lo
  have hztail_q : U ^ 2 * nUpper q T / T ^ 3 ≤ 0.002 := by
    have hq0' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hqmR' : (q : ℝ) ≤ (qmaxNat d : ℝ) := by exact_mod_cast hqm
    have hTpos : 0 < T := by positivity
    have hqt : nUpper q T ≤ nUpper (qmaxNat d) T := by
      unfold nUpper
      have h1 : Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1)) ≤
          Real.log ((qmaxNat d : ℝ) * T / (2 * Real.pi * Real.exp 1)) :=
        Real.log_le_log (by positivity) (by gcongr)
      have h2 : Real.log ((q : ℝ) * T) ≤ Real.log ((qmaxNat d : ℝ) * T) :=
        Real.log_le_log (by positivity) (by gcongr)
      gcongr
    have hle : U ^ 2 * nUpper q T / T ^ 3 ≤ U ^ 2 * nUpper (qmaxNat d) T / T ^ 3 := by gcongr
    exact hle.trans hztail_qm
  have h12_nn : 0 ≤ zeroSumPart12 q U := zeroSumPart12_nonneg hq2 (by linarith only [hU10000])
  have hzb := zeroSum_bound_10000 hq2 hU10000
  have hzs_ub : (1 + δ ^ 2 / 32) * zeroSumPart12 q U + (1 + δ ^ 2 / 8) * (zeroSumPart3 q U + U ^ 2 * nUpper q T / T ^ 3) ≤
      (1 + δ ^ 2 / 8) * ((1 / Real.pi) * ((Real.log U) ^ 2 / 2 + Real.log (q : ℝ) * Real.log U) -
        0.425 * Real.log U + 1.913 * Real.log (q : ℝ) + 11.052) := by
    have h12_le : (1 + δ ^ 2 / 32) * zeroSumPart12 q U ≤ (1 + δ ^ 2 / 8) * zeroSumPart12 q U :=
      mul_le_mul_of_nonneg_right hCmCt h12_nn
    have h3_le : (1 + δ ^ 2 / 8) * (zeroSumPart3 q U + U ^ 2 * nUpper q T / T ^ 3) ≤
        (1 + δ ^ 2 / 8) * (zeroSumPart3 q U + 0.002) := by gcongr
    calc (1 + δ ^ 2 / 32) * zeroSumPart12 q U + (1 + δ ^ 2 / 8) * (zeroSumPart3 q U + U ^ 2 * nUpper q T / T ^ 3)
        ≤ (1 + δ ^ 2 / 8) * (zeroSumPart12 q U + zeroSumPart3 q U + 0.002) := by linarith only [h12_le, h3_le]
      _ ≤ (1 + δ ^ 2 / 8) * ((1 / Real.pi) * ((Real.log U) ^ 2 / 2 + Real.log (q : ℝ) * Real.log U) -
            0.425 * Real.log U + 1.913 * Real.log (q : ℝ) + 11.052) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith only [hzb]
  have hzero_le : ‖∑ z ∈ Z, ((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z‖ ≤
      Real.sqrt y * (1 + δ ^ 2 / 8) *
        ((1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (q : ℝ) * Real.log (2 / δ)) -
          0.425 * Real.log (2 / δ) + 1.913 * Real.log (q : ℝ) + 11.052) := by
    calc ‖∑ z ∈ Z, ((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z‖
        ≤ ∑ z ∈ Z, w z := norm_sum_le _ _
      _ = Real.sqrt y * ∑ z ∈ Z, w0 z := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ρ hρ => hw_eq ρ hρ
      _ ≤ Real.sqrt y * ((1 + δ ^ 2 / 32) * zeroSumPart12 q U +
            (1 + δ ^ 2 / 8) * (zeroSumPart3 q U + U ^ 2 * nUpper q T / T ^ 3)) :=
          mul_le_mul_of_nonneg_left hzsum (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt y * ((1 + δ ^ 2 / 8) * ((1 / Real.pi) * ((Real.log U) ^ 2 / 2 + Real.log (q : ℝ) * Real.log U) -
            0.425 * Real.log U + 1.913 * Real.log (q : ℝ) + 11.052)) :=
          mul_le_mul_of_nonneg_left hzs_ub (Real.sqrt_nonneg _)
      _ = _ := by ring
  let S_χ := ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)
  let S_prim := ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χq (n : ZMod q)
  let Zs := ∑ z ∈ Z, ((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z
  have hprim : ‖S_prim‖ ≤
      Real.sqrt y * (1 + δ ^ 2 / 8) *
        ((1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (q : ℝ) * Real.log (2 / δ)) -
          0.425 * Real.log (2 / δ) + 1.913 * Real.log (q : ℝ) + 11.052) +
      ((3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.012 + 5 * (Real.log x + 2 * δ)) := by
    have h2 : ‖S_prim + Zs‖ ≤
        0.002 + ((3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.01 + 5 * (Real.log x + 2 * δ)) := by
      linarith only [hZ_bnd, hgm_tail, hlow_ub, hlog_y_ub]
    have htri : ‖S_prim‖ ≤ ‖S_prim + Zs‖ + ‖Zs‖ := by
      calc ‖S_prim‖ = ‖(S_prim + Zs) - Zs‖ := by congr 1; ring
        _ ≤ ‖S_prim + Zs‖ + ‖Zs‖ := norm_sub_le _ _
    linarith only [htri, h2, hzero_le]
  have htri2 : ‖S_χ‖ ≤ ‖S_χ - S_prim‖ + ‖S_prim‖ := by
    calc ‖S_χ‖ = ‖(S_χ - S_prim) + S_prim‖ := by ring_nf
      _ ≤ ‖S_χ - S_prim‖ + ‖S_prim‖ := norm_add_le _ _
  have h1 : ‖S_χ - S_prim‖ ≤ (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ) := heuler.trans heuler_ub
  linarith only [htri2, h1, hprim]

private def qmaxNat1 (m : ℕ) : ℕ := if m ≤ 2 then 1 else qmaxNat m

private lemma card_nonprincipal (m : ℕ) [NeZero m] :
    (Finset.univ.filter (fun χ : DirichletCharacter ℂ m => χ ≠ 1)).card = m.totient - 1 := by
  classical
  have hc1 := Finset.card_filter_add_card_filter_not (fun χ : DirichletCharacter ℂ m => χ ≠ 1) (s := Finset.univ)
  have heq1 : (Finset.univ.filter (fun χ : DirichletCharacter ℂ m => ¬ χ ≠ 1)) = {1} := by ext χ; simp
  rw [heq1, Finset.card_singleton] at hc1
  have hcard_univ : (Finset.univ : Finset (DirichletCharacter ℂ m)).card = m.totient := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hpos : 1 ≤ m.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  omega

private lemma conductor_le_qmaxNat1_of_ne_one {m : ℕ} [NeZero m]
    (ψ : DirichletCharacter ℂ m) (hψ : ψ ≠ 1) :
    ψ.conductor ≤ qmaxNat1 m := by
  by_cases hm : m ≤ 2
  · have hm_tot : m.totient = 1 := by
      have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
      have : m = 1 ∨ m = 2 := by omega
      rcases this with rfl | rfl <;> decide
    have hcard := card_nonprincipal m
    rw [hm_tot] at hcard
    have hmem : ψ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ m => χ ≠ 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ ψ, hψ⟩
    have hpos : 0 < (Finset.univ.filter (fun χ : DirichletCharacter ℂ m => χ ≠ 1)).card :=
      Finset.card_pos.mpr ⟨ψ, hmem⟩
    omega
  · unfold qmaxNat1
    simp [hm]
    exact conductor_le_qmaxNat (by omega) ψ

private lemma sum_log_cond_le_of_two_divisors {d m₁ m₂ : ℕ} [NeZero d]
    (hd : 3 ≤ d) (hm₁_pos : 1 ≤ m₁) (hm₂_pos : 1 ≤ m₂)
    (hm₁ : m₁ ∣ d) (hm₂ : m₂ ∣ d) (hcop : Nat.Coprime m₁ m₂) :
    (m₁.totient - 1) + (m₂.totient - 1) ≤ d.totient - 1 ∧
    ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1), Real.log (χ.conductor : ℝ) ≤
      ((m₁.totient - 1 : ℕ) : ℝ) * Real.log (qmaxNat1 m₁ : ℝ) +
      ((m₂.totient - 1 : ℕ) : ℝ) * Real.log (qmaxNat1 m₂ : ℝ) +
      ((d.totient - 1 - (m₁.totient - 1) - (m₂.totient - 1) : ℕ) : ℝ) * Real.log (qmaxNat d : ℝ) := by
  classical
  have : NeZero m₁ := ⟨by omega⟩
  have : NeZero m₂ := ⟨by omega⟩
  let S := Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1)
  let S₁ := Finset.univ.filter (fun ψ : DirichletCharacter ℂ m₁ => ψ ≠ 1)
  let S₂ := Finset.univ.filter (fun ψ : DirichletCharacter ℂ m₂ => ψ ≠ 1)
  let A₁ := S₁.image (DirichletCharacter.changeLevel hm₁)
  let A₂ := S₂.image (DirichletCharacter.changeLevel hm₂)
  have hA₁_sub : A₁ ⊆ S := by
    intro χ hχ
    rcases Finset.mem_image.mp hχ with ⟨ψ, hψ, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro heq
    exact (Finset.mem_filter.mp hψ).2 ((DirichletCharacter.changeLevel_eq_one_iff hm₁).mp heq)
  have hA₂_sub : A₂ ⊆ S := by
    intro χ hχ
    rcases Finset.mem_image.mp hχ with ⟨ψ, hψ, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro heq
    exact (Finset.mem_filter.mp hψ).2 ((DirichletCharacter.changeLevel_eq_one_iff hm₂).mp heq)
  have hdisj : Disjoint A₁ A₂ := by
    refine Finset.disjoint_left.mpr fun χ hχ₁ hχ₂ => ?_
    rcases Finset.mem_image.mp hχ₁ with ⟨ψ₁, hψ₁, h1⟩
    rcases Finset.mem_image.mp hχ₂ with ⟨ψ₂, _, h2⟩
    have hdvd₁ : χ.conductor ∣ m₁ := by
      rw [← h1, ψ₁.conductor_changeLevel hm₁]
      exact ψ₁.conductor_dvd_level
    have hdvd₂ : χ.conductor ∣ m₂ := by
      rw [← h2, ψ₂.conductor_changeLevel hm₂]
      exact ψ₂.conductor_dvd_level
    have hdvd_gcd : χ.conductor ∣ Nat.gcd m₁ m₂ := Nat.dvd_gcd hdvd₁ hdvd₂
    rw [hcop.gcd_eq_one] at hdvd_gcd
    have hc1 : χ.conductor = 1 := Nat.dvd_one.mp hdvd_gcd
    have hχ1 : χ = 1 := DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hc1
    exact (Finset.mem_filter.mp (hA₁_sub hχ₁)).2 hχ1
  have hcard_S : S.card = d.totient - 1 := card_nonprincipal d
  have hcard_A₁ : A₁.card = m₁.totient - 1 := by
    rw [Finset.card_image_of_injective _ (DirichletCharacter.changeLevel_injective hm₁)]
    exact card_nonprincipal m₁
  have hcard_A₂ : A₂.card = m₂.totient - 1 := by
    rw [Finset.card_image_of_injective _ (DirichletCharacter.changeLevel_injective hm₂)]
    exact card_nonprincipal m₂
  have hunion_sub : A₁ ∪ A₂ ⊆ S := Finset.union_subset hA₁_sub hA₂_sub
  have hcard_union : (A₁ ∪ A₂).card = (m₁.totient - 1) + (m₂.totient - 1) := by
    rw [Finset.card_union_of_disjoint hdisj, hcard_A₁, hcard_A₂]
  have hle_card : (m₁.totient - 1) + (m₂.totient - 1) ≤ d.totient - 1 := by
    rw [← hcard_union, ← hcard_S]
    exact Finset.card_le_card hunion_sub
  have hcard_sdiff : (S \ (A₁ ∪ A₂)).card = d.totient - 1 - (m₁.totient - 1) - (m₂.totient - 1) := by
    have hsum := Finset.card_sdiff_add_card_eq_card hunion_sub
    omega
  have hsum_A₁ : ∑ χ ∈ A₁, Real.log (χ.conductor : ℝ) ≤
      ((m₁.totient - 1 : ℕ) : ℝ) * Real.log (qmaxNat1 m₁ : ℝ) := by
    calc ∑ χ ∈ A₁, Real.log (χ.conductor : ℝ)
        ≤ ∑ _χ ∈ A₁, Real.log (qmaxNat1 m₁ : ℝ) := by
          refine Finset.sum_le_sum fun χ hχ => ?_
          rcases Finset.mem_image.mp hχ with ⟨ψ, hψ, rfl⟩
          rw [ψ.conductor_changeLevel hm₁]
          have hqpos : (0 : ℝ) < (ψ.conductor : ℝ) :=
            by exact_mod_cast Nat.pos_of_ne_zero ψ.conductor_ne_zero
          have hqle : (ψ.conductor : ℝ) ≤ (qmaxNat1 m₁ : ℝ) := by
            exact_mod_cast conductor_le_qmaxNat1_of_ne_one ψ (Finset.mem_filter.mp hψ).2
          exact Real.log_le_log hqpos hqle
      _ = ((m₁.totient - 1 : ℕ) : ℝ) * Real.log (qmaxNat1 m₁ : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_A₁]
  have hsum_A₂ : ∑ χ ∈ A₂, Real.log (χ.conductor : ℝ) ≤
      ((m₂.totient - 1 : ℕ) : ℝ) * Real.log (qmaxNat1 m₂ : ℝ) := by
    calc ∑ χ ∈ A₂, Real.log (χ.conductor : ℝ)
        ≤ ∑ _χ ∈ A₂, Real.log (qmaxNat1 m₂ : ℝ) := by
          refine Finset.sum_le_sum fun χ hχ => ?_
          rcases Finset.mem_image.mp hχ with ⟨ψ, hψ, rfl⟩
          rw [ψ.conductor_changeLevel hm₂]
          have hqpos : (0 : ℝ) < (ψ.conductor : ℝ) :=
            by exact_mod_cast Nat.pos_of_ne_zero ψ.conductor_ne_zero
          have hqle : (ψ.conductor : ℝ) ≤ (qmaxNat1 m₂ : ℝ) := by
            exact_mod_cast conductor_le_qmaxNat1_of_ne_one ψ (Finset.mem_filter.mp hψ).2
          exact Real.log_le_log hqpos hqle
      _ = ((m₂.totient - 1 : ℕ) : ℝ) * Real.log (qmaxNat1 m₂ : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_A₂]
  have hsum_rem : ∑ χ ∈ S \ (A₁ ∪ A₂), Real.log (χ.conductor : ℝ) ≤
      ((d.totient - 1 - (m₁.totient - 1) - (m₂.totient - 1) : ℕ) : ℝ) * Real.log (qmaxNat d : ℝ) := by
    calc ∑ χ ∈ S \ (A₁ ∪ A₂), Real.log (χ.conductor : ℝ)
        ≤ ∑ _χ ∈ S \ (A₁ ∪ A₂), Real.log (qmaxNat d : ℝ) := by
          refine Finset.sum_le_sum fun χ _ => ?_
          have hqpos : (0 : ℝ) < (χ.conductor : ℝ) :=
            by exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero
          have hqle : (χ.conductor : ℝ) ≤ (qmaxNat d : ℝ) := by
            exact_mod_cast conductor_le_qmaxNat hd χ
          exact Real.log_le_log hqpos hqle
      _ = ((d.totient - 1 - (m₁.totient - 1) - (m₂.totient - 1) : ℕ) : ℝ) * Real.log (qmaxNat d : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_sdiff]
  have hsplit : ∑ χ ∈ S, Real.log (χ.conductor : ℝ) =
      (∑ χ ∈ A₁, Real.log (χ.conductor : ℝ)) + (∑ χ ∈ A₂, Real.log (χ.conductor : ℝ)) +
      (∑ χ ∈ S \ (A₁ ∪ A₂), Real.log (χ.conductor : ℝ)) := by
    rw [← Finset.sum_union hdisj, add_comm, Finset.sum_sdiff hunion_sub]
  refine ⟨hle_card, ?_⟩
  linarith only [hsplit, hsum_A₁, hsum_A₂, hsum_rem]

private lemma part2_norm_error_hi_gen (hGRH : GRHHyp) {d a m₁ m₂ : ℕ}
    (hd : 3 ≤ d) (hd105 : d ≤ 105) (hφ48 : d.totient ≤ 48) (ha : Nat.Coprime a d)
    (hm₁_pos : 1 ≤ m₁) (hm₂_pos : 1 ≤ m₂) (hm₁ : m₁ ∣ d) (hm₂ : m₂ ∣ d) (hcop : Nat.Coprime m₁ m₂)
    {x : ℝ} (hx : 25000000000000 ≤ x) :
    let φ : ℝ := (d.totient : ℝ)
    let c : ℝ := 4 * φ
    let δ : ℝ := c / Real.sqrt x
    let avgL : ℝ :=
      (((m₁.totient - 1 : ℕ) : ℝ) * Real.log (qmaxNat1 m₁ : ℝ) +
       ((m₂.totient - 1 : ℕ) : ℝ) * Real.log (qmaxNat1 m₂ : ℝ) +
       ((d.totient - 1 - (m₁.totient - 1) - (m₂.totient - 1) : ℕ) : ℝ) * Real.log (qmaxNat d : ℝ)) /
      (φ - 1)
    let p123 : ℝ := (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + avgL * Real.log (2 / δ)) -
      0.425 * Real.log (2 / δ) + 1.913 * avgL + 11.052
    let extra : ℝ := (3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.012 +
      5 * (Real.log x + 2 * δ) + (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ)
    let err_hi : ℝ := ((φ - 1) / φ) * ((1 + 0.55 * δ) * p123 + extra / Real.sqrt x) +
      (1 / φ) * (1 + 1.1 * δ) * (Real.log x + 2 * δ) ^ 2 / (8 * Real.pi) +
      (c / φ) * (1 + 1.2 * δ)
    psiAP x d a ≤ x / φ + Real.sqrt x * err_hi := by
  have : NeZero d := ⟨by omega⟩
  intro φ c δ avgL p123 extra err_hi
  have hx340 : (340000 : ℝ) ≤ x := by linarith only [hx]
  have hx0 : 0 < x := by linarith only [hx]
  have hsx_ge : (5000000 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith only [hx])
  have hsx_pos : 0 < Real.sqrt x := by linarith only [hsx_ge]
  have hφ2 : (2 : ℝ) ≤ φ := by dsimp [φ]; exact_mod_cast totient_ge_two_of_three_le hd
  have hφ_le30 : φ ≤ 48 := by
    dsimp [φ]
    exact_mod_cast hφ48
  have hφpos : 0 < φ := by linarith only [hφ2]
  have hφm1_pos : 0 < φ - 1 := by linarith only [hφ2]
  have hc_ge8 : (8 : ℝ) ≤ c := by dsimp [c]; linarith only [hφ2]
  have hc_le120 : c ≤ 192 := by dsimp [c]; linarith only [hφ_le30]
  have hd_lt : (d : ℝ) < Real.sqrt x := by
    have hd30R : (d : ℝ) ≤ 105 := by exact_mod_cast hd105
    linarith only [hd30R, hsx_ge]
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ_lo : 2 / Real.sqrt x ≤ δ := by dsimp [δ]; gcongr; linarith only [hc_ge8]
  have hδ18 : δ ≤ 1 / 18 := by
    dsimp [δ]
    rw [div_le_iff₀ hsx_pos]
    linarith only [hc_le120, hsx_ge]
  have hU10000 : 10000 ≤ 2 / δ := by
    rw [le_div_iff₀ hδ0]
    have h1 : δ ≤ 192 / 5000000 := by
      dsimp [δ]
      calc c / Real.sqrt x ≤ 192 / Real.sqrt x := by gcongr
        _ ≤ 192 / 5000000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsx_ge
    linarith only [h1]
  have hsw_hi := (smoothPhi_ap_sandwich (by linarith only [hx] : 2 ≤ x) hδ0 d a).2
  obtain ⟨y, hy_def⟩ : ∃ y : ℝ, y = x * Real.exp δ := ⟨_, rfl⟩
  have hy_pos : 0 < y := by rw [hy_def]; positivity
  have hyl : x * Real.exp (-δ) ≤ y := by rw [hy_def]; gcongr; linarith only [hδ0]
  have hyh : y ≤ x * Real.exp δ := hy_def.le
  have hsy_sq : Real.sqrt y = Real.sqrt x * Real.exp (δ / 2) := by
    rw [hy_def, Real.sqrt_mul hx0.le]
    congr 1
    refine (Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le).mpr ?_
    rw [← Real.exp_add]; ring_nf
  have hcards : ((Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1)).card : ℝ) = φ - 1 := by
    have h1 := card_nonprincipal d
    have h2 : 1 ≤ d.totient := by have := totient_ge_two_of_three_le hd; omega
    have h3 : ((d.totient - 1 : ℕ) : ℝ) = φ - 1 := by dsimp [φ]; rw [Nat.cast_sub h2]; simp
    rw [h1, h3]
  have horth := smooth_orthogonality (d := d) ha y δ
  let S_ap := ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      if Nat.ModEq d n a then ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) else (0 : ℝ)
  let S_princ := (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) *
        (1 : DirichletCharacter ℂ d) (n : ZMod d)).re
  have hS_ap_re : (φ * S_ap : ℝ) = ((d.totient : ℂ) *
      (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        if Nat.ModEq d n a then
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ)
        else 0)).re := by
    rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, Complex.re_sum]
    congr 1; refine Finset.sum_congr rfl fun n _ => ?_; split_ifs <;> simp
  have hsplit_char :
      ∑ χ : DirichletCharacter ℂ d, χ (a : ZMod d)⁻¹ *
        ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d) =
      (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) *
          (1 : DirichletCharacter ℂ d) (n : ZMod d)) +
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1), χ (a : ZMod d)⁻¹ *
        ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d) := by
    have ha1 : (1 : DirichletCharacter ℂ d) (a : ZMod d)⁻¹ = 1 := by
      have hu : IsUnit (a : ZMod d)⁻¹ := by
        obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime a d).mpr ha
        rw [← hu, ZMod.inv_coe_unit]; exact (u⁻¹).isUnit
      exact MulChar.one_apply hu
    have h1 := Finset.add_sum_erase Finset.univ (fun χ : DirichletCharacter ℂ d => χ (a : ZMod d)⁻¹ *
      ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d))
      (Finset.mem_univ 1)
    have heq_f : Finset.univ.erase (1 : DirichletCharacter ℂ d) =
        Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1) := by ext χ; simp
    rw [← h1, ha1, one_mul, heq_f]
  have hdiff_eq : |φ * S_ap - S_princ| =
      |(∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1), χ (a : ZMod d)⁻¹ *
        ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)).re| := by
    rw [hS_ap_re, horth, hsplit_char, Complex.add_re]; congr 1; dsimp [S_princ]; ring
  have hsum_cond := (sum_log_cond_le_of_two_divisors hd hm₁_pos hm₂_pos hm₁ hm₂ hcop).2
  have hlogU_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by linarith only [hU10000])
  have hcoeff_nn : 0 ≤ Real.sqrt y * (1 + δ ^ 2 / 8) * ((1 / Real.pi) * Real.log (2 / δ) + 1.913) := by
    have : 0 ≤ (1 / Real.pi) * Real.log (2 / δ) + 1.913 := by positivity
    positivity
  have ho_raw : |φ * S_ap - S_princ| ≤ (φ - 1) * (Real.sqrt y * (1 + δ ^ 2 / 8) * p123 + extra) := by
    rw [hdiff_eq]
    let S := Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1)
    let C0 : ℝ := Real.sqrt y * (1 + δ ^ 2 / 8) *
        ((1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2) - 0.425 * Real.log (2 / δ) + 11.052) + extra
    let C1 : ℝ := Real.sqrt y * (1 + δ ^ 2 / 8) * ((1 / Real.pi) * Real.log (2 / δ) + 1.913)
    have hbound_S :
        ∑ χ ∈ S, ‖χ (a : ZMod d)⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
            ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)‖ ≤
        ∑ χ ∈ S, (C0 + C1 * Real.log (χ.conductor : ℝ)) := by
      refine Finset.sum_le_sum fun χ hχ => ?_
      have hχ1 : χ ≠ 1 := (Finset.mem_filter.mp hχ).2
      rw [norm_mul]
      have h1 := mul_le_of_le_one_left
        (norm_nonneg (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)))
        (χ.norm_le_one (a : ZMod d)⁻¹)
      have h2 := nonprincipal_smooth_bound_q hGRH hd χ hχ1 hx340 hd_lt hδ_lo hδ18 hU10000 hyl hyh
      have h3 : Real.sqrt y * (1 + δ ^ 2 / 8) *
          ((1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (χ.conductor : ℝ) * Real.log (2 / δ)) -
            0.425 * Real.log (2 / δ) + 1.913 * Real.log (χ.conductor : ℝ) + 11.052) + extra =
          C0 + C1 * Real.log (χ.conductor : ℝ) := by
        dsimp [C0, C1, extra]; ring
      exact (h1.trans h2).trans h3.le
    have hsum_eval :
        ∑ χ ∈ S, (C0 + C1 * Real.log (χ.conductor : ℝ)) ≤
        (φ - 1) * (Real.sqrt y * (1 + δ ^ 2 / 8) * p123 + extra) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcards, ← Finset.mul_sum]
      have hmul : C1 * (∑ χ ∈ S, Real.log (χ.conductor : ℝ)) ≤ C1 * ((φ - 1) * avgL) := by
        have havg : (φ - 1) * avgL =
            ((m₁.totient - 1 : ℕ) : ℝ) * Real.log (qmaxNat1 m₁ : ℝ) +
            ((m₂.totient - 1 : ℕ) : ℝ) * Real.log (qmaxNat1 m₂ : ℝ) +
            ((d.totient - 1 - (m₁.totient - 1) - (m₂.totient - 1) : ℕ) : ℝ) * Real.log (qmaxNat d : ℝ) := by
          dsimp [avgL]; field_simp [hφm1_pos.ne']
        rw [havg]
        exact mul_le_mul_of_nonneg_left hsum_cond hcoeff_nn
      have halg : (φ - 1) * C0 + C1 * ((φ - 1) * avgL) =
          (φ - 1) * (Real.sqrt y * (1 + δ ^ 2 / 8) * p123 + extra) := by
        dsimp [C0, C1, p123]; ring
      linarith only [hmul, halg]
    have hnorm_sum := norm_sum_le S (fun χ => χ (a : ZMod d)⁻¹ *
      ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d))
    exact (Complex.abs_re_le_norm _).trans (hnorm_sum.trans (hbound_S.trans hsum_eval))
  have ho := (abs_le.mp ho_raw).2
  have hylo : 73.2 ≤ y * Real.exp (-δ) := by
    have : y * Real.exp (-δ) = x := by rw [hy_def, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    linarith only [this, hx]
  have hprinc := (smooth_principal_avg_bounds hGRH hd hylo hδ0).2
  have hyexp_x : y * Real.exp δ = x * Real.exp (2 * δ) := by rw [hy_def, mul_assoc, ← Real.exp_add, two_mul]
  have hsqrt_x2 : Real.sqrt (x * Real.exp (2 * δ)) = Real.sqrt x * Real.exp δ := by
    rw [Real.sqrt_mul hx0.le]
    congr 1
    refine (Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le).mpr ?_
    rw [← Real.exp_add]; ring_nf
  have hlog_x2 : Real.log (x * Real.exp (2 * δ)) = Real.log x + 2 * δ := by
    rw [Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp]
  conv at hprinc => rhs; rw [hyexp_x, hsqrt_x2, hlog_x2]
  have hsinh2 : ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 ≤ 1 + δ ^ 2 / 8 := by
    have heq : (Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ =
        (Real.exp (δ / 2) - Real.exp (-(δ / 2))) / (2 * (δ / 2)) := by ring
    rw [heq]
    have hs := sinh_div_sq_le (by positivity : 0 < δ / 2) (by linarith only [hδ18])
    linarith only [hs]
  have hexp_11 : Real.exp δ ≤ 1 + 1.1 * δ := by
    have he1 : Real.exp δ - 1 ≤ δ + δ ^ 2 := exp_sub_one_le_of_nonneg_le_half hδ0.le (by linarith only [hδ18])
    have hsq : δ ^ 2 ≤ 0.1 * δ := by nlinarith only [hδ0, hδ18]
    linarith only [he1, hsq]
  have hexp_half_55 : Real.exp (δ / 2) * (1 + δ ^ 2 / 8) ≤ 1 + 0.55 * δ := by
    have he1 : Real.exp (δ / 2) - 1 ≤ δ / 2 + (δ / 2) ^ 2 :=
      exp_sub_one_le_of_nonneg_le_half (by positivity) (by linarith only [hδ18])
    have hprod : Real.exp (δ / 2) * (1 + δ ^ 2 / 8) ≤ (1 + δ / 2 + (δ / 2) ^ 2) * (1 + δ ^ 2 / 8) :=
      mul_le_mul (by linarith only [he1]) le_rfl (by positivity) (by positivity)
    have hexp_alg : (1 + δ / 2 + (δ / 2) ^ 2) * (1 + δ ^ 2 / 8) =
        1 + δ / 2 + (3 / 8 : ℝ) * δ ^ 2 + (1 / 16 : ℝ) * δ ^ 3 + (1 / 32 : ℝ) * δ ^ 4 := by ring
    have hsq1 : δ ^ 2 ≤ 1 / 324 := by nlinarith only [hδ0, hδ18]
    have hsq : δ ^ 2 ≤ (1 / 18 : ℝ) * δ := by nlinarith only [hδ0, hδ18]
    have hcb1 : δ ^ 3 ≤ 1 / 5832 := by nlinarith only [hsq1, hδ0, hδ18]
    have hcb : δ ^ 3 ≤ (1 / 324 : ℝ) * δ := by nlinarith only [hsq1, hδ0]
    have hq4 : δ ^ 4 ≤ (1 / 5832 : ℝ) * δ := by nlinarith only [hcb1, hδ0]
    rw [hexp_alg] at hprod
    linarith only [hprod, hsq, hcb, hq4, hδ0]
  have hexp_12 : Real.exp δ * (1 + δ ^ 2 / 8) - 1 ≤ δ * (1 + 1.2 * δ) := by
    have he1 : Real.exp δ - 1 ≤ δ + δ ^ 2 := exp_sub_one_le_of_nonneg_le_half hδ0.le (by linarith only [hδ18])
    have h18_sq : δ ^ 2 ≤ 1 / 324 := by nlinarith only [hδ0, hδ18]
    have hprod : Real.exp δ * (1 + δ ^ 2 / 8) ≤ (1 + δ + δ ^ 2) * (1 + δ ^ 2 / 8) :=
      mul_le_mul (by linarith only [he1]) le_rfl (by positivity) (by positivity)
    have hexp_ring : (1 + δ + δ ^ 2) * (1 + δ ^ 2 / 8) - 1 =
        δ + (9 / 8 : ℝ) * δ ^ 2 + (δ ^ 2 * (δ + δ ^ 2)) / 8 := by ring
    have hdeg : δ ^ 2 * (δ + δ ^ 2) ≤ δ ^ 2 * (1 / 18 + 1 / 324) :=
      mul_le_mul_of_nonneg_left (by linarith only [hδ18, h18_sq]) (sq_nonneg δ)
    linarith only [hprod, hexp_ring, hdeg, sq_nonneg δ]
  have hsh_hi : y * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 - x ≤ Real.sqrt x * c * (1 + 1.2 * δ) := by
    calc y * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 - x
        ≤ y * (1 + δ ^ 2 / 8) - x := by gcongr
      _ = x * (Real.exp δ * (1 + δ ^ 2 / 8) - 1) := by rw [hy_def]; ring
      _ ≤ x * (δ * (1 + 1.2 * δ)) := mul_le_mul_of_nonneg_left hexp_12 hx0.le
      _ = (Real.sqrt x * Real.sqrt x) * (c / Real.sqrt x * (1 + 1.2 * δ)) := by rw [Real.mul_self_sqrt hx0.le]
      _ = Real.sqrt x * c * (1 + 1.2 * δ) := by field_simp [hsx_pos.ne']
  have hsw' : psiAP x d a ≤ S_ap := by simpa only [← hy_def] using hsw_hi
  have hp123_nn : 0 ≤ p123 := by
    have havg_nn : 0 ≤ avgL := by
      dsimp [avgL]
      apply div_nonneg _ hφm1_pos.le
      have hqm1 : 1 ≤ qmaxNat1 m₁ := by
        unfold qmaxNat1 qmaxNat; split_ifs <;> omega
      have hqm2 : 1 ≤ qmaxNat1 m₂ := by
        unfold qmaxNat1 qmaxNat; split_ifs <;> omega
      have hqmd : 1 ≤ qmaxNat d := by unfold qmaxNat; split_ifs <;> omega
      have hl1 : 0 ≤ Real.log (qmaxNat1 m₁ : ℝ) := Real.log_nonneg (by exact_mod_cast hqm1)
      have hl2 : 0 ≤ Real.log (qmaxNat1 m₂ : ℝ) := Real.log_nonneg (by exact_mod_cast hqm2)
      have hld : 0 ≤ Real.log (qmaxNat d : ℝ) := Real.log_nonneg (by exact_mod_cast hqmd)
      positivity
    have hpi_hi : Real.pi ≤ 4 := by linarith only [Real.pi_lt_d4]
    have h1 : (1 / 4 : ℝ) ≤ 1 / Real.pi := one_div_le_one_div_of_le Real.pi_pos hpi_hi
    have hquad : 0 ≤ (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2) - 0.425 * Real.log (2 / δ) + 11.052 := by
      have hlu2 : (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2) ≥ (1 / 4 : ℝ) * ((Real.log (2 / δ)) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      nlinarith only [hlu2, sq_nonneg (Real.log (2 / δ) - 1.7)]
    have havg_t : 0 ≤ (1 / Real.pi) * (avgL * Real.log (2 / δ)) + 1.913 * avgL := by positivity
    dsimp [p123]; linarith only [hquad, havg_t]
  have h1 : φ * psiAP x d a - x ≤
      Real.sqrt x * c * (1 + 1.2 * δ) +
      Real.sqrt x * (1 + 1.1 * δ) * (Real.log x + 2 * δ) ^ 2 / (8 * Real.pi) +
      (φ - 1) * (Real.sqrt x * (1 + 0.55 * δ) * p123 + extra) := by
    have hmul_sy : Real.sqrt y * (1 + δ ^ 2 / 8) * p123 ≤ Real.sqrt x * (1 + 0.55 * δ) * p123 := by
      rw [hsy_sq]
      calc Real.sqrt x * Real.exp (δ / 2) * (1 + δ ^ 2 / 8) * p123
          = Real.sqrt x * (Real.exp (δ / 2) * (1 + δ ^ 2 / 8)) * p123 := by ring
        _ ≤ Real.sqrt x * (1 + 0.55 * δ) * p123 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_half_55 hsx_pos.le) hp123_nn
    have hprinc_ub : Real.sqrt x * Real.exp δ * (Real.log x + 2 * δ) ^ 2 / (8 * Real.pi) ≤
        Real.sqrt x * (1 + 1.1 * δ) * (Real.log x + 2 * δ) ^ 2 / (8 * Real.pi) := by
      gcongr
    have hmul_phi := mul_le_mul_of_nonneg_left hsw' hφpos.le
    have ho_le : (φ - 1) * (Real.sqrt y * (1 + δ ^ 2 / 8) * p123 + extra) ≤
        (φ - 1) * (Real.sqrt x * (1 + 0.55 * δ) * p123 + extra) := by
      gcongr
    linarith only [hmul_phi, ho, ho_le, hprinc, hprinc_ub, hsh_hi]
  have halg : Real.sqrt x * (φ * err_hi) =
      (φ - 1) * (Real.sqrt x * (1 + 0.55 * δ) * p123 + extra) +
      Real.sqrt x * (1 + 1.1 * δ) * (Real.log x + 2 * δ) ^ 2 / (8 * Real.pi) +
      Real.sqrt x * c * (1 + 1.2 * δ) := by
    dsimp [err_hi]; field_simp [hφpos.ne', hsx_pos.ne']
  have hdiv_eq : x / φ + Real.sqrt x * err_hi = (x + φ * (Real.sqrt x * err_hi)) / φ := by
    field_simp [hφpos.ne']
  rw [hdiv_eq]
  refine (le_div_iff₀' hφpos).mpr ?_
  calc φ * psiAP x d a = (φ * psiAP x d a - x) + x := by ring
    _ ≤ Real.sqrt x * (φ * err_hi) + x := add_le_add (by linarith only [h1, halg]) le_rfl
    _ = x + φ * (Real.sqrt x * err_hi) := by ring

private def phiT (n : ℕ) : ℕ :=
  if n = 3 then 2 else if n = 35 then 24 else if n = 105 then 48 else 0

private lemma phiT_eq_totient {n : ℕ} (h : 1 ≤ phiT n) : phiT n = n.totient := by
  unfold phiT at h ⊢
  split_ifs at h ⊢ with h1 h2 h3
  · subst h1; decide
  · subst h2; decide
  · subst h3; decide
  · omega

private def divPair (d : ℕ) : ℕ × ℕ :=
  if d = 105 then (35, 3) else (1, 1)

private def checkMod (sqA lB d : ℕ) : Bool :=
  let ph := phiT d
  let p := divPair d
  let m1 := p.1
  let m2 := p.2
  let ph1 := phiT m1
  let ph2 := phiT m2
  if decide (3 ≤ d ∧ 2 ≤ ph ∧ 1 ≤ ph1 ∧ 1 ≤ ph2 ∧ 1 ≤ m1 ∧ 1 ≤ m2 ∧
      m1 ∣ d ∧ m2 ∣ d ∧ Nat.Coprime m1 m2 ∧ (ph1 - 1) + (ph2 - 1) ≤ ph - 1 ∧
      0 < sqA ∧ 0 < lB) then
    let c : ℚ := (4 * ph : ℕ)
    let phQ : ℚ := (ph : ℕ)
    let sqAQ : ℚ := (sqA : ℕ)
    let lBQ : ℚ := ((lB : ℕ) : ℚ) / 1000000
    let piLo : ℚ := 3141592 / 1000000
    let l2Lo : ℚ := 693147 / 1000000
    let c1 : ℚ := (ph1 - 1 : ℕ)
    let c2 : ℚ := (ph2 - 1 : ℕ)
    let crem : ℚ := (ph - 1 - (ph1 - 1) - (ph2 - 1) : ℕ)
    let avgL : ℚ :=
      (c1 * (((logHi (qmaxNat1 m1) : ℕ) : ℚ) / 1000000) +
       c2 * (((logHi (qmaxNat1 m2) : ℕ) : ℚ) / 1000000) +
       crem * (((logHi (qmaxNat d) : ℕ) : ℚ) / 1000000)) / (phQ - 1)
    let dHi : ℚ := c / sqAQ
    let LUHi : ℚ := lBQ / 2 - l2Lo - (((logLo ph : ℕ) : ℚ) / 1000000)
    let p123Hi : ℚ := (1 / piLo) * (LUHi * LUHi / 2 + avgL * LUHi) -
        (425 / 1000 : ℚ) * LUHi + (1913 / 1000 : ℚ) * avgL + (11052 / 1000 : ℚ)
    let extraHi : ℚ := (3 / 2 : ℚ) * ((262 / 100 : ℚ) * (((logHi (qmaxNat d) : ℕ) : ℚ) / 1000000) +
        (1178 / 100 : ℚ)) + (12 / 1000 : ℚ) +
        (5 + (((logHi d : ℕ) : ℚ) / 1000000) / l2Lo) * (lBQ + 2 * dHi)
    let errHi : ℚ := ((phQ - 1) / phQ) * ((1 + (55 / 100 : ℚ) * dHi) * p123Hi + extraHi / sqAQ) +
        (1 / phQ) * (1 + (11 / 10 : ℚ) * dHi) * (lBQ + 2 * dHi) ^ 2 / (8 * piLo) +
        (c / phQ) * (1 + (12 / 10 : ℚ) * dHi)
    let rhsLo : ℚ := sqAQ / (3360 * lBQ)
    decide (9 ≤ LUHi ∧ errHi ≤ rhsLo)
  else false

private lemma logLo_10000_ge : 9000000 ≤ logLo 10000 := by decide +kernel

private lemma checkMod_sound (hGRH : GRHHyp) {sqA lB B d a : ℕ}
    (hchk : checkMod sqA lB d = true) (ha : Nat.Coprime a d)
    {x : ℝ} (hx12 : 25000000000000 ≤ x)
    (hsqA : (sqA : ℝ) ≤ Real.sqrt x) (hxB : x ≤ (B : ℝ)) (hB1 : 1 ≤ B)
    (hlB : logHi B ≤ lB) (hd105 : d = 105) (hcap : lB ≤ 33000000) :
    |psiAP x d a - x / (d.totient : ℝ)| ≤ x / ((3360 : ℝ) * Real.log x) := by
  unfold checkMod at hchk
  dsimp only at hchk
  split_ifs at hchk with hcond
  rcases decide_eq_true_eq.mp hcond with
    ⟨hd3, hph2_n, hph1_n, hph2b_n, hm1_1, hm2_1, hm1_dvd, hm2_dvd, hcop, _, hsqA_pos_n, hlB_pos_n⟩
  rcases decide_eq_true_eq.mp hchk with ⟨hLU9_q, herr_q⟩
  set m1 := (divPair d).1
  set m2 := (divPair d).2
  have hph_eq : phiT d = d.totient := phiT_eq_totient (by omega)
  have hph1_eq : phiT m1 = m1.totient := phiT_eq_totient hph1_n
  have hph2_eq : phiT m2 = m2.totient := phiT_eq_totient hph2b_n
  have htot48 : d.totient = 48 := by subst hd105; decide
  have hmain := part2_norm_error_hi_gen hGRH hd3 (by omega) (by omega) ha hm1_1 hm2_1 hm1_dvd hm2_dvd hcop hx12
  dsimp only at hmain
  set φ : ℝ := (d.totient : ℝ)
  set c : ℝ := 4 * φ
  set δ : ℝ := c / Real.sqrt x
  set avgL : ℝ :=
    (((m1.totient - 1 : ℕ) : ℝ) * Real.log (qmaxNat1 m1 : ℝ) +
     ((m2.totient - 1 : ℕ) : ℝ) * Real.log (qmaxNat1 m2 : ℝ) +
     ((d.totient - 1 - (m1.totient - 1) - (m2.totient - 1) : ℕ) : ℝ) * Real.log (qmaxNat d : ℝ)) /
    (φ - 1)
  set p123 : ℝ := (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + avgL * Real.log (2 / δ)) -
    0.425 * Real.log (2 / δ) + 1.913 * avgL + 11.052
  set extra : ℝ := (3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.012 +
    5 * (Real.log x + 2 * δ) + (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ)
  set err_hi : ℝ := ((φ - 1) / φ) * ((1 + 0.55 * δ) * p123 + extra / Real.sqrt x) +
    (1 / φ) * (1 + 1.1 * δ) * (Real.log x + 2 * δ) ^ 2 / (8 * Real.pi) +
    (c / φ) * (1 + 1.2 * δ)
  have hx0 : 0 < x := by linarith only [hx12]
  have hsx_ge : (5000000 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith only [hx12])
  have hsx_pos : 0 < Real.sqrt x := by linarith only [hsx_ge]
  have hsqA_pos : (0 : ℝ) < (sqA : ℝ) := by exact_mod_cast hsqA_pos_n
  have hlB_pos : (0 : ℝ) < (lB : ℝ) / 1000000 := by
    have : (0 : ℝ) < (lB : ℝ) := by exact_mod_cast hlB_pos_n
    positivity
  have hφ2 : (2 : ℝ) ≤ φ := by dsimp [φ]; rw [← hph_eq]; exact_mod_cast hph2_n
  have hφpos : 0 < φ := by linarith only [hφ2]
  have hφm1_pos : 0 < φ - 1 := by linarith only [hφ2]
  have hc_pos : 0 < c := by dsimp [c]; linarith only [hφ2]
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hpi_lo : (3.141592 : ℝ) ≤ Real.pi := Real.pi_gt_d6.le
  have hpi_hi : Real.pi ≤ (4 : ℝ) := by linarith only [Real.pi_lt_d4]
  have hinv_pi_le : 1 / Real.pi ≤ 1 / (3.141592 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) hpi_lo
  have hl2_lo : (0.693147 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith only [hx12])
  have hlogx_le : Real.log x ≤ (lB : ℝ) / 1000000 := by
    have h1 : Real.log x ≤ Real.log (B : ℝ) := Real.log_le_log hx0 hxB
    have h2 := (logLo_le_log_le_logHi hB1).2
    have h3 : (logHi B : ℝ) ≤ (lB : ℝ) := by exact_mod_cast hlB
    linarith only [h1, h2, h3]
  have hδ_le : δ ≤ c / (sqA : ℝ) := by
    dsimp [δ]
    exact div_le_div_of_nonneg_left hc_pos.le hsqA_pos hsqA
  have hqm1_ge1 : 1 ≤ qmaxNat1 m1 := by unfold qmaxNat1 qmaxNat; split_ifs <;> omega
  have hqm2_ge1 : 1 ≤ qmaxNat1 m2 := by unfold qmaxNat1 qmaxNat; split_ifs <;> omega
  have hqmd_ge1 : 1 ≤ qmaxNat d := by unfold qmaxNat; split_ifs <;> omega
  set avgLHi : ℝ :=
    (((m1.totient - 1 : ℕ) : ℝ) * ((logHi (qmaxNat1 m1) : ℝ) / 1000000) +
     ((m2.totient - 1 : ℕ) : ℝ) * ((logHi (qmaxNat1 m2) : ℝ) / 1000000) +
     ((d.totient - 1 - (m1.totient - 1) - (m2.totient - 1) : ℕ) : ℝ) *
       ((logHi (qmaxNat d) : ℝ) / 1000000)) / (φ - 1)
  have havgL_nn : 0 ≤ avgL := by
    dsimp [avgL]
    apply div_nonneg _ hφm1_pos.le
    have hl1 : 0 ≤ Real.log (qmaxNat1 m1 : ℝ) := Real.log_nonneg (by exact_mod_cast hqm1_ge1)
    have hl2 : 0 ≤ Real.log (qmaxNat1 m2 : ℝ) := Real.log_nonneg (by exact_mod_cast hqm2_ge1)
    have hld : 0 ≤ Real.log (qmaxNat d : ℝ) := Real.log_nonneg (by exact_mod_cast hqmd_ge1)
    positivity
  have havgL_le : avgL ≤ avgLHi := by
    dsimp [avgL, avgLHi]
    apply div_le_div_of_nonneg_right _ hφm1_pos.le
    have h1 := (logLo_le_log_le_logHi hqm1_ge1).2
    have h2 := (logLo_le_log_le_logHi hqm2_ge1).2
    have h3 := (logLo_le_log_le_logHi hqmd_ge1).2
    gcongr
  have havgLHi_nn : 0 ≤ avgLHi := havgL_nn.trans havgL_le
  set lBR : ℝ := (lB : ℝ) / 1000000
  set dHiR : ℝ := c / (sqA : ℝ)
  set LUHiR : ℝ := lBR / 2 - 0.693147 - (logLo d.totient : ℝ) / 1000000
  have hLU_eq : Real.log (2 / δ) = Real.log x / 2 - Real.log 2 - Real.log φ := by
    have h2d : 2 / δ = Real.sqrt x / (2 * φ) := by
      dsimp [δ, c]; field_simp [hsx_pos.ne', hφpos.ne']; ring
    rw [h2d, Real.log_div hsx_pos.ne' (by positivity), Real.log_sqrt hx0.le,
      Real.log_mul (by norm_num) hφpos.ne']
    ring
  have hLU_le : Real.log (2 / δ) ≤ LUHiR := by
    rw [hLU_eq]
    have hlogφ_ge : (logLo d.totient : ℝ) / 1000000 ≤ Real.log φ := by
      dsimp [φ]; exact (logLo_le_log_le_logHi (by rw [← hph_eq]; omega)).1
    dsimp [LUHiR]
    linarith only [hlogx_le, hl2_lo, hlogφ_ge]
  have hLU_ge9 : (9 : ℝ) ≤ Real.log (2 / δ) := by
    have hU10000 : (10000 : ℝ) ≤ 2 / δ := by
      have hφ_le30 : φ ≤ 48 := by dsimp [φ]; rw [htot48]; norm_num
      have hc_le120 : c ≤ 192 := by dsimp [c]; linarith only [hφ_le30]
      have h1 : δ ≤ 192 / 5000000 := by
        dsimp [δ]
        calc c / Real.sqrt x ≤ 192 / Real.sqrt x := by gcongr
          _ ≤ 192 / 5000000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsx_ge
      rw [le_div_iff₀ hδ0]; linarith only [h1]
    have h1 := (logLo_le_log_le_logHi (n := 10000) (by norm_num)).1
    have h2 : (9000000 : ℝ) ≤ (logLo 10000 : ℝ) := by exact_mod_cast logLo_10000_ge
    have h3 : Real.log (10000 : ℝ) ≤ Real.log (2 / δ) := Real.log_le_log (by norm_num) hU10000
    linarith only [h1, h2, h3]
  set p123HiR : ℝ := (1 / 3.141592) * (LUHiR * LUHiR / 2 + avgLHi * LUHiR) -
      0.425 * LUHiR + 1.913 * avgLHi + 11.052
  have hp123_le : p123 ≤ p123HiR := by
    have hdiff_LU : (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2) - 0.425 * Real.log (2 / δ) ≤
        (1 / Real.pi) * (LUHiR * LUHiR / 2) - 0.425 * LUHiR := by
      have hsub : ((1 / Real.pi) * (LUHiR * LUHiR / 2) - 0.425 * LUHiR) -
          ((1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2) - 0.425 * Real.log (2 / δ)) =
          (LUHiR - Real.log (2 / δ)) * ((1 / Real.pi) * ((Real.log (2 / δ) + LUHiR) / 2) - 0.425) := by ring
      have hfac1 : 0 ≤ LUHiR - Real.log (2 / δ) := by linarith only [hLU_le]
      have hpi_inv : (1 / 4 : ℝ) ≤ 1 / Real.pi := one_div_le_one_div_of_le Real.pi_pos hpi_hi
      have hsum18 : (18 : ℝ) ≤ Real.log (2 / δ) + LUHiR := by linarith only [hLU_ge9, hLU_le]
      have hfac2 : 0 ≤ (1 / Real.pi) * ((Real.log (2 / δ) + LUHiR) / 2) - 0.425 := by
        have : (1 / 4 : ℝ) * (18 / 2) ≤ (1 / Real.pi) * ((Real.log (2 / δ) + LUHiR) / 2) :=
          mul_le_mul hpi_inv (by linarith only [hsum18]) (by norm_num) (by positivity)
        linarith only [this]
      have := mul_nonneg hfac1 hfac2
      linarith only [this, hsub]
    have hprod_le : avgL * Real.log (2 / δ) ≤ avgLHi * LUHiR :=
      mul_le_mul havgL_le hLU_le (by linarith only [hLU_ge9]) havgLHi_nn
    have hquad_nn : 0 ≤ LUHiR * LUHiR / 2 + avgLHi * LUHiR := by
      have : 0 ≤ LUHiR := by linarith only [hLU_ge9, hLU_le]
      positivity
    have hpi_step : (1 / Real.pi) * (LUHiR * LUHiR / 2 + avgLHi * LUHiR) ≤
        (1 / 3.141592) * (LUHiR * LUHiR / 2 + avgLHi * LUHiR) :=
      mul_le_mul_of_nonneg_right hinv_pi_le hquad_nn
    have hprod_pi : (1 / Real.pi) * (avgL * Real.log (2 / δ)) ≤ (1 / Real.pi) * (avgLHi * LUHiR) :=
      mul_le_mul_of_nonneg_left hprod_le (by positivity)
    dsimp [p123, p123HiR]
    linarith only [hdiff_LU, hprod_pi, hpi_step, havgL_le]
  have hp123Hi_nn : 0 ≤ p123HiR := by
    have h1 : (0 : ℝ) ≤ LUHiR := by linarith only [hLU_ge9, hLU_le]
    have h2 : (1 / 3.141592 : ℝ) * (LUHiR * LUHiR / 2) - 0.425 * LUHiR + 11.052 ≥ 0 := by
      nlinarith only [sq_nonneg (LUHiR - 1.4)]
    have h3 : 0 ≤ (1 / 3.141592 : ℝ) * (avgLHi * LUHiR) + 1.913 * avgLHi := by positivity
    dsimp [p123HiR]; linarith only [h2, h3]
  set extraHiR : ℝ := (3 / 2 : ℝ) * (2.62 * ((logHi (qmaxNat d) : ℝ) / 1000000) + 11.78) + 0.012 +
      (5 + ((logHi d : ℝ) / 1000000) / 0.693147) * (lBR + 2 * dHiR)
  have hextra_le : extra ≤ extraHiR := by
    have h1 := (logLo_le_log_le_logHi hqmd_ge1).2
    have h2 := (logLo_le_log_le_logHi (by omega : 1 ≤ d)).2
    have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
    have hdiv_l2 : Real.log (d : ℝ) / Real.log 2 ≤ ((logHi d : ℝ) / 1000000) / 0.693147 := by
      calc Real.log (d : ℝ) / Real.log 2 ≤ ((logHi d : ℝ) / 1000000) / Real.log 2 := by gcongr
        _ ≤ ((logHi d : ℝ) / 1000000) / 0.693147 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hl2_lo
    have harg_le : Real.log x + 2 * δ ≤ lBR + 2 * dHiR := by linarith only [hlogx_le, hδ_le]
    have harg_nn : 0 ≤ Real.log x + 2 * δ := by positivity
    have hprod : (5 + Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ) ≤
        (5 + ((logHi d : ℝ) / 1000000) / 0.693147) * (lBR + 2 * dHiR) :=
      mul_le_mul (by linarith only [hdiv_l2]) harg_le harg_nn (by positivity)
    have hdist : 5 * (Real.log x + 2 * δ) + (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ) =
        (5 + Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ) := by ring
    dsimp [extra, extraHiR]
    linarith only [h1, hprod, hdist]
  have hextraHi_nn : 0 ≤ extraHiR := by
    dsimp [extraHiR, lBR, dHiR]; positivity
  set errHiR : ℝ := ((φ - 1) / φ) * ((1 + 0.55 * dHiR) * p123HiR + extraHiR / (sqA : ℝ)) +
      (1 / φ) * (1 + 1.1 * dHiR) * (lBR + 2 * dHiR) ^ 2 / (8 * 3.141592) +
      (c / φ) * (1 + 1.2 * dHiR)
  have herr_le : err_hi ≤ errHiR := by
    have ht1a : (1 + 0.55 * δ) * p123 ≤ (1 + 0.55 * dHiR) * p123HiR := by
      have h1 : 1 + 0.55 * δ ≤ 1 + 0.55 * dHiR := by linarith only [hδ_le]
      have h2 : (1 + 0.55 * δ) * p123 ≤ (1 + 0.55 * δ) * p123HiR :=
        mul_le_mul_of_nonneg_left hp123_le (by positivity)
      have h3 : (1 + 0.55 * δ) * p123HiR ≤ (1 + 0.55 * dHiR) * p123HiR :=
        mul_le_mul_of_nonneg_right h1 hp123Hi_nn
      linarith only [h2, h3]
    have ht1b : extra / Real.sqrt x ≤ extraHiR / (sqA : ℝ) := by
      calc extra / Real.sqrt x ≤ extraHiR / Real.sqrt x := by gcongr
        _ ≤ extraHiR / (sqA : ℝ) := div_le_div_of_nonneg_left hextraHi_nn hsqA_pos hsqA
    have ht1 : ((φ - 1) / φ) * ((1 + 0.55 * δ) * p123 + extra / Real.sqrt x) ≤
        ((φ - 1) / φ) * ((1 + 0.55 * dHiR) * p123HiR + extraHiR / (sqA : ℝ)) := by
      apply mul_le_mul_of_nonneg_left (by linarith only [ht1a, ht1b]) (by positivity)
    have ht2 : (1 / φ) * (1 + 1.1 * δ) * (Real.log x + 2 * δ) ^ 2 / (8 * Real.pi) ≤
        (1 / φ) * (1 + 1.1 * dHiR) * (lBR + 2 * dHiR) ^ 2 / (8 * 3.141592) := by
      have hsq : (Real.log x + 2 * δ) ^ 2 ≤ (lBR + 2 * dHiR) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith only [hlogx_le, hδ_le]) 2
      have hnum : (1 / φ) * (1 + 1.1 * δ) * (Real.log x + 2 * δ) ^ 2 ≤
          (1 / φ) * (1 + 1.1 * dHiR) * (lBR + 2 * dHiR) ^ 2 := by
        have h1 : (1 / φ) * (1 + 1.1 * δ) ≤ (1 / φ) * (1 + 1.1 * dHiR) := by gcongr
        exact mul_le_mul h1 hsq (by positivity) (by positivity)
      calc (1 / φ) * (1 + 1.1 * δ) * (Real.log x + 2 * δ) ^ 2 / (8 * Real.pi)
          ≤ ((1 / φ) * (1 + 1.1 * dHiR) * (lBR + 2 * dHiR) ^ 2) / (8 * Real.pi) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ ((1 / φ) * (1 + 1.1 * dHiR) * (lBR + 2 * dHiR) ^ 2) / (8 * 3.141592) :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hpi_lo])
    have ht3 : (c / φ) * (1 + 1.2 * δ) ≤ (c / φ) * (1 + 1.2 * dHiR) := by gcongr
    dsimp [err_hi, errHiR]
    linarith only [ht1, ht2, ht3]
  have herr_qR : errHiR ≤ (sqA : ℝ) / ((3360 : ℝ) * lBR) := by
    have hcast : ((_ : ℚ) : ℝ) ≤ ((_ : ℚ) : ℝ) := Rat.cast_le.mpr herr_q
    rw [hph_eq, hph1_eq, hph2_eq] at hcast
    push_cast at hcast
    convert hcast using 1
    dsimp [errHiR, p123HiR, extraHiR, LUHiR, avgLHi, dHiR, lBR, c, φ]; ring
  have hrhs_le : (sqA : ℝ) / ((3360 : ℝ) * lBR) ≤ Real.sqrt x / ((3360 : ℝ) * Real.log x) := by
    calc (sqA : ℝ) / ((3360 : ℝ) * lBR)
        ≤ Real.sqrt x / ((3360 : ℝ) * lBR) := div_le_div_of_nonneg_right hsqA (by positivity)
      _ ≤ Real.sqrt x / ((3360 : ℝ) * Real.log x) :=
        div_le_div_of_nonneg_left hsx_pos.le (by positivity) (by linarith only [hlogx_le])
  have hmul : Real.sqrt x * err_hi ≤ x / ((3360 : ℝ) * Real.log x) := by
    calc Real.sqrt x * err_hi
        ≤ Real.sqrt x * (Real.sqrt x / ((3360 : ℝ) * Real.log x)) :=
          mul_le_mul_of_nonneg_left (herr_le.trans (herr_qR.trans hrhs_le)) hsx_pos.le
      _ = (Real.sqrt x * Real.sqrt x) / ((3360 : ℝ) * Real.log x) := by ring
      _ = x / ((3360 : ℝ) * Real.log x) := by rw [Real.mul_self_sqrt hx0.le]
  have hφ4 : 4 ≤ φ := by dsimp [φ]; rw [htot48]; norm_num
  have hφle : φ ≤ 48 := by dsimp [φ]; rw [htot48]; norm_num
  have hcHi : c ≤ 200 := by dsimp [c]; linarith only [hφle]
  have hcLo : 2 ≤ c := by dsimp [c]; linarith only [hφ4]
  have hdlt : (d : ℝ) < Real.sqrt x := by
    have hdR : (d : ℝ) ≤ 105 := by exact_mod_cast hd105.le
    linarith only [hdR, hsx_ge]
  have hDavg : ∀ [NeZero d],
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
        Real.log (χ.conductor : ℝ) ≤ (φ-1)*avgL := by
    intro _
    have h := (sum_log_cond_le_of_two_divisors hd3 hm1_1 hm2_1 hm1_dvd hm2_dvd hcop).2
    dsimp only [avgL]
    convert h using 1
    field_simp [hφm1_pos.ne']
  have hlow := Ap105Lower.lower_of_conductor hGRH hd3 ha hx12 hdlt hcLo hcHi havgL_nn hDavg
  have hLcap : Real.log x ≤ 33 := by
    have hlR : (lB : ℝ) ≤ 33000000 := by exact_mod_cast hcap
    apply hlogx_le.trans
    change (lB : ℝ) / 1000000 ≤ 33
    exact (div_le_iff₀ (by norm_num)).mpr (by linarith only [hlR])
  have hquot : Real.log (d : ℝ) / Real.log 2 ≤ 7 := by
    apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
    have hd32 : (d:ℝ) ≤ (2:ℝ)^7 := by exact_mod_cast (show d ≤ 2^7 by omega)
    have hl := Real.log_le_log (by exact_mod_cast (show 0 < d by omega)) hd32
    rw [Real.log_pow] at hl
    exact hl
  have hδmax : 4*φ/Real.sqrt x ≤ 1 := by
    apply (div_le_iff₀ hsx_pos).mpr
    linarith only [hφle, hsx_ge]
  have he := Ap105Budget.lower_le_upper (extra := extra) hφ4 hsx_pos hlogx_pos.le hLcap
    hLU_ge9 havgL_nn hquot Real.pi_pos hpi_hi hδmax
  have scaled := mul_le_mul_of_nonneg_left he hsx_pos.le
  change _ ≤ Real.sqrt x * err_hi at scaled
  have hboth := (hlow.trans scaled).trans hmul
  exact abs_le.mpr ⟨by linarith only [hboth], by linarith only [hmain, hmul]⟩


private lemma log_pow_div_sqrt_antitone {k : ℕ} (hk : 1 ≤ k) {a b : ℝ}
    (ha : 0 < a) (hloga : 2 * (k : ℝ) ≤ Real.log a) (hab : a ≤ b) :
    (Real.log b) ^ k / Real.sqrt b ≤ (Real.log a) ^ k / Real.sqrt a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hrewrite : ∀ {x : ℝ}, 0 < x →
      (Real.log x) ^ k / Real.sqrt x = (Real.log x) ^ k * Real.exp (-(Real.log x) / 2) := by
    intro x hx
    have hsq : Real.sqrt x = Real.exp (Real.log x / 2) := by
      refine (Real.sqrt_eq_iff_mul_self_eq hx.le (Real.exp_pos _).le).mpr ?_
      rw [← Real.exp_add]
      have hhalf : Real.log x / 2 + Real.log x / 2 = Real.log x := by ring
      rw [hhalf, Real.exp_log hx]
    rw [hsq, div_eq_mul_inv, ← Real.exp_neg]
    congr 2
    ring
  rw [hrewrite ha, hrewrite hb]
  let f : ℝ → ℝ := fun u => u ^ k * Real.exp (-u / 2)
  have hderiv : ∀ u : ℝ,
      HasDerivAt f (((k : ℝ) - u / 2) * u ^ (k - 1) * Real.exp (-u / 2)) u := by
    intro u
    have h1 : HasDerivAt (fun t : ℝ => t ^ k) ((k : ℝ) * u ^ (k - 1)) u := hasDerivAt_pow k u
    have h2 : HasDerivAt (fun t : ℝ => -t / 2) (-1 / 2 : ℝ) u := by
      simpa using ((hasDerivAt_id u).neg.div_const (2 : ℝ))
    have h3 : HasDerivAt (fun t : ℝ => Real.exp (-t / 2)) (Real.exp (-u / 2) * (-1 / 2)) u :=
      h2.exp
    have h4 := h1.mul h3
    convert h4 using 1
    cases k with
    | zero => omega
    | succ m =>
      simp only [Nat.succ_sub_one, pow_succ]
      ring
  have hanti : AntitoneOn f (Set.Ici (2 * (k : ℝ))) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) ?_ ?_ ?_
    · exact (Differentiable.continuous fun u => (hderiv u).differentiableAt).continuousOn
    · exact fun u _ => (hderiv u).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ici, Set.mem_Ioi] at hu
      have hu0 : 0 ≤ u := by
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith only [hu, hk0]
      rw [(hderiv u).deriv]
      have hfac : (k : ℝ) - u / 2 ≤ 0 := by linarith only [hu]
      have hpow : 0 ≤ u ^ (k - 1) := pow_nonneg hu0 _
      have hexp : 0 ≤ Real.exp (-u / 2) := (Real.exp_pos _).le
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hfac hpow) hexp
  have hlog_le : Real.log a ≤ Real.log b := Real.log_le_log ha hab
  exact hanti hloga (hloga.trans hlog_le) hlog_le

private lemma logLo_2e14_ge : 32929000 ≤ logLo 200000000000000 := by decide +kernel
private lemma logHi_2e14_le : logHi 200000000000000 ≤ 32930000 := by decide +kernel
private lemma logHi_105_le : logHi 105 ≤ 4654000 := by decide +kernel

private lemma tail_bound_of_grh (hGRH : GRHHyp) {d a n : ℕ}
    (hd3 : 3 ≤ d) (hd105 : d ≤ 105) (ha : Nat.Coprime a d) (hn : 200000000000000 ≤ n) :
    |psiAP (n : ℝ) d a - (n : ℝ) / (d.totient : ℝ)| ≤ (n : ℝ) / ((3360 : ℝ) * Real.log (n : ℝ)) := by
  set x : ℝ := (n : ℝ)
  set x0 : ℝ := (200000000000000 : ℝ)
  have hx0_le : x0 ≤ x := by dsimp [x0, x]; exact_mod_cast hn
  have hx0_pos : 0 < x0 := by positivity
  have hx_pos : 0 < x := lt_of_lt_of_le hx0_pos hx0_le
  have hx100 : (100 : ℝ) ≤ x := by linarith only [hx0_le]
  have hgm := Conjectures.Goldbach.GmUnsmoothPsiAp hGRH x d a hx100 hd3 ha
  have hlogx0_bounds := logLo_le_log_le_logHi (n := 200000000000000) (by norm_num)
  have hlogx0_lo : (32.929 : ℝ) ≤ Real.log x0 := by
    have h1 : (32929000 : ℝ) ≤ (logLo 200000000000000 : ℝ) := by exact_mod_cast logLo_2e14_ge
    have h2 : (logLo 200000000000000 : ℝ) / 1000000 ≤ Real.log x0 := by simpa [x0] using hlogx0_bounds.1
    linarith only [h1, h2]
  have hlogx0_hi : Real.log x0 ≤ (32.93 : ℝ) := by
    have h1 : (logHi 200000000000000 : ℝ) ≤ 32930000 := by exact_mod_cast logHi_2e14_le
    have h2 : Real.log x0 ≤ (logHi 200000000000000 : ℝ) / 1000000 := by simpa [x0] using hlogx0_bounds.2
    linarith only [h1, h2]
  have hlogx_pos : 0 < Real.log x := by
    have := Real.log_le_log hx0_pos hx0_le
    linarith only [this, hlogx0_lo]
  have hlogd_hi : Real.log (d : ℝ) ≤ (4.654 : ℝ) := by
    have h1 : Real.log (d : ℝ) ≤ Real.log (105 : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < d)) (by exact_mod_cast hd105)
    have h2 := (logLo_le_log_le_logHi (n := 105) (by norm_num)).2
    have h3 : (logHi 105 : ℝ) ≤ 4654000 := by exact_mod_cast logHi_105_le
    push_cast at h2
    linarith only [h1, h2, h3]
  have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
  have hsqx0 : (14142135 : ℝ) ≤ Real.sqrt x0 := Real.le_sqrt_of_sq_le (by norm_num [x0])
  have hsqx0_pos : 0 < Real.sqrt x0 := by linarith only [hsqx0]
  have hanti1 : Real.log x / Real.sqrt x ≤ Real.log x0 / Real.sqrt x0 := by
    simpa only [pow_one] using
      log_pow_div_sqrt_antitone (k := 1) le_rfl hx0_pos (by push_cast; linarith only [hlogx0_lo]) hx0_le
  have hanti2 : (Real.log x) ^ 2 / Real.sqrt x ≤ (Real.log x0) ^ 2 / Real.sqrt x0 :=
    log_pow_div_sqrt_antitone (k := 2) (by norm_num) hx0_pos (by push_cast; linarith only [hlogx0_lo]) hx0_le
  have hanti3 : (Real.log x) ^ 3 / Real.sqrt x ≤ (Real.log x0) ^ 3 / Real.sqrt x0 :=
    log_pow_div_sqrt_antitone (k := 3) (by norm_num) hx0_pos (by push_cast; linarith only [hlogx0_lo]) hx0_le
  have hpi_lo : (3.1415 : ℝ) ≤ Real.pi := Real.pi_gt_d4.le
  have hq1 : Real.log x0 / Real.sqrt x0 ≤ 32.93 / 14142135 := by
    calc Real.log x0 / Real.sqrt x0 ≤ 32.93 / Real.sqrt x0 := by gcongr
      _ ≤ 32.93 / 14142135 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqx0
  have hq2 : (Real.log x0) ^ 2 / Real.sqrt x0 ≤ 32.93 ^ 2 / 14142135 := by
    have hsq_le : (Real.log x0) ^ 2 ≤ 32.93 ^ 2 := by nlinarith only [hlogx0_lo, hlogx0_hi]
    calc (Real.log x0) ^ 2 / Real.sqrt x0 ≤ 32.93 ^ 2 / Real.sqrt x0 := by gcongr
      _ ≤ 32.93 ^ 2 / 14142135 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqx0
  have hq3 : (Real.log x0) ^ 3 / Real.sqrt x0 ≤ 32.93 ^ 3 / 14142135 := by
    have hcb_le : (Real.log x0) ^ 3 ≤ 32.93 ^ 3 :=
      pow_le_pow_left₀ (by linarith only [hlogx0_lo]) hlogx0_hi 3
    calc (Real.log x0) ^ 3 / Real.sqrt x0 ≤ 32.93 ^ 3 / Real.sqrt x0 := by gcongr
      _ ≤ 32.93 ^ 3 / 14142135 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqx0
  have ht1 : (Real.log x) ^ 3 / Real.sqrt x / (8 * Real.pi) ≤ (32.93 ^ 3 / 14142135) / (8 * 3.1415) := by
    calc (Real.log x) ^ 3 / Real.sqrt x / (8 * Real.pi)
        ≤ (32.93 ^ 3 / 14142135) / (8 * Real.pi) :=
          div_le_div_of_nonneg_right (hanti3.trans hq3) (by positivity)
      _ ≤ (32.93 ^ 3 / 14142135) / (8 * 3.1415) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hpi_lo])
  have ht2 : Real.log (d : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) / (2 * Real.pi) ≤
      4.654 * (32.93 ^ 2 / 14142135) / (2 * 3.1415) := by
    have hnum : Real.log (d : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) ≤ 4.654 * (32.93 ^ 2 / 14142135) :=
      mul_le_mul hlogd_hi (hanti2.trans hq2) (by positivity) (by norm_num)
    calc Real.log (d : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) / (2 * Real.pi)
        ≤ (4.654 * (32.93 ^ 2 / 14142135)) / (2 * Real.pi) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ (4.654 * (32.93 ^ 2 / 14142135)) / (2 * 3.1415) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hpi_lo])
  have ht3 : (3 / 4 : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) ≤ (3 / 4 : ℝ) * (32.93 ^ 2 / 14142135) :=
    mul_le_mul_of_nonneg_left (hanti2.trans hq2) (by norm_num)
  have ht4 : (1 / 2 : ℝ) * Real.log (d : ℝ) * (Real.log x / Real.sqrt x) ≤
      (1 / 2 : ℝ) * 4.654 * (32.93 / 14142135) := by
    have h1 : (1 / 2 : ℝ) * Real.log (d : ℝ) ≤ (1 / 2 : ℝ) * 4.654 := by linarith only [hlogd_hi]
    exact mul_le_mul h1 (hanti1.trans hq1) (by positivity) (by norm_num)
  have hratio : 3360 * ((Real.log x) ^ 3 / Real.sqrt x / (8 * Real.pi) +
      Real.log (d : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) / (2 * Real.pi) +
      (3 / 4 : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) +
      (1 / 2 : ℝ) * Real.log (d : ℝ) * (Real.log x / Real.sqrt x)) ≤ 1 := by
    linarith only [ht1, ht2, ht3, ht4]
  have hsqx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hden_pos : 0 < (3360 : ℝ) * Real.log x := by positivity
  have hgm_le : Real.sqrt x * ((Real.log x) ^ 2 / (8 * Real.pi) +
      Real.log (d : ℝ) * Real.log x / (2 * Real.pi) +
      (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (d : ℝ)) ≤ x / ((3360 : ℝ) * Real.log x) := by
    rw [le_div_iff₀ hden_pos]
    have hlhs : Real.sqrt x * ((Real.log x) ^ 2 / (8 * Real.pi) +
        Real.log (d : ℝ) * Real.log x / (2 * Real.pi) +
        (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (d : ℝ)) * ((3360 : ℝ) * Real.log x) =
        x * (3360 * ((Real.log x) ^ 3 / Real.sqrt x / (8 * Real.pi) +
          Real.log (d : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) / (2 * Real.pi) +
          (3 / 4 : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) +
          (1 / 2 : ℝ) * Real.log (d : ℝ) * (Real.log x / Real.sqrt x))) := by
      have hsq2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
      field_simp [hsqx_pos.ne', Real.pi_ne_zero]
      nlinarith only [hsq2]
    rw [hlhs]
    nlinarith only [hratio, hx_pos]
  exact hgm.trans hgm_le

private lemma logHi_s0 : logHi 34440000000000 ≤ 31170279 := by decide +kernel
private lemma logHi_s1 : logHi 109900000000000 ≤ 32330632 := by decide +kernel
private lemma logHi_s2 : logHi 200000000000000 ≤ 32929380 := by decide +kernel

private lemma slab0_ok : checkMod 5385164 31170279 105 = true := by decide +kernel
private lemma slab1_ok : checkMod 5868560 32330632 105 = true := by decide +kernel
private lemma slab2_ok : checkMod 10483320 32929380 105 = true := by decide +kernel

/-- Analytic range for the modulus 105: for every residue class coprime to 105 and every
natural x at least 2.9e13 the class sum of the von Mangoldt function is within
x/(3360 log x) of x/phi(105). GRH is discharged through LFunction_ne_zero_of_half_lt_re. -/
theorem analytic (q a n : ℕ) (hq : q = 105) (ha : a.Coprime q)
    (hn : 29000000000000 ≤ n) :
    |(∑ k ∈ Finset.range (n + 1) with k % q = a % q, ArithmeticFunction.vonMangoldt k) -
      (n : ℝ) / (q.totient : ℝ)| ≤ (n : ℝ) / ((3360 : ℝ) * Real.log (n : ℝ)) := by
  subst hq
  have hd3 : 3 ≤ 105 := by norm_num
  rw [show (∑ k ∈ Finset.range (n+1) with k % 105 = a % 105, ArithmeticFunction.vonMangoldt k) =
    psiAP (n : ℝ) 105 a from sum_range_modEq_eq_psiAP n 105 a]
  by_cases top : 200000000000000 ≤ n
  · exact tail_bound_of_grh LFunction_ne_zero_of_half_lt_re hd3 le_rfl ha top
  have below : n ≤ 200000000000000 := by omega
  have hbase : (25000000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 25000000000000 ≤ n by omega)
  by_cases below0 : n ≤ 34440000000000
  · have hlo : (29000000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact checkMod_sound LFunction_ne_zero_of_half_lt_re slab0_ok ha hbase
      (Real.le_sqrt_of_sq_le (by push_cast; linarith only [hlo])) (by exact_mod_cast below0) (by decide)
      logHi_s0 rfl (by decide)
  by_cases below1 : n ≤ 109900000000000
  · have hlo : (34440000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 34440000000000 ≤ n by omega)
    exact checkMod_sound LFunction_ne_zero_of_half_lt_re slab1_ok ha hbase
      (Real.le_sqrt_of_sq_le (by push_cast; linarith only [hlo])) (by exact_mod_cast below1) (by decide)
      logHi_s1 rfl (by decide)
  have hlo : (109900000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 109900000000000 ≤ n by omega)
  exact checkMod_sound LFunction_ne_zero_of_half_lt_re slab2_ok ha hbase
    (Real.le_sqrt_of_sq_le (by push_cast; linarith only [hlo])) (by exact_mod_cast below) (by decide)
    logHi_s2 rfl (by decide)

end Ap105Upper
end

/-- The analytic piece in exactly the shape of the frozen statement, specialised to x3 at
least 2.9e13 (the hypotheses force x1 = 105). -/
theorem Ap105Analytic.frozen_shape : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Odd x1 →
    ¬Nat.Prime x1 → x2 < x1 → x2.Coprime x1 → (29000000000000 : ℕ) ≤ x3 → (100 : ℕ) < x1 →
    |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x12 -
      ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3) := by
  intro x1 x2 x3 _ h105 hodd hnp _ hcop hx h100
  have hq : x1 = 105 := by
    have h101 : x1 ≠ 101 := by rintro rfl; norm_num at hnp
    have h103 : x1 ≠ 103 := by rintro rfl; norm_num at hnp
    have h102 : x1 ≠ 102 := by rintro rfl; exact absurd hodd (by decide)
    have h104 : x1 ≠ 104 := by rintro rfl; exact absurd hodd (by decide)
    omega
  exact Ap105Upper.analytic x1 x2 x3 hq hcop hx

end
end


/-!
Final assembly (architect). The only gaps are the interface theorems of the data workstreams
(`hist_words_correct`, `count_*`, `scalar_*`, `lanes_exact`, `level_words_correct`,
`thresholds_correct`, `moments_correct`, `check_ref`); this file itself has none.

* q: 100 < x1 ≤ 105, odd, not prime forces x1 = 105.
* x ≥ 2.9e13: `Ap105Analytic.frozen_shape`.
* 1e12 ≤ x < 2.9e13: `Ap105BudgetMesh.band_of_nodes` on the nodes `Ap105Spec.xAt i`,
  i ≤ 55170, with node certificates from `check_all`.
-/

section
namespace Ap105Final
open Ap105Spec Ap105ResolvedCoarse Ap105BudgetMesh

/-- every residue a prime to 105 passes the reference check at every node -/
theorem check_all {a : ℕ} (ha : a < 105) (hc : a.Coprime 105) {i : ℕ} (hi : i ≤ 55170) :
    (refBox i).lo ≤ (Ap105ShortInt.shortBox 105 capB a (J i)).lo ∧
      (Ap105ShortInt.shortBox 105 capB a (J i)).hi ≤ (refBox i).hi := by
  obtain ⟨hlt, hres⟩ := Ap105Fourier.dl105_spec a ha hc
  have h := Ap105Checks.check_ref (Ap105Fourier.dl105 a) hlt i hi
  rwa [hres] at h

/-- the band 1e12 ≤ n < 2.9e13 -/
theorem band_main {a n : ℕ} (ha : a < 105) (hc : a.Coprime 105)
    (lo : 1000000000000 ≤ n) (hi : n < 29000000000000) :
    |Ap105Grid.psi 105 a n - (n:ℝ)/(Nat.totient 105)| ≤ (n:ℝ)/(3360*Real.log (n:ℝ)) :=
  band_of_nodes xAt (k := 55170) (by decide) (fun _ h => node_bottom h) (fun _ h => node_top h)
    (fun _ h => node_near h) (fun _ h => node_ok ha hc h (check_all ha hc h))
    (node_low.trans lo) (hi.le.trans node_high.le)

/-- 100 < q ≤ 105, q odd and not prime: q = 105 -/
theorem modulus_eq {x1 : ℕ} (h105 : x1 ≤ 105) (hodd : Odd x1) (hnp : ¬Nat.Prime x1) (h100 : 100 < x1) :
    x1 = 105 := by
  have h101 : x1 ≠ 101 := by rintro rfl; norm_num at hnp
  have h103 : x1 ≠ 103 := by rintro rfl; norm_num at hnp
  have h102 : x1 ≠ 102 := by rintro rfl; exact absurd hodd (by decide)
  have h104 : x1 ≠ 104 := by rintro rfl; exact absurd hodd (by decide)
  omega

end Ap105Final
end

theorem Conjectures.Cuts.Taskce118ba595c8acdefcfb4802 : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Odd x1 → ¬Nat.Prime x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → (100 : ℕ) < x1 → |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3)) := by
  intro x1 x2 x3 h3 h105 hodd hnp hlt hcop hx h100
  by_cases top : 29000000000000 ≤ x3
  · exact Ap105Analytic.frozen_shape x1 x2 x3 h3 h105 hodd hnp hlt hcop top h100
  have hq := Ap105Final.modulus_eq h105 hodd hnp h100
  subst hq
  exact Ap105Final.band_main hlt hcop (by norm_num at hx; exact hx) (by omega)
