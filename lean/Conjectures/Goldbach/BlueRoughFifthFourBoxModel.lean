import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod

section

namespace FourBox

def mesh : Nat := 1200
def first : Nat := 480
def cells : Nat := 320
def halfRoot : Nat := 600
def orderChange : Nat := 720
def scale : Nat := 1000000000

/-- Numerator and denominator of the maximum of `(R-1)/(R+1)` on cell `i`. -/
def logArgument (i : Nat) : Nat × Nat :=
  if i < orderChange then
    (5 * (i + 1) - 2 * mesh, 5 * (i + 1))
  else
    (2 * mesh - 3 * i, i)

def minProduct (i : Nat) : Nat := min (i * (mesh - i)) ((i + 1) * (mesh - (i + 1)))

def cellsWeight (i : Nat) : Nat := if i < halfRoot then 5 else 6

/-- The log upper polynomial at `a/b` has denominator `60*b^5`. -/
def logUpperNumerator (a b : Nat) : Nat :=
  120 * a * b^4 + 40 * a^3 * b^2 + 27 * a^5

def cellNumerator (i : Nat) : Nat :=
  let (a, b) := logArgument i
  cellsWeight i * mesh * logUpperNumerator a b

def cellDenominator (i : Nat) : Nat :=
  900 * minProduct i * (logArgument i).2^5

def cellUnits (i : Nat) : Nat :=
  let den := cellDenominator i
  (scale * cellNumerator i + den - 1) / den

def sumUnits : Nat :=
  (List.range cells).foldl (fun total j => total + cellUnits (first + j)) 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sumUnits_eq : sumUnits = 157591059 := by decide

theorem sumUnits_lt_target : sumUnits < 158000000 := by
  rw [sumUnits_eq]
  decide


end FourBox

end

noncomputable section

open Set MeasureTheory
open scoped BigOperators


namespace FourBox

private def logPoly (z : ℝ) : ℝ := 2*z + (2/3)*z^3 + (9/20)*z^5

private def logGap (z : ℝ) : ℝ := logPoly z - (Real.log (1+z) - Real.log (1-z))

private theorem logGap_deriv {z : ℝ} (h₀ : 0 ≤ z) (h₁ : z ≤ 1/3) :
    HasDerivAt logGap (z^4 * (1-9*z^2) / (4*(1-z^2))) z := by
  have hplus : 1 + z ≠ 0 := by linarith
  have hminus : 1 - z ≠ 0 := by linarith
  have hsq : 1 - z^2 ≠ 0 := by nlinarith
  have hId := hasDerivAt_id z
  have hA := (Real.hasDerivAt_log hplus).comp z ((hasDerivAt_const z (1:ℝ)).add hId)
  have hB := (Real.hasDerivAt_log hminus).comp z ((hasDerivAt_const z (1:ℝ)).sub hId)
  have hP := ((hId.const_mul (2:ℝ)).add ((hId.pow 3).const_mul (2/3:ℝ))).add
    ((hId.pow 5).const_mul (9/20:ℝ))
  unfold logGap logPoly
  convert hP.sub (hA.sub hB) using 1
  · rfl
  · simp only [id_eq, zero_add, zero_sub, mul_one, mul_neg]
    norm_num
    field_simp [hplus, hminus, hsq]
    ring

private theorem logRatio_le {z : ℝ} (h₀ : 0 ≤ z) (h₁ : z ≤ 1/3) :
    Real.log ((1+z)/(1-z)) ≤ logPoly z := by
  have hF : ∀ x ∈ Icc (0:ℝ) (1/3),
      HasDerivAt logGap (x^4*(1-9*x^2)/(4*(1-x^2))) x :=
    fun _ hx => logGap_deriv hx.1 hx.2
  have hcont : ContinuousOn logGap (Icc (0:ℝ) (1/3)) :=
    fun x hx => (hF x hx).continuousAt.continuousWithinAt
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0:ℝ) (1/3)) hcont
    (fun x hx => (hF x (interior_subset hx)).hasDerivWithinAt) (fun x hx => by
      have hx' := interior_subset hx
      have hmul := mul_nonneg (show 0 ≤ 1-3*x by linarith [hx'.2])
        (show 0 ≤ 1+3*x by linarith [hx'.1])
      have hsq : 0 < 1-x^2 := by nlinarith [hx'.1, hx'.2]
      exact div_nonneg (mul_nonneg (pow_nonneg hx'.1 _) (by nlinarith)) (by positivity))
  have h := hm (show (0:ℝ) ∈ Icc 0 (1/3) by constructor <;> norm_num) ⟨h₀,h₁⟩ h₀
  rw [Real.log_div (by linarith) (by linarith)]
  have hz : logGap 0 = 0 := by norm_num [logGap, logPoly]
  rw [hz] at h
  exact sub_nonneg.mp h

private def point (i : Nat) : ℝ := (i:ℝ)/1200

private theorem point_mono {i j : Nat} (h : i ≤ j) : point i ≤ point j := by
  unfold point
  gcongr

private def zLeft (s : ℝ) : ℝ := (5*s-2)/(5*s)
private def zRight (s : ℝ) : ℝ := (2-3*s)/s

def integrand (left : Bool) (k : Nat) (s : ℝ) : ℝ :=
  let z := if left then zLeft s else zRight s
  (k:ℝ)/15 * Real.log ((1+z)/(1-z)) / (s*(1-s))

private theorem zLeft_bounds {s : ℝ} (h₀ : 2/5 ≤ s) (h₁ : s ≤ 3/5) :
    0 ≤ zLeft s ∧ zLeft s ≤ 1/3 := by
  have hd : 0 < 5*s := by linarith
  exact ⟨div_nonneg (by linarith) hd.le, (div_le_iff₀ hd).2 (by linarith)⟩

private theorem zRight_bounds {s : ℝ} (h₀ : 3/5 ≤ s) (h₁ : s ≤ 2/3) :
    0 ≤ zRight s ∧ zRight s ≤ 1/3 := by
  have hd : 0 < s := by linarith
  exact ⟨div_nonneg (by linarith) hd.le, (div_le_iff₀ hd).2 (by linarith)⟩

private theorem zLeft_mono {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : zLeft s ≤ zLeft t := by
  unfold zLeft
  apply (div_le_div_iff₀ (by positivity) (by linarith)).2
  nlinarith

private theorem zRight_antitone {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    zRight t ≤ zRight s := by
  unfold zRight
  apply (div_le_div_iff₀ (hs.trans_le hst) hs).2
  nlinarith

private theorem cellUnits_upper (i : Nat) (hd : 0 < cellDenominator i) :
    (cellNumerator i:ℝ)/(cellDenominator i) ≤ (cellUnits i:ℝ)/scale := by
  let a := scale * cellNumerator i
  let d := cellDenominator i
  change (cellNumerator i:ℝ)/(d:ℝ) ≤ (((a+d-1)/d:ℕ):ℝ)/(scale:ℝ)
  have hmod : (a+d-1) % d < d := Nat.mod_lt _ (show 0 < d from hd)
  have hdecomp := Nat.mod_add_div (a+d-1) d
  have hn : a ≤ d * ((a+d-1)/d) := by omega
  apply (div_le_div_iff₀ (by exact_mod_cast hd) (by norm_num [scale])).2
  exact_mod_cast (by simpa [a, Nat.mul_comm] using hn)


private theorem logPoly_mono {z t : ℝ} (hz : 0 ≤ z) (h : z ≤ t) :
    logPoly z ≤ logPoly t := by
  unfold logPoly
  gcongr

private theorem logPoly_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ logPoly z := by
  unfold logPoly
  positivity

private theorem left_endpoint {i : ℕ} (hi : 480 ≤ i) (ht : i < 720) :
    zLeft (point (i+1)) = (logArgument i).1 / ((logArgument i).2 : ℝ) := by
  have hsub : 2 * mesh ≤ 5 * (i+1) := by unfold mesh; omega
  unfold logArgument orderChange
  rw [ite_eq_left ht]
  push_cast [Nat.cast_sub hsub]
  simp only [zLeft, point, mesh, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  have h : (i:ℝ) + 1 ≠ 0 := by positivity
  field_simp

private theorem right_endpoint {i : ℕ} (hi : 720 ≤ i) (ht : i < 800) :
    zRight (point i) = (logArgument i).1 / ((logArgument i).2 : ℝ) := by
  have hsub : 3*i ≤ 2*mesh := by unfold mesh; omega
  unfold logArgument orderChange
  rw [ite_eq_right (Nat.not_lt.mpr hi)]
  push_cast [Nat.cast_sub hsub]
  simp only [zRight, point, mesh, Nat.cast_ofNat]
  have h : (i : ℝ) ≠ 0 := by exact_mod_cast (show i ≠ 0 by omega)
  field_simp

private theorem cell_b_pos {i : ℕ} (hi : 480 ≤ i) :
    0 < (logArgument i).2 := by
  unfold logArgument orderChange
  split <;> omega

private theorem minProduct_pos {i : ℕ} (hi : 480 ≤ i) (ht : i < 800) :
    0 < minProduct i := by
  unfold minProduct mesh
  exact lt_min (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (by omega))

private theorem cell_denom_pos {i : ℕ} (hi : 480 ≤ i) (ht : i < 800) :
    0 < cellDenominator i := by
  unfold cellDenominator
  have := minProduct_pos hi ht
  have := cell_b_pos hi
  positivity

private theorem minProduct_le {i : ℕ} (ht : i < 800) {s : ℝ}
    (hs : s ∈ Icc (point i) (point (i+1))) :
    (minProduct i : ℝ)/1200^2 ≤ s*(1-s) := by
  have ha : i ≤ mesh := by unfold mesh; omega
  have hb : i+1 ≤ mesh := by unfold mesh; omega
  have hA : (minProduct i : ℝ)/1200^2 ≤ point i * (1-point i) := by
    have hm : (minProduct i : ℝ) ≤ ((i * (mesh-i) : ℕ) : ℝ) := by
      exact_mod_cast (min_le_left (i*(mesh-i)) ((i+1)*(mesh-(i+1))))
    push_cast [Nat.cast_sub ha] at hm
    simp only [point, mesh, Nat.cast_ofNat] at hm ⊢
    nlinarith
  have hB : (minProduct i : ℝ)/1200^2 ≤ point (i+1) * (1-point (i+1)) := by
    have hm : (minProduct i : ℝ) ≤ (((i+1) * (mesh-(i+1)) : ℕ) : ℝ) := by
      exact_mod_cast (min_le_right (i*(mesh-i)) ((i+1)*(mesh-(i+1))))
    push_cast [Nat.cast_sub hb] at hm
    simp only [point, mesh, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hm ⊢
    nlinarith
  by_cases h : s + point i ≤ 1
  · refine hA.trans ?_
    nlinarith [mul_nonneg (sub_nonneg.mpr hs.1) (show 0 ≤ 1-s-point i by linarith)]
  · refine hB.trans ?_
    nlinarith [mul_nonneg (sub_nonneg.mpr hs.2)
      (show 0 ≤ s+point (i+1)-1 by linarith [le_of_not_ge h, hs.1, hs.2])]

private theorem cell_formula {i : ℕ} (hi : 480 ≤ i) (ht : i < 800) :
    (1/1200:ℝ) * ((cellsWeight i : ℝ)/15 *
      logPoly ((logArgument i).1 / ((logArgument i).2 : ℝ)) /
      ((minProduct i : ℝ)/1200^2)) = (cellNumerator i : ℝ)/cellDenominator i := by
  have hb : ((logArgument i).2 : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (cell_b_pos hi))
  have hd : (minProduct i : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (minProduct_pos hi ht))
  simp only [cellNumerator, cellDenominator, mesh, logUpperNumerator, logPoly,
    Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  field_simp
  ring

private theorem cell_integral_le {i k : ℕ} {left : Bool}
    (hi : 480 ≤ i) (ht : i < 800) (hk : k = cellsWeight i)
    (hz : ∀ s ∈ Icc (point i) (point (i+1)),
      let z := if left then zLeft s else zRight s
      0 ≤ z ∧ z ≤ 1/3 ∧ z ≤ (logArgument i).1 / ((logArgument i).2 : ℝ))
    (hint : IntervalIntegrable (integrand left k) volume (point i) (point (i+1))) :
    (∫ s in point i..point (i+1), integrand left k s) ≤ (cellUnits i : ℝ)/scale := by
  subst k
  let top : ℝ := (cellsWeight i : ℝ)/15 *
    logPoly ((logArgument i).1 / ((logArgument i).2 : ℝ)) /
      ((minProduct i : ℝ)/1200^2)
  have hstep : point i ≤ point (i+1) := point_mono (by omega)
  have hm : 0 < (minProduct i : ℝ)/1200^2 := by
    have hd : 0 < (minProduct i : ℝ) := by exact_mod_cast (minProduct_pos hi ht)
    positivity
  have hmon : ∀ s ∈ Icc (point i) (point (i+1)), integrand left (cellsWeight i) s ≤ top := by
    intro s hs
    obtain ⟨hz0, hz1, hza⟩ := hz s hs
    have hden := minProduct_le ht hs
    have hlog := (logRatio_le hz0 hz1).trans (logPoly_mono hz0 hza)
    unfold integrand top
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by positivity))
      (hm.le.trans hden)).trans ?_
    exact div_le_div_of_nonneg_left (mul_nonneg (by positivity)
      (logPoly_nonneg (hz0.trans hza))) hm hden
  calc
    _ ≤ ∫ _ in point i..point (i+1), top :=
      intervalIntegral.integral_mono_on hstep hint (intervalIntegrable_const) hmon
    _ = (cellNumerator i : ℝ)/cellDenominator i := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have hw : point (i+1) - point i = 1/1200 := by push_cast [point]; ring
      rw [hw]
      exact cell_formula hi ht
    _ ≤ _ := cellUnits_upper i (cell_denom_pos hi ht)


private def domain (left : Bool) : Set ℝ :=
  if left then Icc (2/5) (3/5) else Icc (3/5) (2/3)

private theorem in_domain {i : ℕ} {left : Bool} (hi : 480 ≤ i) (ht : i < 800)
    (hleft : left = decide (i < 720)) :
    Icc (point i) (point (i+1)) ⊆ domain left := by
  intro s hs
  by_cases h : i < 720
  · have hL : left = true := by simp [hleft, h]
    have ha := (point_mono hi).trans hs.1
    have hb := hs.2.trans (point_mono (show i+1 ≤ 720 by omega))
    norm_num [domain, hL, point] at ha hb ⊢
    constructor <;> linarith
  · have hL : left = false := by simp [hleft, h]
    have ha := (point_mono (show 720 ≤ i by omega)).trans hs.1
    have hb := hs.2.trans (point_mono (show i+1 ≤ 800 by omega))
    norm_num [domain, hL, point] at ha hb ⊢
    constructor <;> linarith

private theorem integrand_cont (left : Bool) (k : ℕ) :
    ContinuousOn (integrand left k) (domain left) := by
  let z : ℝ → ℝ := fun s => if left then zLeft s else zRight s
  have hs : ∀ s ∈ domain left, 0 < s ∧ s < 1 := by
    cases left <;> intro s h <;> simp [domain] at h <;>
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hz : ∀ s ∈ domain left, 0 ≤ z s ∧ z s ≤ 1/3 := by
    cases left <;> intro s h <;> simp [domain] at h
    · simpa [z] using zRight_bounds h.1 h.2
    · simpa [z] using zLeft_bounds h.1 h.2
  have cz : ContinuousOn z (domain left) := by
    cases left
    · simp only [z, Bool.false_eq_true, ite_false, zRight]
      exact (by fun_prop : ContinuousOn (fun s : ℝ => 2-3*s) _).div
        continuousOn_id (fun s h => (hs s h).1.ne')
    · simp only [z, ite_true, zLeft]
      exact (by fun_prop : ContinuousOn (fun s : ℝ => 5*s-2) _).div
        (by fun_prop) (fun s h => by linarith [(hs s h).1])
  have cr : ContinuousOn (fun s => (1+z s)/(1-z s)) (domain left) :=
    (continuousOn_const.add cz).div (continuousOn_const.sub cz)
      (fun s h => by linarith [(hz s h).2])
  have cl : ContinuousOn (fun s => Real.log ((1+z s)/(1-z s))) (domain left) :=
    cr.log (fun s h => ne_of_gt (div_pos (by linarith [(hz s h).1]) (by linarith [(hz s h).2])))
  exact (continuousOn_const.mul cl).div (by fun_prop)
    (fun s h => ne_of_gt (mul_pos (hs s h).1 (sub_pos.mpr (hs s h).2)))

private theorem cell_integrable {i k : ℕ} {left : Bool} (hi : 480 ≤ i) (ht : i < 800)
    (hleft : left = decide (i < 720)) :
    IntervalIntegrable (integrand left k) volume (point i) (point (i+1)) := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (point_mono (Nat.le_succ i))]
  exact (integrand_cont left k).mono (in_domain hi ht hleft)

private theorem cell_le {i k : ℕ} {left : Bool} (hi : 480 ≤ i) (ht : i < 800)
    (hleft : left = decide (i < 720)) (hk : k = cellsWeight i) :
    (∫ s in point i..point (i+1), integrand left k s) ≤ (cellUnits i : ℝ)/scale := by
  refine cell_integral_le hi ht hk ?_ (cell_integrable hi ht hleft)
  intro s hs
  have hd := in_domain hi ht hleft hs
  by_cases h : i < 720
  · have hL : left = true := by simp [hleft, h]
    simp [domain, hL] at hd
    simp only [hL, ite_true]
    refine ⟨(zLeft_bounds hd.1 hd.2).1, (zLeft_bounds hd.1 hd.2).2, ?_⟩
    rw [← left_endpoint hi h]
    exact zLeft_mono (by linarith [hd.1]) hs.2
  · have hL : left = false := by simp [hleft, h]
    simp [domain, hL] at hd
    simp only [hL, Bool.false_eq_true, ite_false]
    rw [← right_endpoint (Nat.le_of_not_gt h) ht]
    have hp := point_mono (show 480 ≤ i from hi)
    have hpos : 0 < point i := lt_of_lt_of_le (by norm_num [point]) hp
    exact ⟨(zRight_bounds hd.1 hd.2).1, (zRight_bounds hd.1 hd.2).2,
      zRight_antitone hpos hs.1⟩

private theorem block_le (left : Bool) (k a n : ℕ)
    (h : ∀ j < n, 480 ≤ a+j ∧ a+j < 800 ∧
      left = decide (a+j < 720) ∧ k = cellsWeight (a+j)) :
    (∫ s in point a..point (a+n), integrand left k s) ≤
      ∑ j ∈ Finset.range n, (cellUnits (a+j) : ℝ)/scale := by
  let points := fun j : ℕ => point (a+j)
  have hint (j : ℕ) (hj : j < n) :
      IntervalIntegrable (integrand left k) volume (points j) (points (j+1)) := by
    obtain ⟨hi, ht, hl, _⟩ := h j hj
    simpa only [points, Nat.add_assoc] using cell_integrable (k := k) hi ht hl
  have heq := intervalIntegral.sum_integral_adjacent_intervals hint
  change (∑ j ∈ Finset.range n, ∫ s in points j..points (j+1), integrand left k s) =
    (∫ s in point a..point (a+n), integrand left k s) at heq
  rw [← heq]
  apply Finset.sum_le_sum
  intro j hj
  obtain ⟨hi, ht, hl, hk⟩ := h j (Finset.mem_range.mp hj)
  simpa only [points, Nat.add_assoc] using cell_le hi ht hl hk

private theorem fold_units (n : ℕ) :
    (List.range n).foldl (fun total j => total + cellUnits (first+j)) 0 =
      ∑ j ∈ Finset.range n, cellUnits (first+j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.foldl_append, Finset.sum_range_succ, ← ih]; rfl

/-- The three integral pieces split at the half-root and ordering cutoffs. -/
def modelIntegral : ℝ :=
    (∫ s in (2/5 : ℝ)..1/2, integrand true 5 s) +
    (∫ s in (1/2 : ℝ)..3/5, integrand true 6 s) +
    (∫ s in (3/5 : ℝ)..2/3, integrand false 6 s)

theorem modelIntegral_le_certificate : modelIntegral ≤ (sumUnits : ℝ)/scale := by
  have hA := block_le true 5 480 120 (by
    intro j hj
    have h1 : 480+j < 720 := by omega
    have h2 : 480+j < 600 := by omega
    exact ⟨by omega, by omega, by simp [h1], by simp [cellsWeight, halfRoot, h2]⟩)
  have hB := block_le true 6 600 120 (by
    intro j hj
    have h1 : 600+j < 720 := by omega
    have h2 : ¬ 600+j < 600 := by omega
    exact ⟨by omega, by omega, by simp [h1], by simp [cellsWeight, halfRoot, h2]⟩)
  have hC := block_le false 6 720 80 (by
    intro j hj
    have h1 : ¬ 720+j < 720 := by omega
    have h2 : ¬ 720+j < 600 := by omega
    exact ⟨by omega, by omega, by simp [h1], by simp [cellsWeight, halfRoot, h2]⟩)
  have h := add_le_add (add_le_add hA hB) hC
  have hsum : (∑ j ∈ Finset.range 120, (cellUnits (480+j) : ℝ)/scale) +
      (∑ j ∈ Finset.range 120, (cellUnits (600+j) : ℝ)/scale) +
      (∑ j ∈ Finset.range 80, (cellUnits (720+j) : ℝ)/scale) =
      (sumUnits : ℝ)/scale := by
    unfold sumUnits
    rw [fold_units, Nat.cast_sum, Finset.sum_div]
    change _ = ∑ j ∈ Finset.range ((120+120)+80), (cellUnits (480+j) : ℝ)/scale
    rw [Finset.sum_range_add, Finset.sum_range_add]
    simp only [Nat.add_left_comm 480, ← Nat.add_assoc]
  rw [hsum] at h
  simpa only [modelIntegral, show point 480 = 2/5 by norm_num [point],
    show point (480+120) = 1/2 by norm_num [point],
    show point 600 = 1/2 by norm_num [point],
    show point (600+120) = 3/5 by norm_num [point],
    show point 720 = 3/5 by norm_num [point],
    show point (720+80) = 2/3 by norm_num [point]] using h

theorem modelIntegral_lt_target : modelIntegral < (158/1000:ℝ) :=
  modelIntegral_le_certificate.trans_lt (by rw [sumUnits_eq]; norm_num [scale])

private theorem left_ratio (s : ℝ) (hs : s ∈ Icc (2/5 : ℝ) (3/5)) :
    (1+zLeft s)/(1-zLeft s) = 5*s-1 := by
  have hp : s ≠ 0 := by linarith [hs.1]
  have hq : 1-zLeft s ≠ 0 := by linarith [(zLeft_bounds hs.1 hs.2).2]
  apply (div_eq_iff hq).mpr
  unfold zLeft
  field_simp
  ring

private theorem right_ratio (s : ℝ) (hs : s ∈ Icc (3/5 : ℝ) (2/3)) :
    (1+zRight s)/(1-zRight s) = (1-s)/(2*s-1) := by
  have hp : s ≠ 0 := by linarith [hs.1]
  have hq : 1-zRight s ≠ 0 := by linarith [(zRight_bounds hs.1 hs.2).2]
  have hr : 2*s-1 ≠ 0 := by linarith [hs.1]
  apply (div_eq_iff hq).mpr
  unfold zRight
  field_simp
  ring

/-- The paper's integral, split at 1/2 and 3/5, with the explicit log arguments. -/
theorem paperIntegral_le_certificate :
    (∫ s in (2/5 : ℝ)..1/2, (1/3)*Real.log (5*s-1)/(s*(1-s))) +
    (∫ s in (1/2 : ℝ)..3/5, (2/5)*Real.log (5*s-1)/(s*(1-s))) +
    (∫ s in (3/5 : ℝ)..2/3, (2/5)*Real.log ((1-s)/(2*s-1))/(s*(1-s))) ≤
      (sumUnits : ℝ)/scale := by
  have hA : (∫ s in (2/5 : ℝ)..1/2, integrand true 5 s) =
      ∫ s in (2/5 : ℝ)..1/2, (1/3)*Real.log (5*s-1)/(s*(1-s)) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num)]
    intro s hs
    simp only [integrand, ite_true]
    rw [left_ratio s ⟨hs.1, hs.2.trans (by norm_num)⟩]
    norm_num
  have hB : (∫ s in (1/2 : ℝ)..3/5, integrand true 6 s) =
      ∫ s in (1/2 : ℝ)..3/5, (2/5)*Real.log (5*s-1)/(s*(1-s)) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num)]
    intro s hs
    simp only [integrand, ite_true]
    rw [left_ratio s ⟨(by norm_num : (2/5 : ℝ) ≤ 1/2).trans hs.1, hs.2⟩]
    norm_num
  have hC : (∫ s in (3/5 : ℝ)..2/3, integrand false 6 s) =
      ∫ s in (3/5 : ℝ)..2/3, (2/5)*Real.log ((1-s)/(2*s-1))/(s*(1-s)) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num)]
    intro s hs
    simp only [integrand, Bool.false_eq_true, ite_false]
    rw [right_ratio s hs]
    norm_num
  simpa only [modelIntegral, hA, hB, hC] using modelIntegral_le_certificate

theorem paperIntegral_lt_target :
    (∫ s in (2/5 : ℝ)..1/2, (1/3)*Real.log (5*s-1)/(s*(1-s))) +
    (∫ s in (1/2 : ℝ)..3/5, (2/5)*Real.log (5*s-1)/(s*(1-s))) +
    (∫ s in (3/5 : ℝ)..2/3, (2/5)*Real.log ((1-s)/(2*s-1))/(s*(1-s))) < (158/1000:ℝ) :=
  paperIntegral_le_certificate.trans_lt (by rw [sumUnits_eq]; norm_num [scale])


end FourBox

end

noncomputable section

open scoped BigOperators


namespace FourBox

def localFactor (N : ℕ) : ℝ :=
  ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2)

def twinFactor : ℝ :=
  ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1

def mainScale (N : ℕ) : ℝ :=
  2 * twinFactor * localFactor N * N / (Real.log N)^2

def boxes (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  let P := (Finset.Icc 2 N).filter Nat.Prime
  (P.product (P.product P)).filter (fun i =>
    let u := i.1
    let v := i.2.1
    let w := i.2.2
    u < v ∧ v < w ∧ N < u^5 ∧ (u*v).Coprime N ∧ N < 3*u*v*w ∧ 3*u*v*w < 2*N)

def boxSum (N : ℕ) : ℝ :=
  ∑ i ∈ boxes N, (if (i.1*i.2.1)^2 ≤ N then (1:ℝ) else 6/5) *
    2 * twinFactor * localFactor (i.1*i.2.1*N) / Real.log (N-i.1*i.2.1*i.2.2)

def frozenStatement : Prop :=
  ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
    boxSum N ≤ (158/1000 : ℝ) * mainScale N

theorem mainScale_nonneg (N : ℕ) : 0 ≤ mainScale N := by
  have ht : 0 ≤ twinFactor := by
    unfold twinFactor
    apply tprod_nonneg
    intro p
    split
    · rename_i hp
      have hp' : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p from hp.2)
      have hd : 0 < ((p : ℝ)-1)^2 := pow_pos (by linarith) _
      have h : (1 : ℝ) ≤ ((p : ℝ)-1)^2 := by nlinarith
      exact sub_nonneg.mpr ((div_le_iff₀ hd).mpr (by simpa using h))
    · norm_num
  have hD : 0 ≤ localFactor N := by
    apply Finset.prod_nonneg
    intro p hp
    have h : (2 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
    exact div_nonneg (by linarith) (by linarith)
  unfold mainScale
  positivity

private theorem localFactor_mul {a b : ℕ} (hab : a.Coprime b) :
    localFactor (a*b) = localFactor a * localFactor b := by
  classical
  unfold localFactor
  rw [hab.primeFactors_mul, Finset.filter_union, Finset.prod_union]
  exact hab.disjoint_primeFactors.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

theorem localFactor_prime_pair {u v N : ℕ} (hu : u.Prime) (hv : v.Prime)
    (huv : u < v) (hu₂ : 2 < u) (hcop : (u*v).Coprime N) :
    localFactor (u*v*N) =
      ((u : ℝ)-1)/((u : ℝ)-2) * (((v : ℝ)-1)/((v : ℝ)-2)) * localFactor N := by
  rw [localFactor_mul hcop, localFactor_mul ((Nat.coprime_primes hu hv).mpr huv.ne)]
  have hv₂ : 2 < v := hu₂.trans huv
  simp only [localFactor, hu.primeFactors, hv.primeFactors, Finset.filter_singleton,
    ite_eq_left hu₂, ite_eq_left hv₂, Finset.prod_singleton]

/-- Membership gives the central bounds on the log argument and the outside
ordering boundary used in the upper estimate for the longest prime. -/
theorem box_geometry {N : ℕ} {i : ℕ × ℕ × ℕ} (hi : i ∈ boxes N) :
    (N : ℝ)/3 < N-(i.1 : ℝ)*i.2.1*i.2.2 ∧
    N-(i.1 : ℝ)*i.2.1*i.2.2 < 2*N/3 ∧
    3*i.1*i.2.1^2 < 2*N := by
  obtain ⟨u, v, w⟩ := i
  have h := (Finset.mem_filter.mp hi).2
  change u < v ∧ v < w ∧ N < u^5 ∧ (u*v).Coprime N ∧
    N < 3*u*v*w ∧ 3*u*v*w < 2*N at h
  obtain ⟨_, hvw, hu, _, ha, hb⟩ := h
  have ha' : (N : ℝ) < 3*(u : ℝ)*v*w := by exact_mod_cast ha
  have hb' : 3*(u : ℝ)*v*w < 2*N := by exact_mod_cast hb
  have hup : 0 < u := by
    by_contra hn
    have : u = 0 := by omega
    simp [this] at hu
  have hvp : 0 < v := by omega
  refine ⟨by nlinarith only [hb'], by nlinarith only [ha'], ?_⟩
  have hmul := Nat.mul_lt_mul_of_pos_left hvw (show 0 < 3*u*v by positivity)
  simpa only [pow_two, Nat.mul_assoc] using hmul.trans hb

/-- A one-sided estimate suffices. The error may depend on its prescribed tolerance,
but the resulting threshold must work for all sufficiently large even integers. -/
def UpperApproximation : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
    boxSum N ≤ (modelIntegral + ε) * mainScale N

/-- The unresolved analytic input is an explicit hypothesis of this theorem. -/
theorem frozenStatement_of_upperApproximation (h : UpperApproximation) :
    frozenStatement := by
  change ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
    boxSum N ≤ (158/1000 : ℝ) * mainScale N
  let ε := (158/1000 : ℝ) - modelIntegral
  obtain ⟨N₀, h₄, hN₀⟩ := h ε (sub_pos.mpr modelIntegral_lt_target)
  refine ⟨N₀, h₄, fun N hN hEven => ?_⟩
  have heq : modelIntegral + ε = (158/1000 : ℝ) := by dsimp [ε]; ring
  simpa only [heq] using hN₀ N hN hEven


end FourBox

end

noncomputable section

open scoped BigOperators


namespace FourBox

def primesAtMost (N : ℕ) : Finset ℕ := (Finset.Icc 2 N).filter Nat.Prime

def shortPairs (N : ℕ) : Finset (ℕ × ℕ) :=
  ((primesAtMost N).product (primesAtMost N)).filter fun q =>
    q.1 < q.2 ∧ N < q.1^5 ∧ 3*q.1*q.2^2 < 2*N

def longPrimes (N : ℕ) (q : ℕ × ℕ) : Finset ℕ :=
  (primesAtMost N).filter fun w =>
    q.2 < w ∧ N < 3*q.1*q.2*w ∧ 3*q.1*q.2*w < 2*N

def halfWeight (u v N : ℕ) : ℝ := if (u*v)^2 ≤ N then 1 else 6/5

def W (N : ℕ) (q : ℕ × ℕ) : ℝ := N / ((q.1 : ℝ)*q.2)

def expCoord (N q : ℕ) : ℝ := Real.log q / Real.log N

def pairKernel (N : ℕ) (q : ℕ × ℕ) : ℝ :=
  halfWeight q.1 q.2 N / ((q.1 : ℝ)*q.2*(1-expCoord N q.1-expCoord N q.2))

def pairMass (N : ℕ) : ℝ := ∑ q ∈ shortPairs N, pairKernel N q

theorem halfWeight_nonneg (u v N : ℕ) : 0 ≤ halfWeight u v N := by
  unfold halfWeight
  split <;> norm_num

theorem shortPairs_data {N : ℕ} {q : ℕ × ℕ} (hq : q ∈ shortPairs N) :
    q.1.Prime ∧ q.2.Prime ∧ q.1 < q.2 ∧ N < q.1^5 ∧ 3*q.1*q.2^2 < 2*N := by
  rcases Finset.mem_filter.mp hq with ⟨hpr, hineq⟩
  rcases Finset.mem_product.mp hpr with ⟨hu, hv⟩
  exact ⟨(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2, hineq⟩

private theorem boxes_data {N : ℕ} {i : ℕ × ℕ × ℕ} (hi : i ∈ boxes N) :
    (i.1, i.2.1) ∈ shortPairs N ∧ i.2.2 ∈ longPrimes N (i.1, i.2.1) ∧
      (i.1*i.2.1).Coprime N := by
  obtain ⟨hpr, hineq⟩ := Finset.mem_filter.mp hi
  obtain ⟨hu, hvw⟩ := Finset.mem_product.mp hpr
  obtain ⟨hv, hw⟩ := Finset.mem_product.mp hvw
  obtain ⟨huv, hvw, hu5, hcop, ha, hb⟩ := hineq
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩,
    huv, hu5, (box_geometry hi).2.2⟩, Finset.mem_filter.mpr ⟨hw, hvw, ha, hb⟩, hcop⟩

theorem one_lt_W {N : ℕ} {q : ℕ × ℕ} (hq : q ∈ shortPairs N) : 1 < W N q := by
  obtain ⟨hu, hv, _, _, hbound⟩ := shortPairs_data hq
  have huv : 0 < (q.1 : ℝ)*q.2 := mul_pos (by exact_mod_cast hu.pos) (by exact_mod_cast hv.pos)
  have hv₁ : (1 : ℝ) ≤ q.2 := by exact_mod_cast hv.one_lt.le
  have hb : 3*(q.1 : ℝ)*q.2^2 < 2*N := by exact_mod_cast hbound
  unfold W
  apply (lt_div_iff₀ huv).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hv₁) huv.le]

theorem log_W {N : ℕ} (hN : 1 < N) {q : ℕ × ℕ} (hq : q ∈ shortPairs N) :
    Real.log (W N q) = (1-expCoord N q.1-expCoord N q.2)*Real.log N := by
  obtain ⟨hu, hv, _, _, _⟩ := shortPairs_data hq
  have hL : Real.log N ≠ 0 := (Real.log_pos (by exact_mod_cast hN)).ne'
  have hN₀ : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hu₀ : (q.1 : ℝ) ≠ 0 := by exact_mod_cast hu.ne_zero
  have hv₀ : (q.2 : ℝ) ≠ 0 := by exact_mod_cast hv.ne_zero
  simp only [W, Real.log_div hN₀ (mul_ne_zero hu₀ hv₀), Real.log_mul hu₀ hv₀, expCoord]
  field_simp
  ring

theorem pairKernel_nonneg {N : ℕ} (hN : 1 < N) {q : ℕ × ℕ} (hq : q ∈ shortPairs N) :
    0 ≤ pairKernel N q := by
  obtain ⟨hu, hv, _, _, _⟩ := shortPairs_data hq
  have hL := Real.log_pos (show (1 : ℝ) < N by exact_mod_cast hN)
  have hs : 0 < 1-expCoord N q.1-expCoord N q.2 := by
    apply pos_of_mul_pos_left _ hL.le
    rw [← log_W hN hq]
    exact Real.log_pos (one_lt_W hq)
  unfold pairKernel
  exact div_nonneg (halfWeight_nonneg ..)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hs.le)

theorem pairMass_nonneg {N : ℕ} (hN : 1 < N) : 0 ≤ pairMass N :=
  Finset.sum_nonneg fun _ hq => pairKernel_nonneg hN hq

theorem longPrimes_mem_window {N : ℕ} {q : ℕ × ℕ} (hq : q ∈ shortPairs N)
    {w : ℕ} (hw : w ∈ longPrimes N q) :
    w.Prime ∧ W N q / 3 < (w : ℝ) ∧ (w : ℝ) < 2 * W N q / 3 := by
  obtain ⟨hp, _, ha, hb⟩ := Finset.mem_filter.mp hw
  obtain ⟨hu, hv, _, _, _⟩ := shortPairs_data hq
  have hd : 0 < (q.1 : ℝ)*q.2 := mul_pos (by exact_mod_cast hu.pos) (by exact_mod_cast hv.pos)
  refine ⟨(Finset.mem_filter.mp hp).2, ?_, ?_⟩
  · have ha' : (N : ℝ) < 3*(q.1 : ℝ)*q.2*w := by exact_mod_cast ha
    unfold W
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 3), div_lt_iff₀ hd]
    nlinarith only [ha']
  · have hb' : 3*(q.1 : ℝ)*q.2*w < 2*N := by exact_mod_cast hb
    unfold W
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 3), ← mul_div_assoc, lt_div_iff₀ hd]
    nlinarith only [hb']

/-- A common bound on the individual weight is converted to a bound on the
prime-pair kernel by counting the third coordinates in each fiber. -/
theorem boxSum_le_pairMass {N : ℕ} (hN : 1 < N) {R C : ℝ} (hR : 0 ≤ R)
    (hweight : ∀ i ∈ boxes N,
      (if (i.1*i.2.1)^2 ≤ N then (1:ℝ) else 6/5) * 2 * twinFactor *
        localFactor (i.1*i.2.1*N) / Real.log (N-i.1*i.2.1*i.2.2) ≤
      R * (Real.log N / N) * halfWeight i.1 i.2.1 N * mainScale N)
    (hcount : ∀ q ∈ shortPairs N, ((longPrimes N q).card : ℝ) ≤
      C * W N q / Real.log (W N q)) :
    boxSum N ≤ (R * C * pairMass N) * mainScale N := by
  classical
  let weight (q : ℕ × ℕ) : ℝ := R * (Real.log N / N) * halfWeight q.1 q.2 N * mainScale N
  have hL := Real.log_pos (show (1 : ℝ) < N by exact_mod_cast hN)
  have hN₀ : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hH := mainScale_nonneg N
  have hweight₀ (q : ℕ × ℕ) : 0 ≤ weight q := by
    have := halfWeight_nonneg q.1 q.2 N
    dsimp [weight]
    positivity
  calc
    boxSum N ≤ ∑ i ∈ boxes N, weight (i.1, i.2.1) := Finset.sum_le_sum hweight
    _ = ∑ q ∈ shortPairs N, ∑ i ∈ (boxes N).filter (fun i => (i.1, i.2.1) = q),
         weight q := by
      symm
      rw [← Finset.sum_fiberwise_of_maps_to (fun i hi => (boxes_data hi).1)
        (fun i => weight (i.1, i.2.1))]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2]
    _ ≤ ∑ q ∈ shortPairs N, ((longPrimes N q).card : ℝ) * weight q := by
      apply Finset.sum_le_sum
      intro q _
      rw [Finset.sum_const, nsmul_eq_mul]
      have hc : ((boxes N).filter (fun i => (i.1, i.2.1) = q)).card ≤
          (longPrimes N q).card := by
        apply Finset.card_le_card_of_injOn (fun i : ℕ × ℕ × ℕ => i.2.2)
        · intro i hi
          have ⟨hb, hq⟩ := Finset.mem_filter.mp hi
          change i.2.2 ∈ longPrimes N q
          simpa only [hq] using (boxes_data hb).2.1
        · intro i hi j hj hij
          have he := (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
          have hf : i.1 = j.1 := congrArg (fun z : ℕ × ℕ => z.1) he
          have hs : i.2.1 = j.2.1 := congrArg (fun z : ℕ × ℕ => z.2) he
          exact Prod.ext hf (Prod.ext hs hij)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hweight₀ q)
    _ ≤ ∑ q ∈ shortPairs N, (C * W N q / Real.log (W N q)) * weight q :=
      Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_right (hcount q hq) (hweight₀ q)
    _ = _ := by
      rw [pairMass, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro q hq
      obtain ⟨hu, hv, _, _, _⟩ := shortPairs_data hq
      have hu₀ : (q.1 : ℝ) ≠ 0 := by exact_mod_cast hu.ne_zero
      have hv₀ : (q.2 : ℝ) ≠ 0 := by exact_mod_cast hv.ne_zero
      have hs : 1-expCoord N q.1-expCoord N q.2 ≠ 0 := by
        intro hz
        have hlw := log_W hN hq
        rw [hz, zero_mul] at hlw
        exact (Real.log_pos (one_lt_W hq)).ne' hlw
      rw [log_W hN hq]
      unfold W weight pairKernel
      field_simp [hN₀.ne', hL.ne', hu₀, hv₀, hs]

theorem threshold_lt_W {M N : ℕ} (hM : M^5 ≤ N)
    {q : ℕ × ℕ} (hq : q ∈ shortPairs N) : (M : ℝ) < W N q := by
  obtain ⟨hu, hv, huv, hu5, hb⟩ := shortPairs_data hq
  have hMu : M < q.1 := lt_of_not_ge fun h => (hu5.not_ge ((Nat.pow_le_pow_left h 5).trans hM))
  have hMv : (M : ℝ) < q.2 := by exact_mod_cast hMu.trans huv
  have huv₀ : 0 < (q.1 : ℝ)*q.2 := mul_pos (by exact_mod_cast hu.pos) (by exact_mod_cast hv.pos)
  have hb' : 3*(q.1 : ℝ)*q.2^2 < 2*N := by exact_mod_cast hb
  have hprod := mul_lt_mul_of_pos_left hMv huv₀
  have hp : 0 ≤ ((q.1 : ℝ)*q.2)*q.2 := by positivity
  unfold W
  apply (lt_div_iff₀ huv₀).mpr
  nlinarith only [hb', hprod, hp]

theorem shortPair_coordinates {N : ℕ} (hN : 1 < N) {q : ℕ × ℕ}
    (hq : q ∈ shortPairs N) :
    1/5 < expCoord N q.1 ∧ expCoord N q.1 < expCoord N q.2 ∧
      expCoord N q.1 + 2*expCoord N q.2 < 1 ∧
      ((q.1*q.2)^2 ≤ N ↔ expCoord N q.1 + expCoord N q.2 ≤ 1/2) := by
  obtain ⟨hu, hv, huv, hu5, hb⟩ := shortPairs_data hq
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hL := Real.log_pos hn
  have hu₀ : (0 : ℝ) < q.1 := by exact_mod_cast hu.pos
  have hv₀ : (0 : ℝ) < q.2 := by exact_mod_cast hv.pos
  have hp : (N : ℝ) < (q.1 : ℝ)^5 := by exact_mod_cast hu5
  have hq' : (q.1 : ℝ)*q.2^2 < N := by
    have hb' : 3*(q.1 : ℝ)*q.2^2 < 2*N := by exact_mod_cast hb
    nlinarith only [hb', (show 0 ≤ (q.1 : ℝ)*q.2^2 by positivity)]
  have hpow := Real.log_lt_log (by linarith : 0 < (N : ℝ)) hp
  rw [Real.log_pow] at hpow
  have hprod := Real.log_lt_log (by positivity : 0 < (q.1 : ℝ)*q.2^2) hq'
  rw [Real.log_mul hu₀.ne' (pow_ne_zero _ hv₀.ne'), Real.log_pow] at hprod
  simp only [Nat.cast_ofNat] at hpow hprod
  unfold expCoord
  refine ⟨(lt_div_iff₀ hL).mpr (by linarith), ?_, ?_, ?_⟩
  · exact div_lt_div_of_pos_right (Real.log_lt_log hu₀ (by exact_mod_cast huv)) hL
  · rw [← mul_div_assoc, ← add_div, div_lt_iff₀ hL]
    linarith
  · rw [← add_div, div_le_iff₀ hL]
    have hlo : Real.log (((q.1 : ℝ)*q.2)^2) =
        2 * (Real.log q.1 + Real.log q.2) := by
      rw [Real.log_pow, Real.log_mul hu₀.ne' hv₀.ne']
      norm_num
    constructor
    · intro h
      have h' : ((q.1 : ℝ)*q.2)^2 ≤ N := by exact_mod_cast h
      have hs := Real.log_le_log (by positivity) h'
      rw [hlo] at hs
      linarith
    · intro h
      have hs : Real.log (((q.1 : ℝ)*q.2)^2) ≤ Real.log N := by rw [hlo]; linarith
      exact_mod_cast ((Real.log_le_log_iff (by positivity) (by linarith)).mp hs)

/-- Once the two short primes and log N are large, the local-factor and
logarithm corrections inflate each summand by at most (1 + δ)^3. -/
theorem box_weight_le {N M : ℕ} {δ : ℝ} (hN : 4 ≤ N)
    (hδ : 0 < δ) (hM : (2 : ℝ) + 1/δ < M) (hNM : M^5 ≤ N)
    (hlog : (1+δ)*Real.log 3 ≤ δ*Real.log N)
    {i : ℕ × ℕ × ℕ} (hi : i ∈ boxes N) :
    (if (i.1*i.2.1)^2 ≤ N then (1:ℝ) else 6/5) * 2 * twinFactor *
        localFactor (i.1*i.2.1*N) / Real.log (N-i.1*i.2.1*i.2.2) ≤
      (1+δ)^3 * (Real.log N / N) * halfWeight i.1 i.2.1 N * mainScale N := by
  obtain ⟨u, v, w⟩ := i
  obtain ⟨hq, _, hcop⟩ := boxes_data hi
  obtain ⟨hu, hv, huv, hu5, _⟩ := shortPairs_data hq
  have hMu : M < u := lt_of_not_ge fun h => hu5.not_ge ((Nat.pow_le_pow_left h 5).trans hNM)
  have hvu : (u : ℝ) < v := by exact_mod_cast huv
  have huM : (M : ℝ) < u := by exact_mod_cast hMu
  have hu₂ : 2 < u := by
    exact_mod_cast (show (2 : ℝ) < u by linarith [div_pos (by norm_num : (0:ℝ) < 1) hδ])
  have factorBound (z : ℝ) (hz : (M : ℝ) < z) :
      0 ≤ (z-1)/(z-2) ∧ (z-1)/(z-2) ≤ 1+δ := by
    have hh : 0 < z-2 := by linarith [div_pos (by norm_num : (0 : ℝ) < 1) hδ]
    have hd : 1 < (z-2)*δ := (div_lt_iff₀ hδ).1 (by linarith)
    exact ⟨div_nonneg (by linarith) hh.le, (div_le_iff₀ hh).2 (by nlinarith only [hd])⟩
  let t := (N : ℝ)-u*v*w
  let L := Real.log N
  have ht : (N : ℝ)/3 < t := (box_geometry hi).1
  have hN' : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hL : 0 < L := Real.log_pos (by linarith)
  have hlt : 0 < Real.log t := Real.log_pos (by linarith)
  have hln := Real.log_lt_log (by linarith : 0 < (N : ℝ)/3) ht
  rw [Real.log_div (by linarith : (N : ℝ) ≠ 0) (by norm_num)] at hln
  have hratio : L/Real.log t ≤ 1+δ := by
    apply (div_le_iff₀ hlt).2
    have h1 : (1+δ)*(L-Real.log 3) ≤ (1+δ)*Real.log t :=
      mul_le_mul_of_nonneg_left hln.le (by positivity)
    nlinarith only [h1, hlog]
  obtain ⟨hu0, hu1⟩ := factorBound u huM
  obtain ⟨hv0, hv1⟩ := factorBound v (huM.trans hvu)
  have hf : (u-1 : ℝ)/(u-2) * ((v-1 : ℝ)/(v-2)) * (L/Real.log t) ≤ (1+δ)^3 := by
    have hh := mul_le_mul hu1 hv1 hv0 (by positivity : 0 ≤ 1+δ)
    have hh' := mul_le_mul hh hratio (div_nonneg hL.le hlt.le)
      (by positivity : 0 ≤ (1+δ)*(1+δ))
    simpa only [pow_succ, pow_zero, one_mul] using hh'
  change halfWeight u v N * 2 * twinFactor * localFactor (u*v*N) / Real.log t ≤ _
  rw [localFactor_prime_pair hu hv huv hu₂ hcop]
  have heq : halfWeight u v N * 2 * twinFactor *
        ((u-1 : ℝ)/(u-2) * ((v-1 : ℝ)/(v-2)) * localFactor N) / Real.log t =
      ((u-1 : ℝ)/(u-2) * ((v-1 : ℝ)/(v-2)) * (L/Real.log t)) *
        (L/N) * halfWeight u v N * mainScale N := by
    unfold mainScale
    change _ = _ * (2 * twinFactor * localFactor N * N / L^2)
    have hNr : (N : ℝ) ≠ 0 := by linarith
    field_simp [hNr, hL.ne', hlt.ne']
  rw [heq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hf (by positivity))
      (halfWeight_nonneg ..)) (mainScale_nonneg _)

end FourBox

end

noncomputable section

open Filter Asymptotics Set MeasureTheory
open scoped Topology BigOperators


namespace FourBox

def piReal (x : ℝ) : ℝ := Nat.primeCounting ⌊x⌋₊

theorem pntRatio : Tendsto (fun x : ℝ => piReal x * Real.log x / x) atTop (𝓝 1) := by
  have hne : ∀ᶠ x : ℝ in atTop, x / Real.log x ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_ne_zero (by linarith) (Real.log_pos hx).ne'
  have h := (isEquivalent_iff_tendsto_one hne).mp Nat.isEquivalent_primeCounting
  apply h.congr
  intro x
  change piReal x / (x / Real.log x) = _
  rw [div_div_eq_mul_div]

theorem eventually_pi_bounds {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      (1-ε)*x/Real.log x ≤ piReal x ∧ piReal x ≤ (1+ε)*x/Real.log x := by
  filter_upwards [(tendsto_order.1 pntRatio).1 (1-ε) (by linarith),
    (tendsto_order.1 pntRatio).2 (1+ε) (by linarith),
    eventually_gt_atTop (1 : ℝ)] with x hlo hhi hx
  have hl := Real.log_pos hx
  have hx' : 0 < x := by linarith
  constructor
  · apply (div_le_iff₀ hl).2
    exact ((lt_div_iff₀ hx').1 hlo).le
  · apply (le_div_iff₀ hl).2
    exact ((div_lt_iff₀ hx').1 hhi).le

private theorem tendsto_log_ratio_const_mul {k : ℝ} (hk : 0 < k) :
    Tendsto (fun x : ℝ => Real.log x / Real.log (k*x)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun x : ℝ => (Real.log x)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have h := tendsto_const_nhds (x := (1 : ℝ)) |>.div
    (tendsto_const_nhds (x := (1 : ℝ)) |>.add (hinv.const_mul (Real.log k)))
    (by simp)
  have h' : Tendsto (fun x : ℝ => 1 / (1 + Real.log k * (Real.log x)⁻¹)) atTop (𝓝 1) := by
    change Tendsto (fun x : ℝ => 1 / (1 + Real.log k * (Real.log x)⁻¹))
      atTop (𝓝 (1 / (1 + Real.log k * 0))) at h
    simpa only [mul_zero, add_zero, div_one] using h
  apply h'.congr'
  filter_upwards [eventually_gt_atTop (max 1 k⁻¹)] with x hx
  have hx1 : 1 < x := (le_max_left _ _).trans_lt hx
  have hx₀ : 0 < x := by linarith
  rw [Real.log_mul hk.ne' hx₀.ne']
  field_simp [(Real.log_pos hx1).ne']
  ring

private theorem pnt_scaled {k : ℝ} (hk : 0 < k) :
    Tendsto (fun x : ℝ => piReal (k*x) * Real.log x / x) atTop (𝓝 k) := by
  have hscaled := pntRatio.comp (tendsto_id.const_mul_atTop hk)
  have h := (hscaled.mul (tendsto_log_ratio_const_mul hk)).const_mul k
  have h' : Tendsto
      (fun x : ℝ => k * ((piReal (k*x) * Real.log (k*x) / (k*x)) *
        (Real.log x / Real.log (k*x)))) atTop (𝓝 k) := by
    simpa only [Function.comp_apply, id_eq, mul_one] using h
  apply h'.congr'
  filter_upwards [eventually_gt_atTop (max 1 k⁻¹)] with x hx
  have hx₀ : 0 < x := by linarith [(le_max_left 1 k⁻¹).trans_lt hx]
  have hkx : 1 < k*x := by
    calc
      1 = k * k⁻¹ := (mul_inv_cancel₀ hk.ne').symm
      _ < k*x := mul_lt_mul_of_pos_left ((le_max_right _ _).trans_lt hx) hk
  field_simp [hk.ne', hx₀.ne', (Real.log_pos hkx).ne']

theorem pnt_window_ratio :
    Tendsto (fun x : ℝ => (piReal (2*x/3) - piReal (x/3)) * Real.log x / x)
      atTop (𝓝 (1/3)) := by
  have h := (pnt_scaled (show (0 : ℝ) < 2/3 by norm_num)).sub
    (pnt_scaled (show (0 : ℝ) < 1/3 by norm_num))
  have hh : (2/3 : ℝ) - 1/3 = 1/3 := by norm_num
  rw [hh] at h
  refine h.congr fun x => ?_
  have h₂ : (2/3:ℝ)*x = 2*x/3 := by ring
  have h₁ : (1/3:ℝ)*x = x/3 := by ring
  rw [h₂, h₁]
  ring

theorem eventually_pnt_window_upper {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, piReal (2*x/3) - piReal (x/3) ≤ (1/3+ε)*x/Real.log x := by
  filter_upwards [(tendsto_order.1 pnt_window_ratio).2 (1/3+ε) (by linarith),
    eventually_gt_atTop (1 : ℝ)] with x h hx
  have hl := Real.log_pos hx
  exact (le_div_iff₀ hl).2 (((div_lt_iff₀ (by linarith : 0 < x)).1 h).le)

end FourBox

end

noncomputable section

open Filter Set MeasureTheory
open scoped Topology BigOperators


namespace FourBox

def primeRecipWindow (a b : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (p : ℝ)⁻¹

private theorem piReal_eq_sum (x : ℝ) :
    piReal x = ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, if k.Prime then (1 : ℝ) else 0 := by
  unfold piReal Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_eq_card_filter_range, Nat.range_succ_eq_Icc_zero,
    Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  simp

private theorem integrable_pi_div_sq {a b : ℝ} (ha : 1 < a) :
    IntegrableOn (fun t => piReal t / t^2) (Icc a b) := by
  have hf : IntegrableOn (fun t : ℝ => (t^2)⁻¹) (Icc a b) := by
    apply ContinuousOn.integrableOn_Icc
    exact ((continuous_id : Continuous (fun z : ℝ => z)).pow 2).continuousOn.inv₀ (fun x hx => pow_ne_zero _ (show x ≠ 0 by linarith [hx.1]))
  have h := integrableOn_mul_sum_Icc (m := 0) (c := fun k => if k.Prime then (1:ℝ) else 0)
    (by linarith : 0 ≤ a) hf
  simpa only [div_eq_inv_mul, piReal_eq_sum] using h

theorem primeRecipWindow_abel {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    primeRecipWindow a b =
    piReal b / b - piReal a / a + ∫ t in a..b, piReal t / t^2 := by
  have ha₀ : 0 ≤ a := by linarith
  have hd (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt (fun x : ℝ => x⁻¹) (-(t^2)⁻¹) t := by
    simpa using hasDerivAt_inv (show t ≠ 0 by linarith [ht.1])
  have hint : IntegrableOn (deriv (fun x : ℝ => x⁻¹)) (Icc a b) := by
    refine ContinuousOn.integrableOn_Icc ?_
    apply ContinuousOn.congr (f := fun t : ℝ => -(t^2)⁻¹)
    · exact (((continuous_id : Continuous (fun z : ℝ => z)).pow 2).continuousOn.inv₀ (fun x hx => pow_ne_zero _ (show x ≠ 0 by linarith [hx.1]))).neg
    · exact fun t ht => (hd t ht).deriv
  have h := sum_mul_eq_sub_sub_integral_mul (fun k => if k.Prime then (1 : ℝ) else 0)
    (f := fun x => x⁻¹) ha₀ hab (fun t ht => (hd t ht).differentiableAt) hint
  simp only [primeRecipWindow, Finset.sum_filter]
  have hleft : (∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, if k.Prime then (k : ℝ)⁻¹ else 0) =
      ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (k : ℝ)⁻¹ * (if k.Prime then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro k _
    split <;> simp_all
  simp only [← piReal_eq_sum] at h
  rw [hleft, h]
  simp only [← intervalIntegral.integral_of_le hab, div_eq_inv_mul]
  have heq : (∫ t in a..b, deriv (fun x : ℝ => x⁻¹) t * piReal t) =
      ∫ t in a..b, -((t^2)⁻¹ * piReal t) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab]
    intro t ht
    change deriv (fun x : ℝ => x⁻¹) t * piReal t = -((t^2)⁻¹ * piReal t)
    rw [(hd t ht).deriv, neg_mul]
  rw [heq, intervalIntegral.integral_neg, sub_neg_eq_add]

theorem tendsto_pi_div_self : Tendsto (fun x : ℝ => piReal x / x) atTop (𝓝 0) := by
  have hl : Tendsto (fun x : ℝ => (Real.log x)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have h : Tendsto (fun x : ℝ => (piReal x * Real.log x / x) * (Real.log x)⁻¹)
      atTop (𝓝 0) := by simpa only [mul_zero] using pntRatio.mul hl
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  field_simp [(Real.log_pos hx).ne']

private theorem integral_inv_log_power {X α β : ℝ} (hX : 1 < X) (hα : 0 < α)
    (hβ : 0 < β) :
    (∫ t in X^α..X^β, t⁻¹ / Real.log t) = Real.log (β/α) := by
  have hX₀ : 0 < X := by linarith
  have ha := Real.one_lt_rpow hX hα
  have hb := Real.one_lt_rpow hX hβ
  rw [integral_inv_div_log ha hb, ← Real.log_div (Real.log_pos hb).ne' (Real.log_pos ha).ne',
    Real.log_rpow hX₀, Real.log_rpow hX₀]
  congr 1
  field_simp [(Real.log_pos hX).ne']

theorem tendsto_primeRecip_integral {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    Tendsto (fun X : ℝ => ∫ t in X^α..X^β, piReal t / t^2)
      atTop (𝓝 (Real.log (β/α))) := by
  have hβ := hα.trans_le hαβ
  let K := Real.log (β/α)
  have hK : 0 ≤ K := Real.log_nonneg ((le_div_iff₀ hα).2 (by simpa using hαβ))
  apply Metric.tendsto_nhds.2
  intro e he
  let ε := e/(2*(K+1))
  have he₀ : 0 < ε := by dsimp [ε]; positivity
  have heK : ε*K < e := by
    calc
      ε*K ≤ ε*(K+1) := mul_le_mul_of_nonneg_left (by linarith) he₀.le
      _ = e/2 := by dsimp [ε]; field_simp
      _ < e := by linarith
  obtain ⟨A, hA⟩ := eventually_atTop.mp (eventually_pi_bounds he₀)
  have hpow : Tendsto (fun X : ℝ => X^α) atTop atTop := tendsto_rpow_atTop hα
  filter_upwards [eventually_gt_atTop (1 : ℝ), hpow.eventually (eventually_ge_atTop A)]
    with X hX hXa
  let a := X^α
  let b := X^β
  have ha : 1 < a := Real.one_lt_rpow hX hα
  have hab : a ≤ b := Real.rpow_le_rpow_of_exponent_le hX.le hαβ
  have hi : IntervalIntegrable (fun t => piReal t / t^2) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact integrable_pi_div_sq ha
  have hj : IntervalIntegrable (fun t : ℝ => t⁻¹ / Real.log t) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    have ht (t : ℝ) (ht : t ∈ Icc a b) : 1 < t := ha.trans_le ht.1
    fun_prop (disch := intro t ht'; have h := ht t ht'; first | linarith | exact (Real.log_pos h).ne')
  have hbase : (∫ t in a..b, t⁻¹ / Real.log t) = K := integral_inv_log_power hX hα hβ
  have hpt (t : ℝ) (ht : t ∈ Icc a b) :
      (1-ε)*(t⁻¹/Real.log t) ≤ piReal t/t^2 ∧
      piReal t/t^2 ≤ (1+ε)*(t⁻¹/Real.log t) := by
    have ht₀ : 0 < t := by linarith [ha.trans_le ht.1]
    obtain ⟨hl, hu⟩ := hA t (hXa.trans ht.1)
    have hid (c : ℝ) : (c*t/Real.log t)/t^2 = c*(t⁻¹/Real.log t) := by
      field_simp [ht₀.ne']
    constructor
    · rw [← hid]
      exact div_le_div_of_nonneg_right hl (sq_nonneg _)
    · rw [← hid]
      exact div_le_div_of_nonneg_right hu (sq_nonneg _)
  have hlo := intervalIntegral.integral_mono_on hab (hj.const_mul (1-ε)) hi
    (fun t ht => (hpt t ht).1)
  have hhi := intervalIntegral.integral_mono_on hab hi (hj.const_mul (1+ε))
    (fun t ht => (hpt t ht).2)
  rw [intervalIntegral.integral_const_mul, hbase] at hlo hhi
  change dist (∫ t in a..b, piReal t/t^2) K < e
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [hhi, hlo, heK]

/-- Mertens-type logarithmic-window limit, derived from ordinary PNT by Abel summation. -/
theorem tendsto_primeRecipWindow {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    Tendsto (fun X : ℝ => primeRecipWindow (X^α) (X^β))
      atTop (𝓝 (Real.log (β/α))) := by
  have hβ := hα.trans_le hαβ
  have ha := tendsto_pi_div_self.comp (tendsto_rpow_atTop hα)
  have hb := tendsto_pi_div_self.comp (tendsto_rpow_atTop hβ)
  have h := (hb.sub ha).add (tendsto_primeRecip_integral hα hαβ)
  rw [sub_self, zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
  exact (primeRecipWindow_abel (Real.one_lt_rpow hX hα)
    (Real.rpow_le_rpow_of_exponent_le hX.le hαβ)).symm

end FourBox

end

noncomputable section

open Filter
open scoped Topology BigOperators


namespace FourBox

theorem card_longPrimes_le_window {N : ℕ} {q : ℕ × ℕ} (hq : q ∈ shortPairs N) :
    ((longPrimes N q).card : ℝ) ≤ piReal (2*W N q/3) - piReal (W N q/3) := by
  have hx : 0 < W N q := lt_trans zero_lt_one (one_lt_W hq)
  have hle : W N q / 3 ≤ 2*W N q/3 := by linarith
  have hsub : ⌊W N q / 3⌋₊.primesLE ⊆ ⌊2*W N q / 3⌋₊.primesLE :=
    Nat.primesLE_mono (Nat.floor_le_floor hle)
  have hc := Finset.card_le_card (show longPrimes N q ⊆
      ⌊2*W N q / 3⌋₊.primesLE \ ⌊W N q / 3⌋₊.primesLE from fun p hp => by
        obtain ⟨hprime, hlo, hhi⟩ := longPrimes_mem_window hq hp
        refine Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hhi.le, hprime⟩, ?_⟩
        intro ha
        exact hlo.not_ge ((Nat.cast_le.mpr (Nat.mem_primesLE.mp ha).1).trans
          (Nat.floor_le (by positivity))))
  rw [Finset.card_sdiff_of_subset hsub, Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting] at hc
  unfold piReal
  calc
    _ ≤ ((⌊2*W N q/3⌋₊.primeCounting - ⌊W N q/3⌋₊.primeCounting : ℕ) : ℝ) :=
      Nat.cast_le.mpr hc
    _ = _ := Nat.cast_sub (Nat.monotone_primeCounting (Nat.floor_le_floor hle))

/-- The ordinary PNT provides a single threshold for all short pairs. -/
theorem eventually_boxSum_le_pairMass {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, boxSum N ≤
      ((1+δ)^3 * (1/3+δ) * pairMass N) * mainScale N := by
  obtain ⟨A, hA⟩ := eventually_atTop.mp (eventually_pnt_window_upper hδ)
  obtain ⟨M, hM⟩ := exists_nat_gt (max A (2 + 1/δ))
  have hA' : A ≤ (M : ℝ) := (le_max_left _ _).trans hM.le
  have hM' : (2 : ℝ)+1/δ < M := (le_max_right _ _).trans_lt hM
  have hLog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop ((1+δ)*Real.log 3/δ))
  filter_upwards [eventually_ge_atTop (4 : ℕ), eventually_ge_atTop (M^5), hLog]
    with N hN hNM hLogN
  have hLN : (1+δ)*Real.log 3 ≤ δ*Real.log N := by
    simpa [mul_comm δ] using (div_le_iff₀ hδ).1 hLogN
  apply boxSum_le_pairMass (show 1 < N by omega) (by positivity)
  · intro i hi
    exact box_weight_le hN hδ hM' hNM hLN hi
  · intro q hq
    exact (card_longPrimes_le_window hq).trans (hA _ (hA'.trans (threshold_lt_W hNM hq).le))

/-- After normalization and PNT, only the integral bound for the two-prime
kernel remains. The upper-limit formulation suffices for the frozen goal. -/
def ShortPairUpper : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, pairMass N ≤ 3*modelIntegral + ε

theorem upperApproximation_of_shortPairUpper (h : ShortPairUpper) : UpperApproximation := by
  intro ε hε
  let F : ℝ → ℝ := fun δ => (1+δ)^3*(1/3+δ)*(3*modelIntegral+δ)
  have hF : ContinuousAt F 0 := by unfold F; fun_prop
  obtain ⟨r, hr, hsmall⟩ := Metric.continuousAt_iff.1 hF ε hε
  let δ := r/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hnear : dist δ 0 < r := by rw [Real.dist_eq, sub_zero, abs_of_pos hδ]; dsimp [δ]; linarith
  have hdiff := hsmall hnear
  have hF0 : F 0 = modelIntegral := by unfold F; ring
  rw [Real.dist_eq, hF0, abs_lt] at hdiff
  have hbound : F δ ≤ modelIntegral + ε := by linarith [hdiff.2]
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((eventually_boxSum_le_pairMass hδ).and (h δ hδ))
  refine ⟨max 4 N₀, le_max_left .., fun N hN _ => ?_⟩
  obtain ⟨hbox, hpair⟩ := hN₀ N ((le_max_right ..).trans hN)
  have hH := mainScale_nonneg N
  calc
    boxSum N ≤ ((1+δ)^3*(1/3+δ)*pairMass N) * mainScale N := hbox
    _ ≤ F δ * mainScale N :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpair (by positivity)) hH
    _ ≤ (modelIntegral+ε) * mainScale N := mul_le_mul_of_nonneg_right hbound hH

theorem frozenStatement_of_shortPairUpper (h : ShortPairUpper) : frozenStatement :=
  frozenStatement_of_upperApproximation (upperApproximation_of_shortPairUpper h)


end FourBox

end

noncomputable section

open Filter
open scoped Topology BigOperators


namespace FourBox

def logWindow (N : ℕ) (a b : ℝ) : Finset ℕ :=
  (primesAtMost N).filter fun p => a < expCoord N p ∧ expCoord N p ≤ b

def logWindowMass (N : ℕ) (a b : ℝ) : ℝ := ∑ p ∈ logWindow N a b, (p:ℝ)⁻¹

theorem logWindow_eq {N : ℕ} (hN : 1 < N) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hb : b ≤ 1) :
    logWindow N a b = (Finset.Ioc ⌊(N:ℝ)^a⌋₊ ⌊(N:ℝ)^b⌋₊).filter Nat.Prime := by
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hn₀ : 0 < (N : ℝ) := by linarith
  have hL := Real.log_pos hn
  have hap := Real.one_lt_rpow hn ha
  have hbp := Real.one_lt_rpow hn (ha.trans_le hab)
  have hle : (N : ℝ)^b ≤ N := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn.le hb
  ext p
  simp only [logWindow, primesAtMost, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  by_cases hp : p.Prime
  · have hp₀ : 0 < (p : ℝ) := by exact_mod_cast hp.pos
    have hlo : a < expCoord N p ↔ (N : ℝ)^a < p := by
      rw [expCoord, lt_div_iff₀ hL, ← Real.log_rpow hn₀,
        Real.log_lt_log_iff (by linarith) hp₀]
    have hhi : expCoord N p ≤ b ↔ (p : ℝ) ≤ (N : ℝ)^b := by
      rw [expCoord, div_le_iff₀ hL, ← Real.log_rpow hn₀,
        Real.log_le_log_iff hp₀ (by linarith)]
    have hle_p : (p : ℝ) ≤ (N : ℝ)^b → p ≤ N := by
      intro h
      exact_mod_cast h.trans hle
    simp only [hp, and_true, hlo, hhi, Nat.floor_lt (by linarith : 0 ≤ (N : ℝ)^a),
      Nat.le_floor_iff (by linarith : 0 ≤ (N : ℝ)^b)]
    exact ⟨fun h => h.2, fun h => ⟨⟨hp.two_le, hle_p h.2⟩, h⟩⟩
  · simp [hp]

theorem tendsto_logWindowMass {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    Tendsto (fun N => logWindowMass N a b) atTop (𝓝 (Real.log (b/a))) := by
  refine ((tendsto_primeRecipWindow ha hab).comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with N hN
  simp [logWindowMass, logWindow_eq hN ha hab hb, primeRecipWindow]

structure LogRect where
  xlo : ℝ
  xhi : ℝ
  ylo : ℝ
  yhi : ℝ
  cap : ℝ

def LogRect.Valid (r : LogRect) : Prop :=
  0 < r.xlo ∧ r.xlo ≤ r.xhi ∧ r.xhi ≤ 1 ∧
  0 < r.ylo ∧ r.ylo ≤ r.yhi ∧ r.yhi ≤ 1 ∧ 0 ≤ r.cap

def LogRect.cost (r : LogRect) : ℝ :=
  r.cap * Real.log (r.xhi/r.xlo) * Real.log (r.yhi/r.ylo)

open Classical in
def LogRect.value (r : LogRect) (x y : ℝ) : ℝ :=
  if r.xlo < x ∧ x ≤ r.xhi ∧ r.ylo < y ∧ y ≤ r.yhi then r.cap else 0

def pairDensityWeight (x y : ℝ) : ℝ := (if x+y ≤ 1/2 then 1 else 6/5) / (1-x-y)

def CoversPairDomain {ι : Type*} (s : Finset ι) (r : ι → LogRect) : Prop :=
  ∀ x y : ℝ, 1/5 < x → x < y → x+2*y < 1 →
    pairDensityWeight x y ≤ ∑ j ∈ s, (r j).value x y

theorem pairKernel_eq_density {N : ℕ} (hN : 1 < N) {q : ℕ × ℕ} (hq : q ∈ shortPairs N) :
    pairKernel N q = ((q.1 : ℝ)⁻¹ * (q.2 : ℝ)⁻¹) *
      pairDensityWeight (expCoord N q.1) (expCoord N q.2) := by
  have hhalf := (shortPair_coordinates hN hq).2.2.2
  simp only [pairKernel, halfWeight, pairDensityWeight, hhalf, div_eq_mul_inv, mul_inv]
  ring

private theorem rect_sum_eq (N : ℕ) (r : LogRect) :
    (∑ q ∈ (primesAtMost N).product (primesAtMost N),
      ((q.1 : ℝ)⁻¹ * (q.2 : ℝ)⁻¹) * r.value (expCoord N q.1) (expCoord N q.2)) =
    r.cap * logWindowMass N r.xlo r.xhi * logWindowMass N r.ylo r.yhi := by
  classical
  have hprod :
      (∑ q ∈ (logWindow N r.xlo r.xhi).product (logWindow N r.ylo r.yhi),
        r.cap * (q.1 : ℝ)⁻¹ * (q.2 : ℝ)⁻¹) =
      r.cap * logWindowMass N r.xlo r.xhi * logWindowMass N r.ylo r.yhi := by
    rw [Finset.product_eq_sprod, Finset.sum_product]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    rfl
  rw [← hprod]
  unfold logWindow
  rw [Finset.product_eq_sprod, Finset.product_eq_sprod, ← Finset.filter_product]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q _
  unfold LogRect.value
  by_cases h : r.xlo < expCoord N q.1 ∧ expCoord N q.1 ≤ r.xhi ∧
      r.ylo < expCoord N q.2 ∧ expCoord N q.2 ≤ r.yhi
  · rw [ite_eq_left h]
    rw [ite_eq_left ⟨⟨h.1, h.2.1⟩, h.2.2⟩]
    ring
  · rw [ite_eq_right h]
    rw [ite_eq_right (fun h' => h ⟨h'.1.1, h'.1.2, h'.2⟩)]
    ring

theorem pairMass_le_rectangles {ι : Type*} (s : Finset ι) (r : ι → LogRect)
    (hv : ∀ j ∈ s, (r j).Valid) (hcover : CoversPairDomain s r)
    {N : ℕ} (hN : 1 < N) :
    pairMass N ≤ ∑ j ∈ s, (r j).cap *
      logWindowMass N (r j).xlo (r j).xhi * logWindowMass N (r j).ylo (r j).yhi := by
  unfold pairMass
  have hval (j : ι) (hj : j ∈ s) (x y : ℝ) : 0 ≤ (r j).value x y := by
    unfold LogRect.value
    split
    · exact (hv j hj).2.2.2.2.2.2
    · rfl
  calc
    _ ≤ ∑ q ∈ shortPairs N, ((q.1 : ℝ)⁻¹ * (q.2 : ℝ)⁻¹) *
        (∑ j ∈ s, (r j).value (expCoord N q.1) (expCoord N q.2)) := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨hlo, hsort, hub, _⟩ := shortPair_coordinates hN hq
      rw [pairKernel_eq_density hN hq]
      exact mul_le_mul_of_nonneg_left (hcover _ _ hlo hsort hub) (by positivity)
    _ ≤ ∑ q ∈ (primesAtMost N).product (primesAtMost N),
        ((q.1 : ℝ)⁻¹ * (q.2 : ℝ)⁻¹) *
        (∑ j ∈ s, (r j).value (expCoord N q.1) (expCoord N q.2)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro q _ _
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j hj => hval j hj ..)
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun j _ => rect_sum_eq N (r j))

/-- A fixed finite cover can be used before sending the integer parameter to infinity. -/
theorem eventually_pairMass_le_rectangles {ι : Type*} (s : Finset ι) (r : ι → LogRect)
    (hv : ∀ j ∈ s, (r j).Valid) (hcover : CoversPairDomain s r)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N in atTop, pairMass N ≤ (∑ j ∈ s, (r j).cost) + ε := by
  have hlim : Tendsto
      (fun N => ∑ j ∈ s, (r j).cap *
        logWindowMass N (r j).xlo (r j).xhi * logWindowMass N (r j).ylo (r j).yhi)
      atTop (𝓝 (∑ j ∈ s, (r j).cost)) := by
    apply tendsto_finsetSum
    intro j hj
    obtain ⟨hx, hxx, hx₁, hy, hyy, hy₁, _⟩ := hv j hj
    exact ((tendsto_logWindowMass hx hxx hx₁).const_mul _).mul (tendsto_logWindowMass hy hyy hy₁)
  filter_upwards [(tendsto_order.1 hlim).2 _ (lt_add_of_pos_right _ he),
    eventually_gt_atTop (1 : ℕ)] with N hN hN'
  exact (pairMass_le_rectangles s r hv hcover hN').trans hN.le

theorem shortPairUpper_of_rectangles
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ rs : List LogRect, (∀ r ∈ rs, r.Valid) ∧
        CoversPairDomain Finset.univ (fun j : Fin rs.length => rs[j]) ∧
        (∑ j : Fin rs.length, rs[j].cost) ≤ 3*modelIntegral + ε) : ShortPairUpper := by
  intro ε he
  obtain ⟨rs, hv, hc, hsum⟩ := h (ε/2) (half_pos he)
  filter_upwards [eventually_pairMass_le_rectangles Finset.univ
    (fun j : Fin rs.length => rs[j]) (fun j _ => hv _ (List.getElem_mem j.isLt))
    hc (half_pos he)] with N hN
  linarith


end FourBox

end

noncomputable section

open Filter Set MeasureTheory
open scoped Topology BigOperators


namespace FourBox

def closedDomain : Set (ℝ × ℝ) :=
  {p | 1/5 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.1+2*p.2 ≤ 1}

def cClosed (s : ℝ) : ℝ := if s < 1/2 then 1 else 6/5

open Classical in
def pairDensity (p : ℝ × ℝ) : ℝ :=
  if p ∈ closedDomain then cClosed (p.1+p.2)/(3*p.1*p.2*(1-p.1-p.2)) else 0

def lowerSlice (s : ℝ) : ℝ := max (1/5) (2*s-1)

def sliceDensity (s x : ℝ) : ℝ :=
  if x ∈ Icc (lowerSlice s) (s/2) then cClosed s / (3*x*(s-x)*(1-s)) else 0

theorem closedDomain_measurable : MeasurableSet closedDomain := by
  exact (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_snd).inter
      (measurableSet_le (measurable_fst.add (measurable_const.mul measurable_snd)) measurable_const))

theorem closedDomain_bounds {p : ℝ × ℝ} (hp : p ∈ closedDomain) :
    1/5 ≤ p.1 ∧ p.1 ≤ 1 ∧ 1/5 ≤ p.2 ∧ p.2 ≤ 1 ∧ 1/5 ≤ 1-p.1-p.2 := by
  obtain ⟨hx, hxy, hs⟩ := hp
  exact ⟨hx, by linarith, by linarith, by linarith, by linarith⟩

theorem cClosed_bounds (s : ℝ) : 0 ≤ cClosed s ∧ cClosed s ≤ 6/5 := by
  unfold cClosed
  split <;> norm_num

private theorem cClosed_measurable : Measurable cClosed := by
  unfold cClosed
  exact measurable_const.ite (measurableSet_lt measurable_id measurable_const) measurable_const

theorem pairDensity_measurable : Measurable pairDensity := by
  unfold pairDensity
  refine Measurable.ite closedDomain_measurable ?_ measurable_const
  exact (cClosed_measurable.comp (measurable_fst.add measurable_snd)).div
    (((measurable_const.mul measurable_fst).mul measurable_snd).mul
      ((measurable_const.sub measurable_fst).sub measurable_snd))

theorem pairDensity_bound (p : ℝ × ℝ) : |pairDensity p| ≤ 50 := by
  unfold pairDensity
  split
  · rename_i hp
    obtain ⟨hx, _, hy, _, hz⟩ := closedDomain_bounds hp
    have hb : (3*(1/5)*(1/5)*(1/5) : ℝ) ≤ 3*p.1*p.2*(1-p.1-p.2) := by
      gcongr
    have hden : 0 < 3*p.1*p.2*(1-p.1-p.2) := lt_of_lt_of_le (by norm_num) hb
    rw [abs_of_nonneg (div_nonneg (cClosed_bounds _).1 hden.le)]
    exact (div_le_iff₀ hden).mpr ((cClosed_bounds _).2.trans (by linarith))
  · norm_num

theorem pairDensity_integrable : Integrable pairDensity ((volume : Measure ℝ).prod volume) := by
  let s := (Icc (1/5:ℝ) 1) ×ˢ (Icc (1/5:ℝ) 1)
  have hs : MeasurableSet s := measurableSet_Icc.prod measurableSet_Icc
  have hfin : ((volume : Measure ℝ).prod volume) s < ⊤ := by
    dsimp only [s]
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
  have : IsFiniteMeasure (((volume : Measure ℝ).prod volume).restrict s) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hfin⟩
  have hInt : IntegrableOn pairDensity s ((volume : Measure ℝ).prod volume) :=
    Integrable.of_bound pairDensity_measurable.aestronglyMeasurable 50
      (Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using pairDensity_bound p)
  have heq : s.indicator pairDensity = pairDensity := by
    funext p
    by_cases hp : p ∈ s
    · simp [hp]
    · have hp' : p ∉ closedDomain := fun hd => by
        obtain ⟨hx, hx', hy, hy', _⟩ := closedDomain_bounds hd
        exact hp ⟨⟨hx,hx'⟩, ⟨hy,hy'⟩⟩
      simp [hp, pairDensity, hp']
  rw [← heq]
  exact hInt.integrable_indicator hs

theorem slice_eq (x y : ℝ) : pairDensity (x,y) = sliceDensity (x+y) x := by
  have h : (x,y) ∈ closedDomain ↔ x ∈ Icc (lowerSlice (x+y)) ((x+y)/2) := by
    change (1/5 ≤ x ∧ x ≤ y ∧ x+2*y ≤ 1) ↔ _
    simp only [mem_Icc, lowerSlice, max_le_iff]
    constructor
    · intro ⟨h1,h2,h3⟩
      exact ⟨⟨h1,by linarith⟩,by linarith⟩
    · intro ⟨⟨h1,h2⟩,h3⟩
      exact ⟨h1,by linarith,by linarith⟩
  unfold pairDensity sliceDensity
  rw [h]
  congr 1
  simp only
  congr 1
  ring

private def shear : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun p := (p.1+p.2, p.1)
  invFun p := (p.2, p.1-p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  measurable_toFun := (measurable_fst.add measurable_snd).prodMk measurable_fst
  measurable_invFun := measurable_snd.prodMk (measurable_fst.sub measurable_snd)

private theorem shear_measurePreserving :
    MeasurePreserving shear ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) := by
  have h := (measurePreserving_add_prod (volume : Measure ℝ) volume).comp
    (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)))
  convert h using 1
  funext p
  exact Prod.ext (add_comm ..) rfl

private theorem slice_empty {s : ℝ} (hs : s ∉ Icc (2/5 : ℝ) (2/3)) :
    ∫ x : ℝ, sliceDensity s x = 0 := by
  have h (x : ℝ) : x ∉ Icc (lowerSlice s) (s/2) := by
    intro ⟨ha, hb⟩
    have h₁ := (le_max_left (1/5) (2*s-1)).trans ha
    have h₂ := (le_max_right (1/5) (2*s-1)).trans ha
    exact hs ⟨by linarith, by linarith⟩
  simp [sliceDensity, h]

private theorem slice_eval {s : ℝ} (hs : s ∈ Icc (2/5 : ℝ) (2/3)) :
    (∫ x : ℝ, sliceDensity s x) =
      cClosed s / 3 * Real.log ((s-lowerSlice s)/lowerSlice s)/(s*(1-s)) := by
  let l := lowerSlice s
  have hle : l ≤ s/2 := max_le (by linarith [hs.1]) (by linarith [hs.2])
  have hl : 0 < l := lt_of_lt_of_le (by norm_num) (le_max_left ..)
  have hd : 0 < s*(1-s) := mul_pos (by linarith [hs.1]) (by linarith [hs.2])
  let k := cClosed s / (3*s*(1-s))
  let g := fun x : ℝ => cClosed s / (3*x*(s-x)*(1-s))
  let F := fun x => k*(Real.log x - Real.log (s-x))
  have hg (x : ℝ) (hx : x ∈ Icc l (s/2)) : HasDerivAt F (g x) x := by
    have hx0 : 0 < x := hl.trans_le hx.1
    have hx1 : 0 < s-x := by linarith [hx.2, hs.1]
    have hd1 := Real.hasDerivAt_log hx0.ne'
    have hd2 := (Real.hasDerivAt_log hx1.ne').comp x
      ((hasDerivAt_const x s).sub (hasDerivAt_id x))
    convert (hd1.sub hd2).const_mul k using 1
    · rfl
    · simp only [zero_sub, mul_neg, mul_one]
      unfold k g
      have hs0 : s ≠ 0 := by linarith [hs.1]
      have hs1 : 1-s ≠ 0 := by linarith [hs.2]
      field_simp [hx0.ne', hx1.ne', hs0, hs1]
      ring
  have hInt : IntervalIntegrable g volume l (s/2) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hle]
    unfold g
    have hcont : Continuous (fun x : ℝ => 3*x*(s-x)*(1-s)) := by fun_prop
    apply continuousOn_const.div hcont.continuousOn
    intro t ht
    have ht0 : 0 < t := hl.trans_le ht.1
    have ht1 : 0 < s-t := by linarith [ht.2, hs.1]
    have hs1 : 0 < 1-s := by linarith [hs.2]
    exact (mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 3) ht0) ht1) hs1).ne'
  have hG : (∫ x in l..s/2, g x) = F (s/2) - F l :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hg t (by
      simpa [uIcc_of_le hle] using ht)) hInt
  have heq : sliceDensity s = (Icc l (s/2)).indicator g := by
    funext x
    unfold sliceDensity
    rw [Set.indicator_apply]
  rw [heq]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hle, hG]
  have hhalf : s-s/2 = s/2 := by ring
  have hl' : s-l ≠ 0 := by linarith [hs.1]
  rw [Real.log_div hl' hl.ne']
  dsimp only [F]
  rw [hhalf, sub_self]
  unfold k
  field_simp [(ne_of_gt hd), show s ≠ 0 by linarith [hs.1], show 1-s ≠ 0 by linarith [hs.2]]
  ring

private theorem leftRadical_eq {s : ℝ} (h₁ : 2/5 ≤ s) (h₂ : s ≤ 3/5) :
    (s-lowerSlice s)/lowerSlice s = (1+(5*s-2)/(5*s))/(1-(5*s-2)/(5*s)) := by
  rw [lowerSlice, max_eq_left (by linarith)]
  have h : s ≠ 0 := by linarith
  have hden : 1-(5*s-2)/(5*s) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h₀
    have hs : 0 < 5*s := by linarith
    have h' := (eq_div_iff hs.ne').mp h₀
    linarith
  apply (eq_div_iff hden).mpr
  field_simp
  ring

private theorem rightRadical_eq {s : ℝ} (h₁ : 3/5 ≤ s) (_h₂ : s ≤ 2/3) :
    (s-lowerSlice s)/lowerSlice s = (1+(2-3*s)/s)/(1-(2-3*s)/s) := by
  rw [lowerSlice, max_eq_right (by linarith)]
  have h : s ≠ 0 := by linarith
  have hs : 2*s-1 ≠ 0 := by linarith
  have hden : 1-(2-3*s)/s ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h₀
    have h' := (eq_div_iff h).mp h₀
    linarith
  apply (eq_div_iff hden).mpr
  have ha : 1+(2-3*s)/s = (2*(1-s))/s := by field_simp; ring
  have hb : 1-(2-3*s)/s = (2*(2*s-1))/s := by field_simp; ring
  have hc : s-(2*s-1) = 1-s := by ring
  rw [ha, hb, hc]
  field_simp [hs, h]
  rw [mul_div_cancel_right₀ _ (show s*2-1 ≠ 0 by linarith)]

/-- The two-dimensional density has exactly the integral already bounded by the certificate. -/
theorem integral_pairDensity_eq_model :
    (∫ p : ℝ × ℝ, pairDensity p ∂((volume : Measure ℝ).prod volume)) = modelIntegral := by
  let f := fun p : ℝ × ℝ => sliceDensity p.1 p.2
  have hcomp : f ∘ shear = pairDensity := by
    funext p
    exact (slice_eq p.1 p.2).symm
  have hfi : Integrable f ((volume : Measure ℝ).prod volume) :=
    (shear_measurePreserving.integrable_comp_emb shear.measurableEmbedding).mp
      (hcomp.symm ▸ pairDensity_integrable)
  let I := fun s => ∫ x : ℝ, sliceDensity s x
  have hI : Integrable I volume := hfi.integral_prod_left
  have hfull : (∫ s : ℝ, I s) = ∫ s in (2/5:ℝ)..2/3, I s := by
    have heq : I = (Icc (2/5:ℝ) (2/3)).indicator I := by
      funext s
      by_cases hs : s ∈ Icc (2/5:ℝ) (2/3)
      · simp [hs]
      · simp [hs, I, slice_empty hs]
    conv_lhs => rw [heq]
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num)]
  have hA : (∫ s in (2/5:ℝ)..1/2, I s) = ∫ s in (2/5:ℝ)..1/2, integrand true 5 s := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro s hs
    rw [show I s = _ from slice_eval ⟨hs.1.le, by linarith [hs.2]⟩,
      leftRadical_eq hs.1.le (by linarith [hs.2])]
    change cClosed s/3 * _ / (s*(1-s)) = (5:ℝ)/15 * _ / (s*(1-s))
    rw [show cClosed s = 1 by exact ite_eq_left hs.2]
    norm_num
    rfl
  have hB : (∫ s in (1/2:ℝ)..3/5, I s) = ∫ s in (1/2:ℝ)..3/5, integrand true 6 s := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro s hs
    have ha : 2/5 ≤ s := by linarith [hs.1]
    rw [show I s = _ from slice_eval ⟨ha, by linarith [hs.2]⟩, leftRadical_eq ha hs.2.le]
    change cClosed s/3 * _ / (s*(1-s)) = (6:ℝ)/15 * _ / (s*(1-s))
    rw [show cClosed s = 6/5 by exact ite_eq_right hs.1.not_gt]
    norm_num
    rfl
  have hC : (∫ s in (3/5:ℝ)..2/3, I s) = ∫ s in (3/5:ℝ)..2/3, integrand false 6 s := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro s hs
    rw [show I s = _ from slice_eval ⟨by linarith [hs.1], hs.2.le⟩, rightRadical_eq hs.1.le hs.2.le]
    change cClosed s/3 * _ / (s*(1-s)) = (6:ℝ)/15 * _ / (s*(1-s))
    rw [show cClosed s = 6/5 by exact ite_eq_right (show ¬ s < 1/2 by linarith [hs.1])]
    norm_num
    rfl
  calc
    _ = ∫ p : ℝ × ℝ, f p ∂((volume : Measure ℝ).prod volume) := by
      rw [← shear_measurePreserving.integral_comp' f, ← hcomp]
      rfl
    _ = ∫ s : ℝ, I s := integral_prod f hfi
    _ = modelIntegral := by
      rw [hfull, ← intervalIntegral.integral_add_adjacent_intervals
        (hI.intervalIntegrable (a := (2/5:ℝ)) (b := 3/5)) (hI.intervalIntegrable (a := (3/5:ℝ)) (b := 2/3))]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hI.intervalIntegrable (a := (2/5:ℝ)) (b := 1/2)) (hI.intervalIntegrable (a := (1/2:ℝ)) (b := 3/5))]
      rw [hA, hB, hC]
      rfl


end FourBox

end

noncomputable section

open Filter Set MeasureTheory
open scoped Topology BigOperators


namespace FourBox

private def base : ℝ := 1/10

private def stepSize (n : ℕ) : ℝ := (1-base)/(n+1)

private def gridPoint (n j : ℕ) : ℝ := base + j * stepSize n

private theorem step_pos (n : ℕ) : 0 < stepSize n := by unfold stepSize base; positivity

private theorem point_le {n i j : ℕ} (h : i ≤ j) : gridPoint n i ≤ gridPoint n j := by
  unfold gridPoint
  gcongr
  exact (step_pos n).le

private theorem first_point (n : ℕ) : gridPoint n 0 = base := by simp [gridPoint]

private theorem last_point (n : ℕ) : gridPoint n (n+1) = 1 := by
  unfold gridPoint stepSize
  push_cast
  have h : (n:ℝ)+1 ≠ 0 := by positivity
  field_simp
  ring

private theorem point_step (n j : ℕ) : gridPoint n (j+1) = gridPoint n j + stepSize n := by
  unfold gridPoint
  push_cast
  ring

private abbrev gridIx (n : ℕ) := Fin (n+1) × Fin (n+1)

private def cell (n : ℕ) (i : gridIx n) : LogRect :=
  let xl := gridPoint n i.1
  let xh := gridPoint n (i.1+1)
  let yl := gridPoint n i.2
  let yh := gridPoint n (i.2+1)
  ⟨xl,xh,yl,yh,
    if 1/5 ≤ xh ∧ xl ≤ yh ∧ xl+2*yl ≤ 1 then
      cClosed (xh+yh) / max (1/5) (1-xh-yh)
    else 0⟩

private theorem cell_cap_bound (n : ℕ) (i : gridIx n) : 0 ≤ (cell n i).cap ∧ (cell n i).cap ≤ 6 := by
  unfold cell
  dsimp only
  split
  · have hm := le_max_left (1/5:ℝ) (1-gridPoint n (i.1+1)-gridPoint n (i.2+1))
    have hp : 0 < max (1/5:ℝ) (1-gridPoint n (i.1+1)-gridPoint n (i.2+1)) :=
      lt_of_lt_of_le (by norm_num) hm
    exact ⟨div_nonneg (cClosed_bounds _).1 hp.le,
      (div_le_iff₀ hp).mpr ((cClosed_bounds _).2.trans (by linarith))⟩
  · norm_num

private theorem cell_valid (n : ℕ) (i : gridIx n) : (cell n i).Valid := by
  have hp (j : ℕ) : 0 < gridPoint n j := by
    have h := point_le (n := n) (Nat.zero_le j)
    rw [first_point] at h
    exact lt_of_lt_of_le (by norm_num [base]) h
  have hlast (j : Fin (n+1)) : gridPoint n (j+1) ≤ 1 := by
    rw [← last_point n]
    exact point_le (by omega)
  exact ⟨hp _, point_le (Nat.le_succ _), hlast _, hp _, point_le (Nat.le_succ _),
    hlast _, (cell_cap_bound n i).1⟩

private theorem index_exists (n : ℕ) {x : ℝ} (hx : x ∈ Ioc base 1) :
    ∃ j : Fin (n+1), x ∈ Ioc (gridPoint n j) (gridPoint n (j+1)) := by
  have hex : ∃ j : ℕ, j < n+1 ∧ x ≤ gridPoint n (j+1) :=
    ⟨n, Nat.lt_succ_self n, by simpa only [last_point] using hx.2⟩
  let j := Nat.find hex
  have hj := Nat.find_spec hex
  refine ⟨⟨j, hj.1⟩, ?_, hj.2⟩
  change gridPoint n j < x
  by_cases hz : j = 0
  · simpa only [hz, first_point] using hx.1
  · by_contra! hxlo
    have h := Nat.find_min hex (show j-1 < j by omega)
    apply h
    exact ⟨by omega, by rwa [Nat.sub_add_cancel (show 1 ≤ j by omega)]⟩

private theorem index_unique (n : ℕ) {x : ℝ} {j k : Fin (n+1)}
    (hj : x ∈ Ioc (gridPoint n j) (gridPoint n (j+1)))
    (hk : x ∈ Ioc (gridPoint n k) (gridPoint n (k+1))) : j = k := by
  apply Fin.ext
  by_contra hne
  obtain hlt | hgt := lt_or_gt_of_ne hne
  · exact (hk.1.not_ge (hj.2.trans (point_le (by omega))))
  · exact (hj.1.not_ge (hk.2.trans (point_le (by omega))))

private def square : Set (ℝ × ℝ) := Ioc base 1 ×ˢ Ioc base 1

private def gridValue (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  ∑ i : gridIx n, (cell n i).value p.1 p.2

private theorem gridValue_eq (n : ℕ) (p : ℝ × ℝ) (i : gridIx n)
    (hx : p.1 ∈ Ioc (gridPoint n i.1) (gridPoint n (i.1+1)))
    (hy : p.2 ∈ Ioc (gridPoint n i.2) (gridPoint n (i.2+1))) :
    gridValue n p = (cell n i).cap := by
  classical
  unfold gridValue
  rw [Finset.sum_eq_single i]
  · exact ite_eq_left ⟨hx.1,hx.2,hy.1,hy.2⟩
  · intro j _ hj
    unfold LogRect.value
    apply ite_eq_right
    intro h
    apply hj
    exact Prod.ext (index_unique n ⟨h.1,h.2.1⟩ hx) (index_unique n ⟨h.2.2.1,h.2.2.2⟩ hy)
  · simp

private theorem gridValue_zero (n : ℕ) (p : ℝ × ℝ) (h : p ∉ square) : gridValue n p = 0 := by
  classical
  unfold gridValue
  apply Finset.sum_eq_zero
  intro i _
  unfold LogRect.value
  refine ite_eq_right fun hx => h ?_
  change p.1 ∈ Ioc base 1 ∧ p.2 ∈ Ioc base 1
  obtain ⟨h1,h2,h3,h4,h5,h6,_⟩ := cell_valid n i
  have hl (j : ℕ) : base ≤ gridPoint n j := (first_point n) ▸ point_le (n := n) (Nat.zero_le j)
  exact ⟨⟨(hl _).trans_lt hx.1,hx.2.1.trans h3⟩,
    ⟨(hl _).trans_lt hx.2.2.1,hx.2.2.2.trans h6⟩⟩

private theorem grid_covers (n : ℕ) : CoversPairDomain Finset.univ (cell n) := by
  intro x y hx hxy hsum
  have hp : (x,y) ∈ closedDomain := ⟨hx.le,hxy.le,hsum.le⟩
  obtain ⟨_,hx₁,hy₀,hy₁,hden⟩ := closedDomain_bounds hp
  obtain ⟨i,hi⟩ := index_exists n (show x ∈ Ioc base 1 from ⟨by unfold base; linarith, hx₁⟩)
  obtain ⟨j,hj⟩ := index_exists n (show y ∈ Ioc base 1 from ⟨by unfold base; linarith, hy₁⟩)
  change pairDensityWeight x y ≤ gridValue n (x,y)
  rw [gridValue_eq n (x,y) (i,j) hi hj]
  have happ : 1/5 ≤ gridPoint n (i+1) ∧ gridPoint n i ≤ gridPoint n (j+1) ∧
      gridPoint n i+2*gridPoint n j ≤ 1 :=
    ⟨hx.le.trans hi.2, by linarith [hi.1,hj.2], by linarith [hi.1,hj.1]⟩
  have hden' : 0 < max (1/5 : ℝ) (1-gridPoint n (i+1)-gridPoint n (j+1)) :=
    lt_of_lt_of_le (by norm_num) (le_max_left ..)
  have hw : (if x+y ≤ 1/2 then (1:ℝ) else 6/5) ≤ cClosed (gridPoint n (i+1)+gridPoint n (j+1)) := by
    unfold cClosed
    split_ifs with h₁ h₂
    · rfl
    · norm_num
    · exfalso
      exact h₁ (by linarith [hi.2,hj.2])
    · rfl
  have hpos : 0 ≤ (if x+y ≤ 1/2 then (1:ℝ) else 6/5) := by split <;> norm_num
  show _ ≤ (if _ then _ else _)
  rw [ite_eq_left happ]
  unfold pairDensityWeight
  exact (div_le_div_of_nonneg_left hpos hden' (max_le hden (by linarith [hi.2,hj.2]))).trans
    (div_le_div_of_nonneg_right hw hden'.le)

private theorem tendsto_stepSize : Tendsto stepSize atTop (𝓝 0) := by
  have hN : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := by
    refine ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)).congr ?_
    intro n
    change ((n+1:ℕ):ℝ) = (n:ℝ)+1
    push_cast
    rfl
  have h := (tendsto_inv_atTop_zero.comp hN).const_mul (1-base)
  have hlim : (1-base)*0 = 0 := mul_zero _
  rw [hlim] at h
  refine h.congr fun n => ?_
  change (1-base) * ((n:ℝ)+1)⁻¹ = stepSize n
  rw [stepSize, div_eq_mul_inv]

private theorem tendsto_endpoints (x : ℝ) (ix : ∀ n, Fin (n+1))
    (hi : ∀ n, x ∈ Ioc (gridPoint n (ix n)) (gridPoint n ((ix n)+1))) :
    Tendsto (fun n => gridPoint n (ix n)) atTop (𝓝 x) ∧
      Tendsto (fun n => gridPoint n ((ix n)+1)) atTop (𝓝 x) := by
  have hdist (n : ℕ) : dist (gridPoint n (ix n)) x ≤ stepSize n ∧
      dist (gridPoint n ((ix n)+1)) x ≤ stepSize n := by
    have hp := point_step n (ix n)
    have hn := hi n
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hn.1.le),
      abs_of_nonneg (sub_nonneg.mpr hn.2)]
    exact ⟨by linarith [hn.2], by linarith [hn.1]⟩
  constructor
  · refine Metric.tendsto_nhds.2 fun e he => ?_
    filter_upwards [(tendsto_order.1 tendsto_stepSize).2 e he] with n hn
    exact (hdist n).1.trans_lt hn
  · refine Metric.tendsto_nhds.2 fun e he => ?_
    filter_upwards [(tendsto_order.1 tendsto_stepSize).2 e he] with n hn
    exact (hdist n).2.trans_lt hn

private def gridDensity (n : ℕ) (p : ℝ × ℝ) : ℝ := gridValue n p / (3*p.1*p.2)

private theorem gridDensity_tendsto (p : ℝ × ℝ) :
    Tendsto (fun n => gridDensity n p) atTop (𝓝 (pairDensity p)) := by
  classical
  by_cases hP : p ∈ closedDomain
  · have hdom := hP
    obtain ⟨hx, hxy, hsum⟩ := hdom
    obtain ⟨_,hx₁,hy,hy₁,hden⟩ := closedDomain_bounds hP
    have hx' : p.1 ∈ Ioc base 1 := ⟨by unfold base; linarith, hx₁⟩
    have hy' : p.2 ∈ Ioc base 1 := ⟨by unfold base; linarith, hy₁⟩
    choose ix hix using fun n => index_exists n hx'
    choose iy hiy using fun n => index_exists n hy'
    obtain ⟨_, hxhi⟩ := tendsto_endpoints p.1 ix hix
    obtain ⟨_, hyhi⟩ := tendsto_endpoints p.2 iy hiy
    let s := fun n => gridPoint n ((ix n)+1)+gridPoint n ((iy n)+1)
    have hs : Tendsto s atTop (𝓝 (p.1+p.2)) := hxhi.add hyhi
    have hc : Tendsto (fun n => cClosed (s n)) atTop (𝓝 (cClosed (p.1+p.2))) := by
      refine tendsto_const_nhds.congr' ?_
      by_cases hh : p.1+p.2 < 1/2
      · filter_upwards [(tendsto_order.1 hs).2 _ hh] with n hn
        unfold cClosed
        rw [ite_eq_left hh, ite_eq_left hn]
      · apply Eventually.of_forall
        intro n
        have hhn : ¬ s n < 1/2 := by
          have hsle : p.1+p.2 ≤ s n := add_le_add (hix n).2 (hiy n).2
          exact fun h => hh (hsle.trans_lt h)
        unfold cClosed
        rw [ite_eq_right hh]
        change (6/5:ℝ) = (if s n < 1/2 then 1 else 6/5)
        rw [ite_eq_right hhn]
    have hm : Tendsto (fun n => max (1/5 : ℝ) (1-s n)) atTop
        (𝓝 (1-p.1-p.2)) := by
      have h := (tendsto_const_nhds (x := (1/5 : ℝ))).max
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hs)
      have hp : (1:ℝ)-(p.1+p.2) = 1-p.1-p.2 := by ring
      rw [hp, max_eq_right hden] at h
      exact h
    have hlim := (hc.div hm (by linarith)).div_const (3*p.1*p.2)
    have hresult : cClosed (p.1+p.2)/(1-p.1-p.2)/(3*p.1*p.2) = pairDensity p := by
      rw [pairDensity, ite_eq_left hP, div_div]
      congr 1
      ring
    rw [hresult] at hlim
    apply hlim.congr
    intro n
    have hx' := hix n
    have hy' := hiy n
    have htest : 1/5 ≤ gridPoint n ((ix n)+1) ∧
        gridPoint n (ix n) ≤ gridPoint n ((iy n)+1) ∧
        gridPoint n (ix n)+2*gridPoint n (iy n) ≤ 1 :=
      ⟨hx.trans hx'.2, by linarith [hx'.1,hy'.2], by linarith [hx'.1,hy'.1]⟩
    rw [gridDensity, gridValue_eq n p (ix n,iy n) hx' hy']
    change _ = (if _ then _ else _)/_
    rw [ite_eq_left htest]
    have heq : (1:ℝ)-s n = 1-gridPoint n ((ix n)+1)-gridPoint n ((iy n)+1) := by
      unfold s
      ring
    change cClosed (s n) / max (1/5) (1-s n) / (3*p.1*p.2) =
      cClosed (s n) / max (1/5) (1-gridPoint n ((ix n)+1)-gridPoint n ((iy n)+1)) / (3*p.1*p.2)
    rw [heq]
  · rw [pairDensity, ite_eq_right hP]
    apply tendsto_const_nhds.congr'
    by_cases hp : p ∈ square
    · obtain ⟨hx,hy⟩ := hp
      choose ix hix using fun n => index_exists n hx
      choose iy hiy using fun n => index_exists n hy
      obtain ⟨hxlo,hxhi⟩ := tendsto_endpoints p.1 ix hix
      obtain ⟨hylo,hyhi⟩ := tendsto_endpoints p.2 iy hiy
      have hbad : p.1 < 1/5 ∨ p.2 < p.1 ∨ 1 < p.1+2*p.2 := by
        by_contra! hh
        exact hP hh
      have he : ∀ᶠ n in atTop, ¬ (1/5 ≤ gridPoint n ((ix n)+1) ∧
          gridPoint n (ix n) ≤ gridPoint n ((iy n)+1) ∧
          gridPoint n (ix n)+2*gridPoint n (iy n) ≤ 1) := by
        rcases hbad with h | h | h
        · filter_upwards [(tendsto_order.1 hxhi).2 _ h] with n hn
          exact fun htest => hn.not_ge htest.1
        · filter_upwards [hyhi.eventually_lt hxlo h] with n hn
          exact fun htest => hn.not_ge htest.2.1
        · have hs := hxlo.add (hylo.const_mul (2:ℝ))
          filter_upwards [(tendsto_order.1 hs).1 _ h] with n hn
          exact fun htest => hn.not_ge htest.2.2
      filter_upwards [he] with n hn
      rw [gridDensity, gridValue_eq n p (ix n,iy n) (hix n) (hiy n)]
      change _ = (if _ then _ else _)/_
      rw [ite_eq_right hn, zero_div]
    · exact Eventually.of_forall fun n => by simp [gridDensity, gridValue_zero n p hp]

private def cellDensity (n : ℕ) (i : gridIx n) (p : ℝ × ℝ) : ℝ :=
  (cell n i).value p.1 p.2 / (3*p.1*p.2)

private def invOn (a b : ℝ) : ℝ → ℝ := (Ioc a b).indicator fun x => x⁻¹

private theorem cellDensity_eq (n : ℕ) (i : gridIx n) :
    cellDensity n i = fun p => ((cell n i).cap / 3) *
      (invOn (cell n i).xlo (cell n i).xhi p.1 * invOn (cell n i).ylo (cell n i).yhi p.2) := by
  funext p
  unfold cellDensity LogRect.value invOn
  rw [indicator_apply, indicator_apply]
  by_cases hx : p.1 ∈ Ioc (cell n i).xlo (cell n i).xhi <;>
    by_cases hy : p.2 ∈ Ioc (cell n i).ylo (cell n i).yhi
  · rw [ite_eq_left hx, ite_eq_left hy, ite_eq_left ⟨hx.1, hx.2, hy.1, hy.2⟩]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  · rw [ite_eq_left hx, ite_eq_right hy, ite_eq_right (fun h => hy ⟨h.2.2.1,h.2.2.2⟩)]
    simp
  · rw [ite_eq_right hx, ite_eq_left hy, ite_eq_right (fun h => hx ⟨h.1,h.2.1⟩)]
    simp
  · rw [ite_eq_right hx, ite_eq_right hy, ite_eq_right (fun h => hx ⟨h.1,h.2.1⟩)]
    simp

private theorem invOn_integrable {a b : ℝ} (ha : 0 < a) :
    Integrable (invOn a b) volume := by
  apply IntegrableOn.integrable_indicator _ measurableSet_Ioc
  refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
  exact (continuous_id : Continuous (fun x : ℝ => x)).continuousOn.inv₀
    (fun x hx => (ha.trans_le hx.1).ne')

private theorem invOn_integral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ x, invOn a b x) = Real.log (b/a) := by
  rw [invOn, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hab]
  exact integral_inv_of_pos ha (ha.trans_le hab)

private theorem gridDensity_eq_sum (n : ℕ) :
    gridDensity n = fun p => ∑ i : gridIx n, cellDensity n i p := by
  funext p
  simp only [gridDensity, gridValue, cellDensity, Finset.sum_div]

private theorem cellDensity_integrable (n : ℕ) (i : gridIx n) :
    Integrable (cellDensity n i) ((volume : Measure ℝ).prod volume) := by
  obtain ⟨hx, _, _, hy, _, _, _⟩ := cell_valid n i
  rw [cellDensity_eq]
  exact ((invOn_integrable hx).mul_prod (invOn_integrable hy)).const_mul _

private theorem gridDensity_integral (n : ℕ) :
    (∫ p, gridDensity n p ∂((volume : Measure ℝ).prod volume)) =
      (∑ i : gridIx n, (cell n i).cost)/3 := by
  rw [gridDensity_eq_sum, integral_finsetSum _ (fun i _ => cellDensity_integrable n i), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨hx, hxx, _, hy, hyy, _, _⟩ := cell_valid n i
  rw [cellDensity_eq, integral_const_mul, integral_prod_mul, invOn_integral hx hxx,
    invOn_integral hy hyy, LogRect.cost]
  ring

private theorem gridDensity_norm (n : ℕ) (p : ℝ × ℝ) :
    ‖gridDensity n p‖ ≤ square.indicator (fun _ => (200:ℝ)) p := by
  classical
  by_cases hp : p ∈ square
  · rw [indicator_of_mem hp]
    obtain ⟨hx,hy⟩ := hp
    obtain ⟨ix, hix⟩ := index_exists n hx
    obtain ⟨iy, hiy⟩ := index_exists n hy
    unfold gridDensity
    rw [gridValue_eq n p (ix,iy) hix hiy, Real.norm_eq_abs]
    have hx0 : (1/10 : ℝ) ≤ p.1 := hx.1.le
    have hy0 : (1/10 : ℝ) ≤ p.2 := hy.1.le
    have hd : (3*(1/10)*(1/10) : ℝ) ≤ 3*p.1*p.2 := by gcongr
    have hp' : 0 < 3*p.1*p.2 := lt_of_lt_of_le (by norm_num) hd
    obtain ⟨h₀,h₁⟩ := cell_cap_bound n (ix,iy)
    rw [abs_of_nonneg (div_nonneg h₀ hp'.le)]
    exact (div_le_iff₀ hp').mpr (h₁.trans (by linarith))
  · simp [gridDensity, gridValue_zero n p hp, hp]

private theorem tendsto_grid_cost :
    Tendsto (fun n => ∑ i : gridIx n, (cell n i).cost) atTop (𝓝 (3*modelIntegral)) := by
  have hfin : ((volume : Measure ℝ).prod volume) square < ⊤ := by
    unfold square
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
  have hdom : Integrable (square.indicator (fun _ => (200:ℝ))) ((volume : Measure ℝ).prod volume) := by
    apply IntegrableOn.integrable_indicator _ (measurableSet_Ioc.prod measurableSet_Ioc)
    exact integrableOn_const hfin.ne
  have hi := tendsto_integral_of_dominated_convergence _ (fun n => by
    rw [gridDensity_eq_sum]
    exact (integrable_finsetSum _ (fun i _ => cellDensity_integrable n i)).aestronglyMeasurable)
      hdom (fun n => Eventually.of_forall (gridDensity_norm n))
      (Eventually.of_forall gridDensity_tendsto)
  simp_rw [gridDensity_integral, integral_pairDensity_eq_model] at hi
  refine (hi.const_mul 3).congr fun n => ?_
  ring

theorem shortPairUpper : ShortPairUpper := by
  intro ε hε
  obtain ⟨n, hn⟩ := eventually_atTop.mp ((tendsto_order.1 tendsto_grid_cost).2
    (3*modelIntegral + ε/2) (lt_add_of_pos_right _ (half_pos hε)))
  filter_upwards [eventually_pairMass_le_rectangles Finset.univ (cell n)
    (fun i _ => cell_valid n i) (grid_covers n) (half_pos hε)] with N hN
  linarith [hn n le_rfl]

theorem upperApproximation : UpperApproximation := upperApproximation_of_shortPairUpper shortPairUpper

theorem fourBoxModel : frozenStatement := frozenStatement_of_upperApproximation upperApproximation


end FourBox

end

open scoped BigOperators

namespace Conjectures.Goldbach

/-- The complete model on the unchanged frozen proposition. -/
theorem BlueRoughFifthFourBoxModel : (
by
  classical
  exact
    let D := fun N : ℕ => ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2)
    let H := fun N : ℕ => 2*(∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1)*D N*N/(Real.log N)^2
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
    let P := (Finset.Icc 2 N).filter Nat.Prime
    let B := (P.product (P.product P)).filter (fun i => let u := i.1; let v := i.2.1; let w := i.2.2; u < v ∧ v < w ∧ N < u^5 ∧ (u*v).Coprime N ∧ N < 3*u*v*w ∧ 3*u*v*w < 2*N)
    ∑ i ∈ B, (if (i.1*i.2.1)^2 ≤ N then (1:ℝ) else 6/5)*2*(∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1)*D (i.1*i.2.1*N)/Real.log (N-i.1*i.2.1*i.2.2) ≤ (158/1000:ℝ)*H N
) := FourBox.fourBoxModel

end Conjectures.Goldbach
