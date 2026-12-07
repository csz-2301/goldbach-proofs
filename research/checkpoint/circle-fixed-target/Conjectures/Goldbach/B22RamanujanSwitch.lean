import Mathlib.Analysis.Fourier.ZMod
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.Ring

open Finset

namespace Conjectures.Goldbach.B22RamanujanSwitch_aux

noncomputable section

/-- The same normalized additive character is used in both dual variables. -/
def ramanujan (P : ℕ) [NeZero P] (target : ZMod P) : ℂ :=
  ∑ u : (ZMod P)ˣ, ZMod.stdAddChar (target * (u : ZMod P))

theorem additive_orthogonality {P : ℕ} [NeZero P] (c : ZMod P) :
    (∑ x : ZMod P, ZMod.stdAddChar (c * x)) = if c = 0 then (P : ℂ) else 0 := by
  split_ifs with hc
  · simp [hc]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar P hc)

/-- The complete two-variable Fourier transform of a unit hyperbola phase. -/
theorem complete_double_transform {P : ℕ} [NeZero P] (k : (ZMod P)ˣ) (ξ η : ZMod P) :
    (∑ x : ZMod P, ∑ y : ZMod P,
      ZMod.stdAddChar ((k : ZMod P) * x * y + ξ * x + η * y)) =
      (P : ℂ) * ZMod.stdAddChar (-((↑k⁻¹ : ZMod P) * ξ * η)) := by
  classical
  let y₀ : ZMod P := -((↑k⁻¹ : ZMod P) * ξ)
  have hunique (y : ZMod P) : (k : ZMod P) * y + ξ = 0 ↔ y = y₀ := by
    constructor
    · intro hy
      have h := congrArg (fun z : ZMod P => (↑k⁻¹ : ZMod P) * z) hy
      simpa only [y₀, mul_add, ← mul_assoc, Units.inv_mul, one_mul, mul_zero,
        eq_neg_iff_add_eq_zero] using h
    · rintro rfl
      simp [y₀, ← mul_assoc]
  rw [sum_comm]
  calc
    _ = ∑ y : ZMod P, (∑ x : ZMod P, ZMod.stdAddChar (((k : ZMod P) * y + ξ) * x)) *
        ZMod.stdAddChar (η * y) := by
      refine sum_congr rfl fun y _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun x _ => ?_
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    _ = ∑ y : ZMod P, (if y = y₀ then (P : ℂ) else 0) * ZMod.stdAddChar (η * y) := by
      simp only [additive_orthogonality, hunique]
    _ = _ := by
      rw [sum_eq_single y₀]
      · simp only [ite_true]
        congr 1
        dsimp only [y₀]
        ring_nf
      · intro y _ hy
        simp [hy]
      · simp

theorem complete_fricke_transform {P : ℕ} [NeZero P] (b : (ZMod P)ˣ)
    (n ξ η : ZMod P) :
    (∑ u : (ZMod P)ˣ, ZMod.stdAddChar (n * (u : ZMod P)) *
      ∑ x : ZMod P, ∑ y : ZMod P,
        ZMod.stdAddChar ((↑(b * u)⁻¹ : ZMod P) * x * y + ξ * x + η * y)) =
      (P : ℂ) * ramanujan P (n - (b : ZMod P) * ξ * η) := by
  rw [ramanujan, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [complete_double_transform, inv_inv, mul_left_comm, ← AddChar.map_add_eq_mul, Units.val_mul]
  congr 2
  ring

/-- This is the divisibility separation used when the modulus and row share factors. -/
theorem divisor_of_row_mul_iff {a d q : ℕ} (hd : 0 < d) :
    d ∣ a * q ↔ d / d.gcd a ∣ q := by
  let g := d.gcd a
  have hg : 0 < g := Nat.gcd_pos_of_pos_left a hd
  have hl : g * (d / g) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have hr : g * (a / g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have hc : (d / g).Coprime (a / g) := Nat.coprime_div_gcd_div_gcd hg
  change d ∣ a * q ↔ d / g ∣ q
  conv_lhs => rw [← hl, ← hr, mul_assoc]
  rw [Nat.mul_dvd_mul_iff_left hg]
  exact ⟨hc.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h _⟩

theorem quotient_row_mul {a d q : ℕ} (hd : 0 < d)
    (h : d / d.gcd a ∣ q) :
    a * q / d = (a / d.gcd a) * (q / (d / d.gcd a)) := by
  let g := d.gcd a
  have hd' : g * (d / g) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have ha' : g * (a / g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have hq' : d / g * (q / (d / g)) = q := Nat.mul_div_cancel' h
  change a * q / d = (a / g) * (q / (d / g))
  have hmul : a * q = d * ((a / g) * (q / (d / g))) := calc
    a * q = (g * (a / g)) * (d / g * (q / (d / g))) := by rw [ha', hq']
    _ = (g * (d / g)) * ((a / g) * (q / (d / g))) := by ac_rfl
    _ = _ := by rw [hd']
  rw [hmul]
  simp [hd.ne']

theorem moebius_mul_with_coprimality (a b : ℕ) :
    ArithmeticFunction.moebius (a * b) =
      if a.Coprime b then ArithmeticFunction.moebius a * ArithmeticFunction.moebius b else 0 := by
  split_ifs with h
  · exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h
  · exact ArithmeticFunction.moebius_eq_zero_of_not_squarefree
      (fun hsf => h (Nat.coprime_of_squarefree_mul hsf))

theorem moebius_row_quotient {a d q : ℕ} (hd : 0 < d) (hdiv : d ∣ a * q) :
    let a' := a / d.gcd a
    let q' := q / (d / d.gcd a)
    ArithmeticFunction.moebius (a * q / d) =
      if a'.Coprime q' then ArithmeticFunction.moebius a' * ArithmeticFunction.moebius q' else 0 := by
  dsimp only
  rw [quotient_row_mul hd ((divisor_of_row_mul_iff hd).mp hdiv), moebius_mul_with_coprimality]

/-- Opening the short divisor uses the same identity even if the complementary
quotient contains a square. -/
theorem moebius_open_divisor {r w : ℕ} (hr : Squarefree r) (hcop : r.Coprime w) :
    ArithmeticFunction.moebius (r * w) * ArithmeticFunction.moebius r =
      ArithmeticFunction.moebius w := by
  rw [moebius_mul_with_coprimality, ite_eq_left hcop]
  calc
    _ = (ArithmeticFunction.moebius r)^2 * ArithmeticFunction.moebius w := by ring
    _ = _ := by rw [ArithmeticFunction.moebius_sq_eq_one_of_squarefree hr, one_mul]

theorem fixed_target_progression {b ξ η n : ℤ} {a q : ℕ} :
    ((a * q : ℕ) : ℤ) ∣ n - b * ξ * η ↔
      ∃ j : ℤ, n = b * ξ * η + (a : ℤ) * q * j := by
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_⟩
    push_cast at hj
    linear_combination hj
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_⟩
    push_cast
    linear_combination hj

end
end Conjectures.Goldbach.B22RamanujanSwitch_aux

/-- Exact transform at an arbitrary positive modulus, with the target retained. -/
theorem Conjectures.Goldbach.B22RamanujanSwitch {P : ℕ} [NeZero P] (b : (ZMod P)ˣ)
    (n ξ η : ZMod P) :
    (∑ u : (ZMod P)ˣ, ZMod.stdAddChar (n * (u : ZMod P)) *
      ∑ x : ZMod P, ∑ y : ZMod P,
        ZMod.stdAddChar ((↑(b * u)⁻¹ : ZMod P) * x * y + ξ * x + η * y)) =
      (P : ℂ) * Conjectures.Goldbach.B22RamanujanSwitch_aux.ramanujan P (n - (b : ZMod P) * ξ * η) :=
  Conjectures.Goldbach.B22RamanujanSwitch_aux.complete_fricke_transform b n ξ η
