import Mathlib
import Main
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae
import Conjectures.Cuts.Taskc98e29c7c40440bfed306184
import Conjectures.Cuts.Task784adf3ee775545957178eba.M13Spec

noncomputable section

namespace T784G4.Stage1

namespace MicroAnchor

open Finset T784G4.Const

abbrev rowAnchor (r : ℕ) : ℕ := T784G4.Stage1.Anchors.rowAnchor r

theorem rowAnchor_bounds {r : ℕ} (hr : r < 8192) :
    (Q : ℝ) * Real.exp ((r : ℝ) / 140) * (1 - ((2 * r : ℕ) : ℝ) / (Q : ℝ)) ≤ (rowAnchor r : ℝ) ∧
    (rowAnchor r : ℝ) ≤ (Q : ℝ) * Real.exp ((r : ℝ) / 140) :=
  T784G4.Stage1.Anchors.rowAnchor_bounds hr

def stepInvR : ℕ := 78664263390703415581554024892
def invStep1 : ℕ := 78812984889049400

def C1 : ℕ := 16084284383466
def C2 : ℕ := 114887745596
def C3 : ℕ := 547084502
def C4 : ℕ := 1953873
def C5 : ℕ := 5582
def D1 : ℕ := 30678337
def D2 : ℕ := 3423

def invRowAnchor (r : ℕ) : ℕ := T784G4.Stage1.Anchors.rowAnchorLoop 13 r stepInvR ((1 : ℕ) <<< 96)

def invRowScale (r : ℕ) : ℕ := (invRowAnchor r * invStep1) >>> 96

def poly5_50 (s : ℕ) : ℕ :=
  let s2 := s * s
  let s3 := s2 * s
  let s4 := s2 * s2
  let s5 := s4 * s
  ((1 : ℕ) <<< 50) + ((s * C1) >>> 16) + ((s2 * C2) >>> 32) +
    ((s3 * C3) >>> 48) + ((s4 * C4) >>> 64) + ((s5 * C5) >>> 80)

def polyD23 (t : ℕ) : ℕ :=
  let t2 := t * t
  (t * D1 - (t2 >>> 10) * D2 + ((1 : ℕ) <<< 23)) >>> 24

theorem shr_bounds (k a : ℕ) :
    (a : ℝ) / ((2 ^ k : ℕ) : ℝ) - 1 < ((a >>> k : ℕ) : ℝ) ∧
    ((a >>> k : ℕ) : ℝ) ≤ (a : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
  have hpos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  rw [Nat.shiftRight_eq_div_pow]
  constructor
  · have hlt : a < (a / 2 ^ k + 1) * 2 ^ k := by
      have := Nat.div_add_mod a (2 ^ k)
      have := Nat.mod_lt a (Nat.two_pow_pos k)
      nlinarith
    have hltR : (a : ℝ) < (((a / 2 ^ k : ℕ) : ℝ) + 1) * ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hlt
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hpos]; exact hltR
  · rw [le_div_iff₀ hpos]
    exact_mod_cast Nat.div_mul_le_self a (2 ^ k)

theorem stepInvR_bounds :
    (Q : ℝ) * Real.exp (-(1 / 140 : ℝ)) - 1 < (stepInvR : ℝ) ∧
    (stepInvR : ℝ) ≤ (Q : ℝ) * Real.exp (-(1 / 140 : ℝ)) := by
  have hbd := Real.exp_bound (x := -(1 / 140 : ℝ)) (n := 12) (by norm_num) (by decide)
  have hsum : ∑ k ∈ range 12, (-(1 / 140 : ℝ)) ^ k / (k.factorial : ℝ) = (16049518475700861914249383205539 : ℝ) / (16164568296444395520000000000000 : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
  rw [hsum] at hbd
  have hrem : |(-(1 / 140 : ℝ))| ^ 12 * ((Nat.succ 12 : ℝ) / ((12).factorial * ((12 : ℕ) : ℝ))) = (13 : ℝ) / (325877696856319013683200000000000000 : ℝ) := by
    norm_num [Nat.factorial]
  rw [hrem] at hbd
  have hexp_lo : (323558292470129376191267565423666227 : ℝ) / (325877696856319013683200000000000000 : ℝ) ≤ Real.exp (-(1 / 140 : ℝ)) := by
    have h1 := (abs_sub_le_iff.mp hbd).2
    have h2 : (16049518475700861914249383205539 : ℝ) / (16164568296444395520000000000000 : ℝ) - (13 : ℝ) / (325877696856319013683200000000000000 : ℝ) = (323558292470129376191267565423666227 : ℝ) / (325877696856319013683200000000000000 : ℝ) := by norm_num
    linarith
  have hexp_hi : Real.exp (-(1 / 140 : ℝ)) ≤ (323558292470129376191267565423666253 : ℝ) / (325877696856319013683200000000000000 : ℝ) := by
    have h1 := (abs_sub_le_iff.mp hbd).1
    have h2 : (16049518475700861914249383205539 : ℝ) / (16164568296444395520000000000000 : ℝ) + (13 : ℝ) / (325877696856319013683200000000000000 : ℝ) = (323558292470129376191267565423666253 : ℝ) / (325877696856319013683200000000000000 : ℝ) := by norm_num
    linarith
  have hQpos : (0 : ℝ) < Q := by norm_num [Q]
  have hDpos : (0 : ℝ) < (325877696856319013683200000000000000 : ℝ) := by norm_num
  constructor
  · have h1 : (Q : ℝ) * (323558292470129376191267565423666253 : ℝ) < ((stepInvR : ℝ) + 1) * (325877696856319013683200000000000000 : ℝ) := by
      exact_mod_cast (by decide +kernel : Q * 323558292470129376191267565423666253 < (stepInvR + 1) * 325877696856319013683200000000000000)
    have h2 : (Q : ℝ) * Real.exp (-(1 / 140 : ℝ)) ≤ (Q : ℝ) * ((323558292470129376191267565423666253 : ℝ) / (325877696856319013683200000000000000 : ℝ)) :=
      mul_le_mul_of_nonneg_left hexp_hi hQpos.le
    rw [← mul_div_assoc] at h2
    have h3 : (Q : ℝ) * (323558292470129376191267565423666253 : ℝ) / (325877696856319013683200000000000000 : ℝ) < (stepInvR : ℝ) + 1 := (div_lt_iff₀ hDpos).mpr h1
    linarith
  · have h1 : (stepInvR : ℝ) * (325877696856319013683200000000000000 : ℝ) ≤ (Q : ℝ) * (323558292470129376191267565423666227 : ℝ) := by
      exact_mod_cast (by decide +kernel : stepInvR * 325877696856319013683200000000000000 ≤ Q * 323558292470129376191267565423666227)
    have h2 : (Q : ℝ) * ((323558292470129376191267565423666227 : ℝ) / (325877696856319013683200000000000000 : ℝ)) ≤ (Q : ℝ) * Real.exp (-(1 / 140 : ℝ)) :=
      mul_le_mul_of_nonneg_left hexp_lo hQpos.le
    rw [← mul_div_assoc] at h2
    have h3 : (stepInvR : ℝ) ≤ (Q : ℝ) * (323558292470129376191267565423666227 : ℝ) / (325877696856319013683200000000000000 : ℝ) := (le_div_iff₀ hDpos).mpr h1
    linarith

theorem invStep1_bounds :
    ((2 ^ 34 : ℕ) : ℝ) / (Real.exp (1 / (M : ℝ)) - 1) - 1 < (invStep1 : ℝ) ∧
    (invStep1 : ℝ) ≤ ((2 ^ 34 : ℕ) : ℝ) / (Real.exp (1 / (M : ℝ)) - 1) := by
  have he1_pos : (0 : ℝ) < Real.exp (1 / (M : ℝ)) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num [M]))
  have hbd := Real.exp_bound (x := (1 / (M : ℝ))) (n := 4) (by norm_num [M]) (by decide)
  have hsum : ∑ k ∈ range 4, (1 / (M : ℝ)) ^ k / (k.factorial : ℝ) =
      1 + 1 / (M : ℝ) + 1 / (2 * (M : ℝ) ^ 2) + 1 / (6 * (M : ℝ) ^ 3) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; ring
  rw [hsum, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ))] at hbd
  have he_lo : 1 / (M : ℝ) + 1 / (2 * (M : ℝ) ^ 2) + 1 / (6 * (M : ℝ) ^ 3) ≤ Real.exp (1 / (M : ℝ)) - 1 := by
    have h := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ)) 4
    rw [hsum] at h; linarith
  have he_hi : Real.exp (1 / (M : ℝ)) - 1 ≤
      1 / (M : ℝ) + 1 / (2 * (M : ℝ) ^ 2) + 1 / (6 * (M : ℝ) ^ 3) + (1 / (M : ℝ)) ^ 4 * (5 / 96 : ℝ) := by
    have h1 := (abs_sub_le_iff.mp hbd).1
    have h5 : ((Nat.succ 4 : ℕ) : ℝ) / ((4).factorial * (4 : ℕ) : ℝ) = 5 / 96 := by norm_num [Nat.factorial]
    rw [h5] at h1; linarith
  constructor
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ he1_pos]
    have hnum : ((2 ^ 34 : ℕ) : ℝ) < ((invStep1 : ℝ) + 1) * (1 / (M : ℝ) + 1 / (2 * (M : ℝ) ^ 2) + 1 / (6 * (M : ℝ) ^ 3)) := by
      norm_num [invStep1, M]
    have hmul := mul_le_mul_of_nonneg_left he_lo (show (0 : ℝ) ≤ (invStep1 : ℝ) + 1 by positivity)
    linarith
  · rw [le_div_iff₀ he1_pos]
    have hnum : (invStep1 : ℝ) * (1 / (M : ℝ) + 1 / (2 * (M : ℝ) ^ 2) + 1 / (6 * (M : ℝ) ^ 3) +
        (1 / (M : ℝ)) ^ 4 * (5 / 96 : ℝ)) ≤ ((2 ^ 34 : ℕ) : ℝ) := by
      norm_num [invStep1, M]
    have hmul := mul_le_mul_of_nonneg_left he_hi (Nat.cast_nonneg invStep1)
    linarith

theorem mulQ_step_inv {a b : ℕ} {u v ea eb : ℝ}
    (hu : 0 ≤ u) (_hv : 0 ≤ v) (hv1 : v ≤ 1) (hea : 0 ≤ ea) (heb : 0 ≤ eb)
    (ha_lo : (Q : ℝ) * u - ea ≤ (a : ℝ)) (ha_hi : (a : ℝ) ≤ (Q : ℝ) * u)
    (hb_lo : (Q : ℝ) * v - eb ≤ (b : ℝ)) (hb_hi : (b : ℝ) ≤ (Q : ℝ) * v) :
    (Q : ℝ) * (u * v) - (ea + eb * u + 1) ≤ (((a * b) >>> 96 : ℕ) : ℝ) ∧
    (((a * b) >>> 96 : ℕ) : ℝ) ≤ (Q : ℝ) * (u * v) := by
  have hQpos : (0 : ℝ) < Q := by norm_num [Q]
  have hs := shr_bounds 96 (a * b)
  change ((a * b : ℕ) : ℝ) / (Q : ℝ) - 1 < _ ∧ _ ≤ ((a * b : ℕ) : ℝ) / (Q : ℝ) at hs
  constructor
  · by_cases h1 : (Q : ℝ) * u - ea ≤ 0
    · have hqu : (Q : ℝ) * (u * v) ≤ ea := by
        have : (Q : ℝ) * (u * v) = ((Q : ℝ) * u) * v := by ring
        rw [this]; exact (mul_le_of_le_one_right (by positivity) hv1).trans (by linarith)
      linarith [Nat.cast_nonneg (α := ℝ) ((a * b) >>> 96), mul_nonneg heb hu]
    · by_cases h2 : (Q : ℝ) * v - eb ≤ 0
      · have hqv : (Q : ℝ) * (u * v) ≤ eb * u := by
          have : (Q : ℝ) * (u * v) = ((Q : ℝ) * v) * u := by ring
          rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) hu
        linarith [Nat.cast_nonneg (α := ℝ) ((a * b) >>> 96)]
      · have hmul : ((Q : ℝ) * u - ea) * ((Q : ℝ) * v - eb) ≤ (a : ℝ) * (b : ℝ) :=
          mul_le_mul ha_lo hb_lo (by linarith) (Nat.cast_nonneg a)
        have hdiv := div_le_div_of_nonneg_right hmul hQpos.le
        have hexpand : ((Q : ℝ) * u - ea) * ((Q : ℝ) * v - eb) / (Q : ℝ) =
            (Q : ℝ) * (u * v) - ea * v - eb * u + (ea * eb) / (Q : ℝ) := by
          field_simp [hQpos.ne']; ring
        have heab : 0 ≤ (ea * eb) / (Q : ℝ) := by positivity
        have heav : ea * v ≤ ea := mul_le_of_le_one_right hea hv1
        rw [Nat.cast_mul] at hs
        simp only [Nat.cast_one] at hs ⊢
        linarith [hs.1, hdiv, hexpand, heab, heav]
  · have hmul : ((a * b : ℕ) : ℝ) ≤ ((Q : ℝ) * u) * ((Q : ℝ) * v) := by
      rw [Nat.cast_mul]; exact mul_le_mul ha_hi hb_hi (Nat.cast_nonneg b) (by positivity)
    exact hs.2.trans (by rw [div_le_iff₀ hQpos]; linarith only [hmul, show (Q : ℝ) * (u * v) * (Q : ℝ) = ((Q : ℝ) * u) * ((Q : ℝ) * v) by ring])

theorem invRowAnchorLoop_bounds : ∀ (k r b a : ℕ) (eb ea : ℝ) (s t : ℝ),
    0 ≤ s → 0 ≤ t → 0 ≤ eb → 0 ≤ ea → r < 2 ^ k →
    (Q : ℝ) * Real.exp (-s) - eb ≤ (b : ℝ) → (b : ℝ) ≤ (Q : ℝ) * Real.exp (-s) →
    (Q : ℝ) * Real.exp (-t) - ea ≤ (a : ℝ) → (a : ℝ) ≤ (Q : ℝ) * Real.exp (-t) →
    (Q : ℝ) * Real.exp (-(t + (r : ℝ) * s)) - (ea + (r : ℝ) * (eb + 2)) ≤
      (T784G4.Stage1.Anchors.rowAnchorLoop k r b a : ℝ) ∧
    (T784G4.Stage1.Anchors.rowAnchorLoop k r b a : ℝ) ≤ (Q : ℝ) * Real.exp (-(t + (r : ℝ) * s))
  | 0, r, b, a, eb, ea, s, t, hs, ht, heb, hea, hr, hb_lo, hb_hi, ha_lo, ha_hi => by
    have hr0 : r = 0 := by omega
    subst hr0; simp only [T784G4.Stage1.Anchors.rowAnchorLoop, Nat.cast_zero, zero_mul, add_zero]
    exact ⟨ha_lo, ha_hi⟩
  | k + 1, r, b, a, eb, ea, s, t, hs, ht, heb, hea, hr, hb_lo, hb_hi, ha_lo, ha_hi => by
    have hbb := mulQ_step_inv (Real.exp_pos (-s)).le (Real.exp_pos (-s)).le
      (Real.exp_le_one_iff.mpr (by linarith)) heb heb hb_lo hb_hi hb_lo hb_hi
    have hexp_ss : Real.exp (-s) * Real.exp (-s) = Real.exp (-(2 * s)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_ss] at hbb
    have heb_s : eb + eb * Real.exp (-s) + 1 ≤ 2 * eb + 1 := by
      have : eb * Real.exp (-s) ≤ eb := mul_le_of_le_one_right heb (Real.exp_le_one_iff.mpr (by linarith))
      linarith
    have hb2_lo : (Q : ℝ) * Real.exp (-(2 * s)) - (2 * eb + 1) ≤ (((b * b) >>> 96 : ℕ) : ℝ) := by
      have h1 := hbb.1; simp only [Nat.cast_one, Nat.cast_ofNat] at h1 ⊢; linarith
    have hdiv : r / 2 < 2 ^ k := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    dsimp only [T784G4.Stage1.Anchors.rowAnchorLoop]
    have hbpow : b.pow 2 = b * b := by simp [Nat.pow_succ]
    have hpar : r &&& 1 = r % 2 := by
      rw [show (1 : ℕ) = 2 ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    have hshr : r >>> 1 = r / 2 := by rw [Nat.shiftRight_eq_div_pow, pow_one]
    rw [hbpow, hpar, hshr]
    by_cases hodd : r % 2 = 1
    · simp only [hodd, ↓reduceIte]
      have hab := mulQ_step_inv (Real.exp_pos (-t)).le (Real.exp_pos (-s)).le
        (Real.exp_le_one_iff.mpr (by linarith)) hea heb ha_lo ha_hi hb_lo hb_hi
      have hexp_ts : Real.exp (-t) * Real.exp (-s) = Real.exp (-(t + s)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_ts] at hab
      have hea_s : ea + eb * Real.exp (-t) + 1 ≤ ea + eb + 1 := by
        have : eb * Real.exp (-t) ≤ eb := mul_le_of_le_one_right heb (Real.exp_le_one_iff.mpr (by linarith))
        linarith
      have ha'_lo : (Q : ℝ) * Real.exp (-(t + s)) - (ea + eb + 1) ≤ (((a * b) >>> 96 : ℕ) : ℝ) := by linarith [hab.1]
      have ih := invRowAnchorLoop_bounds k (r / 2) ((b * b) >>> 96) ((a * b) >>> 96)
        (2 * eb + 1) (ea + eb + 1) (2 * s) (t + s) (by linarith) (by linarith) (by linarith) (by linarith)
        hdiv hb2_lo hbb.2 ha'_lo hab.2
      have hr_cast : (r : ℝ) = 2 * ((r / 2 : ℕ) : ℝ) + 1 := by
        have : r = 2 * (r / 2) + 1 := by omega
        exact_mod_cast this
      have harg : t + s + ((r / 2 : ℕ) : ℝ) * (2 * s) = t + (r : ℝ) * s := by rw [hr_cast]; ring
      have herr : ea + eb + 1 + ((r / 2 : ℕ) : ℝ) * (2 * eb + 1 + 2) ≤ ea + (r : ℝ) * (eb + 2) := by
        rw [hr_cast]; linarith [show (0 : ℝ) ≤ ((r / 2 : ℕ) : ℝ) by positivity]
      rw [harg] at ih; exact ⟨by linarith [ih.1], ih.2⟩
    · have heven : r % 2 = 0 := by omega
      simp only [heven, show (0 = 1) ↔ False by decide, ↓reduceIte]
      have ih := invRowAnchorLoop_bounds k (r / 2) ((b * b) >>> 96) a
        (2 * eb + 1) ea (2 * s) t (by linarith) ht (by linarith) hea
        hdiv hb2_lo hbb.2 ha_lo ha_hi
      have hr_cast : (r : ℝ) = 2 * ((r / 2 : ℕ) : ℝ) := by
        have : r = 2 * (r / 2) := by omega
        exact_mod_cast this
      have harg : t + ((r / 2 : ℕ) : ℝ) * (2 * s) = t + (r : ℝ) * s := by rw [hr_cast]; ring
      have herr : ea + ((r / 2 : ℕ) : ℝ) * (2 * eb + 1 + 2) ≤ ea + (r : ℝ) * (eb + 2) := by
        rw [hr_cast]; linarith [show (0 : ℝ) ≤ ((r / 2 : ℕ) : ℝ) by positivity]
      rw [harg] at ih; exact ⟨by linarith [ih.1], ih.2⟩

theorem invRowAnchor_bounds {r : ℕ} (hr : r < 8192) :
    (Q : ℝ) * Real.exp (-((r : ℝ) / 140)) - ((3 * r : ℕ) : ℝ) ≤ (invRowAnchor r : ℝ) ∧
    (invRowAnchor r : ℝ) ≤ (Q : ℝ) * Real.exp (-((r : ℝ) / 140)) := by
  have hs := stepInvR_bounds
  have hq : (((1 : ℕ) <<< 96 : ℕ) : ℝ) = (Q : ℝ) := by norm_num [Q]
  have hres := invRowAnchorLoop_bounds 13 r stepInvR ((1 : ℕ) <<< 96) 1 0 (1 / 140 : ℝ) 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hr
    hs.1.le hs.2 (by rw [hq]; norm_num) (by rw [hq]; norm_num)
  have h1 : (0 : ℝ) + (r : ℝ) * (1 / 140 : ℝ) = (r : ℝ) / 140 := by ring
  have h2 : (0 : ℝ) + (r : ℝ) * ((1 : ℝ) + 2) = ((3 * r : ℕ) : ℝ) := by push_cast; ring
  rw [h1, h2] at hres; exact hres

theorem invRowScale_bounds {r : ℕ} (hr : r < 3000) :
    ((2 ^ 34 : ℕ) : ℝ) / (Real.exp ((r : ℝ) / 140) * (Real.exp (1 / (M : ℝ)) - 1)) - 2 < (invRowScale r : ℝ) ∧
    (invRowScale r : ℝ) ≤ ((2 ^ 34 : ℕ) : ℝ) / (Real.exp ((r : ℝ) / 140) * (Real.exp (1 / (M : ℝ)) - 1)) := by
  unfold invRowScale
  have hQpos : (0 : ℝ) < Q := by norm_num [Q]
  have hA := invRowAnchor_bounds (r := r) (by omega)
  have hS := invStep1_bounds
  have hs := shr_bounds 96 (invRowAnchor r * invStep1)
  change ((invRowAnchor r * invStep1 : ℕ) : ℝ) / (Q : ℝ) - 1 < _ ∧
      _ ≤ ((invRowAnchor r * invStep1 : ℕ) : ℝ) / (Q : ℝ) at hs
  have he1_pos : (0 : ℝ) < Real.exp (1 / (M : ℝ)) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num [M]))
  have htarget_eq : (Real.exp (-((r : ℝ) / 140))) * (((2 ^ 34 : ℕ) : ℝ) / (Real.exp (1 / (M : ℝ)) - 1)) =
      ((2 ^ 34 : ℕ) : ℝ) / (Real.exp ((r : ℝ) / 140) * (Real.exp (1 / (M : ℝ)) - 1)) := by
    rw [Real.exp_neg]; field_simp [he1_pos.ne', (Real.exp_pos _).ne']
  constructor
  · have hS_nn : (0 : ℝ) ≤ ((2 ^ 34 : ℕ) : ℝ) / (Real.exp (1 / (M : ℝ)) - 1) - 1 := by
      have : (invStep1 : ℝ) ≥ 1 := by norm_num [invStep1]
      linarith [hS.2]
    have hprod : ((Q : ℝ) * Real.exp (-((r : ℝ) / 140)) - ((3 * r : ℕ) : ℝ)) *
        (((2 ^ 34 : ℕ) : ℝ) / (Real.exp (1 / (M : ℝ)) - 1) - 1) ≤ ((invRowAnchor r * invStep1 : ℕ) : ℝ) := by
      rw [Nat.cast_mul (invRowAnchor r) invStep1]
      exact mul_le_mul hA.1 hS.1.le hS_nn (Nat.cast_nonneg _)
    have hdiv := div_le_div_of_nonneg_right hprod hQpos.le
    have hsmall : ((3 * r : ℕ) : ℝ) * (((2 ^ 34 : ℕ) : ℝ) / (Real.exp (1 / (M : ℝ)) - 1)) / (Q : ℝ) +
        Real.exp (-((r : ℝ) / 140)) ≤ 1 := by
      have hS_le : ((2 ^ 34 : ℕ) : ℝ) / (Real.exp (1 / (M : ℝ)) - 1) ≤ (invStep1 : ℝ) + 1 := by linarith [hS.1]
      have h3r_le : ((3 * r : ℕ) : ℝ) ≤ 9000 := by exact_mod_cast (show 3 * r ≤ 9000 by omega)
      have h1 : ((3 * r : ℕ) : ℝ) * (((2 ^ 34 : ℕ) : ℝ) / (Real.exp (1 / (M : ℝ)) - 1)) / (Q : ℝ) ≤
          9000 * ((invStep1 : ℝ) + 1) / (Q : ℝ) := by
        apply div_le_div_of_nonneg_right (mul_le_mul h3r_le hS_le (by positivity) (by positivity)) hQpos.le
      by_cases hr0 : r = 0
      · subst hr0; simp
      · have hpos_r : (1 : ℝ) / 140 ≤ (r : ℝ) / 140 := by
          have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hr0)
          linarith
        have h3' : Real.exp (-((r : ℝ) / 140)) ≤ Real.exp (-(1 / 140 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
        have h4 : Real.exp (-(1 / 140 : ℝ)) ≤ 1 - 1 / 200 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
          linarith [Real.add_one_le_exp (1 / 140 : ℝ)]
        have h2' : 9000 * ((invStep1 : ℝ) + 1) / (Q : ℝ) ≤ 1 / 200 := by norm_num [invStep1, Q]
        linarith
    have hexpand : ((Q : ℝ) * Real.exp (-((r : ℝ) / 140)) - ((3 * r : ℕ) : ℝ)) *
        (((2 ^ 34 : ℕ) : ℝ) / (Real.exp (1 / (M : ℝ)) - 1) - 1) / (Q : ℝ) =
        ((2 ^ 34 : ℕ) : ℝ) / (Real.exp ((r : ℝ) / 140) * (Real.exp (1 / (M : ℝ)) - 1)) -
        (((3 * r : ℕ) : ℝ) * (((2 ^ 34 : ℕ) : ℝ) / (Real.exp (1 / (M : ℝ)) - 1)) / (Q : ℝ) +
          Real.exp (-((r : ℝ) / 140))) + ((3 * r : ℕ) : ℝ) / (Q : ℝ) := by
      rw [← htarget_eq]; field_simp [hQpos.ne']; ring
    have hnn3r : (0 : ℝ) ≤ ((3 * r : ℕ) : ℝ) / (Q : ℝ) := by positivity
    linarith [hs.1, hdiv, hexpand, hsmall, hnn3r]
  · have hprod : ((invRowAnchor r * invStep1 : ℕ) : ℝ) ≤
        ((Q : ℝ) * Real.exp (-((r : ℝ) / 140))) * (((2 ^ 34 : ℕ) : ℝ) / (Real.exp (1 / (M : ℝ)) - 1)) := by
      rw [Nat.cast_mul (invRowAnchor r) invStep1]
      exact mul_le_mul hA.2 hS.2 (Nat.cast_nonneg _) (by positivity)
    exact hs.2.trans (by rw [div_le_iff₀ hQpos, ← htarget_eq]; linarith)

theorem poly5_50_mono {s t : ℕ} (h : s ≤ t) : poly5_50 s ≤ poly5_50 t := by
  unfold poly5_50
  have h2 : s * s ≤ t * t := Nat.mul_le_mul h h
  have h3 : s * s * s ≤ t * t * t := Nat.mul_le_mul h2 h
  have h4 : s * s * (s * s) ≤ t * t * (t * t) := Nat.mul_le_mul h2 h2
  have h5 : s * s * (s * s) * s ≤ t * t * (t * t) * t := Nat.mul_le_mul h4 h
  simp only [Nat.shiftRight_eq_div_pow]
  have d1 := Nat.div_le_div_right (c := 2 ^ 16) (Nat.mul_le_mul_right C1 h)
  have d2 := Nat.div_le_div_right (c := 2 ^ 32) (Nat.mul_le_mul_right C2 h2)
  have d3 := Nat.div_le_div_right (c := 2 ^ 48) (Nat.mul_le_mul_right C3 h3)
  have d4 := Nat.div_le_div_right (c := 2 ^ 64) (Nat.mul_le_mul_right C4 h4)
  have d5 := Nat.div_le_div_right (c := 2 ^ 80) (Nat.mul_le_mul_right C5 h5)
  omega

theorem poly5_50_lt (s : ℕ) (hs : s ≤ R) : poly5_50 s < 2 ^ 51 := by
  have hmono := poly5_50_mono hs
  have hR : poly5_50 R < 2 ^ 51 := by decide +kernel
  omega

theorem term_bound_aux (k sh C d s : ℕ) (hs : s ≤ R) (hd : 0 < d)
    (hsh : 15 * k ≤ sh)
    (hC_hi : C * (d * M ^ k) ≤ 2 ^ (50 + sh))
    (hC_lo : 2 ^ (50 + sh) ≤ (C + 1) * (d * M ^ k)) :
    (((s ^ k * C) >>> sh : ℕ) : ℝ) ≤ (2 : ℝ) ^ 50 * (((s : ℝ) / (M : ℝ)) ^ k / (d : ℝ)) ∧
    (2 : ℝ) ^ 50 * (((s : ℝ) / (M : ℝ)) ^ k / (d : ℝ)) - 2 ≤ (((s ^ k * C) >>> sh : ℕ) : ℝ) := by
  have hb := shr_bounds sh (s ^ k * C)
  have hMpos : (0 : ℝ) < (M : ℝ) := by norm_num [M]
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hMkpos : (0 : ℝ) < (M : ℝ) ^ k * (d : ℝ) := mul_pos (pow_pos hMpos k) hdpos
  have hsh_cast : ((2 ^ sh : ℕ) : ℝ) = (2 : ℝ) ^ sh := by push_cast; rfl
  rw [hsh_cast] at hb
  have hC_hiR : (C : ℝ) * ((d : ℝ) * (M : ℝ) ^ k) ≤ (2 : ℝ) ^ (50 + sh) := by exact_mod_cast hC_hi
  have hC_loR : (2 : ℝ) ^ (50 + sh) ≤ ((C : ℝ) + 1) * ((d : ℝ) * (M : ℝ) ^ k) := by exact_mod_cast hC_lo
  have hpow : (2 : ℝ) ^ (50 + sh) = (2 : ℝ) ^ 50 * (2 : ℝ) ^ sh := pow_add (2 : ℝ) 50 sh
  have hsk_le : (s : ℝ) ^ k ≤ (2 : ℝ) ^ sh := by
    have hs2 : s ≤ 2 ^ 15 := by dsimp [R] at hs; exact hs
    have hnat : s ^ k ≤ 2 ^ sh := by
      calc s ^ k ≤ (2 ^ 15) ^ k := Nat.pow_le_pow_left hs2 k
        _ = 2 ^ (15 * k) := (pow_mul 2 15 k).symm
        _ ≤ 2 ^ sh := Nat.pow_le_pow_right (by decide : 0 < 2) hsh
    exact_mod_cast hnat
  have hcast : ((s ^ k * C : ℕ) : ℝ) = (s : ℝ) ^ k * (C : ℝ) := by push_cast; rfl
  rw [hcast] at hb
  have hrewrite : (2 : ℝ) ^ 50 * (((s : ℝ) / (M : ℝ)) ^ k / (d : ℝ)) * (2 : ℝ) ^ sh =
      ((s : ℝ) ^ k * (2 : ℝ) ^ (50 + sh)) / ((M : ℝ) ^ k * (d : ℝ)) := by
    rw [div_pow, hpow]; field_simp [hMpos.ne', hdpos.ne']
  constructor
  · refine hb.2.trans ?_; rw [div_le_iff₀ (by positivity), hrewrite, le_div_iff₀ hMkpos]
    have hmul := mul_le_mul_of_nonneg_left hC_hiR (pow_nonneg (Nat.cast_nonneg s) k)
    have hring : (s : ℝ) ^ k * (C : ℝ) * ((M : ℝ) ^ k * (d : ℝ)) = (s : ℝ) ^ k * ((C : ℝ) * ((d : ℝ) * (M : ℝ) ^ k)) := by ring
    linarith
  · have hlo : (2 : ℝ) ^ 50 * (((s : ℝ) / (M : ℝ)) ^ k / (d : ℝ)) - 1 ≤ (s : ℝ) ^ k * (C : ℝ) / (2 : ℝ) ^ sh := by
      rw [le_div_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hC_loR (pow_nonneg (Nat.cast_nonneg s) k)
      have hdivM : (2 : ℝ) ^ 50 * (((s : ℝ) / (M : ℝ)) ^ k / (d : ℝ)) * (2 : ℝ) ^ sh ≤ (s : ℝ) ^ k * (C : ℝ) + (s : ℝ) ^ k := by
        rw [hrewrite, div_le_iff₀ hMkpos]
        have hring : ((s : ℝ) ^ k * (C : ℝ) + (s : ℝ) ^ k) * ((M : ℝ) ^ k * (d : ℝ)) =
            (s : ℝ) ^ k * (((C : ℝ) + 1) * ((d : ℝ) * (M : ℝ) ^ k)) := by ring
        linarith
      linarith [hdivM, hsk_le]
    linarith [hb.1, hlo]

theorem poly5_50_bounds {s : ℕ} (hs : s ≤ R) :
    Real.exp ((s : ℝ) / (M : ℝ)) * (1 - 12 / (2 : ℝ) ^ 50) ≤ (poly5_50 s : ℝ) / (2 : ℝ) ^ 50 ∧
    (poly5_50 s : ℝ) / (2 : ℝ) ^ 50 ≤ Real.exp ((s : ℝ) / (M : ℝ)) := by
  let u : ℝ := (s : ℝ) / (M : ℝ)
  have hMpos : (0 : ℝ) < (M : ℝ) := by norm_num [M]
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu1 : u ≤ 1 / 140 := by
    dsimp [u]; rw [div_le_div_iff₀ hMpos (by norm_num)]
    have : (s : ℝ) ≤ (R : ℝ) := by exact_mod_cast hs
    have : (R : ℝ) * 140 = (M : ℝ) := by norm_num [R, M]
    linarith
  have h1 := term_bound_aux 1 16 C1 1 s hs (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h2 := term_bound_aux 2 32 C2 2 s hs (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h3 := term_bound_aux 3 48 C3 6 s hs (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h4 := term_bound_aux 4 64 C4 24 s hs (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h5 := term_bound_aux 5 80 C5 120 s hs (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : s ^ 1 = s := pow_one s
  have hp2 : s ^ 2 = s * s := sq s
  have hp3 : s ^ 3 = s * s * s := by ring
  have hp4 : s ^ 4 = s * s * (s * s) := by ring
  have hp5 : s ^ 5 = s * s * (s * s) * s := by ring
  rw [hp1] at h1; rw [hp2] at h2; rw [hp3] at h3; rw [hp4] at h4; rw [hp5] at h5
  simp only [pow_one, Nat.cast_one, div_one, Nat.cast_ofNat] at h1 h2 h3 h4 h5
  have hsum6 : ∑ k ∈ range 6, u ^ k / (k.factorial : ℝ) =
      1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; ring
  have hexp_lo : 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 ≤ Real.exp u := by
    rw [← hsum6]; exact Real.sum_le_exp_of_nonneg hu0 6
  have hbd6 := Real.exp_bound (x := u) (n := 6) (by rw [abs_of_nonneg hu0]; linarith) (by decide)
  have hexp_hi : Real.exp u ≤ (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120) +
      u ^ 6 * (7 / 4320 : ℝ) := by
    rw [hsum6, abs_of_nonneg hu0] at hbd6
    have h7 : ((Nat.succ 6 : ℕ) : ℝ) / ((6).factorial * (6 : ℕ) : ℝ) = 7 / 4320 := by norm_num [Nat.factorial]
    rw [h7] at hbd6; linarith [(abs_sub_le_iff.mp hbd6).1]
  have hp_cast : (poly5_50 s : ℝ) = (2 : ℝ) ^ 50 + (((s * C1) >>> 16 : ℕ) : ℝ) +
      ((((s * s) * C2) >>> 32 : ℕ) : ℝ) + ((((s * s * s) * C3) >>> 48 : ℕ) : ℝ) +
      ((((s * s * (s * s)) * C4) >>> 64 : ℕ) : ℝ) + ((((s * s * (s * s) * s) * C5) >>> 80 : ℕ) : ℝ) := by
    unfold poly5_50; push_cast; norm_num
  have hu6 : u ^ 6 * (7 / 4320 : ℝ) ≤ (1 / 140 : ℝ) ^ 6 * (7 / 4320 : ℝ) := by
    have := pow_le_pow_left₀ hu0 hu1 6; linarith
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp u := Real.one_le_exp hu0
  have h250 : (0 : ℝ) < (2 : ℝ) ^ 50 := by positivity
  constructor
  · rw [le_div_iff₀ h250]
    have hrem : (2 : ℝ) ^ 50 * ((1 / 140 : ℝ) ^ 6 * (7 / 4320 : ℝ)) + 10 ≤ 12 := by norm_num
    have hsum_lo : (2 : ℝ) ^ 50 * (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120) - 10 ≤ (poly5_50 s : ℝ) := by
      rw [hp_cast]; dsimp [u] at h1 h2 h3 h4 h5 ⊢; linarith [h1.2, h2.2, h3.2, h4.2, h5.2]
    have h12 : Real.exp u * (1 - 12 / (2 : ℝ) ^ 50) * (2 : ℝ) ^ 50 = (2 : ℝ) ^ 50 * Real.exp u - 12 * Real.exp u := by
      field_simp [h250.ne']
    rw [h12]
    have hexp_hi' : Real.exp u ≤ (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120) +
        (1 / 140 : ℝ) ^ 6 * (7 / 4320 : ℝ) := by linarith
    have hexp_s : (2 : ℝ) ^ 50 * Real.exp u ≤
        (2 : ℝ) ^ 50 * (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120) +
        (2 : ℝ) ^ 50 * ((1 / 140 : ℝ) ^ 6 * (7 / 4320 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hexp_hi' h250.le; linarith
    linarith [hsum_lo, hexp_s, hrem, hexp_ge1]
  · rw [div_le_iff₀ h250]
    have hsum_hi : (poly5_50 s : ℝ) ≤ (2 : ℝ) ^ 50 * (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120) := by
      rw [hp_cast]; dsimp [u] at h1 h2 h3 h4 h5 ⊢; linarith [h1.1, h2.1, h3.1, h4.1, h5.1]
    have hexp_l := mul_le_mul_of_nonneg_left hexp_lo h250.le
    linarith

theorem polyD23_lt (t : ℕ) (ht : t < R) : polyD23 t < 2 ^ 16 := by
  have hdef : polyD23 t = (t * D1 - ((t * t) >>> 10) * D2 + ((1 : ℕ) <<< 23)) >>> 24 := rfl
  rw [hdef, Nat.shiftRight_eq_div_pow]
  have hle : t * D1 - ((t * t) >>> 10) * D2 + ((1 : ℕ) <<< 23) ≤ 32768 * D1 + ((1 : ℕ) <<< 23) := by
    have := Nat.mul_le_mul_right D1 (by dsimp [R] at ht; omega : t ≤ 32768)
    omega
  have hup : (32768 * D1 + ((1 : ℕ) <<< 23)) / 2 ^ 24 < 65536 := by decide +kernel
  have hdiv := Nat.div_le_div_right (c := 2 ^ 24) hle
  omega

theorem polyD23_sub_le (t : ℕ) (ht : t < R) : ((t * t) >>> 10) * D2 ≤ t * D1 := by
  have htR : t ≤ 32768 := by dsimp [R] at ht; omega
  have h1 : (t * t) >>> 10 ≤ t * 32 := by
    rw [Nat.shiftRight_eq_div_pow]
    have hmul : t * t ≤ (t * 32) * 2 ^ 10 := by
      have : 32 * 2 ^ 10 = 32768 := by decide
      calc t * t ≤ t * 32768 := Nat.mul_le_mul_left t htR
        _ = (t * 32) * 2 ^ 10 := by rw [← this]; ring
    exact Nat.div_le_of_le_mul (by linarith)
  have h2 : 32 * D2 ≤ D1 := by decide +kernel
  calc ((t * t) >>> 10) * D2 ≤ (t * 32) * D2 := Nat.mul_le_mul_right D2 h1
    _ = t * (32 * D2) := by ring
    _ ≤ t * D1 := Nat.mul_le_mul_left t h2

theorem polyD23_bounds {t : ℕ} (ht : t < R) :
    |(polyD23 t : ℝ) / (2 : ℝ) ^ 23 - (1 - Real.exp (-((t : ℝ) / (M : ℝ))))| ≤ (125 / 100 : ℝ) / (2 : ℝ) ^ 23 := by
  let u : ℝ := (t : ℝ) / (M : ℝ)
  have hMpos : (0 : ℝ) < (M : ℝ) := by norm_num [M]
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu1 : u ≤ 1 / 140 := by
    dsimp [u]; rw [div_le_div_iff₀ hMpos (by norm_num)]
    have : (t : ℝ) ≤ (R : ℝ) := by exact_mod_cast ht.le
    have : (R : ℝ) * 140 = (M : ℝ) := by norm_num [R, M]
    linarith
  have hbd := Real.exp_bound (x := -u) (n := 3) (by rw [abs_neg, abs_of_nonneg hu0]; linarith) (by decide)
  have hsum3 : ∑ k ∈ range 3, (-u) ^ k / (k.factorial : ℝ) = 1 - u + u ^ 2 / 2 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; ring
  rw [hsum3, abs_neg, abs_of_nonneg hu0] at hbd
  have h418 : ((Nat.succ 3 : ℕ) : ℝ) / ((3).factorial * (3 : ℕ) : ℝ) = 2 / 9 := by norm_num [Nat.factorial]
  rw [h418] at hbd
  have hu3 : u ^ 3 * (2 / 9 : ℝ) ≤ (1 / 140 : ℝ) ^ 3 * (2 / 9 : ℝ) := by
    have := pow_le_pow_left₀ hu0 hu1 3; linarith
  have hD1_hi : (D1 : ℝ) * (M : ℝ) ≤ (2 : ℝ) ^ 47 := by exact_mod_cast (by decide +kernel : D1 * M ≤ 2 ^ 47)
  have hD1_lo : (2 : ℝ) ^ 47 ≤ ((D1 : ℝ) + 1) * (M : ℝ) := by exact_mod_cast (by decide +kernel : 2 ^ 47 ≤ (D1 + 1) * M)
  have hD2_hi : (D2 : ℝ) * (2 * (M : ℝ) ^ 2) ≤ (2 : ℝ) ^ 57 := by exact_mod_cast (by decide +kernel : D2 * (2 * M ^ 2) ≤ 2 ^ 57)
  have hD2_lo : (2 : ℝ) ^ 57 ≤ ((D2 : ℝ) + 1) * (2 * (M : ℝ) ^ 2) := by exact_mod_cast (by decide +kernel : 2 ^ 57 ≤ (D2 + 1) * (2 * M ^ 2))
  have ht_le : (t : ℝ) ≤ 32768 := by exact_mod_cast ht.le
  have htD1_hi : (t : ℝ) * (D1 : ℝ) ≤ (2 : ℝ) ^ 47 * u := by
    dsimp [u]; rw [mul_div_assoc', le_div_iff₀ hMpos]
    have hmul := mul_le_mul_of_nonneg_left hD1_hi (Nat.cast_nonneg (α := ℝ) t)
    linarith only [hmul, show (t : ℝ) * (D1 : ℝ) * (M : ℝ) = (t : ℝ) * ((D1 : ℝ) * (M : ℝ)) by ring,
      show (2 : ℝ) ^ 47 * (t : ℝ) = (t : ℝ) * (2 : ℝ) ^ 47 by ring]
  have htD1_lo : (2 : ℝ) ^ 47 * u - 32768 ≤ (t : ℝ) * (D1 : ℝ) := by
    dsimp [u]; have hmul := mul_le_mul_of_nonneg_left hD1_lo (Nat.cast_nonneg t)
    have hdivM : (2 : ℝ) ^ 47 * ((t : ℝ) / (M : ℝ)) ≤ (t : ℝ) * (D1 : ℝ) + (t : ℝ) := by
      rw [mul_div_assoc', div_le_iff₀ hMpos]
      linarith only [hmul, show ((t : ℝ) * (D1 : ℝ) + (t : ℝ)) * (M : ℝ) = (t : ℝ) * (((D1 : ℝ) + 1) * (M : ℝ)) by ring,
        show (2 : ℝ) ^ 47 * (t : ℝ) = (t : ℝ) * (2 : ℝ) ^ 47 by ring]
    linarith only [hdivM, ht_le]
  have hb10 := shr_bounds 10 (t * t)
  have h10 : ((2 ^ 10 : ℕ) : ℝ) = (2 : ℝ) ^ 10 := by norm_num
  rw [h10] at hb10
  have hD2_pos : (0 : ℝ) < (D2 : ℝ) := by norm_num [D2]
  have ht2_eq : ((t * t : ℕ) : ℝ) = (t : ℝ) ^ 2 := by push_cast; ring
  have hterm2_hi : (((t * t) >>> 10 : ℕ) : ℝ) * (D2 : ℝ) ≤ (2 : ℝ) ^ 47 * (u ^ 2 / 2) := by
    have h1 := mul_le_mul_of_nonneg_right hb10.2 hD2_pos.le
    rw [ht2_eq] at h1; refine h1.trans ?_; dsimp [u]; field_simp [hMpos.ne']
    have h57 : (2 : ℝ) ^ 57 = (2 : ℝ) ^ 47 * (2 : ℝ) ^ 10 := by norm_num
    have hmul := mul_le_mul_of_nonneg_left hD2_hi (sq_nonneg (t : ℝ))
    linarith only [hmul, h57, show (t : ℝ) ^ 2 * (D2 : ℝ) * (2 * (M : ℝ) ^ 2) = (t : ℝ) ^ 2 * ((D2 : ℝ) * (2 * (M : ℝ) ^ 2)) by ring,
      show (2 : ℝ) ^ 47 * (t : ℝ) ^ 2 * (2 : ℝ) ^ 10 = (t : ℝ) ^ 2 * ((2 : ℝ) ^ 47 * (2 : ℝ) ^ 10) by ring]
  have hterm2_lo : (2 : ℝ) ^ 47 * (u ^ 2 / 2) - 1100000 ≤ (((t * t) >>> 10 : ℕ) : ℝ) * (D2 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hb10.1.le hD2_pos.le
    rw [ht2_eq] at h1
    have hmul := mul_le_mul_of_nonneg_left hD2_lo (sq_nonneg (t : ℝ))
    have hdivM : (2 : ℝ) ^ 57 * (u ^ 2 / 2) ≤ (t : ℝ) ^ 2 * (D2 : ℝ) + (t : ℝ) ^ 2 := by
      dsimp [u]; rw [div_pow, div_div, mul_div_assoc', div_le_iff₀ (by positivity)]
      linarith only [hmul, show ((t : ℝ) ^ 2 * (D2 : ℝ) + (t : ℝ) ^ 2) * ((M : ℝ) ^ 2 * 2) = (t : ℝ) ^ 2 * (((D2 : ℝ) + 1) * (2 * (M : ℝ) ^ 2)) by ring,
        show (2 : ℝ) ^ 57 * (t : ℝ) ^ 2 = (t : ℝ) ^ 2 * (2 : ℝ) ^ 57 by ring]
    have hdiv10 : (2 : ℝ) ^ 47 * (u ^ 2 / 2) ≤ (t : ℝ) ^ 2 / (2 : ℝ) ^ 10 * (D2 : ℝ) + (t : ℝ) ^ 2 / (2 : ℝ) ^ 10 := by
      have := div_le_div_of_nonneg_right hdivM (show (0 : ℝ) ≤ (2 : ℝ) ^ 10 by positivity)
      rw [show (2 : ℝ) ^ 57 = (2 : ℝ) ^ 47 * (2 : ℝ) ^ 10 by norm_num] at this
      have hl : (2 : ℝ) ^ 47 * (2 : ℝ) ^ 10 * (u ^ 2 / 2) / (2 : ℝ) ^ 10 = (2 : ℝ) ^ 47 * (u ^ 2 / 2) := by ring
      have hr : ((t : ℝ) ^ 2 * (D2 : ℝ) + (t : ℝ) ^ 2) / (2 : ℝ) ^ 10 =
          (t : ℝ) ^ 2 / (2 : ℝ) ^ 10 * (D2 : ℝ) + (t : ℝ) ^ 2 / (2 : ℝ) ^ 10 := by ring
      linarith only [this, hl, hr]
    have hsmall : (t : ℝ) ^ 2 / (2 : ℝ) ^ 10 + (D2 : ℝ) ≤ 1100000 := by
      have htsq : (t : ℝ) ^ 2 ≤ (32768 : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg t) ht_le 2
      have hnum : (32768 : ℝ) ^ 2 / (2 : ℝ) ^ 10 + (D2 : ℝ) ≤ 1100000 := by norm_num [D2]
      have hdiv := div_le_div_of_nonneg_right htsq (show (0 : ℝ) ≤ (2 : ℝ) ^ 10 by positivity)
      linarith only [hdiv, hnum]
    linarith only [h1, hdiv10, hsmall]
  have hsub := polyD23_sub_le t ht
  have hraw_cast : ((t * D1 - ((t * t) >>> 10) * D2 + ((1 : ℕ) <<< 23) : ℕ) : ℝ) =
      (t : ℝ) * (D1 : ℝ) - (((t * t) >>> 10 : ℕ) : ℝ) * (D2 : ℝ) + (2 : ℝ) ^ 23 := by
    rw [Nat.cast_add, Nat.cast_sub hsub]; push_cast; norm_num
  have hb24 := shr_bounds 24 (t * D1 - ((t * t) >>> 10) * D2 + ((1 : ℕ) <<< 23))
  have h24 : ((2 ^ 24 : ℕ) : ℝ) = (2 : ℝ) ^ 24 := by norm_num
  rw [h24, hraw_cast] at hb24
  have hdef : polyD23 t = (t * D1 - ((t * t) >>> 10) * D2 + ((1 : ℕ) <<< 23)) >>> 24 := rfl
  have h23 : (0 : ℝ) < (2 : ℝ) ^ 23 := by positivity
  have h24pos : (0 : ℝ) < (2 : ℝ) ^ 24 := by positivity
  have hrem3 : (2 : ℝ) ^ 23 * ((1 / 140 : ℝ) ^ 3 * (2 / 9 : ℝ)) ≤ 68 / 100 := by norm_num
  have hbd_pair := abs_le.mp hbd
  have hpow47 : (2 : ℝ) ^ 47 = (2 : ℝ) ^ 23 * (2 : ℝ) ^ 24 := by norm_num
  have hpoly_hi : (polyD23 t : ℝ) ≤ (2 : ℝ) ^ 23 * (u - u ^ 2 / 2) + 57 / 100 := by
    rw [hdef]; refine hb24.2.trans ?_; rw [div_le_iff₀ h24pos]
    have hnum : (t : ℝ) * (D1 : ℝ) - (((t * t) >>> 10 : ℕ) : ℝ) * (D2 : ℝ) + (2 : ℝ) ^ 23 ≤
        (2 : ℝ) ^ 47 * (u - u ^ 2 / 2) + 1100000 + (2 : ℝ) ^ 23 := by linarith [htD1_hi, hterm2_lo]
    have h11 : (1100000 : ℝ) + (2 : ℝ) ^ 23 ≤ (57 / 100 : ℝ) * (2 : ℝ) ^ 24 := by norm_num
    have hmul : ((2 : ℝ) ^ 23 * (u - u ^ 2 / 2) + 57 / 100) * (2 : ℝ) ^ 24 =
        (2 : ℝ) ^ 47 * (u - u ^ 2 / 2) + (57 / 100 : ℝ) * (2 : ℝ) ^ 24 := by rw [hpow47]; ring
    linarith
  have hpoly_lo : (2 : ℝ) ^ 23 * (u - u ^ 2 / 2) - 51 / 100 ≤ (polyD23 t : ℝ) := by
    rw [hdef]
    have hnum : (2 : ℝ) ^ 47 * (u - u ^ 2 / 2) - 32768 + (2 : ℝ) ^ 23 ≤
        (t : ℝ) * (D1 : ℝ) - (((t * t) >>> 10 : ℕ) : ℝ) * (D2 : ℝ) + (2 : ℝ) ^ 23 := by linarith [htD1_lo, hterm2_hi]
    have hdiv := div_le_div_of_nonneg_right hnum h24pos.le
    have hsimp : ((2 : ℝ) ^ 47 * (u - u ^ 2 / 2) - 32768 + (2 : ℝ) ^ 23) / (2 : ℝ) ^ 24 =
        (2 : ℝ) ^ 23 * (u - u ^ 2 / 2) + 1 / 2 - 32768 / (2 : ℝ) ^ 24 := by
      have : (2 : ℝ) ^ 24 = 2 * (2 : ℝ) ^ 23 := by norm_num
      rw [hpow47, this]; field_simp [h23.ne']; ring
    have hsmall : (32768 : ℝ) / (2 : ℝ) ^ 24 ≤ 1 / 100 := by norm_num
    linarith [hb24.1, hdiv, hsimp, hsmall]
  have hbd_lo := mul_le_mul_of_nonneg_left hbd_pair.1 h23.le
  have hbd_hi := mul_le_mul_of_nonneg_left hbd_pair.2 h23.le
  have hu3_scaled := mul_le_mul_of_nonneg_left hu3 h23.le
  change |(polyD23 t : ℝ) / (2 : ℝ) ^ 23 - (1 - Real.exp (-u))| ≤ (125 / 100 : ℝ) / (2 : ℝ) ^ 23
  rw [abs_le]; constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ h23]
    have h2' : (-((125 / 100 : ℝ) / (2 : ℝ) ^ 23) + (1 - Real.exp (-u))) * (2 : ℝ) ^ 23 =
        (2 : ℝ) ^ 23 * (1 - Real.exp (-u)) - 125 / 100 := by field_simp [h23.ne']; ring
    have h1' : (2 : ℝ) ^ 23 * (1 - Real.exp (-u)) - (2 : ℝ) ^ 23 * (u - u ^ 2 / 2) ≤ 68 / 100 := by
      have : (2 : ℝ) ^ 23 * (1 - Real.exp (-u)) - (2 : ℝ) ^ 23 * (u - u ^ 2 / 2) =
          -((2 : ℝ) ^ 23 * (Real.exp (-u) - (1 - u + u ^ 2 / 2))) := by ring
      linarith
    rw [h2']; linarith [h1', hpoly_lo]
  · rw [sub_le_iff_le_add, div_le_iff₀ h23]
    have h2' : ((125 / 100 : ℝ) / (2 : ℝ) ^ 23 + (1 - Real.exp (-u))) * (2 : ℝ) ^ 23 =
        (2 : ℝ) ^ 23 * (1 - Real.exp (-u)) + 125 / 100 := by field_simp [h23.ne']; ring
    have h1' : (2 : ℝ) ^ 23 * (u - u ^ 2 / 2) - (2 : ℝ) ^ 23 * (1 - Real.exp (-u)) ≤ 68 / 100 := by
      have : (2 : ℝ) ^ 23 * (u - u ^ 2 / 2) - (2 : ℝ) ^ 23 * (1 - Real.exp (-u)) =
          (2 : ℝ) ^ 23 * (Real.exp (-u) - (1 - u + u ^ 2 / 2)) := by ring
      linarith
    rw [h2']; linarith [h1', hpoly_hi]

end MicroAnchor

def expBracket56 (j : ℕ) : ℕ × ℕ := T784G4.Stage1.Anchors.expBracket56 j

theorem expBracket56_spec {j : ℕ} (hj : j / T784G4.Const.R < T784G4.Const.nAnchors) :
    ((expBracket56 j).1 : ℝ) / (T784G4.Const.Q56 : ℝ) ≤ Real.exp ((j : ℝ) / (T784G4.Const.M : ℝ)) ∧
    Real.exp ((j : ℝ) / (T784G4.Const.M : ℝ)) ≤ ((expBracket56 j).2 : ℝ) / (T784G4.Const.Q56 : ℝ) :=
  T784G4.Stage1.Anchors.expBracket56_spec hj

namespace MicroBins

open Finset T784G4.Const T784G4.Spec T784.DeMoivreJensen

def X0_48 (i : ℕ) : ℕ :=
  ((MicroAnchor.rowAnchor (r0 + i / R) >>> 50) * MicroAnchor.poly5_50 (i % R)) >>> 48

def rawEdge (i : ℕ) : ℕ :=
  if i < lenB then X0_48 i >>> 48 else MicroAnchor.rowAnchor (r0 + nRows) >>> 96

def edgeClamped (i : ℕ) : ℕ := min (rawEdge i) B

def mLo (i : ℕ) : ℕ := (edgeClamped i + 1) >>> 1
def mHi (i : ℕ) : ℕ := (edgeClamped (i + 1) + 1) >>> 1
def wOdd (i : ℕ) : ℕ := mHi i - mLo i

def binAtoms (i : ℕ) : Finset ℕ :=
  (Finset.Ico (mLo i) (mHi i)).filter (fun m => (2 * m + 1).Coprime wheel)

def cnt (i : ℕ) : ℕ := (binAtoms i).card
def momOdd (i : ℕ) : ℕ := ∑ m ∈ binAtoms i, (m - mLo i)

def frac48 (i : ℕ) : ℕ := (1 + edgeClamped i % 2) * (2 ^ 48) - X0_48 i % (2 ^ 48)
def off25 (i : ℕ) : ℕ := ((frac48 i * MicroAnchor.invRowScale (r0 + i / R)) >>> 57) % (2 ^ 26)
def mom25 (i : ℕ) : ℕ := (momOdd i * MicroAnchor.invRowScale (r0 + i / R)) >>> 8
def val25 (i : ℕ) : ℕ := mom25 i + cnt i * off25 i
def corr25 (i : ℕ) : ℕ := (val25 i * MicroAnchor.polyD23 (i % R)) >>> 23
def S25 (i : ℕ) : ℕ := val25 i - corr25 i
def chordA (i : ℕ) : ℕ := min (((S25 i + 2 ^ 20) >>> 21) % (2 ^ 12)) (16 * cnt i)
def loBin (i : ℕ) : ℕ := 16 * cnt i - chordA i

def h1Fn (i : ℕ) : ℕ :=
  if i < lenB then loBin i + (if i = 0 then 0 else chordA (i - 1)) else 0

theorem exp_r0_ge_40 : (40 : ℝ) ≤ Real.exp ((r0 : ℝ) / 140) := by
  have hle : (37 / 10 : ℝ) ≤ (r0 : ℝ) / 140 := by norm_num [r0]
  have h1 : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h3 : (2718 / 1000 : ℝ) ^ 3 ≤ Real.exp 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) h1 3
  have h07 : 1 + (7 / 10 : ℝ) + (7 / 10 : ℝ) ^ 2 / 2 + (7 / 10 : ℝ) ^ 3 / 6 ≤ Real.exp (7 / 10 : ℝ) := by
    have hsum : ∑ k ∈ range 4, (7 / 10 : ℝ) ^ k / (k.factorial : ℝ) =
        1 + (7 / 10 : ℝ) + (7 / 10 : ℝ) ^ 2 / 2 + (7 / 10 : ℝ) ^ 3 / 6 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; ring
    rw [← hsum]; exact Real.sum_le_exp_of_nonneg (by norm_num) 4
  have hprod : (40 : ℝ) ≤ Real.exp 3 * Real.exp (7 / 10 : ℝ) := by
    have hnum : (40 : ℝ) ≤ (2718 / 1000 : ℝ) ^ 3 * (1 + (7 / 10 : ℝ) + (7 / 10 : ℝ) ^ 2 / 2 + (7 / 10 : ℝ) ^ 3 / 6) := by
      norm_num
    exact hnum.trans (mul_le_mul h3 h07 (by norm_num) (Real.exp_pos 3).le)
  rw [← Real.exp_add, show (3 : ℝ) + 7 / 10 = 37 / 10 by norm_num] at hprod
  exact hprod.trans (Real.exp_le_exp.mpr hle)

theorem X0_48_bounds {i : ℕ} (hi : i < lenB) :
    Real.exp (((off + i : ℕ) : ℝ) / (M : ℝ)) * (1 - 13 / (2 : ℝ) ^ 50) ≤ (X0_48 i : ℝ) / (2 : ℝ) ^ 48 ∧
    (X0_48 i : ℝ) / (2 : ℝ) ^ 48 ≤ Real.exp (((off + i : ℕ) : ℝ) / (M : ℝ)) := by
  unfold X0_48
  let r := r0 + i / R
  let t := i % R
  have ht : t < R := Nat.mod_lt i (by decide)
  have hdiv_lt : i / R < nRows := by
    have : i < R * nRows := by dsimp [lenB, nRows, R] at *; omega
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < R)).mpr this
  have hr8 : r < 8192 := by dsimp [r, r0, nRows] at *; omega
  have hr_ge : (r0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.le_add_right r0 (i / R)
  have hexp_r40 : (40 : ℝ) ≤ Real.exp ((r : ℝ) / 140) :=
    exp_r0_ge_40.trans (Real.exp_le_exp.mpr (by linarith))
  have hexp_t1 : (1 : ℝ) ≤ Real.exp ((t : ℝ) / (M : ℝ)) := Real.one_le_exp (by positivity)
  have hra := MicroAnchor.rowAnchor_bounds hr8
  have hp := MicroAnchor.poly5_50_bounds ht.le
  have hA := MicroAnchor.shr_bounds 50 (MicroAnchor.rowAnchor r)
  have hX := MicroAnchor.shr_bounds 48 ((MicroAnchor.rowAnchor r >>> 50) * MicroAnchor.poly5_50 t)
  have hQ : (Q : ℝ) = ((2 ^ 50 : ℕ) : ℝ) * (2 : ℝ) ^ 46 := by norm_num [Q]
  have h248pos : (0 : ℝ) < (2 : ℝ) ^ 48 := by positivity
  have h250pos : (0 : ℝ) < (2 : ℝ) ^ 50 := by positivity
  have hexp_eq : Real.exp ((r : ℝ) / 140) * Real.exp ((t : ℝ) / (M : ℝ)) =
      Real.exp (((off + i : ℕ) : ℝ) / (M : ℝ)) := by
    rw [← Real.exp_add]; congr 1
    have hMR : (M : ℝ) = 140 * (R : ℝ) := by norm_num [M, R]
    have hdm : (r : ℝ) * (R : ℝ) + (t : ℝ) = ((off + i : ℕ) : ℝ) := by
      have := Nat.div_add_mod i R
      have : r * R + t = off + i := by dsimp [r, t, off]; rw [Nat.add_mul, mul_comm (i / R) R]; omega
      exact_mod_cast this
    have hRne : (R : ℝ) ≠ 0 := by norm_num [R]
    have hMne : (M : ℝ) ≠ 0 := by norm_num [M]
    rw [hMR]; field_simp [hRne, hMne]; linarith [hdm]
  have h48eq : ((2 ^ 48 : ℕ) : ℝ) = (2 : ℝ) ^ 48 := by norm_num
  have h50eq : ((2 ^ 50 : ℕ) : ℝ) = (2 : ℝ) ^ 50 := by norm_num
  rw [h50eq] at hA; rw [h48eq] at hX
  constructor
  · have h2r : ((2 * r : ℕ) : ℝ) / (Q : ℝ) ≤ 1 / (2 : ℝ) ^ 60 := by
      have h1 : ((2 * r : ℕ) : ℝ) ≤ 16384 := by exact_mod_cast (show 2 * r ≤ 16384 by omega)
      have h2 : (Q : ℝ) ≥ 16384 * (2 : ℝ) ^ 60 := by norm_num [Q]
      have h60 : (0 : ℝ) ≤ (2 : ℝ) ^ 60 := by positivity
      rw [div_le_div_iff₀ (by norm_num [Q]) (by positivity)]
      nlinarith only [h1, h2, h60]
    have hA_lo : (2 : ℝ) ^ 46 * Real.exp ((r : ℝ) / 140) * ((1 : ℝ) - (1 : ℝ) / (2 : ℝ) ^ 51) ≤
        ((MicroAnchor.rowAnchor r >>> 50 : ℕ) : ℝ) := by
      have h1 : (Q : ℝ) * Real.exp ((r : ℝ) / 140) * ((1 : ℝ) - (1 : ℝ) / (2 : ℝ) ^ 60) ≤ (MicroAnchor.rowAnchor r : ℝ) :=
        (mul_le_mul_of_nonneg_left (by linarith only [h2r]) (by positivity)).trans hra.1
      have hdiv : (2 : ℝ) ^ 46 * Real.exp ((r : ℝ) / 140) * ((1 : ℝ) - (1 : ℝ) / (2 : ℝ) ^ 60) ≤
          (MicroAnchor.rowAnchor r : ℝ) / (2 : ℝ) ^ 50 := by
        rw [le_div_iff₀ h250pos]
        linarith only [h1, show (2 : ℝ) ^ 46 * Real.exp ((r : ℝ) / 140) * ((1 : ℝ) - (1 : ℝ) / (2 : ℝ) ^ 60) * (2 : ℝ) ^ 50 =
          (Q : ℝ) * Real.exp ((r : ℝ) / 140) * ((1 : ℝ) - (1 : ℝ) / (2 : ℝ) ^ 60) by rw [hQ, h50eq]; ring]
      have hsub : (1 : ℝ) ≤ (2 : ℝ) ^ 46 * Real.exp ((r : ℝ) / 140) * ((1 : ℝ) / (2 : ℝ) ^ 51 - (1 : ℝ) / (2 : ℝ) ^ 60) := by
        have hnum : (1 : ℝ) ≤ (2 : ℝ) ^ 46 * ((1 : ℝ) / (2 : ℝ) ^ 51 - (1 : ℝ) / (2 : ℝ) ^ 60) * 40 := by norm_num
        have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ 46 * ((1 : ℝ) / (2 : ℝ) ^ 51 - (1 : ℝ) / (2 : ℝ) ^ 60) := by norm_num
        nlinarith only [hnum, hpos, hexp_r40]
      linarith only [hA.1, hdiv, hsub]
    have hp_lo : (2 : ℝ) ^ 50 * Real.exp ((t : ℝ) / (M : ℝ)) * ((1 : ℝ) - (12 : ℝ) / (2 : ℝ) ^ 50) ≤
        (MicroAnchor.poly5_50 t : ℝ) := by
      have := (le_div_iff₀ h250pos).mp hp.1; linarith only [this]
    have hprod_lo : (2 : ℝ) ^ 96 * Real.exp (((off + i : ℕ) : ℝ) / (M : ℝ)) *
        (((1 : ℝ) - (1 : ℝ) / (2 : ℝ) ^ 51) * ((1 : ℝ) - (12 : ℝ) / (2 : ℝ) ^ 50)) ≤
        (((MicroAnchor.rowAnchor r >>> 50) * MicroAnchor.poly5_50 t : ℕ) : ℝ) := by
      rw [Nat.cast_mul]; refine le_trans (le_of_eq ?_) (mul_le_mul hA_lo hp_lo (by positivity) (by positivity))
      rw [← hexp_eq]; norm_num; ring
    have hdiv := div_le_div_of_nonneg_right hprod_lo h248pos.le
    have hsimp : (2 : ℝ) ^ 96 * Real.exp (((off + i : ℕ) : ℝ) / (M : ℝ)) *
        (((1 : ℝ) - (1 : ℝ) / (2 : ℝ) ^ 51) * ((1 : ℝ) - (12 : ℝ) / (2 : ℝ) ^ 50)) / (2 : ℝ) ^ 48 =
        (2 : ℝ) ^ 48 * Real.exp (((off + i : ℕ) : ℝ) / (M : ℝ)) *
          (((1 : ℝ) - (1 : ℝ) / (2 : ℝ) ^ 51) * ((1 : ℝ) - (12 : ℝ) / (2 : ℝ) ^ 50)) := by
      rw [show (2 : ℝ) ^ 96 = (2 : ℝ) ^ 48 * (2 : ℝ) ^ 48 by norm_num]; ring
    rw [hsimp] at hdiv
    have hexp_40 : (40 : ℝ) ≤ Real.exp (((off + i : ℕ) : ℝ) / (M : ℝ)) := by
      rw [← hexp_eq]; nlinarith only [hexp_r40, hexp_t1]
    have hgap : (2 : ℝ) ^ 48 * Real.exp (((off + i : ℕ) : ℝ) / (M : ℝ)) * ((1 : ℝ) - (13 : ℝ) / (2 : ℝ) ^ 50) ≤
        (2 : ℝ) ^ 48 * Real.exp (((off + i : ℕ) : ℝ) / (M : ℝ)) *
          (((1 : ℝ) - (1 : ℝ) / (2 : ℝ) ^ 51) * ((1 : ℝ) - (12 : ℝ) / (2 : ℝ) ^ 50)) - 1 := by
      have hnum : (1 : ℝ) ≤ (2 : ℝ) ^ 48 * (((1 : ℝ) - (1 : ℝ) / (2 : ℝ) ^ 51) * ((1 : ℝ) - (12 : ℝ) / (2 : ℝ) ^ 50) - ((1 : ℝ) - (13 : ℝ) / (2 : ℝ) ^ 50)) * 40 := by
        norm_num
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ 48 * (((1 : ℝ) - (1 : ℝ) / (2 : ℝ) ^ 51) * ((1 : ℝ) - (12 : ℝ) / (2 : ℝ) ^ 50) - ((1 : ℝ) - (13 : ℝ) / (2 : ℝ) ^ 50)) := by
        norm_num
      nlinarith only [hnum, hpos, hexp_40]
    rw [le_div_iff₀ h248pos]; linarith [hX.1, hdiv, hgap]
  · have hA_le : ((MicroAnchor.rowAnchor r >>> 50 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 46 * Real.exp ((r : ℝ) / 140) := by
      refine hA.2.trans ?_; rw [div_le_iff₀ h250pos]
      linarith [hra.2, show (2 : ℝ) ^ 46 * Real.exp ((r : ℝ) / 140) * (2 : ℝ) ^ 50 = (Q : ℝ) * Real.exp ((r : ℝ) / 140) by rw [hQ, h50eq]; ring]
    have hp_le : (MicroAnchor.poly5_50 t : ℝ) ≤ (2 : ℝ) ^ 50 * Real.exp ((t : ℝ) / (M : ℝ)) := by
      rw [div_le_iff₀ h250pos] at hp; linarith [hp.2]
    have hprod : (((MicroAnchor.rowAnchor r >>> 50) * MicroAnchor.poly5_50 t : ℕ) : ℝ) ≤
        (2 : ℝ) ^ 96 * Real.exp (((off + i : ℕ) : ℝ) / (M : ℝ)) := by
      rw [Nat.cast_mul]; refine (mul_le_mul hA_le hp_le (by positivity) (by positivity)).trans (le_of_eq ?_)
      rw [← hexp_eq]; norm_num; ring
    have hdiv := div_le_div_of_nonneg_right hprod h248pos.le
    have hsimp : (2 : ℝ) ^ 96 * Real.exp (((off + i : ℕ) : ℝ) / (M : ℝ)) / (2 : ℝ) ^ 48 =
        (2 : ℝ) ^ 48 * Real.exp (((off + i : ℕ) : ℝ) / (M : ℝ)) := by
      rw [show (2 : ℝ) ^ 96 = (2 : ℝ) ^ 48 * (2 : ℝ) ^ 48 by norm_num]; ring
    rw [hsimp] at hdiv
    rw [div_le_iff₀ h248pos]; linarith [hX.2, hdiv]

theorem rawEdge_zero : rawEdge 0 = 40 := by decide +kernel
theorem edgeClamped_zero : edgeClamped 0 = 40 := by decide +kernel
theorem edgeClamped_2393 : edgeClamped (2393 * R) = B := by decide +kernel

theorem rawEdge_step_mono {i : ℕ} (hi : i < lenB) : rawEdge i ≤ rawEdge (i + 1) := by
  have hR : 0 < R := by decide
  by_cases hlast : i % R + 1 < R
  · have hi1 : i + 1 < lenB := by
      have h1 : i / R < nRows := by
        have : i < R * nRows := by dsimp [lenB, nRows, R] at *; omega
        exact (Nat.div_lt_iff_lt_mul hR).mpr this
      have hdm := Nat.div_add_mod i R
      dsimp [lenB, nRows, R] at *; omega
    have hdiv : (i + 1) / R = i / R := by
      have hdm := Nat.div_add_mod i R
      rw [show i + 1 = R * (i / R) + (i % R + 1) by omega, Nat.mul_add_div hR, Nat.div_eq_of_lt hlast, Nat.add_zero]
    have hmod : (i + 1) % R = i % R + 1 := by
      have hdm := Nat.div_add_mod i R
      rw [show i + 1 = R * (i / R) + (i % R + 1) by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt hlast]
    unfold rawEdge; rw [ite_eq_left hi, ite_eq_left hi1]
    unfold X0_48; rw [hdiv, hmod]
    simp only [Nat.shiftRight_eq_div_pow]
    exact Nat.div_le_div_right (Nat.div_le_div_right (Nat.mul_le_mul_left _ (MicroAnchor.poly5_50_mono (by omega))))
  · have hstep_real : (X0_48 i : ℝ) / (2 : ℝ) ^ 48 ≤
        if i + 1 < lenB then (X0_48 (i + 1) : ℝ) / (2 : ℝ) ^ 48
        else (MicroAnchor.rowAnchor (r0 + nRows) : ℝ) / (Q : ℝ) := by
      have hhi := (X0_48_bounds hi).2
      have hstep : Real.exp (((off + i : ℕ) : ℝ) / (M : ℝ)) * (1 + 1 / (M : ℝ)) ≤
          Real.exp (((off + (i + 1) : ℕ) : ℝ) / (M : ℝ)) := by
        have hadd : (((off + (i + 1) : ℕ) : ℝ) / (M : ℝ)) =
            ((off + i : ℕ) : ℝ) / (M : ℝ) + 1 / (M : ℝ) := by push_cast; ring
        rw [hadd, Real.exp_add]
        exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (1 / (M : ℝ))]) (Real.exp_pos _).le
      have hmargin : (1 : ℝ) ≤ (1 + 1 / (M : ℝ)) * (1 - 13 / (2 : ℝ) ^ 50) := by norm_num [M]
      by_cases hi1 : i + 1 < lenB
      · rw [ite_eq_left hi1]
        have hlo := (X0_48_bounds hi1).1
        have h1 : Real.exp (((off + i : ℕ) : ℝ) / (M : ℝ)) ≤
            Real.exp (((off + (i + 1) : ℕ) : ℝ) / (M : ℝ)) * (1 - 13 / (2 : ℝ) ^ 50) := by
          calc Real.exp (((off + i : ℕ) : ℝ) / (M : ℝ))
              ≤ Real.exp (((off + i : ℕ) : ℝ) / (M : ℝ)) * ((1 + 1 / (M : ℝ)) * (1 - 13 / (2 : ℝ) ^ 50)) :=
                le_mul_of_one_le_right (Real.exp_pos _).le hmargin
            _ = (Real.exp (((off + i : ℕ) : ℝ) / (M : ℝ)) * (1 + 1 / (M : ℝ))) * (1 - 13 / (2 : ℝ) ^ 50) := by ring
            _ ≤ Real.exp (((off + (i + 1) : ℕ) : ℝ) / (M : ℝ)) * (1 - 13 / (2 : ℝ) ^ 50) :=
                mul_le_mul_of_nonneg_right hstep (by norm_num)
        linarith
      · rw [ite_eq_right hi1]
        have hi_eq : off + (i + 1) = (r0 + nRows) * R := by
          dsimp [off, lenB, nRows, R] at *; omega
        have hdiv_eq : (((off + (i + 1) : ℕ) : ℝ) / (M : ℝ)) = ((r0 + nRows : ℕ) : ℝ) / 140 := by
          rw [hi_eq]; push_cast
          have hMR : (M : ℝ) = 140 * (R : ℝ) := by norm_num [M, R]
          rw [hMR]; field_simp [show (R : ℝ) ≠ 0 by norm_num [R]]
        have hra := (MicroAnchor.rowAnchor_bounds (r := r0 + nRows) (by decide)).1
        have hQpos : (0 : ℝ) < (Q : ℝ) := by norm_num [Q]
        have hlo : Real.exp (((off + (i + 1) : ℕ) : ℝ) / (M : ℝ)) * (1 - 13 / (2 : ℝ) ^ 50) ≤
            (MicroAnchor.rowAnchor (r0 + nRows) : ℝ) / (Q : ℝ) := by
          rw [hdiv_eq, le_div_iff₀ hQpos]
          have h2r : ((2 * (r0 + nRows) : ℕ) : ℝ) / (Q : ℝ) ≤ 13 / (2 : ℝ) ^ 50 := by
            norm_num [r0, nRows, Q]
          have := mul_le_mul_of_nonneg_left (show 1 - 13 / (2 : ℝ) ^ 50 ≤ 1 - ((2 * (r0 + nRows) : ℕ) : ℝ) / (Q : ℝ) by linarith)
            (show 0 ≤ (Q : ℝ) * Real.exp (((r0 + nRows : ℕ) : ℝ) / 140) by positivity)
          linarith [this.trans hra]
        have h1 : Real.exp (((off + i : ℕ) : ℝ) / (M : ℝ)) ≤
            Real.exp (((off + (i + 1) : ℕ) : ℝ) / (M : ℝ)) * (1 - 13 / (2 : ℝ) ^ 50) := by
          calc Real.exp (((off + i : ℕ) : ℝ) / (M : ℝ))
              ≤ Real.exp (((off + i : ℕ) : ℝ) / (M : ℝ)) * ((1 + 1 / (M : ℝ)) * (1 - 13 / (2 : ℝ) ^ 50)) :=
                le_mul_of_one_le_right (Real.exp_pos _).le hmargin
            _ = (Real.exp (((off + i : ℕ) : ℝ) / (M : ℝ)) * (1 + 1 / (M : ℝ))) * (1 - 13 / (2 : ℝ) ^ 50) := by ring
            _ ≤ Real.exp (((off + (i + 1) : ℕ) : ℝ) / (M : ℝ)) * (1 - 13 / (2 : ℝ) ^ 50) :=
                mul_le_mul_of_nonneg_right hstep (by norm_num)
        linarith
    unfold rawEdge; rw [ite_eq_left hi]
    by_cases hi1 : i + 1 < lenB
    · rw [ite_eq_left hi1] at hstep_real ⊢
      have hle : X0_48 i ≤ X0_48 (i + 1) := by
        have hR : (X0_48 i : ℝ) ≤ (X0_48 (i + 1) : ℝ) := by
          have := mul_le_mul_of_nonneg_right hstep_real (show (0 : ℝ) ≤ (2 : ℝ) ^ 48 by positivity)
          field_simp at this; exact this
        exact_mod_cast hR
      simp only [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_div_right hle
    · rw [ite_eq_right hi1] at hstep_real ⊢
      have hle : X0_48 i * 2 ^ 48 ≤ MicroAnchor.rowAnchor (r0 + nRows) := by
        have hR : ((X0_48 i * 2 ^ 48 : ℕ) : ℝ) ≤ (MicroAnchor.rowAnchor (r0 + nRows) : ℝ) := by
          have hQpos : (0 : ℝ) < (Q : ℝ) := by norm_num [Q]
          have := mul_le_mul_of_nonneg_right hstep_real hQpos.le
          rw [div_mul_cancel₀ _ hQpos.ne', show (Q : ℝ) = (2 : ℝ) ^ 48 * (2 : ℝ) ^ 48 by norm_num [Q]] at this
          push_cast; linarith [show (X0_48 i : ℝ) / (2 : ℝ) ^ 48 * ((2 : ℝ) ^ 48 * (2 : ℝ) ^ 48) = (X0_48 i : ℝ) * (2 : ℝ) ^ 48 by ring]
        exact_mod_cast hR
      simp only [Nat.shiftRight_eq_div_pow]
      have h96 : 2 ^ 96 = 2 ^ 48 * 2 ^ 48 := by decide
      rw [h96, ← Nat.div_div_eq_div_mul]
      exact Nat.div_le_div_right (Nat.le_div_iff_mul_le (by decide) |>.mpr hle)

theorem rawEdge_mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ lenB) : rawEdge i ≤ rawEdge j := by
  induction j with
  | zero =>
    have h0 : i = 0 := by omega
    subst h0; exact le_rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (ih (by omega) (by omega)).trans (rawEdge_step_mono (by omega))

theorem edgeClamped_mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ lenB) : edgeClamped i ≤ edgeClamped j :=
  min_le_min (rawEdge_mono hij hj) le_rfl

noncomputable def bin (n : ℕ) : ℕ :=
  if h : ∃ i, i < lenB ∧ n ≤ edgeClamped (i + 1) then Nat.find h else 0

theorem bin_spec {n : ℕ} (h41 : 41 ≤ n) (hnB : n ≤ B) :
    bin n < 2393 * R ∧ edgeClamped (bin n) < n ∧ n ≤ edgeClamped (bin n + 1) := by
  have hex2393 : 2393 * R - 1 < lenB ∧ n ≤ edgeClamped ((2393 * R - 1) + 1) := by
    refine ⟨by decide, ?_⟩
    rw [show 2393 * R - 1 + 1 = 2393 * R by decide, edgeClamped_2393]
    exact hnB
  have hex : ∃ i, i < lenB ∧ n ≤ edgeClamped (i + 1) := ⟨2393 * R - 1, hex2393⟩
  have hbin : bin n = Nat.find hex := dite_eq_left hex
  rw [hbin]
  have hf := Nat.find_spec hex
  have hle_max : Nat.find hex ≤ 2393 * R - 1 := Nat.find_min' hex hex2393
  have hlt2393 : Nat.find hex < 2393 * R := by dsimp [R] at *; omega
  refine ⟨hlt2393, ?_, hf.2⟩
  by_cases h0 : Nat.find hex = 0
  · rw [h0, edgeClamped_zero]; omega
  · by_contra hle
    have hprev : Nat.find hex - 1 < Nat.find hex := by omega
    have hmin := Nat.find_min hex hprev
    have heq : Nat.find hex - 1 + 1 = Nat.find hex := by omega
    exact hmin ⟨by omega, by rw [heq]; omega⟩

theorem bin_lt_pred {n : ℕ} (h41 : 41 ≤ n) (hnB : n ≤ B) : bin n + 1 < lenB := by
  have h := (bin_spec h41 hnB).1
  dsimp [lenB, nRows, R] at *; omega

theorem bin_eq_iff {n i : ℕ} (h41 : 41 ≤ n) (hnB : n ≤ B) (hi : i < lenB) :
    bin n = i ↔ edgeClamped i < n ∧ n ≤ edgeClamped (i + 1) := by
  have hs := bin_spec h41 hnB
  have hlt : bin n < lenB := by dsimp [lenB, nRows, R] at *; omega
  constructor
  · rintro rfl; exact ⟨hs.2.1, hs.2.2⟩
  · rintro ⟨hlo, hhi⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h2
    · have hm := edgeClamped_mono (show bin n + 1 ≤ i by omega) (by omega)
      omega
    · have hm := edgeClamped_mono (show i + 1 ≤ bin n by omega) (by omega)
      omega

theorem wOdd_le_118 {i : ℕ} (hi : i < lenB) : wOdd i ≤ 118 := by
  unfold wOdd mHi mLo
  by_cases hB : B ≤ rawEdge i
  · have hE0 : edgeClamped i = B := min_eq_right hB
    have hE1 : edgeClamped (i + 1) = B := min_eq_right (hB.trans (rawEdge_step_mono hi))
    rw [hE0, hE1]; omega
  · push Not at hB
    have hE0 : edgeClamped i = rawEdge i := min_eq_left hB.le
    have hE1_le : edgeClamped (i + 1) ≤ rawEdge (i + 1) := min_le_left _ _
    have hX0 := X0_48_bounds hi
    have hshr0 := MicroAnchor.shr_bounds 48 (X0_48 i)
    have h48 : ((2 ^ 48 : ℕ) : ℝ) = (2 : ℝ) ^ 48 := by rw [Nat.cast_pow, Nat.cast_ofNat]
    rw [h48] at hshr0
    have hraw0 : rawEdge i = X0_48 i >>> 48 := by unfold rawEdge; rw [ite_eq_left hi]
    have hX0_ltB : (X0_48 i : ℝ) / (2 : ℝ) ^ 48 < (B : ℝ) := by
      have : (rawEdge i : ℝ) + 1 ≤ (B : ℝ) := by exact_mod_cast (show rawEdge i + 1 ≤ B by omega)
      rw [hraw0] at this; linarith [hshr0.1]
    have hexp0_le : Real.exp (((off + i : ℕ) : ℝ) / (M : ℝ)) ≤ (B : ℝ) / (1 - 13 / (2 : ℝ) ^ 50) := by
      rw [le_div_iff₀ (by norm_num)]; linarith [hX0.1, hX0_ltB]
    have hraw1_le : (rawEdge (i + 1) : ℝ) ≤ Real.exp (((off + (i + 1) : ℕ) : ℝ) / (M : ℝ)) := by
      unfold rawEdge
      by_cases hi1 : i + 1 < lenB
      · rw [ite_eq_left hi1]
        have hs1 := (MicroAnchor.shr_bounds 48 (X0_48 (i + 1))).2
        rw [h48] at hs1; exact hs1.trans (X0_48_bounds hi1).2
      · rw [ite_eq_right hi1]
        have hs1 := (MicroAnchor.shr_bounds 96 (MicroAnchor.rowAnchor (r0 + nRows))).2
        have h96 : ((2 ^ 96 : ℕ) : ℝ) = (Q : ℝ) := by norm_num [Q]
        rw [h96] at hs1
        have hra := (MicroAnchor.rowAnchor_bounds (r := r0 + nRows) (by decide)).2
        have hi_eq : off + (i + 1) = (r0 + nRows) * R := by dsimp [off, lenB, nRows, R] at *; omega
        have hdiv_eq : (((off + (i + 1) : ℕ) : ℝ) / (M : ℝ)) = ((r0 + nRows : ℕ) : ℝ) / 140 := by
          rw [hi_eq]; push_cast
          have hMR : (M : ℝ) = 140 * (R : ℝ) := by norm_num [M, R]
          rw [hMR]; field_simp [show (R : ℝ) ≠ 0 by norm_num [R]]
        rw [hdiv_eq]
        exact hs1.trans (by rw [div_le_iff₀ (by norm_num [Q])]; linarith)
    have hstep_hi : Real.exp (1 / (M : ℝ)) - 1 ≤ 218 / (10 : ℝ) ^ 9 := by
      have hbd := Real.exp_bound (x := (1 / (M : ℝ))) (n := 2) (by norm_num [M]) (by decide)
      have hsum : ∑ k ∈ range 2, (1 / (M : ℝ)) ^ k / (k.factorial : ℝ) = 1 + 1 / (M : ℝ) := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; ring
      rw [hsum, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ))] at hbd
      have h2 : (1 / (M : ℝ)) + (1 / (M : ℝ)) ^ 2 * ((2 + 1 : ℕ) / ((2).factorial * 2 : ℝ)) ≤ 218 / (10 : ℝ) ^ 9 := by
        norm_num [M, Nat.factorial]
      linarith [(abs_sub_le_iff.mp hbd).1]
    have hdiff_exp : Real.exp (((off + (i + 1) : ℕ) : ℝ) / (M : ℝ)) - Real.exp (((off + i : ℕ) : ℝ) / (M : ℝ)) =
        Real.exp (((off + i : ℕ) : ℝ) / (M : ℝ)) * (Real.exp (1 / (M : ℝ)) - 1) := by
      have hadd : (((off + (i + 1) : ℕ) : ℝ) / (M : ℝ)) = ((off + i : ℕ) : ℝ) / (M : ℝ) + 1 / (M : ℝ) := by
        push_cast; ring
      rw [hadd, Real.exp_add]; ring
    have hdiff_R : (edgeClamped (i + 1) : ℝ) - (edgeClamped i : ℝ) < 236 := by
      have h1 : (edgeClamped (i + 1) : ℝ) ≤ Real.exp (((off + (i + 1) : ℕ) : ℝ) / (M : ℝ)) :=
        (Nat.cast_le.mpr hE1_le).trans hraw1_le
      have h2 : Real.exp (((off + i : ℕ) : ℝ) / (M : ℝ)) * (1 - 13 / (2 : ℝ) ^ 50) - 1 < (edgeClamped i : ℝ) := by
        rw [hE0, hraw0]; linarith [hX0.1, hshr0.1]
      have hprod1 : Real.exp (((off + i : ℕ) : ℝ) / (M : ℝ)) * (Real.exp (1 / (M : ℝ)) - 1) ≤
          ((B : ℝ) / (1 - 13 / (2 : ℝ) ^ 50)) * (218 / (10 : ℝ) ^ 9) :=
        mul_le_mul hexp0_le hstep_hi (sub_nonneg.mpr (Real.one_le_exp (by positivity))) (by positivity)
      have hprod2 : Real.exp (((off + i : ℕ) : ℝ) / (M : ℝ)) * (13 / (2 : ℝ) ^ 50) ≤
          ((B : ℝ) / (1 - 13 / (2 : ℝ) ^ 50)) * (13 / (2 : ℝ) ^ 50) :=
        mul_le_mul_of_nonneg_right hexp0_le (by positivity)
      have hnum : ((B : ℝ) / (1 - 13 / (2 : ℝ) ^ 50)) * (218 / (10 : ℝ) ^ 9) +
          ((B : ℝ) / (1 - 13 / (2 : ℝ) ^ 50)) * (13 / (2 : ℝ) ^ 50) + 1 < 236 := by norm_num [B]
      linarith [h1, h2, hdiff_exp, hprod1, hprod2, hnum]
    have hdiff_nat : edgeClamped (i + 1) - edgeClamped i ≤ 235 := by
      have hm := edgeClamped_mono (Nat.le_succ i) hi
      have : ((edgeClamped (i + 1) : ℝ) - (edgeClamped i : ℝ)) = ((edgeClamped (i + 1) - edgeClamped i : ℕ) : ℝ) := by
        rw [Nat.cast_sub hm]
      rw [this] at hdiff_R
      have : edgeClamped (i + 1) - edgeClamped i < 236 := by exact_mod_cast hdiff_R
      omega
    simp only [Nat.shiftRight_eq_div_pow, pow_one]; omega

def count105 (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => count105 r k + if (2 * (r + k) + 1).Coprime 105 then 1 else 0

theorem count105_eq_card (r : ℕ) : ∀ k : ℕ,
    count105 r k = ((Finset.range k).filter (fun u => (2 * (r + u) + 1).Coprime 105)).card
  | 0 => by simp [count105]
  | k + 1 => by
    rw [count105, count105_eq_card r k, Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]
    · omega

def checkCop105 (k bound : ℕ) : ℕ → Bool
  | 0 => true
  | r + 1 => (count105 r k ≤ bound) && checkCop105 k bound r

theorem checkCop105_sound (k bound : ℕ) : ∀ n : ℕ,
    checkCop105 k bound n = true → ∀ r < n, count105 r k ≤ bound
  | 0, _, _, hr => by omega
  | n + 1, h, r, hr => by
    simp only [checkCop105, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
    · exact checkCop105_sound k bound n h.2 r hlt
    · exact h.1

theorem checkCop105_105_ok : checkCop105 105 48 105 = true := by decide +kernel
theorem checkCop105_13_ok : checkCop105 13 7 105 = true := by decide +kernel

theorem cop105_105 (r : ℕ) (hr : r < 105) :
    ((Finset.range 105).filter (fun u => (2 * (r + u) + 1).Coprime 105)).card ≤ 48 := by
  rw [← count105_eq_card]
  exact checkCop105_sound 105 48 105 checkCop105_105_ok r hr

theorem cop105_13 (r : ℕ) (hr : r < 105) :
    ((Finset.range 13).filter (fun u => (2 * (r + u) + 1).Coprime 105)).card ≤ 7 := by
  rw [← count105_eq_card]
  exact checkCop105_sound 13 7 105 checkCop105_13_ok r hr

theorem card_cop105_range (m k : ℕ) (hk : k ≤ 118) :
    ((Finset.range k).filter (fun u => (2 * (m + u) + 1).Coprime 105)).card ≤ 55 := by
  have hmod_eq : ∀ a b, (2 * (a + b) + 1).Coprime 105 ↔ (2 * (a % 105 + b) + 1).Coprime 105 := fun a b => by
    have h1 : 2 * (a + b) + 1 = 2 * (a % 105 + b) + 1 + (2 * (a / 105)) * 105 := by
      have := Nat.div_add_mod a 105; omega
    rw [h1, Nat.coprime_comm, Nat.coprime_add_mul_right_right, Nat.coprime_comm]
  have hfilt : ∀ n, ((Finset.range n).filter (fun u => (2 * (m + u) + 1).Coprime 105)).card =
      ((Finset.range n).filter (fun u => (2 * (m % 105 + u) + 1).Coprime 105)).card := fun n => by
    congr 1; ext u
    simp only [Finset.mem_filter]
    rw [hmod_eq]
  by_cases h105 : k ≤ 105
  · calc ((Finset.range k).filter (fun u => (2 * (m + u) + 1).Coprime 105)).card
        ≤ ((Finset.range 105).filter (fun u => (2 * (m + u) + 1).Coprime 105)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h105))
      _ ≤ 48 := by rw [hfilt]; exact cop105_105 (m % 105) (Nat.mod_lt m (by decide))
      _ ≤ 55 := by decide
  · have hsplit : Finset.range k = Finset.range 105 ∪ Finset.Ico 105 k := by
      ext u; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range 105) (Finset.Ico 105 k) :=
      Finset.disjoint_left.mpr fun u h1 h2 => by simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
    have hc1 : ((Finset.range 105).filter (fun u => (2 * (m + u) + 1).Coprime 105)).card ≤ 48 := by
      rw [hfilt]; exact cop105_105 (m % 105) (Nat.mod_lt m (by decide))
    have hc2 : ((Finset.Ico 105 k).filter (fun u => (2 * (m + u) + 1).Coprime 105)).card ≤ 7 := by
      have hbij : ((Finset.Ico 105 k).filter (fun u => (2 * (m + u) + 1).Coprime 105)).card =
          ((Finset.range (k - 105)).filter (fun u => (2 * (m + 105 + u) + 1).Coprime 105)).card := by
        refine Finset.card_bij (fun u _ => u - 105) ?_ ?_ ?_
        · intro u hu; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hu ⊢
          exact ⟨by omega, by convert hu.2 using 2; omega⟩
        · intro a ha b hb hab; simp only [Finset.mem_filter, Finset.mem_Ico] at ha hb; omega
        · intro u hu; simp only [Finset.mem_filter, Finset.mem_range] at hu
          exact ⟨105 + u, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by
            convert hu.2 using 2; omega⟩, by omega⟩
      rw [hbij]
      calc ((Finset.range (k - 105)).filter (fun u => (2 * (m + 105 + u) + 1).Coprime 105)).card
          ≤ ((Finset.range 13).filter (fun u => (2 * (m + 105 + u) + 1).Coprime 105)).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega)))
        _ = ((Finset.range 13).filter (fun u => (2 * ((m + 105) % 105 + u) + 1).Coprime 105)).card := by
            congr 1; ext u
            simp only [Finset.mem_filter]
            rw [hmod_eq]
        _ ≤ 7 := cop105_13 ((m + 105) % 105) (Nat.mod_lt _ (by decide))
    omega

theorem cnt_le_55 {i : ℕ} (hi : i < lenB) : cnt i ≤ 55 := by
  unfold cnt binAtoms
  have hw := wOdd_le_118 hi
  have hle : mLo i ≤ mHi i := by
    unfold mLo mHi; simp only [Nat.shiftRight_eq_div_pow, pow_one]
    exact Nat.div_le_div_right (Nat.add_le_add_right (edgeClamped_mono (Nat.le_succ i) hi) 1)
  have hbij : ((Finset.Ico (mLo i) (mHi i)).filter (fun m => (2 * m + 1).Coprime wheel)).card =
      ((Finset.range (wOdd i)).filter (fun u => (2 * (mLo i + u) + 1).Coprime wheel)).card := by
    refine Finset.card_bij (fun m _ => m - mLo i) ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hm ⊢
      exact ⟨by unfold wOdd; omega, by convert hm.2 using 2; omega⟩
    · intro a ha b hb hab; simp only [Finset.mem_filter, Finset.mem_Ico] at ha hb; omega
    · intro u hu; simp only [Finset.mem_filter, Finset.mem_range] at hu
      exact ⟨mLo i + u, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by unfold wOdd at hu; omega⟩, hu.2⟩, by omega⟩
  rw [hbij]
  have hsub : (Finset.range (wOdd i)).filter (fun u => (2 * (mLo i + u) + 1).Coprime wheel) ⊆
      (Finset.range (wOdd i)).filter (fun u => (2 * (mLo i + u) + 1).Coprime 105) := by
    intro u hu; simp only [Finset.mem_filter] at hu ⊢
    exact ⟨hu.1, Nat.Coprime.coprime_dvd_right (by decide : 105 ∣ wheel) hu.2⟩
  exact (Finset.card_le_card hsub).trans (card_cop105_range (mLo i) (wOdd i) hw)

theorem chordA_le (i : ℕ) : chordA i ≤ 16 * cnt i := Nat.min_le_right _ _

theorem h1Fn_lt {i : ℕ} (hi : i < lenB) : h1Fn i < 2 ^ W1 := by
  have hdef : h1Fn i = loBin i + (if i = 0 then 0 else chordA (i - 1)) := by
    unfold h1Fn; exact ite_eq_left hi
  have hlo : loBin i ≤ 16 * cnt i := Nat.sub_le _ _
  have hc1 : cnt i ≤ 55 := cnt_le_55 hi
  have hprev : (if i = 0 then 0 else chordA (i - 1)) ≤ 16 * 55 := by
    by_cases hi0 : i = 0
    · rw [ite_eq_left hi0]; exact Nat.zero_le _
    · rw [ite_eq_right hi0]
      have hc0 := cnt_le_55 (Nat.lt_of_le_of_lt (Nat.sub_le i 1) hi)
      have hA0 := chordA_le (i - 1)
      exact hA0.trans (Nat.mul_le_mul_left 16 hc0)
  have hW1 : 2 ^ W1 = 4096 := by decide
  rw [hdef, hW1]
  have h1 : loBin i ≤ 16 * 55 := hlo.trans (Nat.mul_le_mul_left 16 hc1)
  have h2 : loBin i + (if i = 0 then 0 else chordA (i - 1)) ≤ 16 * 55 + 16 * 55 := Nat.add_le_add h1 hprev
  exact Nat.lt_of_le_of_lt h2 (by decide)

theorem h1Fn_zero {i : ℕ} (hi : lenB ≤ i) : h1Fn i = 0 := by
  unfold h1Fn; rw [ite_eq_right (by omega)]

theorem chordA_last_zero : chordA (lenB - 1) = 0 := by
  have h0 : cnt (lenB - 1) = 0 := by
    unfold cnt binAtoms
    have hE0 : edgeClamped (lenB - 1) = B :=
      le_antisymm (min_le_right _ _) (edgeClamped_2393 ▸ edgeClamped_mono (by dsimp [lenB, nRows, R]; omega) (by dsimp [lenB, nRows, R]; omega))
    have hE1 : edgeClamped (lenB - 1 + 1) = B :=
      le_antisymm (min_le_right _ _) (edgeClamped_2393 ▸ edgeClamped_mono (by dsimp [lenB, nRows, R]; omega) (by dsimp [lenB, nRows, R]; omega))
    unfold mLo mHi; rw [hE0, hE1, Finset.Ico_self, Finset.filter_empty, Finset.card_empty]
  have hle := chordA_le (lenB - 1)
  rw [h0, Nat.mul_zero] at hle
  exact Nat.eq_zero_of_le_zero hle

def checkNotCop40 : ℕ → Bool
  | 0 => true
  | 1 => true
  | k + 1 => !(k + 1).Coprime wheel && checkNotCop40 k

theorem checkNotCop40_sound : ∀ n : ℕ, checkNotCop40 n = true → ∀ k ≤ n, 1 < k → ¬ k.Coprime wheel
  | 0, _, _, hk, h1 => by omega
  | 1, _, _, hk, h1 => by omega
  | n + 2, h, k, hk, h1 => by
    simp only [checkNotCop40, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact h.1
    · exact checkNotCop40_sound (n + 1) h.2 k (by omega) h1

theorem coprime_wheel_ge41 {n : ℕ} (h1 : 1 < n) (hc : n.Coprime wheel) : 41 ≤ n := by
  by_contra hlt
  exact checkNotCop40_sound 40 (by decide +kernel) n (by omega) h1 hc

theorem coprime_wheel_odd {n : ℕ} (hc : n.Coprime wheel) : n % 2 = 1 := by
  have h2 : n.Coprime 2 := Nat.Coprime.coprime_dvd_right (by decide : 2 ∣ wheel) hc
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two, Nat.dvd_iff_mod_eq_zero] at h2
  omega

theorem sum_atom_bin_eq_binAtoms {i : ℕ} (hi : i < lenB) (f : ℕ → ℝ) :
    (∑ a : Atom B with bin (atomVal a) = i, f (atomVal a)) =
      ∑ m ∈ binAtoms i, f (2 * m + 1) := by
  refine Finset.sum_bij (fun a _ => atomVal a / 2) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    have h41 : 41 ≤ atomVal a := coprime_wheel_ge41 a.2.1 a.2.2
    have hnB : atomVal a ≤ B := Nat.lt_succ_iff.mp a.1.2
    have hodd : atomVal a % 2 = 1 := coprime_wheel_odd a.2.2
    have hiff := (bin_eq_iff h41 hnB hi).mp ha
    have heq : 2 * (atomVal a / 2) + 1 = atomVal a := by omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ?_, by rw [heq]; exact a.2.2⟩
    unfold mLo mHi; simp only [Nat.shiftRight_eq_div_pow, pow_one]
    generalize edgeClamped i = e0 at hiff ⊢; generalize edgeClamped (i + 1) = e1 at hiff ⊢; omega
  · intro a1 _ a2 _ h
    have hodd1 := coprime_wheel_odd a1.2.2
    have hodd2 := coprime_wheel_odd a2.2.2
    exact Subtype.ext (Fin.ext (by dsimp [atomVal] at h ⊢; omega))
  · intro m hm
    simp only [binAtoms, Finset.mem_filter, Finset.mem_Ico] at hm
    obtain ⟨⟨hlo, hhi⟩, hcop⟩ := hm
    unfold mLo at hlo; unfold mHi at hhi; simp only [Nat.shiftRight_eq_div_pow, pow_one] at hlo hhi
    have hE0_ge40 : 40 ≤ edgeClamped i := edgeClamped_zero ▸ edgeClamped_mono (Nat.zero_le i) (by omega)
    have hE1_leB : edgeClamped (i + 1) ≤ B := min_le_right _ _
    have hgt_e : edgeClamped i < 2 * m + 1 := by generalize edgeClamped i = e0 at hlo ⊢; omega
    have hle_e : 2 * m + 1 ≤ edgeClamped (i + 1) := by generalize edgeClamped (i + 1) = e1 at hhi ⊢; omega
    have h41 : 41 ≤ 2 * m + 1 := lt_of_le_of_lt hE0_ge40 hgt_e
    have hnB : 2 * m + 1 ≤ B := hle_e.trans hE1_leB
    have hbin : bin (2 * m + 1) = i := (bin_eq_iff h41 hnB hi).mpr ⟨hgt_e, hle_e⟩
    let a : Atom B := ⟨⟨2 * m + 1, Nat.lt_succ_of_le hnB⟩, by dsimp; omega, hcop⟩
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbin⟩, by dsimp [a, atomVal]; omega⟩
  · intro a _
    have hodd := coprime_wheel_odd a.2.2
    exact congrArg f (by dsimp [atomVal]; omega)

noncomputable def t0 (n : ℕ) : ℝ :=
  let i := bin n
  let x0 := Real.exp (((off + i : ℕ) : ℝ) / (M : ℝ))
  let x1 := Real.exp (((off + i + 1 : ℕ) : ℝ) / (M : ℝ))
  min 1 (max 0 (((n : ℝ) - x0) / (x1 - x0)))

theorem t0_bounds (n : ℕ) : 0 ≤ t0 n ∧ t0 n ≤ 1 :=
  ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

theorem nat_182_le_2p50 : 182 ≤ 2 ^ 50 := by decide +kernel
theorem nat_M14_le_6_2p50 : M * 14 * 10 ^ 8 ≤ 6 * 2 ^ 50 := by decide +kernel
theorem nat_13_10p9_M_le : 13 * 10 ^ 9 * M ≤ 54 * 2 ^ 50 := by decide +kernel
theorem nat_13_10_M_le : 13 * 10 * M ≤ 2 ^ 50 := by decide +kernel

theorem t0_log_approx_at (n i : ℕ) (hi_def : bin n = i)
    (hi_2393 : i < 2393 * R) (hgt_e : edgeClamped i < n) (hle_e : n ≤ edgeClamped (i + 1))
    (h41 : 41 ≤ n) (hnB : n ≤ B) :
    |t0 n - ((M : ℝ) * Real.log (n : ℝ) - ((off + i : ℕ) : ℝ))| ≤ 1 / (10 : ℝ) ^ 7 := by
  have hi : i < lenB := by dsimp [lenB, nRows, R] at hi_2393 ⊢; omega
  set x0 := Real.exp (((off + i : ℕ) : ℝ) / (M : ℝ))
  set x1 := Real.exp (((off + i + 1 : ℕ) : ℝ) / (M : ℝ))
  have hMpos : (0 : ℝ) < (M : ℝ) := by norm_num [M]
  have hx0_pos : 0 < x0 := Real.exp_pos _
  have hx1_gt : x0 < x1 := Real.exp_lt_exp.mpr (by
    rw [div_lt_div_iff_of_pos_right hMpos]; push_cast; linarith only [])
  have hdX_pos : 0 < x1 - x0 := sub_pos.mpr hx1_gt
  have hX0 := X0_48_bounds hi
  have hshr0 := MicroAnchor.shr_bounds 48 (X0_48 i)
  have h48 : ((2 ^ 48 : ℕ) : ℝ) = (2 : ℝ) ^ 48 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [h48] at hshr0
  have hn_gt_X0 : (X0_48 i : ℝ) / (2 : ℝ) ^ 48 < (n : ℝ) := by
    have hE0_ltB : edgeClamped i < B := lt_of_lt_of_le hgt_e hnB
    have hraw0_ltB : rawEdge i < B := by
      by_contra hge
      have hEq : edgeClamped i = B := min_eq_right (Nat.le_of_not_lt hge)
      exact absurd (hEq ▸ hE0_ltB) (lt_irrefl B)
    have hE0_eq : edgeClamped i = rawEdge i := min_eq_left hraw0_ltB.le
    have hraw0 : rawEdge i = X0_48 i >>> 48 := by unfold rawEdge; rw [ite_eq_left hi]
    have hlt : X0_48 i >>> 48 < n := by rw [← hraw0, ← hE0_eq]; exact hgt_e
    have hsucc : (X0_48 i >>> 48 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith only [hshr0.1, hsucc]
  have hn_le_x1 : (n : ℝ) ≤ x1 := by
    have h1 : n ≤ rawEdge (i + 1) := hle_e.trans (min_le_left _ _)
    have h1R : (n : ℝ) ≤ (rawEdge (i + 1) : ℝ) := by exact_mod_cast h1
    have hi1 : i + 1 < lenB := by dsimp [lenB, nRows, R] at hi_2393 ⊢; omega
    have hraw1 : rawEdge (i + 1) = X0_48 (i + 1) >>> 48 := by unfold rawEdge; rw [ite_eq_left hi1]
    have hs1 := (MicroAnchor.shr_bounds 48 (X0_48 (i + 1))).2
    rw [h48] at hs1
    have hX1 := (X0_48_bounds hi1).2
    rw [show off + (i + 1) = off + i + 1 by omega] at hX1
    exact h1R.trans (by rw [hraw1]; exact hs1.trans hX1)
  have hx0_lo : x0 * (1 - 13 / (2 : ℝ) ^ 50) < (n : ℝ) := lt_of_le_of_lt hX0.1 hn_gt_X0
  set x' := max (n : ℝ) x0
  have hx'_lo : x0 ≤ x' := le_max_right _ _
  have hx'_hi : x' ≤ x1 := max_le hn_le_x1 hx1_gt.le
  have hx1_cast : x1 = Real.exp ((((off + i : ℕ) : ℝ) + 1) / (M : ℝ)) := by
    dsimp only [x1]; exact congrArg Real.exp (by rw [Nat.cast_add, Nat.cast_one])
  have hchord := log_chord_bounds (M : ℝ) ((off + i : ℕ) : ℝ) x' hMpos hx'_lo (hx1_cast ▸ hx'_hi)
  have hchord_cast : (x' - x0) / (x1 - x0) = min 1 (max 0 (((n : ℝ) - x0) / (x1 - x0))) := by
    have h01 : 0 ≤ (x' - x0) / (x1 - x0) ∧ (x' - x0) / (x1 - x0) ≤ 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hx'_lo) hdX_pos.le, (div_le_one hdX_pos).mpr (sub_le_sub_right hx'_hi x0)⟩
    by_cases hnx : x0 ≤ (n : ℝ)
    · have : x' = (n : ℝ) := max_eq_left hnx
      rw [this] at h01 ⊢
      rw [max_eq_right h01.1, min_eq_right h01.2]
    · push Not at hnx
      have : x' = x0 := max_eq_right hnx.le
      rw [this, sub_self, zero_div]
      have hneg : ((n : ℝ) - x0) / (x1 - x0) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith only [hnx]) hdX_pos.le
      rw [max_eq_left hneg, min_eq_right (by norm_num)]
  have hlog_diff : 0 ≤ (M : ℝ) * Real.log x' - (M : ℝ) * Real.log (n : ℝ) ∧
      (M : ℝ) * Real.log x' - (M : ℝ) * Real.log (n : ℝ) ≤ 6 / (10 : ℝ) ^ 8 := by
    by_cases hnx : x0 ≤ (n : ℝ)
    · have : x' = (n : ℝ) := max_eq_left hnx; rw [this]; norm_num
    · push Not at hnx
      have : x' = x0 := max_eq_right hnx.le; rw [this]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      constructor
      · have hlg := Real.log_le_log hn_pos hnx.le
        have hmul := mul_le_mul_of_nonneg_left hlg hMpos.le
        linarith only [hmul]
      · have hratio : x0 / (n : ℝ) ≤ 1 + 14 / (2 : ℝ) ^ 50 := by
          rw [div_le_iff₀ hn_pos]
          have h1 : (1 : ℝ) ≤ (1 - 13 / (2 : ℝ) ^ 50) * (1 + 14 / (2 : ℝ) ^ 50) := by
            have h250 : (182 : ℝ) ≤ (2 : ℝ) ^ 50 := by exact_mod_cast nat_182_le_2p50
            have h250p : (0 : ℝ) < (2 : ℝ) ^ 50 := by positivity
            rw [show (1 - 13 / (2 : ℝ) ^ 50) * (1 + 14 / (2 : ℝ) ^ 50) = 1 + ((2 : ℝ) ^ 50 - 182) / ((2 : ℝ) ^ 50 * (2 : ℝ) ^ 50) by
              field_simp [h250p.ne']; ring]
            have : (0 : ℝ) ≤ ((2 : ℝ) ^ 50 - 182) / ((2 : ℝ) ^ 50 * (2 : ℝ) ^ 50) := div_nonneg (by linarith only [h250]) (by positivity)
            linarith only [this]
          have hmul1 := mul_le_mul_of_nonneg_left h1 hx0_pos.le
          have hmul2 := mul_le_mul_of_nonneg_right hx0_lo.le (show (0 : ℝ) ≤ 1 + 14 / (2 : ℝ) ^ 50 by positivity)
          linarith only [hmul1, hmul2, show x0 * ((1 - 13 / (2 : ℝ) ^ 50) * (1 + 14 / (2 : ℝ) ^ 50)) = (x0 * (1 - 13 / (2 : ℝ) ^ 50)) * (1 + 14 / (2 : ℝ) ^ 50) by ring]
        have hlog_le : Real.log (x0 / (n : ℝ)) ≤ 14 / (2 : ℝ) ^ 50 := by
          have := Real.log_le_sub_one_of_pos (div_pos hx0_pos hn_pos); linarith only [this, hratio]
        rw [Real.log_div hx0_pos.ne' hn_pos.ne'] at hlog_le
        have hM14 : (M : ℝ) * (14 / (2 : ℝ) ^ 50) ≤ 6 / (10 : ℝ) ^ 8 := by
          have hnat : (M : ℝ) * 14 * (10 : ℝ) ^ 8 ≤ 6 * (2 : ℝ) ^ 50 := by exact_mod_cast nat_M14_le_6_2p50
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [hnat]
        have hmul := mul_le_mul_of_nonneg_left hlog_le hMpos.le
        linarith only [hmul, hM14]
  have h8M : 1 / (8 * (M : ℝ)) ≤ 3 / (10 : ℝ) ^ 8 := by norm_num [M]
  have ht0_eq : t0 n = (x' - x0) / (x1 - x0) := by
    unfold t0; rw [hi_def]; exact hchord_cast.symm
  rw [ht0_eq, abs_le]
  have hch1 : (x' - x0) / (x1 - x0) ≤ (M : ℝ) * Real.log x' - ((off + i : ℕ) : ℝ) := by
    rw [hx1_cast]; exact hchord.1
  have hch2 : (M : ℝ) * Real.log x' - ((off + i : ℕ) : ℝ) ≤
      (x' - x0) / (x1 - x0) + 1 / (8 * (M : ℝ)) := by
    rw [hx1_cast]; exact hchord.2
  constructor <;> linarith only [hch1, hch2, hlog_diff.1, hlog_diff.2, h8M]

end MicroBins
end T784G4.Stage1

end
