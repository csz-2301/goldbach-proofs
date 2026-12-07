import Mathlib
import Main
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae
import Conjectures.Cuts.Taskc98e29c7c40440bfed306184
import Conjectures.Cuts.Task784adf3ee775545957178eba.M02TailTransfer
import Conjectures.Cuts.Task784adf3ee775545957178eba.M03DeMoivreJensen

noncomputable section

namespace T784G4.Stage1.Anchors

open Finset

def M0 : ℕ := 4587520
def R0 : ℕ := 32768
def Q0 : ℕ := 2 ^ 96
def Q56 : ℕ := 2 ^ 56
def r0 : ℕ := 519
def off : ℕ := 17006592
def nRows : ℕ := 2400
def lenB : ℕ := 78643200
def nAnchors : ℕ := 4224
def qSplit : ℕ := 16
def eps1 : ℝ := (2049 : ℝ) / 65536

def stepR : ℕ := 79796103908201242752391539904
def step1 : ℕ := 79228179784635071552064208042

def rowAnchorLoop : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | k + 1, r, p, acc =>
      let acc' := if (r &&& 1) = 1 then (acc * p) >>> 96 else acc
      rowAnchorLoop k (r >>> 1) ((Nat.pow p 2) >>> 96) acc'

def rowAnchor (r : ℕ) : ℕ := rowAnchorLoop 13 r stepR ((1 : ℕ) <<< 96)
def subAnchor (t : ℕ) : ℕ := rowAnchorLoop 15 t step1 ((1 : ℕ) <<< 96)

def expBracket56 (j : ℕ) : ℕ × ℕ :=
  let r := j >>> 15
  let t := j &&& 32767
  let lo := (rowAnchor r * subAnchor t) >>> 136
  (lo, lo + (lo >>> 76) + 3)

theorem log_chord_aux (u : ℝ) (hu : 0 < u) :
    Real.log ((Real.exp u - 1) / u) + u / (Real.exp u - 1) - 1 ≤ u ^ 2 / 8 := by
  let G : ℝ → ℝ := fun x =>
    x ^ 2 / 8 - (Real.log ((Real.exp x - 1) / x) + x / (Real.exp x - 1) - 1)
  suffices hG : 0 ≤ G u by dsimp [G] at hG; linarith
  have hderiv_nonneg : ∀ x : ℝ, 0 < x →
      0 ≤ ((x - 2) * Real.exp x + (x + 2)) ^ 2 / (4 * x * (Real.exp x - 1) ^ 2) := by
    intro x hx; positivity
  have hhasDeriv : ∀ x : ℝ, 0 < x →
      HasDerivAt G (((x - 2) * Real.exp x + (x + 2)) ^ 2 / (4 * x * (Real.exp x - 1) ^ 2)) x := by
    intro x hx
    have hE1_pos : 0 < Real.exp x - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
    have hA_pos : 0 < (Real.exp x - 1) / x := div_pos hE1_pos hx
    have hd1 : HasDerivAt (fun y : ℝ => y ^ 2 / 8) (x / 4) x := by
      convert (hasDerivAt_pow 2 x).div_const 8 using 1; ring
    have hd2 : HasDerivAt (fun y : ℝ => Real.exp y - 1) (Real.exp x) x :=
      (Real.hasDerivAt_exp x).sub_const 1
    have hd3 : HasDerivAt (fun y : ℝ => (Real.exp y - 1) / y)
        ((Real.exp x * x - (Real.exp x - 1) * 1) / x ^ 2) x :=
      hd2.div (hasDerivAt_id x) hx.ne'
    have hd4 : HasDerivAt (fun y : ℝ => Real.log ((Real.exp y - 1) / y))
        (((Real.exp x * x - (Real.exp x - 1) * 1) / x ^ 2) / ((Real.exp x - 1) / x)) x :=
      hd3.log hA_pos.ne'
    have hd5 : HasDerivAt (fun y : ℝ => y / (Real.exp y - 1))
        ((1 * (Real.exp x - 1) - x * Real.exp x) / (Real.exp x - 1) ^ 2) x :=
      (hasDerivAt_id x).div hd2 hE1_pos.ne'
    have hdG : HasDerivAt G
        (x / 4 - (((Real.exp x * x - (Real.exp x - 1) * 1) / x ^ 2) / ((Real.exp x - 1) / x) +
          (1 * (Real.exp x - 1) - x * Real.exp x) / (Real.exp x - 1) ^ 2 - 0)) x :=
      hd1.sub ((hd4.add hd5).sub (hasDerivAt_const x 1))
    convert hdG using 1; field_simp [hx.ne', hE1_pos.ne']; ring
  have hmono : ∀ a b : ℝ, 0 < a → a ≤ b → G a ≤ G b := by
    intro a b ha hab
    have hcont : ContinuousOn G (Set.Icc a b) := fun x hx =>
      (hhasDeriv x (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ interior (Set.Icc a b), 0 ≤ deriv G x := by
      intro x hx; rw [interior_Icc] at hx
      have hxpos : 0 < x := lt_trans ha hx.1
      rw [(hhasDeriv x hxpos).deriv]; exact hderiv_nonneg x hxpos
    exact monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont
      (fun x hx => by rw [interior_Icc] at hx; exact (hhasDeriv x (lt_trans ha hx.1)).differentiableAt.differentiableWithinAt)
      hdiff (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  have hsmall : ∀ eps : ℝ, 0 < eps → eps ≤ 1 / 2 → -2 * eps ≤ G eps := by
    intro eps heps1 heps2
    have h1me_pos : 0 < 1 - eps := by linarith
    have hexp_neg : 1 - eps ≤ Real.exp (-eps) := by linarith [Real.add_one_le_exp (-eps)]
    have hexp_ub : Real.exp eps ≤ 1 / (1 - eps) := by
      rw [Real.exp_neg] at hexp_neg
      have hmul : (1 - eps) * Real.exp eps ≤ 1 := calc
        (1 - eps) * Real.exp eps ≤ (Real.exp eps)⁻¹ * Real.exp eps :=
          mul_le_mul_of_nonneg_right hexp_neg (Real.exp_pos eps).le
        _ = 1 := inv_mul_cancel₀ (Real.exp_pos eps).ne'
      exact (le_div_iff₀' h1me_pos).mpr hmul
    have hE1_pos : 0 < Real.exp eps - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr heps1)
    have hA_pos : 0 < (Real.exp eps - 1) / eps := div_pos hE1_pos heps1
    have hA_ub : (Real.exp eps - 1) / eps ≤ 1 / (1 - eps) := by
      rw [div_le_iff₀ heps1]
      have : 1 / (1 - eps) - 1 = eps / (1 - eps) := by field_simp [h1me_pos.ne']; ring
      have hsub : Real.exp eps - 1 ≤ eps / (1 - eps) := by linarith
      linarith [show (1 / (1 - eps)) * eps = eps / (1 - eps) by ring]
    have hlog_le : Real.log ((Real.exp eps - 1) / eps) ≤ (Real.exp eps - 1) / eps - 1 :=
      Real.log_le_sub_one_of_pos hA_pos
    have h1ltA : 1 < (Real.exp eps - 1) / eps := by
      rw [one_lt_div heps1]; linarith [Real.add_one_lt_exp heps1.ne']
    have hinv_le : eps / (Real.exp eps - 1) - 1 ≤ 0 := by
      have : eps / (Real.exp eps - 1) = 1 / ((Real.exp eps - 1) / eps) := by
        field_simp [heps1.ne', hE1_pos.ne']
      rw [this]; linarith [(div_le_one hA_pos).mpr h1ltA.le]
    have hA1_ub : (Real.exp eps - 1) / eps - 1 ≤ 2 * eps := by
      have h1 : 1 / (1 - eps) - 1 = eps / (1 - eps) := by field_simp [h1me_pos.ne']; ring
      have h2 : eps / (1 - eps) ≤ 2 * eps := by rw [div_le_iff₀ h1me_pos]; nlinarith
      linarith
    have hsq_nn : 0 ≤ eps ^ 2 / 8 := by positivity
    dsimp [G]; linarith
  by_contra hlt; push Not at hlt
  set eps := min (u / 2) (min (1 / 4 : ℝ) (-G u / 4))
  have heps_pos : 0 < eps := lt_min (by linarith) (lt_min (by norm_num) (by linarith))
  have heps_u : eps ≤ u := (min_le_left _ _).trans (by linarith)
  have heps_half : eps ≤ 1 / 2 := (min_le_right _ _).trans ((min_le_left _ _).trans (by norm_num))
  have h1 : G eps ≤ G u := hmono eps u heps_pos heps_u
  have h2 : -2 * eps ≤ G eps := hsmall eps heps_pos heps_half
  have h3 : G u / 2 ≤ -2 * eps := by
    have : eps ≤ -G u / 4 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  linarith

theorem log_chord_bounds (M j x : ℝ) (hM : 0 < M)
    (hx0 : Real.exp (j / M) ≤ x) (hx1 : x ≤ Real.exp ((j + 1) / M)) :
    (x - Real.exp (j / M)) / (Real.exp ((j + 1) / M) - Real.exp (j / M)) ≤ M * Real.log x - j ∧
      M * Real.log x - j ≤
        (x - Real.exp (j / M)) / (Real.exp ((j + 1) / M) - Real.exp (j / M)) + 1 / (8 * M) := by
  set x0 := Real.exp (j / M); set x1 := Real.exp ((j + 1) / M)
  have hx0_pos : 0 < x0 := Real.exp_pos _
  have hx_pos : 0 < x := lt_of_lt_of_le hx0_pos hx0
  set d : ℝ := 1 / M
  have hd_pos : 0 < d := one_div_pos.mpr hM
  set t : ℝ := M * Real.log x - j
  have ht_bounds : 0 ≤ t ∧ t ≤ 1 := by
    have hlog0 : j / M ≤ Real.log x := by rw [← Real.log_exp (j / M)]; exact Real.log_le_log hx0_pos hx0
    have hlog1 : Real.log x ≤ (j + 1) / M := by rw [← Real.log_exp ((j + 1) / M)]; exact Real.log_le_log hx_pos hx1
    have h1 : j ≤ M * Real.log x := (div_le_iff₀' hM).mp hlog0 |>.trans_eq (by ring)
    have h2 : M * Real.log x ≤ j + 1 := by have := (le_div_iff₀' hM).mp hlog1; linarith
    dsimp [t]; constructor <;> linarith
  have hx_eq : x = x0 * Real.exp (t * d) := by
    dsimp [x0, t, d]; rw [← Real.exp_add]
    have harg : j / M + (M * Real.log x - j) * (1 / M) = Real.log x := by field_simp [hM.ne']; ring
    rw [harg, Real.exp_log hx_pos]
  have hx1_eq : x1 = x0 * Real.exp d := by
    dsimp [x1, x0, d]; rw [← Real.exp_add]; congr 1; ring
  have hE1_pos : 0 < Real.exp d - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hd_pos)
  have hchord_eq : (x - x0) / (x1 - x0) = (Real.exp (t * d) - 1) / (Real.exp d - 1) := by
    rw [hx_eq, hx1_eq]
    have hnum : x0 * Real.exp (t * d) - x0 = x0 * (Real.exp (t * d) - 1) := by ring
    have hden : x0 * Real.exp d - x0 = x0 * (Real.exp d - 1) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ hx0_pos.ne']
  rw [hchord_eq]; constructor
  · rw [div_le_iff₀ hE1_pos]
    have hconv := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ d)
      (sub_nonneg.mpr ht_bounds.2) ht_bounds.1 (by ring : (1 - t) + t = 1)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv; linarith
  · set A : ℝ := (Real.exp d - 1) / d
    have hA_gt : 1 < A := by dsimp [A]; rw [one_lt_div hd_pos]; linarith [Real.add_one_lt_exp hd_pos.ne']
    have hA_pos : 0 < A := lt_trans zero_lt_one hA_gt
    set tStar : ℝ := Real.log A / d
    have hexp_tStar : Real.exp (tStar * d) = A := by
      dsimp [tStar]; rw [div_mul_cancel₀ _ hd_pos.ne', Real.exp_log hA_pos]
    have htan : A + (Real.exp d - 1) * (t - tStar) ≤ Real.exp (t * d) := by
      have hmul := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((t - tStar) * d)) hA_pos.le
      have hexp_prod : A * Real.exp ((t - tStar) * d) = Real.exp (t * d) := by
        rw [← hexp_tStar, ← Real.exp_add]; congr 1; ring
      have hAd : A * d = Real.exp d - 1 := div_mul_cancel₀ _ hd_pos.ne'
      calc A + (Real.exp d - 1) * (t - tStar) = A * ((t - tStar) * d + 1) := by rw [← hAd]; ring
        _ ≤ A * Real.exp ((t - tStar) * d) := hmul
        _ = Real.exp (t * d) := hexp_prod
    have hdiff_le : t - (Real.exp (t * d) - 1) / (Real.exp d - 1) ≤ tStar - (A - 1) / (Real.exp d - 1) := by
      rw [sub_le_sub_iff]
      have h1 : t * (Real.exp d - 1) - (Real.exp (t * d) - 1) ≤ tStar * (Real.exp d - 1) - (A - 1) := by linarith
      rw [← sub_le_sub_iff]
      have h2 := div_le_div_of_nonneg_right h1 hE1_pos.le
      convert h2 using 1 <;> field_simp [hE1_pos.ne']
    have hstar_eq : tStar - (A - 1) / (Real.exp d - 1) = (Real.log A + d / (Real.exp d - 1) - 1) / d := by
      dsimp [tStar, A]; field_simp [hd_pos.ne', hE1_pos.ne']; ring
    have haux := log_chord_aux d hd_pos
    have hbound : (Real.log A + d / (Real.exp d - 1) - 1) / d ≤ d / 8 := by
      rw [div_le_iff₀ hd_pos]; dsimp [A] at haux ⊢; linarith [show d / 8 * d = d ^ 2 / 8 by ring]
    have hd8 : d / 8 = 1 / (8 * M) := by dsimp [d]; ring
    linarith

theorem nat_div_lower {a b : ℕ} (hb : 0 < b) : (a : ℝ) / (b : ℝ) - 1 < ((a / b : ℕ) : ℝ) := by
  have hlt : (a : ℝ) < (((a / b : ℕ) : ℝ) + 1) * (b : ℝ) := by
    exact_mod_cast show a < (a / b + 1) * b by have := Nat.lt_div_mul_add (a := a) (b := b) hb; linarith
  rw [sub_lt_iff_lt_add, div_lt_iff₀ (by exact_mod_cast hb)]; exact hlt

theorem shr_bounds (k a : ℕ) :
    (a : ℝ) / (2 : ℝ) ^ k - 1 < ((a >>> k : ℕ) : ℝ) ∧ ((a >>> k : ℕ) : ℝ) ≤ (a : ℝ) / (2 : ℝ) ^ k := by
  rw [Nat.shiftRight_eq_div_pow]
  have h2 : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; rfl
  have h1 := nat_div_lower (a := a) (Nat.two_pow_pos k); rw [h2] at h1
  exact ⟨h1, by simpa [h2] using (Nat.cast_div_le : ((a / 2 ^ k : ℕ) : ℝ) ≤ (a : ℝ) / ((2 ^ k : ℕ) : ℝ))⟩

theorem step_bounds_of_taylor
    (den nTerms step nN dN remScale remNum : ℕ)
    (hden : 1 ≤ den) (hn : 0 < nTerms) (hd : 0 < dN) (hrs : 0 < remScale)
    (hsum : ∑ k ∈ range nTerms, (1 / (den : ℝ)) ^ k / (k.factorial : ℝ) = (nN : ℝ) / (dN : ℝ))
    (hrem : |(1 / (den : ℝ))| ^ nTerms * ((nTerms + 1 : ℕ) / ((nTerms).factorial * nTerms : ℝ)) =
      (remNum : ℝ) / ((dN * remScale : ℕ) : ℝ))
    (hlo_nat : step * dN ≤ ((1 : ℕ) <<< 96) * nN)
    (hhi_nat : ((1 : ℕ) <<< 96) * (nN * remScale + remNum) ≤ (step + 1) * (dN * remScale)) :
    (Q0 : ℝ) * Real.exp (1 / (den : ℝ)) * (1 - 1 / (Q0 : ℝ)) ≤ (step : ℝ) ∧
    (step : ℝ) ≤ (Q0 : ℝ) * Real.exp (1 / (den : ℝ)) := by
  have hden_pos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have h1le : |(1 / (den : ℝ))| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by exact_mod_cast hden) (by positivity)
  have hlo := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (den : ℝ)) nTerms
  have hbd := Real.exp_bound (x := (1 / (den : ℝ))) (n := nTerms) h1le hn
  have hhi : Real.exp (1 / (den : ℝ)) ≤ (nN : ℝ) / (dN : ℝ) + (remNum : ℝ) / ((dN * remScale : ℕ) : ℝ) := by
    have h1 := (abs_sub_le_iff.mp hbd).1
    rw [← hsum, ← hrem]
    linarith
  have hQ96 : (((1 : ℕ) <<< 96 : ℕ) : ℝ) = (Q0 : ℝ) := by norm_num [Q0]
  have hd_pos : (0 : ℝ) < (dN : ℝ) := by exact_mod_cast hd
  have hrs_pos : (0 : ℝ) < (remScale : ℝ) := by exact_mod_cast hrs
  have hnum_lo : (step : ℝ) ≤ (Q0 : ℝ) * ((nN : ℝ) / (dN : ℝ)) := by
    rw [← mul_div_assoc, le_div_iff₀ hd_pos, ← hQ96]; exact_mod_cast hlo_nat
  have hcomb : (nN : ℝ) / (dN : ℝ) + (remNum : ℝ) / ((dN * remScale : ℕ) : ℝ) =
      ((nN * remScale + remNum : ℕ) : ℝ) / ((dN * remScale : ℕ) : ℝ) := by
    push_cast; field_simp [hd_pos.ne', hrs_pos.ne']
  have hnum_hi : (Q0 : ℝ) * ((nN : ℝ) / (dN : ℝ) + (remNum : ℝ) / ((dN * remScale : ℕ) : ℝ)) ≤ (step : ℝ) + 1 := by
    rw [hcomb, ← mul_div_assoc, div_le_iff₀ (by positivity), ← hQ96]; exact_mod_cast hhi_nat
  have hQpos : (0 : ℝ) < Q0 := by norm_num [Q0]
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp (1 / (den : ℝ)) := by
    have h0 : (0 : ℝ) ≤ 1 / (den : ℝ) := by positivity
    have := Real.add_one_le_exp (1 / (den : ℝ))
    linarith
  refine ⟨?_, by rw [hsum] at hlo; linarith [mul_le_mul_of_nonneg_left hlo hQpos.le]⟩
  have h1 : (Q0 : ℝ) * Real.exp (1 / (den : ℝ)) ≤ (step : ℝ) + 1 := by
    linarith [mul_le_mul_of_nonneg_left hhi hQpos.le]
  have h2 : (Q0 : ℝ) * Real.exp (1 / (den : ℝ)) * (1 - 1 / (Q0 : ℝ)) =
      (Q0 : ℝ) * Real.exp (1 / (den : ℝ)) - Real.exp (1 / (den : ℝ)) := by field_simp [hQpos.ne']
  linarith

theorem stepR_bounds :
    (Q0 : ℝ) * Real.exp (1 / 140 : ℝ) * (1 - 1 / (Q0 : ℝ)) ≤ (stepR : ℝ) ∧
    (stepR : ℝ) ≤ (Q0 : ℝ) * Real.exp (1 / 140 : ℝ) := by
  have hsum : ∑ k ∈ range 12, (1 / (140 : ℝ)) ^ k / (k.factorial : ℝ) = (16280442843566677457404561917541 : ℝ) / (16164568296444395520000000000000 : ℝ) := by
    norm_num [sum_range_succ, Nat.factorial]
  have hrem : |(1 / (140 : ℝ))| ^ 12 * ((12 + 1 : ℕ) / ((12).factorial * 12 : ℝ)) =
      (13 : ℝ) / ((16164568296444395520000000000000 * 20160 : ℕ) : ℝ) := by
    norm_num [Nat.factorial]
  exact step_bounds_of_taylor 140 12 stepR 16280442843566677457404561917541 16164568296444395520000000000000 20160 13
    (by decide) (by decide) (by decide) (by decide) hsum hrem (by decide +kernel) (by decide +kernel)

theorem step1_bounds :
    (Q0 : ℝ) * Real.exp (1 / (M0 : ℝ)) * (1 - 1 / (Q0 : ℝ)) ≤ (step1 : ℝ) ∧
    (step1 : ℝ) ≤ (Q0 : ℝ) * Real.exp (1 / (M0 : ℝ)) := by
  have hsum : ∑ k ∈ range 5, (1 / (4587520 : ℝ)) ^ k / (k.factorial : ℝ) = (10629754122136652849419386881 : ℝ) / (10629751805034392023203840000 : ℝ) := by
    norm_num [sum_range_succ, Nat.factorial]
  have hrem : |(1 / (4587520 : ℝ))| ^ 5 * ((5 + 1 : ℕ) / ((5).factorial * 5 : ℝ)) =
      (6 : ℝ) / ((10629751805034392023203840000 * 114688000 : ℕ) : ℝ) := by
    norm_num [Nat.factorial]
  exact step_bounds_of_taylor 4587520 5 step1 10629754122136652849419386881 10629751805034392023203840000 114688000 6
    (by decide) (by decide) (by decide) (by decide) hsum hrem (by decide +kernel) (by decide +kernel)

theorem mulQ_step {a b : ℕ} {u v ea eb : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hea : 0 ≤ ea) (heb : 0 ≤ eb)
    (ha_lo : (Q0 : ℝ) * Real.exp u * (1 - ea) ≤ (a : ℝ)) (ha_hi : (a : ℝ) ≤ (Q0 : ℝ) * Real.exp u)
    (hb_lo : (Q0 : ℝ) * Real.exp v * (1 - eb) ≤ (b : ℝ)) (hb_hi : (b : ℝ) ≤ (Q0 : ℝ) * Real.exp v) :
    (Q0 : ℝ) * Real.exp (u + v) * (1 - (ea + eb + 1 / (Q0 : ℝ))) ≤ (((a * b) >>> 96 : ℕ) : ℝ) ∧
    (((a * b) >>> 96 : ℕ) : ℝ) ≤ (Q0 : ℝ) * Real.exp (u + v) := by
  have hQpos : (0 : ℝ) < Q0 := by norm_num [Q0]
  have hs := shr_bounds 96 (a * b); rw [show (2 : ℝ) ^ 96 = (Q0 : ℝ) by norm_num [Q0]] at hs
  have hexp_uv : 1 ≤ Real.exp (u + v) := Real.one_le_exp (by linarith)
  have hmul_exp : Real.exp u * Real.exp v = Real.exp (u + v) := (Real.exp_add u v).symm
  constructor
  · by_cases hpos : 0 ≤ 1 - (ea + eb + 1 / (Q0 : ℝ))
    · have h1ea : 0 ≤ 1 - ea := by linarith [show (0 : ℝ) < 1 / (Q0 : ℝ) by positivity]
      have h1eb : 0 ≤ 1 - eb := by linarith [show (0 : ℝ) < 1 / (Q0 : ℝ) by positivity]
      have hprod : ((Q0 : ℝ) * Real.exp u * (1 - ea)) * ((Q0 : ℝ) * Real.exp v * (1 - eb)) ≤ ((a * b : ℕ) : ℝ) := by
        push_cast; exact mul_le_mul ha_lo hb_lo (by positivity) (by positivity)
      have hdiv := div_le_div_of_nonneg_right hprod hQpos.le
      have hsimp : ((Q0 : ℝ) * Real.exp u * (1 - ea)) * ((Q0 : ℝ) * Real.exp v * (1 - eb)) / (Q0 : ℝ) =
          (Q0 : ℝ) * Real.exp (u + v) * ((1 - ea) * (1 - eb)) := by rw [← hmul_exp]; field_simp [hQpos.ne']
      have h3 : (Q0 : ℝ) * Real.exp (u + v) * (1 - (ea + eb + 1 / (Q0 : ℝ))) =
          (Q0 : ℝ) * Real.exp (u + v) * (1 - (ea + eb)) - Real.exp (u + v) := by field_simp [hQpos.ne']; ring
      have h4 : (Q0 : ℝ) * Real.exp (u + v) * (1 - (ea + eb)) ≤
          (Q0 : ℝ) * Real.exp (u + v) * ((1 - ea) * (1 - eb)) := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      linarith [hs.1, hdiv, hsimp, h3, h4, hexp_uv]
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hpos)).trans (by positivity)
  · have hprod : ((a * b : ℕ) : ℝ) ≤ ((Q0 : ℝ) * Real.exp u) * ((Q0 : ℝ) * Real.exp v) := by
      push_cast; exact mul_le_mul ha_hi hb_hi (by positivity) (by positivity)
    exact hs.2.trans (by rw [div_le_iff₀ hQpos, ← hmul_exp]; linarith)

theorem expLoop_bounds (D : ℝ) (hD : 0 < D) :
    ∀ (k j r p acc : ℕ) (v ea : ℝ), 0 ≤ v → 0 ≤ ea →
      ((Q0 : ℝ) * Real.exp (((2 ^ j : ℕ) : ℝ) / D) * (1 - ((2 ^ (j + 1) - 1 : ℕ) : ℝ) / (Q0 : ℝ)) ≤ (p : ℝ)) →
      ((p : ℝ) ≤ (Q0 : ℝ) * Real.exp (((2 ^ j : ℕ) : ℝ) / D)) →
      ((Q0 : ℝ) * Real.exp v * (1 - ea) ≤ (acc : ℝ)) → ((acc : ℝ) ≤ (Q0 : ℝ) * Real.exp v) →
      (Q0 : ℝ) * Real.exp (v + ((r % 2 ^ k * 2 ^ j : ℕ) : ℝ) / D) *
          (1 - (ea + ((2 * (r % 2 ^ k * 2 ^ j) : ℕ) : ℝ) / (Q0 : ℝ))) ≤ (rowAnchorLoop k r p acc : ℝ) ∧
      (rowAnchorLoop k r p acc : ℝ) ≤ (Q0 : ℝ) * Real.exp (v + ((r % 2 ^ k * 2 ^ j : ℕ) : ℝ) / D) := by
  intro k; induction k with
  | zero =>
    intro j r p acc v ea _ _ _ _ halo hahi
    simp only [rowAnchorLoop, pow_zero, Nat.mod_one, zero_mul, Nat.cast_zero, zero_div, add_zero]
    exact ⟨by simpa using halo, hahi⟩
  | succ k ih =>
    intro j r p acc v ea hv hea hplo hphi halo hahi
    have hQpos : (0 : ℝ) < Q0 := by norm_num [Q0]
    have hs : (0 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) / D := by positivity
    have hep : (0 : ℝ) ≤ ((2 ^ (j + 1) - 1 : ℕ) : ℝ) / (Q0 : ℝ) := by positivity
    have hsq := mulQ_step hs hs hep hep hplo hphi hplo hphi; rw [← Nat.pow_two p] at hsq
    have h2j : ((2 ^ j : ℕ) : ℝ) / D + ((2 ^ j : ℕ) : ℝ) / D = ((2 ^ (j + 1) : ℕ) : ℝ) / D := by
      push_cast; rw [pow_succ]; ring
    have he2j : ((2 ^ (j + 1) - 1 : ℕ) : ℝ) / (Q0 : ℝ) + ((2 ^ (j + 1) - 1 : ℕ) : ℝ) / (Q0 : ℝ) + 1 / (Q0 : ℝ) =
        ((2 ^ (j + 1 + 1) - 1 : ℕ) : ℝ) / (Q0 : ℝ) := by
      rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_sub Nat.one_le_two_pow]; push_cast
      rw [pow_succ (2 : ℝ) (j + 1)]; field_simp [hQpos.ne']; ring
    simp only [Nat.cast_one] at hsq; rw [h2j, he2j] at hsq
    have hmod : r % 2 ^ (k + 1) = r % 2 + 2 * ((r / 2) % 2 ^ k) := by
      have h1 := Nat.div_add_mod r 2; have h2 := Nat.div_add_mod (r / 2) (2 ^ k)
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
      have hlt : r % 2 + 2 * ((r / 2) % 2 ^ k) < 2 ^ (k + 1) := by
        have := Nat.mod_lt r (by decide : 0 < 2); have := Nat.mod_lt (r / 2) (Nat.two_pow_pos k); rw [hpow]; omega
      conv_lhs => rw [show r = (r % 2 + 2 * ((r / 2) % 2 ^ k)) + 2 ^ (k + 1) * ((r / 2) / 2 ^ k) by rw [hpow]; linarith]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    have hmul : r % 2 ^ (k + 1) * 2 ^ j = (r % 2) * 2 ^ j + ((r / 2) % 2 ^ k) * 2 ^ (j + 1) := by
      rw [hmod, add_mul, pow_succ]; ring
    rw [rowAnchorLoop]
    rw [Nat.and_one_is_mod, show r >>> 1 = r / 2 from by rw [Nat.shiftRight_eq_div_pow, pow_one]]
    by_cases hbit : r % 2 = 1
    · simp only [hbit, ↓reduceIte]
      have hacc := mulQ_step hv hs hea hep halo hahi hplo hphi
      have he_acc : ea + ((2 ^ (j + 1) - 1 : ℕ) : ℝ) / (Q0 : ℝ) + 1 / (Q0 : ℝ) = ea + ((2 * 2 ^ j : ℕ) : ℝ) / (Q0 : ℝ) := by
        rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; rw [pow_succ (2 : ℝ) j]; field_simp [hQpos.ne']; ring
      simp only [Nat.cast_one] at hacc; rw [he_acc] at hacc
      have hrec := ih (j + 1) (r / 2) ((Nat.pow p 2) >>> 96) ((acc * p) >>> 96)
        (v + ((2 ^ j : ℕ) : ℝ) / D) (ea + ((2 * 2 ^ j : ℕ) : ℝ) / (Q0 : ℝ))
        (by linarith) (by positivity) hsq.1 hsq.2 hacc.1 hacc.2
      rwa [show v + ((2 ^ j : ℕ) : ℝ) / D + (((r / 2) % 2 ^ k * 2 ^ (j + 1) : ℕ) : ℝ) / D =
            v + ((r % 2 ^ (k + 1) * 2 ^ j : ℕ) : ℝ) / D by rw [hmul, hbit, one_mul]; push_cast; ring,
          show ea + ((2 * 2 ^ j : ℕ) : ℝ) / (Q0 : ℝ) + ((2 * ((r / 2) % 2 ^ k * 2 ^ (j + 1)) : ℕ) : ℝ) / (Q0 : ℝ) =
            ea + ((2 * (r % 2 ^ (k + 1) * 2 ^ j) : ℕ) : ℝ) / (Q0 : ℝ) by rw [hmul, hbit, one_mul]; push_cast; ring] at hrec
    · have hb0 : r % 2 = 0 := by omega
      simp only [hbit, ↓reduceIte]
      have hrec := ih (j + 1) (r / 2) ((Nat.pow p 2) >>> 96) acc v ea hv hea hsq.1 hsq.2 halo hahi
      rwa [show v + (((r / 2) % 2 ^ k * 2 ^ (j + 1) : ℕ) : ℝ) / D =
            v + ((r % 2 ^ (k + 1) * 2 ^ j : ℕ) : ℝ) / D by rw [hmul, hb0, zero_mul, zero_add],
          show ea + ((2 * ((r / 2) % 2 ^ k * 2 ^ (j + 1)) : ℕ) : ℝ) / (Q0 : ℝ) =
            ea + ((2 * (r % 2 ^ (k + 1) * 2 ^ j) : ℕ) : ℝ) / (Q0 : ℝ) by rw [hmul, hb0, zero_mul, zero_add]] at hrec

theorem rowAnchor_bounds {r : ℕ} (hr : r < 8192) :
    (Q0 : ℝ) * Real.exp ((r : ℝ) / 140) * (1 - ((2 * r : ℕ) : ℝ) / (Q0 : ℝ)) ≤ (rowAnchor r : ℝ) ∧
    (rowAnchor r : ℝ) ≤ (Q0 : ℝ) * Real.exp ((r : ℝ) / 140) := by
  unfold rowAnchor
  have hmod : r % 2 ^ 13 = r := Nat.mod_eq_of_lt (by omega)
  have hs := stepR_bounds; have h1 : (((1 : ℕ) <<< 96 : ℕ) : ℝ) = (Q0 : ℝ) := by norm_num [Q0]
  have h := expLoop_bounds 140 (by norm_num) 13 0 r stepR ((1 : ℕ) <<< 96) 0 0 le_rfl le_rfl
    (by simpa using hs.1) (by simpa using hs.2) (by rw [h1]; simp) (by rw [h1]; simp)
  rw [hmod] at h
  simpa using h

theorem subAnchor_bounds {t : ℕ} (ht : t < 32768) :
    (Q0 : ℝ) * Real.exp ((t : ℝ) / (M0 : ℝ)) * (1 - ((2 * t : ℕ) : ℝ) / (Q0 : ℝ)) ≤ (subAnchor t : ℝ) ∧
    (subAnchor t : ℝ) ≤ (Q0 : ℝ) * Real.exp ((t : ℝ) / (M0 : ℝ)) := by
  unfold subAnchor
  have hmod : t % 2 ^ 15 = t := Nat.mod_eq_of_lt (by omega)
  have hs := step1_bounds; have h1 : (((1 : ℕ) <<< 96 : ℕ) : ℝ) = (Q0 : ℝ) := by norm_num [Q0]
  have h := expLoop_bounds (M0 : ℝ) (by norm_num [M0]) 15 0 t step1 ((1 : ℕ) <<< 96) 0 0 le_rfl le_rfl
    (by simpa using hs.1) (by simpa using hs.2) (by rw [h1]; simp) (by rw [h1]; simp)
  rw [hmod] at h
  simpa using h

theorem expBracket56_pair_alg
    (Q0 Q56 P76 P80 P82 P136 A B lo lo76 E r t Er Et : ℝ)
    (hQ0pos : 0 < Q0) (hQ56pos : 0 < Q56) (hP136pos : 0 < P136)
    (hP76pos : 0 < P76) (hP80pos : 0 < P80) (hP82pos : 0 < P82)
    (hP76_ge1 : 1 ≤ P76) (hP80_ge1 : 1 ≤ P80)
    (hQ192 : Q0 * Q0 = P136 * Q56)
    (hP80_eq : P80 = 16 * P76) (hP82_eq : P82 = 4 * P80)
    (hr_le : 2 * r * P82 ≤ Q0) (ht_le : 2 * t * P80 ≤ Q0)
    (hE_nn : 0 ≤ E) (hA_nn : 0 ≤ A) (hB_nn : 0 ≤ B)
    (hlo_1 : A * B / P136 - 1 < lo) (hlo_2 : lo ≤ A * B / P136)
    (hlo_76 : lo / P76 - 1 < lo76)
    (hA_lo : Q0 * Er * (1 - 2 * r / Q0) ≤ A) (hA_hi : A ≤ Q0 * Er)
    (hB_lo : Q0 * Et * (1 - 2 * t / Q0) ≤ B) (hB_hi : B ≤ Q0 * Et)
    (hEr_nn : 0 ≤ Er) (hEt_nn : 0 ≤ Et) (hexp : Er * Et = E) :
    lo / Q56 ≤ E ∧ E ≤ (lo + lo76 + 3) / Q56 := by
  constructor
  · have hprod : A * B ≤ P136 * (Q56 * E) := by
      refine (mul_le_mul hA_hi hB_hi hB_nn (mul_nonneg hQ0pos.le hEr_nn)).trans (le_of_eq ?_)
      calc (Q0 * Er) * (Q0 * Et) = (Q0 * Q0) * (Er * Et) := by ring
        _ = P136 * (Q56 * E) := by rw [hQ192, hexp]; ring
    have hdiv : A * B / P136 ≤ Q56 * E :=
      (div_le_iff₀ hP136pos).mpr (by linarith only [hprod])
    rw [div_le_iff₀ hQ56pos]
    linarith only [hlo_2, hdiv]
  · have hr2 : 2 * r / Q0 ≤ 1 / P82 := by
      rw [div_le_div_iff₀ hQ0pos hP82pos, one_mul]; exact hr_le
    have ht2 : 2 * t / Q0 ≤ 1 / P80 := by
      rw [div_le_div_iff₀ hQ0pos hP80pos, one_mul]; exact ht_le
    have hA1 : Q0 * Er * (1 - 1 / P82) ≤ A :=
      (mul_le_mul_of_nonneg_left (by linarith only [hr2]) (mul_nonneg hQ0pos.le hEr_nn)).trans hA_lo
    have hB1 : Q0 * Et * (1 - 1 / P80) ≤ B :=
      (mul_le_mul_of_nonneg_left (by linarith only [ht2]) (mul_nonneg hQ0pos.le hEt_nn)).trans hB_lo
    have hprod : P136 * (Q56 * E * ((1 - 1 / P82) * (1 - 1 / P80))) ≤ A * B := by
      refine le_trans (le_of_eq ?_) (mul_le_mul hA1 hB1 ?_ hA_nn)
      · calc P136 * (Q56 * E * ((1 - 1 / P82) * (1 - 1 / P80)))
            = (Q0 * Q0) * (Er * Et) * ((1 - 1 / P82) * (1 - 1 / P80)) := by rw [hQ192, hexp]; ring
          _ = (Q0 * Er * (1 - 1 / P82)) * (Q0 * Et * (1 - 1 / P80)) := by ring
      · have : 0 ≤ 1 - 1 / P80 := sub_nonneg.mpr (div_le_one_of_le₀ hP80_ge1 hP80pos.le)
        exact mul_nonneg (mul_nonneg hQ0pos.le hEt_nn) this
    have hlo_gt : Q56 * E * ((1 - 1 / P82) * (1 - 1 / P80)) - 1 < lo := by
      have hdiv := div_le_div_of_nonneg_right hprod hP136pos.le
      have hsimp : P136 * (Q56 * E * ((1 - 1 / P82) * (1 - 1 / P80))) / P136 =
          Q56 * E * ((1 - 1 / P82) * (1 - 1 / P80)) := by field_simp [hP136pos.ne']
      rw [hsimp] at hdiv
      linarith only [hdiv, hlo_1]
    have hinv : 1 ≤ (1 - 1 / P82) * (1 - 1 / P80) * (1 + 1 / P76) := by
      have hid : (1 - 1 / P82) * (1 - 1 / P80) * (1 + 1 / P76) - 1 =
          (944 * P76 ^ 2 - 79 * P76 + 1) / (1024 * P76 ^ 3) := by
        rw [hP82_eq, hP80_eq]; field_simp [hP76pos.ne']; ring
      have hnum_nn : 0 ≤ 944 * P76 ^ 2 - 79 * P76 + 1 := by nlinarith only [hP76_ge1]
      have hden_pos : 0 < 1024 * P76 ^ 3 := by positivity
      have hdiv_nn : 0 ≤ (944 * P76 ^ 2 - 79 * P76 + 1) / (1024 * P76 ^ 3) :=
        div_nonneg hnum_nn hden_pos.le
      linarith only [hid, hdiv_nn]
    have hE_mul : Q56 * E ≤ Q56 * E * ((1 - 1 / P82) * (1 - 1 / P80)) * (1 + 1 / P76) := by
      have h2 := mul_le_mul_of_nonneg_left hinv (mul_nonneg hQ56pos.le hE_nn)
      linarith only [h2]
    have h176pos : 0 ≤ 1 + 1 / P76 := add_nonneg zero_le_one (div_nonneg zero_le_one hP76pos.le)
    have hmul_lo : (Q56 * E * ((1 - 1 / P82) * (1 - 1 / P80)) - 1) * (1 + 1 / P76) ≤ lo * (1 + 1 / P76) :=
      mul_le_mul_of_nonneg_right hlo_gt.le h176pos
    have h3 : lo * (1 + 1 / P76) + 2 < lo + lo76 + 3 := by
      have hmul : lo * (1 + 1 / P76) = lo + lo / P76 := by ring
      linarith only [hmul, hlo_76]
    have h4 : Q56 * E - 1 - 1 / P76 ≤ lo * (1 + 1 / P76) := by linarith only [hE_mul, hmul_lo]
    have h76le : 1 / P76 ≤ 1 := div_le_one_of_le₀ hP76_ge1 hP76pos.le
    rw [le_div_iff₀ hQ56pos]
    linarith only [h3, h4, h76le]

theorem expBracket56_pair_aux (A B lo : ℕ) (hlo_eq : lo = (A * B) >>> 136) (E : ℝ) (r t : ℕ)
    (hE_nn : 0 ≤ E) (hr : r < 4224) (ht : t < 32768)
    (hA_lo : (Q0 : ℝ) * Real.exp ((r : ℝ) / 140) * (1 - ((2 * r : ℕ) : ℝ) / (Q0 : ℝ)) ≤ (A : ℝ))
    (hA_hi : (A : ℝ) ≤ (Q0 : ℝ) * Real.exp ((r : ℝ) / 140))
    (hB_lo : (Q0 : ℝ) * Real.exp ((t : ℝ) / (M0 : ℝ)) * (1 - ((2 * t : ℕ) : ℝ) / (Q0 : ℝ)) ≤ (B : ℝ))
    (hB_hi : (B : ℝ) ≤ (Q0 : ℝ) * Real.exp ((t : ℝ) / (M0 : ℝ)))
    (hexp : Real.exp ((r : ℝ) / 140) * Real.exp ((t : ℝ) / (M0 : ℝ)) = E) :
    (lo : ℝ) / (Q56 : ℝ) ≤ E ∧ E ≤ ((lo + (lo >>> 76) + 3 : ℕ) : ℝ) / (Q56 : ℝ) := by
  have hlo_s := shr_bounds 136 (A * B)
  rw [← hlo_eq, Nat.cast_mul, show (2 : ℝ) ^ 136 = ((2 : ℝ) ^ 34) ^ 4 from by rw [← pow_mul]] at hlo_s
  have h76_s : (lo : ℝ) / ((2 : ℝ) ^ 19) ^ 4 - 1 < ((lo >>> 76 : ℕ) : ℝ) := by
    have h1 := nat_div_lower (a := lo) (Nat.two_pow_pos 76)
    rw [← Nat.shiftRight_eq_div_pow] at h1
    have hpow : ((2 ^ 76 : ℕ) : ℝ) = ((2 : ℝ) ^ 19) ^ 4 := by
      have hnat : 2 ^ 76 = (2 ^ 19) ^ 4 := (pow_mul 2 19 4).symm
      rw [hnat, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    rwa [hpow] at h1
  have hQ0eq : (Q0 : ℝ) = (2 : ℝ) ^ 96 := by rw [show Q0 = 2 ^ 96 from rfl, Nat.cast_pow, Nat.cast_ofNat]
  have hQ56eq : (Q56 : ℝ) = (2 : ℝ) ^ 56 := by rw [show Q56 = 2 ^ 56 from rfl, Nat.cast_pow, Nat.cast_ofNat]
  have hQ192 : (Q0 : ℝ) * (Q0 : ℝ) = ((2 : ℝ) ^ 34) ^ 4 * (Q56 : ℝ) := by
    rw [hQ0eq, hQ56eq, ← pow_mul, ← pow_add, ← pow_add]
  have hP80_eq : ((2 : ℝ) ^ 20) ^ 4 = 16 * ((2 : ℝ) ^ 19) ^ 4 := by
    rw [← pow_mul, ← pow_mul, show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_add]
  have hP82_eq : ((2 : ℝ) ^ 41) ^ 2 = 4 * ((2 : ℝ) ^ 20) ^ 4 := by
    rw [← pow_mul, ← pow_mul, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add]
  have hr_le : 2 * (r : ℝ) * ((2 : ℝ) ^ 41) ^ 2 ≤ (Q0 : ℝ) := by
    have h1 : 2 * r * (2 ^ 41) ^ 2 ≤ Q0 := by
      have : 2 * r ≤ 2 ^ 14 := by omega
      calc 2 * r * (2 ^ 41) ^ 2 = 2 * r * 2 ^ 82 := by rw [← pow_mul]
        _ ≤ 2 ^ 14 * 2 ^ 82 := Nat.mul_le_mul_right _ this
        _ = 2 ^ 96 := by rw [← pow_add]
        _ = Q0 := rfl
    have h1R : ((2 * r : ℕ) : ℝ) * (((2 ^ 41) ^ 2 : ℕ) : ℝ) ≤ (Q0 : ℝ) := by
      rw [← Nat.cast_mul]; exact_mod_cast h1
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at h1R
    exact h1R
  have ht_le : 2 * (t : ℝ) * ((2 : ℝ) ^ 20) ^ 4 ≤ (Q0 : ℝ) := by
    have h1 : 2 * t * (2 ^ 20) ^ 4 ≤ Q0 := by
      have : 2 * t ≤ 2 ^ 16 := by omega
      calc 2 * t * (2 ^ 20) ^ 4 = 2 * t * 2 ^ 80 := by rw [← pow_mul]
        _ ≤ 2 ^ 16 * 2 ^ 80 := Nat.mul_le_mul_right _ this
        _ = 2 ^ 96 := by rw [← pow_add]
        _ = Q0 := rfl
    have h1R : ((2 * t : ℕ) : ℝ) * (((2 ^ 20) ^ 4 : ℕ) : ℝ) ≤ (Q0 : ℝ) := by
      rw [← Nat.cast_mul]; exact_mod_cast h1
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at h1R
    exact h1R
  rw [Nat.cast_mul, Nat.cast_ofNat] at hA_lo hB_lo
  have hres := expBracket56_pair_alg (Q0 : ℝ) (Q56 : ℝ) (((2 : ℝ) ^ 19) ^ 4) (((2 : ℝ) ^ 20) ^ 4) (((2 : ℝ) ^ 41) ^ 2) (((2 : ℝ) ^ 34) ^ 4)
    (A : ℝ) (B : ℝ) (lo : ℝ) ((lo >>> 76 : ℕ) : ℝ) E (r : ℝ) (t : ℝ)
    (Real.exp ((r : ℝ) / 140)) (Real.exp ((t : ℝ) / (M0 : ℝ)))
    (by rw [hQ0eq]; positivity) (by rw [hQ56eq]; positivity) (by positivity)
    (by positivity) (by positivity) (by positivity)
    (one_le_pow₀ (one_le_pow₀ (by norm_num))) (one_le_pow₀ (one_le_pow₀ (by norm_num)))
    hQ192 hP80_eq hP82_eq hr_le ht_le hE_nn (Nat.cast_nonneg A) (Nat.cast_nonneg B)
    hlo_s.1 hlo_s.2 h76_s hA_lo hA_hi hB_lo hB_hi
    (Real.exp_pos _).le (Real.exp_pos _).le hexp
  refine ⟨hres.1, ?_⟩
  push_cast
  exact hres.2

theorem expBracket56_pair_bounds (A B : ℕ) (E : ℝ) (r t : ℕ)
    (hE_nn : 0 ≤ E) (hr : r < 4224) (ht : t < 32768)
    (hA_lo : (Q0 : ℝ) * Real.exp ((r : ℝ) / 140) * (1 - ((2 * r : ℕ) : ℝ) / (Q0 : ℝ)) ≤ (A : ℝ))
    (hA_hi : (A : ℝ) ≤ (Q0 : ℝ) * Real.exp ((r : ℝ) / 140))
    (hB_lo : (Q0 : ℝ) * Real.exp ((t : ℝ) / (M0 : ℝ)) * (1 - ((2 * t : ℕ) : ℝ) / (Q0 : ℝ)) ≤ (B : ℝ))
    (hB_hi : (B : ℝ) ≤ (Q0 : ℝ) * Real.exp ((t : ℝ) / (M0 : ℝ)))
    (hexp : Real.exp ((r : ℝ) / 140) * Real.exp ((t : ℝ) / (M0 : ℝ)) = E) :
    let lo := (A * B) >>> 136
    (lo : ℝ) / (Q56 : ℝ) ≤ E ∧ E ≤ ((lo + (lo >>> 76) + 3 : ℕ) : ℝ) / (Q56 : ℝ) :=
  expBracket56_pair_aux A B ((A * B) >>> 136) rfl E r t hE_nn hr ht hA_lo hA_hi hB_lo hB_hi hexp

theorem expBracket56_spec {j : ℕ} (hj : j / R0 < nAnchors) :
    ((expBracket56 j).1 : ℝ) / (Q56 : ℝ) ≤ Real.exp ((j : ℝ) / (M0 : ℝ)) ∧
    Real.exp ((j : ℝ) / (M0 : ℝ)) ≤ ((expBracket56 j).2 : ℝ) / (Q56 : ℝ) := by
  dsimp only [expBracket56]
  have hR_eq : j >>> 15 = j / R0 := by rw [Nat.shiftRight_eq_div_pow]; rfl
  have hT_eq : j &&& 32767 = j % R0 := by
    rw [show (32767 : ℕ) = 2 ^ 15 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]; rfl
  rw [hR_eq, hT_eq]
  have hr4224 : j / R0 < 4224 := hj
  have hr : j / R0 < 8192 := lt_trans hr4224 (by decide)
  have ht : j % R0 < 32768 := Nat.mod_lt j (by decide)
  have hA := rowAnchor_bounds hr; have hB := subAnchor_bounds ht
  have hexp_eq : Real.exp (((j / R0 : ℕ) : ℝ) / 140) * Real.exp (((j % R0 : ℕ) : ℝ) / (M0 : ℝ)) =
      Real.exp ((j : ℝ) / (M0 : ℝ)) := by
    rw [← Real.exp_add]; congr 1
    have hdm : (j / R0) * R0 + j % R0 = j := by have := Nat.div_add_mod j R0; linarith
    have hMR : (M0 : ℝ) = 140 * (R0 : ℝ) := by norm_num [M0, R0]
    have hRne : (R0 : ℝ) ≠ 0 := by norm_num [R0]
    have hdmR : ((j / R0 : ℕ) : ℝ) * (R0 : ℝ) + ((j % R0 : ℕ) : ℝ) = (j : ℝ) := by exact_mod_cast hdm
    rw [hMR]; field_simp [hRne]; linarith
  exact expBracket56_pair_bounds (rowAnchor (j / R0)) (subAnchor (j % R0)) (Real.exp ((j : ℝ) / (M0 : ℝ)))
    (j / R0) (j % R0) (Real.exp_pos _).le hr4224 ht hA.1 hA.2 hB.1 hB.2 hexp_eq

end T784G4.Stage1.Anchors

end
