import Mathlib
import Conjectures.Goldbach.BalancedRoughSmallFactorException

open Finset ArithmeticFunction MeasureTheory AddCircle Filter
open GoldbachDensity GoldbachDensityCircle GoldbachSquareRootLog BalancedRoughProof
open scoped Topology

namespace BalancedRoughEnergy
noncomputable section

private def sparse (w : ℕ → ℂ) (r k : ℕ) : ℂ :=
  if r ∣ k then w (k / r) else 0

private theorem sparse_at (w : ℕ → ℂ) {r : ℕ} (hr : 0 < r) (b : ℕ) :
    sparse w r (r * b) = w b := by
  simp [sparse, Nat.mul_div_cancel_left _ hr]

private theorem sparse_off (w : ℕ → ℂ) (r k : ℕ)
    (hk : k ∉ Set.range (fun b : ℕ => r * b)) : sparse w r k = 0 := by
  exact ite_eq_right (fun ⟨b, hb⟩ => hk ⟨b, hb.symm⟩)

private theorem sparse_summable {w : ℕ → ℂ} (hw : Summable (fun b => ‖w b‖))
    {r : ℕ} (hr : 0 < r) : Summable (fun k => ‖sparse w r k‖) := by
  have hi : Function.Injective (fun b : ℕ => r * b) := fun _ _ => Nat.eq_of_mul_eq_mul_left hr
  apply (hi.summable_iff (fun k hk => by simp [sparse_off w r k hk])).mp
  simpa only [Function.comp_def, sparse_at w hr] using hw

private theorem sparse_series (w : ℕ → ℂ) {r : ℕ} (hr : 0 < r) (t : CircleOne) :
    positiveFrequencySeries (sparse w r) t = positiveFrequencySeries w (r • t) := by
  have hi : Function.Injective (fun b : ℕ => r * b) := fun _ _ => Nat.eq_of_mul_eq_mul_left hr
  unfold positiveFrequencySeries
  rw [← hi.tsum_eq (f := fun k : ℕ => sparse w r k * fourier (k : ℤ) t)
    (Function.support_subset_iff'.mpr fun k hk => by simp [sparse_off w r k hk])]
  apply tsum_congr
  intro b
  rw [sparse_at w hr]
  congr 1
  simp only [fourier_apply, natCast_zsmul, smul_smul, Nat.mul_comm r b]

private theorem sparse_formula {y : ℝ} (hy : 0 < y) {r m : ℕ} (hr : 0 < r) :
    sparse (mangoldtWeight (y/r)) r m =
      if r ∣ m then ((vonMangoldt (m/r) * Real.exp (-(m:ℝ)/y) : ℝ) : ℂ) else 0 := by
  by_cases hd : r ∣ m
  · rcases hd with ⟨b,rfl⟩
    rw [sparse_at _ hr]
    simp only [dvd_mul_right, ite_true, Nat.mul_div_cancel_left _ hr, mangoldtWeight, Nat.cast_mul]
    congr 3; field_simp
  · simp [sparse,hd]

private theorem exp_log_bound {X : ℝ} (hX : 1 ≤ X) (n : ℕ) :
    Real.log n * Real.exp (-(n:ℝ)/X) ≤ (Real.log X+2)*Real.exp (-(n:ℝ)/(2*X)) := by
  have hx : 0 < X := by linarith
  have hlog := Real.log_nonneg hX
  by_cases hn : n=0
  · subst n; simp; linarith
  have hpos : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  let u := (n:ℝ)/(2*X)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have ha := Real.log_le_sub_one_of_pos (div_pos hpos hx)
  rw [Real.log_div hpos.ne' hx.ne'] at ha
  have hΛ : Real.log n ≤ Real.log X + 2*u := by
    have eq : 2*u = (n:ℝ)/X := by dsimp [u]; ring
    rw [eq]; linarith
  have hau : Real.log n ≤ (Real.log X+2)*Real.exp u := by
    have hge : 1 ≤ Real.exp u := Real.one_le_exp hu
    nlinarith [Real.add_one_le_exp u,mul_le_mul_of_nonneg_left hge hlog]
  have harg : -(n:ℝ)/X = -u+-u := by dsimp [u]; ring
  rw [harg,Real.exp_add]
  have heq : -(n:ℝ)/(2*X) = -u := by dsimp [u]; ring
  rw [heq]
  calc
    _ ≤ ((Real.log X+2)*Real.exp u) * (Real.exp (-u)*Real.exp (-u)) :=
      mul_le_mul_of_nonneg_right hau (by positivity)
    _ = _ := by rw [Real.exp_neg]; field_simp

private theorem exp_summable {t : ℝ} (ht : 0<t) :
    Summable (fun n : ℕ => Real.exp (-(n:ℝ)/t)) := by
  simpa only [mul_neg, div_eq_mul_inv, neg_mul] using
    (Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr (inv_pos.mpr ht)))

private theorem geometric_mass {X : ℝ} (hx : 0 < X) :
    (∑' n : ℕ, Real.exp (-(n:ℝ)/X)) ≤ X+1 := by
  let r := Real.exp (-(1/X))
  have hr : 0 < r := Real.exp_pos _
  have hr' : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have ht (n : ℕ) : Real.exp (-(n:ℝ)/X) = r^n := by
    rw [← Real.exp_nat_mul]
    congr 1; ring
  simp_rw [ht]
  rw [tsum_geometric_of_lt_one hr.le hr']
  have E := Real.add_one_le_exp (1/X)
  have hp : 0 < Real.exp (1/X) := Real.exp_pos _
  have hr'' : r ≤ X/(X+1) := by
    rw [show r = (Real.exp (1/X))⁻¹ from Real.exp_neg _]
    rw [← one_div, div_le_div_iff₀ hp (show 0<X+1 by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right E hx.le,div_mul_cancel₀ (1:ℝ) hx.ne']
  apply (inv_le_iff_one_le_mul₀ (sub_pos.mpr hr')).2
  nlinarith [mul_le_mul_of_nonneg_right hr'' (by linarith : 0≤X+1),
    div_mul_cancel₀ X (show X+1 ≠ 0 by linarith)]

theorem aggregate_energy (y : ℝ) (S : Finset ℕ) (a : ℕ → ℝ) (hy : 1 ≤ y)
    (hS : ∀ r ∈ S, 0 < r ∧ (r:ℝ) ≤ y) (ha : ∀ r ∈ S, 0 ≤ a r ∧ a r ≤ 2) :
    (∫ t : CircleOne, ‖∑ r ∈ S, (a r:ℂ) * F (y/r) (r • t)‖^2 ∂haarAddCircle) ≤
      8 * y * (logScale y)^2 := by
  classical
  have hy0 : 0<y := by linarith
  let w := fun (r : ℕ) => sparse (mangoldtWeight (y/r)) r
  let b := fun m => ∑ r ∈ S, (a r : ℂ) * w r m
  have hw (r) (hr : r ∈ S) : Summable (fun m => ‖w r m‖) := by
    have hr0 : (0:ℝ)<r := Nat.cast_pos.mpr (hS r hr).1
    exact sparse_summable (mangoldtWeight_summable ((one_le_div hr0).mpr (hS r hr).2)) (hS r hr).1
  have hb0 (m : ℕ) : ‖b m‖ ≤ 2*(Real.log m * Real.exp (-(m:ℝ)/y)) := by
    by_cases hm : m=0
    · subst m; simp [b,w,sparse,mangoldtWeight]
    have hh (r) (hr : r ∈ S) : ‖(a r:ℂ)*w r m‖ ≤
        (if r ∣ m then vonMangoldt (m/r) else 0) * (2 * Real.exp (-(m:ℝ)/y)) := by
      dsimp only [w]; rw [sparse_formula hy0 (hS r hr).1]
      by_cases hd : r ∣ m
      · simp only [if_pos hd,norm_mul,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonneg (ha r hr).1, abs_of_nonneg vonMangoldt_nonneg,abs_of_pos (Real.exp_pos _)]
        calc
          _ ≤ 2 * (vonMangoldt (m/r) * Real.exp (-(m:ℝ)/y)) :=
            mul_le_mul_of_nonneg_right (ha r hr).2 (mul_nonneg vonMangoldt_nonneg (Real.exp_nonneg _))
          _ = _ := by ring
      · simp [hd]
    have hd : (S.filter (fun r => r ∣ m)) ⊆ m.divisors := fun r hr =>
      Nat.mem_divisors.mpr ⟨(mem_filter.mp hr).2,hm⟩
    have hcoef : (∑ r ∈ S, if r ∣ m then vonMangoldt (m/r) else 0) ≤ Real.log m := by
      rw [← Finset.sum_filter]
      calc
        _ ≤ ∑ r ∈ m.divisors, vonMangoldt (m/r) :=
          sum_le_sum_of_subset_of_nonneg hd (fun _ _ _ => vonMangoldt_nonneg)
        _ = _ := by rw [Nat.sum_div_divisors, vonMangoldt_sum]
    calc
      _ ≤ ∑ r ∈ S, ‖(a r:ℂ)*w r m‖ := norm_sum_le _ _
      _ ≤ _ := Finset.sum_le_sum hh
      _ = _ := (Finset.sum_mul ..).symm
      _ ≤ Real.log m * (2 * Real.exp (-(m:ℝ)/y)) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = _ := by ring
  have hdom (m : ℕ) : ‖b m‖ ≤ (2*logScale y)*Real.exp (-(m:ℝ)/(2*y)) := by
    have hh := mul_le_mul_of_nonneg_left (exp_log_bound hy m) (by norm_num : (0:ℝ)≤2)
    exact (hb0 m).trans (hh.trans_eq (by unfold logScale; ring))
  have hb := ((exp_summable (t:=2*y) (by linarith)).mul_left (2*logScale y)).of_nonneg_of_le
    (fun n => norm_nonneg (b n)) hdom
  have hrep (t : CircleOne) : positiveFrequencySeries b t =
      ∑ r ∈ S, (a r:ℂ)*F (y/r) (r • t) := by
    unfold positiveFrequencySeries
    simp only [b,Finset.sum_mul,mul_assoc]
    rw [Summable.tsum_finsetSum]
    · apply Finset.sum_congr rfl
      intro r hr
      rw [tsum_mul_left]
      exact congrArg ((a r:ℂ)*·) (sparse_series (mangoldtWeight (y/r)) (hS r hr).1 t)
    · intro r hr
      apply Summable.of_norm
      simpa [norm_mul] using (hw r hr).mul_left ‖(a r:ℂ)‖
  simp_rw [← hrep]
  rw [series_energy hb]
  let K := (2*logScale y)^2
  have hsq (m : ℕ) : ‖b m‖^2 ≤ K*Real.exp (-(m:ℝ)/y) := by
    have hh := pow_le_pow_left₀ (norm_nonneg _) (hdom m) 2
    rw [mul_pow,← Real.exp_nat_mul] at hh
    have he : (↑(2:ℕ):ℝ)*(-(m:ℝ)/(2*y)) = -(m:ℝ)/y := by push_cast; ring
    rwa [he] at hh
  have hs := (exp_summable hy0).mul_left K
  calc
    _ ≤ ∑' m : ℕ, K*Real.exp (-(m:ℝ)/y) :=
      (hs.of_nonneg_of_le (fun m => sq_nonneg ‖b m‖) hsq).tsum_le_tsum hsq hs
    _ = _ := tsum_mul_left
    _ ≤ K*(y+1) := mul_le_mul_of_nonneg_left (geometric_mass hy0) (sq_nonneg _)
    _ ≤ _ := by dsimp [K]; nlinarith [mul_nonneg (sub_nonneg.mpr hy) (sq_nonneg (logScale y))]

end
end BalancedRoughEnergy


namespace BalancedWindowAnalytics
open Finset ArithmeticFunction MeasureTheory AddCircle Filter
open GoldbachDensity GoldbachDensityCircle GoldbachSquareRootLog BalancedRoughProof BalancedRoughEnergy
open scoped Topology Classical
noncomputable section

-- Local estimates and the Bessel comparison come from BalancedRoughSmallFactorException.


private theorem one_le_logScale {X : ℝ} (hX : 1 ≤ X) : 1 ≤ logScale X := by
  unfold logScale
  linarith [Real.log_nonneg hX]

private theorem totient_ratio_log {X : ℝ} {q : ℕ} (hX : 1 ≤ X) (hq : 0 < q)
    (hqx : (q : ℝ) ≤ X) : (q : ℝ) / q.totient ≤ 2 * logScale X := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hl₂ : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlx := Real.log_nonneg hX
  have hlog : Real.log q / Real.log 2 ≤ 2 * Real.log X := by
    apply (div_le_iff₀ (by linarith : 0 < Real.log 2)).mpr
    nlinarith only [Real.log_le_log hq0 hqx,
      mul_nonneg hlx (show 0 ≤ Real.log 2 - 1 / 2 by linarith)]
  have hr := Conjectures.Goldbach.DeepThreeQuartersFromFareyError_aux.totient_ratio_le q hq
  unfold logScale
  linarith

private theorem sum_inv_totient_log {Q : ℕ} {X : ℝ} (hX : 1 ≤ X) (hQ : (Q : ℝ) ≤ X) :
    ∑ q ∈ Icc 1 Q, (q.totient : ℝ)⁻¹ ≤ 2 * (logScale X) ^ 2 := by
  have hg := one_le_logScale hX
  have hh : ∑ q ∈ Icc 1 Q, (q : ℝ)⁻¹ ≤ logScale X := by
    have h := harmonic_le_one_add_log Q
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
    by_cases h0 : Q = 0
    · simp [h0, zero_le_one.trans hg]
    · have hq : (0 : ℝ) < Q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      exact h.trans (by unfold logScale; linarith [Real.log_le_log hq hQ])
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, (2 * logScale X) * (q : ℝ)⁻¹ := by
      refine sum_le_sum fun q hq => ?_
      have hq0 := (mem_Icc.mp hq).1
      have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq0
      have hqx := (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans hQ
      rw [← div_eq_mul_inv, le_div_iff₀ hqR]
      simpa only [div_eq_mul_inv, mul_comm] using totient_ratio_log hX hq0 hqx
    _ = (2 * logScale X) * ∑ q ∈ Icc 1 Q, (q : ℝ)⁻¹ := (mul_sum ..).symm
    _ ≤ (2 * logScale X) * logScale X :=
      mul_le_mul_of_nonneg_left hh (mul_nonneg (by norm_num) (zero_le_one.trans hg))
    _ = _ := by ring

private theorem major_model_energy_log {X P : ℝ} {Q : ℕ} (hX : 1 ≤ X) (hp : 0 ≤ P)
    (hq : (Q : ℝ) ≤ X) (hsep : 2 * P * Q < X) :
    (∫ t, ‖arcModel X P Q (majorProfile X) t‖ ^ 2 ∂haarAddCircle) ≤
      (2 * Real.pi) * X * (logScale X) ^ 2 := by
  have hX0 := zero_lt_one.trans_le hX
  rw [arcModel_energy X P Q _ (majorProfile_continuous hX0) hX0 hp hsep, sum_arcIndices]
  apply le_trans (b := ∑ q ∈ Icc 1 Q, (Real.pi * X) * (q.totient : ℝ)⁻¹)
  · apply sum_le_sum
    intro q hq
    have hq0 : 0 < q := (mem_Icc.mp hq).1
    have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq0)
    have hcard : ((range q).filter (fun a => a.Coprime q)).card = q.totient := by
      simpa only [Nat.coprime_comm] using (Nat.totient_eq_card_coprime q).symm
    simp only [sum_const, nsmul_eq_mul, hcard]
    have h := majorProfile_interval_energy hX0 hq0 (h := arcWidth X P q)
      (div_nonneg hp (mul_nonneg (Nat.cast_nonneg _) hX0.le))
    apply (mul_le_mul_of_nonneg_left h hφ.le).trans_eq
    field_simp
  · rw [← mul_sum]
    calc
      _ ≤ (Real.pi * X) * (2 * (logScale X) ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_inv_totient_log hX hq) (by positivity)
      _ = _ := by ring

private theorem uniform_error {C y : ℝ} (hC : LocalBound C) (hy : 256 ≤ y)
    (t : CircleOne) :
    ‖F y t - V y (cut y) t‖ ≤ (C+4) * y^(3/4:ℝ) * logScale y := by
  obtain ⟨hq,hqm,hsep,hdir,hwidth,hsize,_⟩ := cut_facts hy
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hlog := one_le_logScale hy1
  have hs : Real.sqrt y ≤ y := Real.sqrt_le_self_iff.mpr (Or.inr hy1)
  have h := global_error_of_rational_approximations (F y) (majorProfile y)
    hy0 (Nat.cast_nonneg _) hsep (hq.trans_le hqm) hqm hdir hwidth
    (show 0 ≤ 4 * y^(3/4:ℝ) * logScale y by positivity)
    (A := C*y^(3/4:ℝ)*logScale y)
    (fun i hi b hb => by
      obtain ⟨hip,him,_,hcop⟩ := mem_majorArcIndices.mp hi
      exact hC y i b hy hip hcop ((Nat.cast_le.mpr him).trans
        (Nat.floor_le (Real.sqrt_nonneg _))) hb)
    (fun i hi b _ hminor => by
      obtain ⟨hip,him,_,_⟩ := mem_majorArcIndices.mp hi
      have hiy := ((Nat.cast_le.mpr him).trans (Nat.floor_le (Real.sqrt_nonneg y))).trans hs
      exact (minor_profile_le_ratio hy0 hip hq hminor).trans
        ((mul_le_mul (totient_ratio_log hy1 hip hiy) hsize (by positivity) (by positivity)).trans_eq
          (by ring))) t
  exact h.trans_eq (by ring)

private theorem local_shift_error {C y : ℝ} (hC : LocalBound C) (hc : 0 < C)
    (hy : 65536 ≤ y) {r : ℕ} (hr : 0 < r) (hrs : (r:ℝ) ≤ Real.sqrt y)
    (hcq : r = 1 ∨ r.Prime ∧ cut y < r) (t : CircleOne) (hV : V y (cut y) t ≠ 0) :
    ‖F (y/r) (r • t) - (r:ℂ)⁻¹ * V y (cut y) t‖ ≤
      C * (y/r)^(3/4:ℝ) * logScale y := by
  have hy0 : 0 < y := by linarith
  have hr0 : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hs : 256 ≤ Real.sqrt y := (Real.le_sqrt (by norm_num) hy0.le).mpr (by linarith)
  have hsy : Real.sqrt y ≤ y/r := by
    apply (le_div_iff₀ hr0).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hrs (Real.sqrt_nonneg y),Real.sq_sqrt hy0.le]
  have hyr := hs.trans hsy
  obtain ⟨_,_,hsep,_,_,_,_⟩ := cut_facts (by linarith : 256 ≤ y)
  obtain ⟨i,hi,hm⟩ : ∃ i ∈ majorArcIndices (cut y),
      |arcCoordinate i t| ≤ arcWidth y (cut y) i.1 := by
    by_contra! h
    exact hV (arcModel_eq_zero_of_not_mem (majorProfile y) t h)
  obtain ⟨hi0,hiQ,_,hic⟩ := mem_majorArcIndices.mp hi
  have hic' : (r*i.2).Coprime i.1 := by
    rcases hcq with rfl | ⟨hpri,hlt⟩
    · simpa only [one_mul] using hic
    · exact Nat.Coprime.mul_left ((hpri.coprime_iff_not_dvd).mpr
        (fun hd => (Nat.not_le_of_gt (hiQ.trans_lt hlt)) (Nat.le_of_dvd hi0 hd))) hic
  let b := arcCoordinate i t
  have hQs := (cut_le_root (y := y)).trans (Real.sqrt_le_sqrt hsy)
  have hiR : 0 < (i.1:ℝ) := Nat.cast_pos.mpr hi0
  have hb : |(r:ℝ)*b| ≤ (2 / Real.sqrt (y/r))/i.1 := by
    rw [abs_mul, abs_of_pos hr0]
    calc
      _ ≤ (r:ℝ) * ((cut y:ℝ)/(i.1*y)) := mul_le_mul_of_nonneg_left hm hr0.le
      _ = ((cut y:ℝ)/(y/r))/i.1 := by field_simp
      _ ≤ (Real.sqrt (y/r)/(y/r))/i.1 := by gcongr
      _ = (1/Real.sqrt (y/r))/i.1 := by rw [Real.sqrt_div_self', one_div]
      _ ≤ _ := by gcongr; norm_num
  have hh := hC (y/r) (i.1, r*i.2) (r*b) hyr hi0 hic'
    ((Nat.cast_le.mpr hiQ).trans hQs) hb
  rw [circle_dilate (lift_arcCoordinate i t) r, model_shift (b := b) hr] at hh
  rw [V, arcModel_eq_of_mem (majorProfile y) hy0 (Nat.cast_nonneg _) hsep t hi hm]
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add_left (Real.log_le_log (by positivity) (div_le_self hy0.le hr1)) 2

private theorem mixed_bessel (E : Finset ℕ) (f g v : CircleOne → ℂ) (c : ℂ) {A B : ℝ}
    (hf : MemLp f 2 haarAddCircle) (hg : MemLp g 2 haarAddCircle)
    (hv : MemLp v 2 haarAddCircle) (hA : ∀ t, ‖f t - v t‖ ≤ A)
    (hB : ∀ t, v t ≠ 0 → ‖g t - c * v t‖ ≤ B) :
    ∑ n ∈ E, ‖fourierCoeff (fun t => f t * g t) (n:ℤ) -
      c * fourierCoeff (fun t => (v t)^2) (n:ℤ)‖^2 ≤
      2 * (A^2 * (∫ t, ‖g t‖^2 ∂haarAddCircle) +
        B^2 * (∫ t, ‖v t‖^2 ∂haarAddCircle)) := by
  let d := fun t => (f t - v t) * g t
  let e := fun t => (g t - c * v t) * v t
  have hd (t) : ‖d t‖ ≤ A * ‖g t‖ := by
    rw [show d t = _ from rfl, norm_mul]
    exact mul_le_mul_of_nonneg_right (hA t) (norm_nonneg _)
  have he (t) : ‖e t‖ ≤ B * ‖v t‖ := by
    by_cases ht : v t = 0
    · simp [e, ht]
    · rw [show e t = _ from rfl, norm_mul]
      exact mul_le_mul_of_nonneg_right (hB t ht) (norm_nonneg _)
  have hd' : MemLp d 2 haarAddCircle := hg.of_le_mul
    ((hf.aestronglyMeasurable.sub hv.aestronglyMeasurable).mul hg.aestronglyMeasurable)
    (Eventually.of_forall hd)
  have he' : MemLp e 2 haarAddCircle := hv.of_le_mul
    ((hg.aestronglyMeasurable.sub (hv.aestronglyMeasurable.const_mul c)).mul hv.aestronglyMeasurable)
    (Eventually.of_forall he)
  have hde := hd'.add he'
  have hfg : Integrable (fun t => f t * g t) haarAddCircle :=
    memLp_one_iff_integrable.mp (hf.fun_mul hg)
  have hvv : Integrable (fun t => (v t)^2) haarAddCircle := by
    simpa only [pow_two] using (memLp_one_iff_integrable.mp (hv.fun_mul hv))
  have hcoeff (n : ℤ) : fourierCoeff (d + e) n =
      fourierCoeff (fun t => f t * g t) n - c * fourierCoeff (fun t => (v t)^2) n := by
    rw [← fourierCoeff.const_mul]
    have hh : d + e = fun t => f t*g t - c*(v t)^2 := by
      funext t; simp only [Pi.add_apply,d,e]; ring
    rw [hh]
    simp only [fourierCoeff,smul_sub]
    exact integral_sub (hfg.fourier_smul _) ((hvv.const_mul c).fourier_smul _)
  simp_rw [← hcoeff]
  apply (nat_fourier_bessel E _ hde).trans
  have hgg := hg.norm.integrable_sq
  have hvv' := hv.norm.integrable_sq
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hgg.const_mul (A^2)) (hvv'.const_mul (B^2)), ← integral_const_mul]
  apply integral_mono hde.norm.integrable_sq (((hgg.const_mul _).add (hvv'.const_mul _)).const_mul _)
  intro t
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (d t) (e t)) 2
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (hd t) 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (he t) 2
  change ‖d t + e t‖^2 ≤ 2 * (A^2 * ‖g t‖^2 + B^2 * ‖v t‖^2)
  nlinarith only [h,h₁,h₂,sq_nonneg (‖d t‖ - ‖e t‖)]

private theorem size_R {X : ℕ} (hx : (1:ℝ) ≤ X) :
    (R X : ℝ) ≤ (X:ℝ)^beta ∧ (R X:ℝ) ≤ Real.sqrt (Y X) ∧ (R X:ℝ) ≤ X := by
  have hR := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg X) beta)
  refine ⟨hR,?_,?_⟩
  · apply hR.trans
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le hx (by norm_num [beta] : beta ≤ 1/2)).trans
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by dsimp [Y]; linarith) (by norm_num))
  · exact hR.trans ((Real.rpow_le_rpow_of_exponent_le hx (by norm_num [beta] : beta ≤ 1)).trans_eq
      (Real.rpow_one _))

private theorem harmonic_mods {X : ℕ} (hX : 0 < X) :
    ∑ r ∈ mods X, (r:ℝ)⁻¹ ≤ 1 + Real.log X := by
  have hR := (mem_Icc.mp (mem_filter.mp (one_mem_mods hX)).1).2
  have hh := harmonic_le_one_add_log (R X)
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at hh
  have hle := (size_R (by exact_mod_cast hX : (1:ℝ) ≤ X)).2.2
  have hpos : 0 < (R X:ℝ) := Nat.cast_pos.mpr hR
  apply (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans
  exact hh.trans (add_le_add_right (Real.log_le_log hpos hle) 1)

-- Finite positive combinations of the shifted prime sum retain their Fourier coefficients.
private theorem aggregate_coefficient {y : ℝ} (S : Finset ℕ) (a : ℕ → ℝ)
    (hy : 1 ≤ y) (hS : ∀ r ∈ S, 0 < r ∧ 1 ≤ y / r) (n : ℕ) :
    fourierCoeff (fun t : CircleOne => F y t *
      (∑ r ∈ S, (a r : ℂ) * F (y/r) (r • t))) (n:ℤ) =
      ↑(Real.exp (-(n:ℝ)/y) * ∑ r ∈ S, a r*T r n) := by
  let f := fun (r:ℕ) (t:CircleOne) => (a r : ℂ) * (F y t * F (y/r) (r • t))
  have hf (r:ℕ) (hr:r ∈ S) : Continuous (f r) := continuous_const.mul
    ((series_continuous (mangoldtWeight_summable hy)).mul
      ((series_continuous (mangoldtWeight_summable (hS r hr).2)).comp (continuous_id.nsmul r)))
  have eqf : (fun t : CircleOne => F y t *
      (∑ r ∈ S, (a r : ℂ) * F (y/r) (r • t))) = ∑ r ∈ S, f r := by
    funext t
    simp only [Finset.sum_apply, mul_sum, f]
    apply sum_congr rfl
    intro r hr
    ring
  rw [eqf, fourierCoeff.sum S f (fun r hr =>
    (hf r hr).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    Finset.sum_apply, mul_sum]
  push_cast
  apply sum_congr rfl
  intro r hr
  dsimp only [f]
  rw [fourierCoeff.const_mul, shifted_coefficient hy (hS r hr).1 (hS r hr).2]
  push_cast
  ring

private theorem aggregate_scaled {X : ℕ} (hX : 65536 ≤ X)
    (S : Finset ℕ) (hS : S ⊆ mods X) (a : ℕ → ℝ) (ha : ∀ r ∈ S, 0 ≤ a r ∧ a r ≤ 2)
    {C : ℝ} (hC : 0 < C) (hlocal : LocalBound C) :
    let y := Y X
    let L := logScale y
    let B := 2*C*y^(3/4:ℝ)*(X:ℝ)^(beta/4)*(1+Real.log X)*L
    (∑ n ∈ win X, |∑ r ∈ S, a r*(T r n-model y n/r)|^2) ≤
      Real.exp 1 ^ 2 * (2 * (((C+4)*y^(3/4:ℝ)*L)^2 * (8*y*L^2) +
        B^2 * ((2*Real.pi)*y*L^2))) := by
  let y := Y X
  let L := logScale y
  let B := 2*C*y^(3/4:ℝ)*(X:ℝ)^(beta/4)*(1+Real.log X)*L
  let g := fun t : CircleOne => ∑ r ∈ S, (a r:ℂ) * F (y/r) (r • t)
  let c : ℝ := ∑ r ∈ S, a r/r
  have hx : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hxp : 0 < (X:ℝ) := by linarith
  have hy : 65536 ≤ y := by dsimp [y,Y]; have := (show (65536:ℝ) ≤ X by exact_mod_cast hX); linarith
  have hy1 : 1 ≤ y := by linarith
  have hyp : 0 < y := by linarith
  have hL : 0 ≤ L := (show 1 ≤ L from one_le_logScale hy1).trans' zero_le_one
  have hR := size_R hx
  have hrange (r:ℕ) (hr:r ∈ S) : 0 < r ∧ (r:ℝ) ≤ Real.sqrt y ∧
      (r = 1 ∨ r.Prime ∧ cut y < r) := by
    obtain ⟨hI,hq⟩ := mem_filter.mp (hS hr)
    obtain ⟨h1,h2⟩ := mem_Icc.mp hI
    exact ⟨h1,(Nat.cast_le.mpr h2).trans hR.2.1,hq⟩
  have hyr (r:ℕ) (hr:r ∈ S) : (r:ℝ) ≤ y :=
    (hrange r hr).2.1.trans (Real.sqrt_le_self_iff.mpr (Or.inr hy1))
  have hydiv (r:ℕ) (hr:r ∈ S) : 1 ≤ y/r :=
    (le_div_iff₀ (Nat.cast_pos.mpr (hrange r hr).1)).mpr (by simpa using hyr r hr)
  have hF := series_continuous (mangoldtWeight_summable hy1)
  have hg : Continuous g := continuous_finsetSum S fun r hr => continuous_const.mul
    ((series_continuous (mangoldtWeight_summable (hydiv r hr))).comp (continuous_id.nsmul r))
  have heg := aggregate_energy y S a hy1 (fun r hr => ⟨(hrange r hr).1,hyr r hr⟩) ha
  change (∫ t, ‖g t‖^2 ∂haarAddCircle) ≤ 8*y*L^2 at heg
  obtain ⟨_,hqm,hsep,_,_,_,_⟩ := cut_facts (by linarith : 256 ≤ y)
  have hqy := ((Nat.cast_le.mpr hqm).trans (Nat.floor_le (Real.sqrt_nonneg y))).trans
    (Real.sqrt_le_self_iff.mpr (Or.inr hy1))
  have hev := major_model_energy_log hy1 (Nat.cast_nonneg (cut y)) hqy hsep
  have hB (t : CircleOne) (ht : V y (cut y) t ≠ 0) :
      ‖g t - (c:ℂ)*V y (cut y) t‖ ≤ B := by
    have heq : g t - (c:ℂ)*V y (cut y) t =
        ∑ r ∈ S, (a r:ℂ)*(F (y/r) (r • t) - (r:ℂ)⁻¹*V y (cut y) t) := by
      dsimp [g,c]; push_cast
      simp only [sum_mul, ←sum_sub_distrib]
      apply sum_congr rfl
      intro r hr
      ring
    rw [heq]
    have ht (r:ℕ) (hr:r ∈ S) : (y/r)^(3/4:ℝ) ≤ y^(3/4:ℝ) * (X:ℝ)^(beta/4) * (r:ℝ)⁻¹ := by
      have hrp : 0 < (r:ℝ) := Nat.cast_pos.mpr (hrange r hr).1
      have hrr := (Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp (hS hr)).1).2).trans hR.1
      have hq := Real.rpow_le_rpow hrp.le hrr (by norm_num : (0:ℝ) ≤ 1/4)
      rw [← Real.rpow_mul hxp.le, show beta*(1/4:ℝ) = beta/4 by ring] at hq
      rw [Real.div_rpow hyp.le hrp.le, ←div_eq_mul_inv]
      apply (div_le_div_iff₀ (Real.rpow_pos_of_pos hrp _) hrp).mpr
      calc
        y^(3/4:ℝ)*r = (y^(3/4:ℝ)*(r:ℝ)^(1/4:ℝ))*(r:ℝ)^(3/4:ℝ) := by
          rw [mul_assoc,← Real.rpow_add hrp]; norm_num
        _ ≤ _ := by gcongr
    have hsum : ∑ r ∈ S, (r:ℝ)⁻¹ ≤ 1+Real.log X :=
      (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity)).trans
        (harmonic_mods (by omega))
    calc
      _ ≤ ∑ r ∈ S, ‖(a r:ℂ)*(F (y/r) (r • t) - (r:ℂ)⁻¹*V y (cut y) t)‖ := norm_sum_le ..
      _ ≤ ∑ r ∈ S, (2*C*y^(3/4:ℝ)*(X:ℝ)^(beta/4)*L) * (r:ℝ)⁻¹ := by
        apply sum_le_sum; intro r hr
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha r hr).1]
        have hh := local_shift_error hlocal hC hy (hrange r hr).1 (hrange r hr).2.1
          (hrange r hr).2.2 t ‹V y (cut y) t ≠ 0›
        calc
          _ ≤ 2 * (C*(y/r)^(3/4:ℝ)*L) :=
            mul_le_mul (ha r hr).2 hh (norm_nonneg _) (by norm_num)
          _ ≤ 2 * (C*(y^(3/4:ℝ)*(X:ℝ)^(beta/4)*(r:ℝ)⁻¹)*L) := by gcongr; exact ht r hr
          _ = _ := by ring
      _ ≤ B := by
        rw [←mul_sum]
        calc
          _ ≤ (2*C*y^(3/4:ℝ)*(X:ℝ)^(beta/4)*L)*(1+Real.log X) := by gcongr
          _ = B := by dsimp [B]; ring
  have hm := mixed_bessel (win X) (F y) g (V y (cut y)) (c:ℂ)
    (hF.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hg.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (arcModel_memLp y (cut y) (cut y) _ (majorProfile_continuous hyp) 2)
    (uniform_error hlocal (by linarith : 256 ≤ y)) hB
  let e := fun n : ℕ => fourierCoeff (fun t : CircleOne => F y t * g t) (n:ℤ) -
    (c:ℂ) * fourierCoeff (fun t => (V y (cut y) t)^2) (n:ℤ)
  have hpoint (n:ℕ) (hn:n ∈ win X) :
      |∑ r ∈ S, a r*(T r n-model y n/r)| ≤ Real.exp 1 * ‖e n‖ := by
    have hfc := aggregate_coefficient S a hy1 (fun r hr => ⟨(hrange r hr).1,hydiv r hr⟩) n
    have hform : (e n).re = Real.exp (-(n:ℝ)/y) * (∑ r ∈ S, a r*T r n) -
          c * (majorArcCoefficient y (cut y) n).re := by
      simp only [e,g,hfc,Complex.ofReal_re,Complex.sub_re,Complex.re_ofReal_mul,
        arcModel_coeff_eq_majorArcCoefficient (cut y) n hyp hsep (majorProfile_continuous hyp)]
    have hcancel : Real.exp ((n:ℝ)/y) * Real.exp (-(n:ℝ)/y) = 1 := by
      rw [← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero]
    have hsum : (∑ r ∈ S, a r*(T r n-model y n/r)) =
        (∑ r ∈ S, a r*T r n) - c*model y n := by
      dsimp [c]; rw [sum_mul,←sum_sub_distrib]
      apply sum_congr rfl; intro r hr; ring
    have heq : (∑ r ∈ S, a r*(T r n-model y n/r)) = Real.exp ((n:ℝ)/y) * (e n).re := by
      rw [hsum,hform,model]
      linear_combination -(∑ r ∈ S, a r*T r n)*hcancel
    rw [heq,abs_mul,abs_of_pos (Real.exp_pos _)]
    have hny : (n:ℝ) ≤ y := by dsimp [y,Y]; exact_mod_cast (mem_Ioc.mp hn).2
    exact mul_le_mul (Real.exp_le_exp.mpr ((div_le_one hyp).mpr hny))
      (Complex.abs_re_le_norm _) (abs_nonneg _) (Real.exp_pos _).le
  have hfin : (∑ n ∈ win X, |∑ r ∈ S, a r*(T r n-model y n/r)|^2) ≤
      Real.exp 1 ^ 2 * ∑ n ∈ win X, ‖e n‖^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro n hn
    simpa only [mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (hpoint n hn) 2
  apply hfin.trans ((mul_le_mul_of_nonneg_left hm (sq_nonneg _)).trans ?_)
  gcongr

private theorem aggregate_growth {C : ℝ} (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop,
    let y := Y X
    let L := logScale y
    let B := 2*C*y^(3/4:ℝ)*(X:ℝ)^(beta/4)*(1+Real.log X)*L
    Real.exp 1 ^ 2 * (2 * (((C+4)*y^(3/4:ℝ)*L)^2 * (8*y*L^2) +
        B^2 * ((2*Real.pi)*y*L^2))) ≤ K*(X:ℝ)^(11/4-(27/50000:ℝ)/4) := by
  let K := Real.exp 1 ^ 2 * 2 * (8*(C+4)^2 + 32*C^2*Real.pi) * (2:ℝ)^(5/2:ℝ) * 4^4
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  have hc := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_ge_atTop (2:ℕ),
    hc.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1),
    hc.eventually (log_power_small 6 (b := (27/50000:ℝ)/4) (d := 1) (by norm_num) (by norm_num))]
    with X hX hl hlog
  change 1 ≤ Real.log (X:ℝ) at hl
  change (Real.log (X:ℝ))^6 ≤ 1*(X:ℝ)^((27/50000:ℝ)/4) at hlog
  rw [one_mul] at hlog
  let x : ℝ := X
  let l := Real.log x
  let L := logScale (2*x)
  have hx : (1:ℝ) ≤ x := by dsimp [x]; exact_mod_cast (show 1 ≤ X by omega)
  have hxp : 0 < x := by linarith
  have hy : 0 < 2*x := by positivity
  have hl' : 1 ≤ l := hl
  have hl0 : 0 ≤ L := (one_le_logScale (show 1 ≤ 2*x by linarith)).trans' zero_le_one
  have hL : L ≤ 4*l := by
    dsimp [L,logScale,l]
    rw [Real.log_mul (by norm_num) hxp.ne']
    dsimp [l] at hl'
    linarith [Real.log_two_lt_d9]
  have hyM : ((2*x)^(3/4:ℝ))^2*(2*x) = (2*x)^(5/2:ℝ) := by
    rw [←Real.rpow_mul_natCast hy.le, ←Real.rpow_add_one hy.ne']
    norm_num
  have hM : ((2*x)^(3/4:ℝ))^2*(2*x)*L^4 ≤
      (2:ℝ)^(5/2:ℝ)*x^(5/2:ℝ)*4^4*l^4 := by
    rw [hyM,Real.mul_rpow (by norm_num) hxp.le]
    have hh := pow_le_pow_left₀ hl0 hL 4
    calc
      _ ≤ ((2:ℝ)^(5/2:ℝ)*x^(5/2:ℝ))*(4*l)^4 := by gcongr
      _ = _ := by ring
  have hH : (1+l)^2 ≤ 4*l^2 := by
    have hh := pow_le_pow_left₀ (by linarith : 0 ≤ 1+l)
      (show 1+l≤2*l by linarith) 2
    nlinarith only [hh]
  have hq : (x^(beta/4))^2=x^(beta/2) := by
    rw [←Real.rpow_mul_natCast hxp.le]; congr 1; norm_num [beta]
  have hq1 : 1 ≤ x^(beta/2) := Real.one_le_rpow hx (by norm_num [beta])
  have hpow : x^(5/2:ℝ)*x^(beta/2)*x^((27/50000:ℝ)/4) =
      x^(11/4-(27/50000:ℝ)/4) := by
    rw [←Real.rpow_add hxp,←Real.rpow_add hxp]
    norm_num [beta]
  let v := (2:ℝ)^(5/2:ℝ)*x^(5/2:ℝ)*4^4
  let u := ((2*x)^(3/4:ℝ))^2*(2*x)*L^4
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hM' : u ≤ v*l^4 := hM
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hsmall : u ≤ v*l^6*x^(beta/2) := by
    calc
      u ≤ v*l^4 := hM'
      _ ≤ v*l^6 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl' (by decide : 4≤6)) hv
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hq1
  have hlarge : u*(1+l)^2 ≤ 4*(v*l^6) := by
    apply (mul_le_mul hM' hH (sq_nonneg _) (mul_nonneg hv (by positivity))).trans_eq
    ring
  change Real.exp 1 ^ 2 * (2 * (((C+4)*(2*x)^(3/4:ℝ)*L)^2 * (8*(2*x)*L^2) +
       (2*C*(2*x)^(3/4:ℝ)*x^(beta/4)*(1+l)*L)^2 * ((2*Real.pi)*(2*x)*L^2))) ≤ _
  calc
    _ = Real.exp 1 ^ 2 * 2 * (8*(C+4)^2*u +
          8*C^2*Real.pi*(x^(beta/4))^2*(u*(1+l)^2)) := by dsimp [u]; ring
    _ ≤ Real.exp 1 ^ 2 * 2 * (8*(C+4)^2*(v*l^6*x^(beta/2)) +
          8*C^2*Real.pi*x^(beta/2)*(4*(v*l^6))) := by rw [hq]; gcongr
    _ = K * (x^(5/2:ℝ)*x^(beta/2)*l^6) := by dsimp [v,K]; ring
    _ ≤ K * (x^(5/2:ℝ)*x^(beta/2)*x^((27/50000:ℝ)/4)) := by
      have hK : 0 ≤ K := by dsimp [K]; positivity
      gcongr
    _ = _ := by rw [hpow]

theorem aggregate_mean_square :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ (S : Finset ℕ), S ⊆ mods X →
      ∀ a : ℕ → ℝ, (∀ r ∈ S, 0 ≤ a r ∧ a r ≤ 2) →
      (∑ n ∈ win X, |∑ r ∈ S, a r*(T r n-model (Y X) n/r)|^2) ≤
        C*(X:ℝ)^(11/4-(27/50000:ℝ)/4) := by
  obtain ⟨C,hC,hloc⟩ := has_local_bound
  obtain ⟨K,hK,hg⟩ := aggregate_growth hC
  refine ⟨K,hK,?_⟩
  filter_upwards [hg,eventually_ge_atTop (65536:ℕ)] with X hx hX
  intro S hS a ha
  exact (aggregate_scaled hX S hS a ha hC hloc).trans hx


end
end BalancedWindowAnalytics

namespace BalancedRoughCenter
open Finset ArithmeticFunction MeasureTheory AddCircle Filter BalancedRoughProof
open scoped Topology Classical
noncomputable section

-- The finite endpoint and semiprime comparisons follow BalancedRoughSmallFactorException.
private def edges (n : ℕ) : Finset ℕ :=
  let e := range (⌊(n:ℝ)^(1-eps)⌋₊ + 1)
  e ∪ e.image (fun k => n-k)

private theorem edge_estimate : ∀ᶠ n : ℕ in atTop,
    ((edges n).card:ℝ)*(Real.log n)^2 ≤ eps*n := by
  filter_upwards [eventually_ge_atTop (1:ℕ),tendsto_natCast_atTop_atTop.eventually
    (log_power_small 2 (b := eps) (d := eps/4) (by norm_num) (by norm_num))] with n hn hs
  let m := ⌊(n:ℝ)^(1-eps)⌋₊
  have hcard : (edges n).card ≤ (m+1)+(m+1) :=
    (card_union_le ..).trans (Nat.add_le_add (card_range _).le
      (card_image_le.trans (card_range _).le))
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hm : (m:ℝ) ≤ (n:ℝ)^(1-eps) := Nat.floor_le (by positivity)
  have hge := Real.one_le_rpow h1 (by norm_num : 0 ≤ 1-eps)
  have hc : ((edges n).card:ℝ) ≤ 4*(n:ℝ)^(1-eps) := by
    have hh : ((edges n).card:ℝ) ≤ ((m:ℝ)+1)+((m:ℝ)+1) := by exact_mod_cast hcard
    linarith
  change Real.log (n:ℝ)^2 ≤ eps/4*(n:ℝ)^eps at hs
  apply (mul_le_mul hc hs (sq_nonneg _) (by positivity)).trans_eq
  have hprod : (n:ℝ)^(1-eps)*(n:ℝ)^eps = n := by rw [← Real.rpow_add hp]; simp
  linear_combination eps * hprod

private theorem away_edges {p n : ℕ} (hp : p ≤ n) (hc : p ∉ edges n) :
    (n:ℝ)^(1-eps) < p ∧ (n:ℝ)^(1-eps) < ((n-p:ℕ):ℝ) := by
  constructor
  · by_contra! h
    exact hc (mem_union_left _ (mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor h))))
  · by_contra! h
    exact hc (mem_union_right _ (mem_image.mpr ⟨n-p,
      mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor h)),by omega⟩))

private def coeff (n r p : ℕ) : ℝ :=
  if r ∣ n-p then vonMangoldt p * vonMangoldt ((n-p)/r) else 0

private theorem coeff_nonneg (n r p : ℕ) : 0 ≤ coeff n r p := by
  unfold coeff
  split_ifs
  · exact mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
  · exact le_rfl

private def ratio (n r : ℕ) := Real.log n / Real.log ((n:ℝ)/r)

private theorem ratio_bounds {n r : ℕ} (hn : 1 < n) (hr : r ∈ primeBand n lo beta) :
    (1/2)*Real.log n ≤ Real.log ((n:ℝ)/r) ∧ 0 ≤ ratio n r ∧ ratio n r ≤ 2 := by
  have h1 : (1:ℝ) < n := by exact_mod_cast hn
  have hp : 0 < (r:ℝ) := Nat.cast_pos.mpr (mem_filter.mp hr).2.pos
  have hrn := (Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp hr).1).2).trans
    (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) beta))
  have hl := Real.log_le_log hp hrn
  rw [Real.log_rpow (by linarith : 0 < (n:ℝ))] at hl
  have hlog := Real.log_pos h1
  have hv : (1/2)*Real.log n ≤ Real.log ((n:ℝ)/r) := by
    rw [Real.log_div (by linarith) hp.ne']
    linarith only [hl.trans (mul_le_mul_of_nonneg_right exp_ranges.2.2.2 hlog.le)]
  have hd : 0 < Real.log ((n:ℝ)/r) := by linarith
  exact ⟨hv,div_nonneg hlog.le hd.le,(div_le_iff₀ hd).mpr (by linarith)⟩

private theorem cutoff_below : ∀ᶠ n : ℕ in atTop,
    ∀ X : ℕ, X ≤ n → (cut (Y X):ℝ) ≤ (n:ℝ)^lo := by
  have h := (tendsto_rpow_atTop (sub_pos.mpr exp_ranges.1)).eventually_ge_atTop
    ((2:ℝ)^(1/4:ℝ))
  filter_upwards [eventually_ge_atTop (2:ℕ),tendsto_natCast_atTop_atTop.eventually h] with n hn hs
  intro X hX
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  apply cut_le_root.trans
  rw [root_eq_fourth (by dsimp [Y]; positivity)]
  calc
    _ ≤ (2*(n:ℝ))^(1/4:ℝ) := by
      apply Real.rpow_le_rpow (by dsimp [Y]; positivity) _ (by norm_num)
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hX) (by norm_num)
    _ = (2:ℝ)^(1/4:ℝ)*(n:ℝ)^(1/4:ℝ) := Real.mul_rpow (by norm_num) hp.le
    _ ≤ (n:ℝ)^(lo-1/4)*(n:ℝ)^(1/4:ℝ) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by rw [← Real.rpow_add hp]; congr 1; ring

private theorem bulk_member {X n p r : ℕ} (hn : 1 < n) (hX : X ≤ n)
    (hcut : (cut (Y X):ℝ) ≤ (n:ℝ)^lo) (he : (n:ℝ)^(1-eps) < ((n-p:ℕ):ℝ))
    (hr : r.Prime) (hrough : ((n-p:ℕ):ℝ)^eta ≤ r) (hR : r ≤ R X) :
    r ∈ primeBand n lo beta ∩ mods X := by
  have hn1 : (1:ℝ) < n := by exact_mod_cast hn
  have hη : 0 < eta := by unfold eta; positivity
  have hee : lo < (1-eps)*eta := by
    unfold lo
    nlinarith only [mul_pos (by norm_num : 0 < eps) hη]
  have hlow : (n:ℝ)^lo < r := calc
    _ < (n:ℝ)^((1-eps)*eta) := Real.rpow_lt_rpow_of_exponent_lt hn1 hee
    _ = ((n:ℝ)^(1-eps))^eta := Real.rpow_mul (Nat.cast_nonneg _) _ _
    _ ≤ ((n-p:ℕ):ℝ)^eta := Real.rpow_le_rpow (by positivity) he.le hη.le
    _ ≤ _ := hrough
  have hhigh : (r:ℝ) ≤ (n:ℝ)^beta := (Nat.cast_le.mpr hR).trans
    ((Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg X) beta)).trans
      (Real.rpow_le_rpow (Nat.cast_nonneg X) (Nat.cast_le.mpr hX) (by norm_num [beta])))
  have hfloor : ⌊(n:ℝ)^lo⌋₊ < r := by
    exact_mod_cast (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) lo)).trans_lt hlow
  have hcr : cut (Y X) < r := by exact_mod_cast hcut.trans_lt hlow
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hfloor,Nat.le_floor hhigh⟩,hr⟩,
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hr.one_le,hR⟩,Or.inr ⟨hr,hcr⟩⟩⟩

private theorem bulk_weight {n p r q : ℕ} (hn : 1 < n) (hp : p.Prime) (hr : r.Prime)
    (hq : q.Prime) (hm : r*q = n-p) (hb : r ∈ primeBand n lo beta)
    (hp' : (n:ℝ)^(1-eps) < p) (hm' : (n:ℝ)^(1-eps) < ((n-p:ℕ):ℝ)) :
    (1-3*eps)*(Real.log n)^2 ≤ ratio n r * coeff n r p := by
  have hn1 : (1:ℝ) < n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hr0 := (Nat.cast_pos.mpr hr.pos : (0:ℝ)<r)
  have hq0 := (Nat.cast_pos.mpr hq.pos : (0:ℝ)<q)
  let L := Real.log n
  let D := Real.log ((n:ℝ)/r)
  have hL : 0 < L := Real.log_pos hn1
  have hLD : (1/2)*L ≤ D := (ratio_bounds hn hb).1
  have hD : 0 < D := by linarith
  have hD' : D = L - Real.log r := Real.log_div hn0.ne' hr0.ne'
  have hpl := Real.log_le_log (Real.rpow_pos_of_pos hn0 _) hp'.le
  rw [Real.log_rpow hn0] at hpl
  have hql := Real.log_le_log (Real.rpow_pos_of_pos hn0 _) hm'.le
  rw [Real.log_rpow hn0,← hm,Nat.cast_mul,Real.log_mul hr0.ne' hq0.ne'] at hql
  have hq' : (1-2*eps)*D ≤ Real.log q := by
    change (1-eps)*L ≤ _ at hql
    linear_combination hql + 2*eps*hLD + hD'
  have hp0 : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
  have hprod := mul_le_mul hpl hq' (mul_nonneg (by norm_num : 0 ≤ 1-2*eps) hD.le) hp0
  have hwt : (1-3*eps)*L*D ≤ Real.log p * Real.log q := by
    apply le_trans _ hprod
    have he : 1-3*eps ≤ (1-eps)*(1-2*eps) := by norm_num [eps]
    change (1-3*eps)*L*D ≤ ((1-eps)*L)*((1-2*eps)*D)
    linear_combination D*(L*he)
  have hd : r ∣ n-p := ⟨q,hm.symm⟩
  rw [coeff,ite_eq_left hd,← hm,Nat.mul_div_cancel_left _ hr.pos,
    vonMangoldt_apply_prime hp,vonMangoldt_apply_prime hq]
  change (1-3*eps)*L^2 ≤ L/D*(Real.log p*Real.log q)
  rw [div_mul_eq_mul_div,le_div_iff₀ hD]
  linear_combination L*hwt

private theorem raw_semiprime {X n : ℕ} (hn : 1 < n) (hX : X ≤ n)
    (hcut : (cut (Y X):ℝ) ≤ (n:ℝ)^lo) :
    (1-3*eps)*Qsmall X n*(Real.log n)^2 ≤ ((edges n).card:ℝ)*(Real.log n)^2 +
      ∑ r ∈ primeBand n lo beta ∩ mods X, ratio n r * T r n := by
  let S := smallSet X n
  let B := primeBand n lo beta ∩ mods X
  let L := (Real.log n)^2
  let edge := fun p : ℕ => if p ∈ edges n then L else 0
  have hnn (r : ℕ) (hr : r ∈ B) (p : ℕ) : 0 ≤ ratio n r * coeff n r p :=
    mul_nonneg (ratio_bounds hn (mem_inter.mp hr).1).2.1 (coeff_nonneg n r p)
  have hpoint (p : ℕ) (hp : p ∈ S) :
      (1-3*eps)*L ≤ edge p + ∑ r ∈ B, ratio n r*coeff n r p := by
    by_cases hc : p ∈ edges n
    · simp only [edge,hc,ite_true]
      have h := sum_nonneg (s := B) (fun r hr => hnn r hr p)
      have hL : 0 ≤ L := sq_nonneg _
      linarith only [h,mul_nonneg (by norm_num : 0 ≤ 3*eps) hL]
    · obtain ⟨hpn,hp, r,q,hr,hq,_,hm,hrough,hR⟩ := mem_filter.mp hp
      have hh := away_edges (Nat.le_of_lt_succ (mem_range.mp hpn)) hc
      have hrB := bulk_member hn hX hcut hh.2 hr hrough hR
      simp only [edge,hc,ite_false,zero_add]
      exact (bulk_weight hn hp hr hq hm (mem_inter.mp hrB).1 hh.1 hh.2).trans
        (single_le_sum (fun i hi => hnn i hi p) hrB)
  have hsum := sum_le_sum hpoint
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_comm (s := S) (t := B)] at hsum
  have hs : S ⊆ range (n+1) := filter_subset _ _
  have hedge : ∑ p ∈ S, edge p ≤ ((edges n).card:ℝ)*L := by
    simp only [edge,← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card
      (fun p (hp : p ∈ S.filter (· ∈ edges n)) => (mem_filter.mp hp).2))) (sq_nonneg _)
  have hrest (r : ℕ) (hr : r ∈ B) :
      ∑ p ∈ S, ratio n r*coeff n r p ≤ ratio n r*T r n := by
    rw [T,mul_sum]
    exact sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => hnn r hr p)
  change (1-3*eps)*(S.card:ℝ)*L ≤ ((edges n).card:ℝ)*L + ∑ r ∈ B, _
  exact (le_of_eq (by ring)).trans (hsum.trans (add_le_add hedge (sum_le_sum hrest)))

abbrev frozenBand (X : ℕ) := primeBand X lo beta ∩ mods X
abbrev frozenWeight (X r : ℕ) := Real.log (X:ℝ) / Real.log ((X:ℝ)/r)
def signedBand (X n : ℕ) : ℝ :=
  ∑ r ∈ frozenBand X, frozenWeight X r * (T r n - model (Y X) n/r)
def signedOne (X n : ℕ) : ℝ := T 1 n - model (Y X) n

theorem frozenWeight_bounds {X r : ℕ} (hX : 1 < X) (hr : r ∈ frozenBand X) :
    0 ≤ frozenWeight X r ∧ frozenWeight X r ≤ 2 :=
  (ratio_bounds hX (mem_inter.mp hr).1).2

private theorem band_subset {X n : ℕ} (hXn : X ≤ n) :
    primeBand n lo beta ∩ mods X ⊆ frozenBand X := by
  intro r hr
  obtain ⟨hband, hmods⟩ := mem_inter.mp hr
  obtain ⟨hboth,hprime⟩ := mem_filter.mp hband
  have hlo : ⌊(X:ℝ)^lo⌋₊ ≤ ⌊(n:ℝ)^lo⌋₊ :=
    Nat.floor_le_floor (Real.rpow_le_rpow (Nat.cast_nonneg X) (Nat.cast_le.mpr hXn)
      (by linarith only [exp_ranges.1] : 0 ≤ lo))
  have hrX := (mem_Icc.mp (mem_filter.mp hmods).1).2
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr
    ⟨hlo.trans_lt (mem_Ioc.mp hboth).1,hrX⟩,hprime⟩,hmods⟩

private theorem moving_ratio_le {X n r : ℕ} (hX : 1 < X) (hXn : X ≤ n)
    (hr : r ∈ primeBand n lo beta ∩ mods X) : ratio n r ≤ frozenWeight X r := by
  have hXr := (mem_inter.mp (band_subset hXn hr)).1
  have hnr := (mem_inter.mp hr).1
  have hX1 : (1:ℝ) < X := by exact_mod_cast hX
  have hn1 : (1:ℝ) < n := hX1.trans_le (Nat.cast_le.mpr hXn)
  have hrPrime := (mem_filter.mp hXr).2
  have hrl : 0 ≤ Real.log (r:ℝ) := Real.log_nonneg (by exact_mod_cast hrPrime.one_le)
  have hdiff := Real.log_le_log (by linarith : 0 < (X:ℝ)) (Nat.cast_le.mpr hXn)
  have hleft := (ratio_bounds (hX.trans_le hXn) hnr).1
  have hright := (ratio_bounds hX hXr).1
  apply (div_le_div_iff₀ (by linarith [Real.log_pos hn1] : 0 < Real.log ((n:ℝ)/r))
    (by linarith [Real.log_pos hX1] : 0 < Real.log ((X:ℝ)/r))).mpr
  rw [Real.log_div (by linarith) (Nat.cast_pos.mpr hrPrime.pos).ne',
    Real.log_div (by linarith) (Nat.cast_pos.mpr hrPrime.pos).ne']
  nlinarith only [mul_le_mul_of_nonneg_right hdiff hrl]

private theorem model_sum_bound {X n : ℕ} (hX : 1 < X) (hXn : X ≤ n)
    (hm : 0 ≤ model (Y X) n) :
    ∑ r ∈ primeBand n lo beta ∩ mods X, ratio n r * T r n ≤
      model (Y X) n * W X lo beta + |signedBand X n| := by
  let m := model (Y X) n
  have hnn (r : ℕ) : 0 ≤ T r n := by
    unfold T
    apply sum_nonneg
    intro p hp
    split_ifs
    · exact mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
    · exact le_rfl
  have hdec : (∑ r ∈ frozenBand X, frozenWeight X r * T r n) =
      m * (∑ r ∈ frozenBand X, weight X r) + signedBand X n := by
    rw [signedBand, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro r _
    dsimp only [m, frozenWeight,weight]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hW : (∑ r ∈ frozenBand X, weight X r) ≤ W X lo beta := by
    apply sum_le_sum_of_subset_of_nonneg inter_subset_left
    intro r hr _
    change 0 ≤ Real.log (X:ℝ)/((r:ℝ)*Real.log ((X:ℝ)/r))
    have hden := (ratio_bounds hX hr).1
    have hlog := Real.log_pos (by exact_mod_cast hX : (1:ℝ) < X)
    exact div_nonneg hlog.le (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  calc
    _ ≤ ∑ r ∈ primeBand n lo beta ∩ mods X, frozenWeight X r * T r n :=
      sum_le_sum (fun r hr => mul_le_mul_of_nonneg_right (moving_ratio_le hX hXn hr) (hnn r))
    _ ≤ ∑ r ∈ frozenBand X, frozenWeight X r * T r n :=
      sum_le_sum_of_subset_of_nonneg (band_subset hXn) (fun r hr _ =>
        mul_nonneg (frozenWeight_bounds hX hr).1 (hnn r))
    _ ≤ _ := by
      rw [hdec]
      exact add_le_add (mul_le_mul_of_nonneg_left hW hm) (le_abs_self _)

theorem positive_le_signed : ∀ᶠ X : ℕ in atTop, ∀ n ∈ win X, Even n →
    max 0 (Qsmall X n - P n + (2*J-1/100000)*H n) ≤
      2*|signedBand X n| + |signedOne X n| := by
  have hpow := prime_power_removal
  have hband := tendsto_natCast_atTop_atTop.eventually prime_weight_bound
  have hmod := tendsto_natCast_atTop_atTop.eventually (model_lower (by norm_num : 0 < eps))
  have hlogOne := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (2:ℕ)).and (hpow.and (edge_estimate.and (hband.and (cutoff_below.and (hmod.and hlogOne))))))
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop (2:ℕ)] with X hXN hX
  intro n hn he
  obtain ⟨hXn,hnX⟩ := mem_Ioc.mp hn
  obtain ⟨hn2,hpp,hedge,_,hcut,_,hlog⟩ := hN n (by omega)
  have hW := (hN X hXN).2.2.2.1
  have hmn := (hN (2*X) (by omega)).2.2.2.2.2.1 n
  rw [Nat.cast_mul,Nat.cast_ofNat] at hmn
  have hX' : (X:ℝ) ≤ n := by exact_mod_cast hXn.le
  have hn' : (n:ℝ) ≤ Y X := by dsimp [Y]; exact_mod_cast hnX
  obtain ⟨hlow,hfull⟩ := hmn (by linarith : Y X/2 ≤ n) hn' he
  let m := model (Y X) n
  let L := (Real.log (n:ℝ))^2
  change 1 ≤ Real.log (n:ℝ) at hlog
  have hL : 1 ≤ L := one_le_pow₀ hlog
  change (1-eps)*(n:ℝ) ≤ m at hlow
  change (2*twin*divFactor n-eps)*(n:ℝ) ≤ m at hfull
  have hnsmall : (n:ℝ) ≤ 2*m := by
    have half : 1/2 ≤ 1-eps := by norm_num [eps]
    linarith only [(mul_le_mul_of_nonneg_right half (Nat.cast_nonneg n)).trans hlow]
  have hm : 0 ≤ m := by linarith only [hnsmall,(Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
  have hOne := neg_abs_le (signedOne X n)
  change -|signedOne X n| ≤ T 1 n - m at hOne
  change T 1 n ≤ P n*L + eps*n at hpp
  have hP : (1-2*eps)*m - |signedOne X n| ≤ P n*L := by
    linear_combination hOne + hpp + eps*hnsmall
  have hraw := (raw_semiprime hn2 hXn.le (hcut X hXn.le)).trans
    (add_le_add hedge (model_sum_bound hX hXn.le hm))
  have hW' := mul_le_mul_of_nonneg_left hW hm
  change (1-3*eps)*Qsmall X n*L ≤ eps*n + (m*W X lo beta + |signedBand X n|) at hraw
  have hQr : (1-3*eps)*(Qsmall X n*L) ≤ (1-J+12*eps)*m + |signedBand X n| := by
    linear_combination hraw + hW' + eps*hnsmall
  have hcoef : 1-J+12*eps ≤ (1-3*eps)*(1-J+24*eps) := by
    unfold eps
    linarith only [J_range.1]
  have hQ : Qsmall X n*L ≤ (1-J+24*eps)*m + 2*|signedBand X n| := by
    apply le_of_mul_le_mul_left (a := 1-3*eps) _ (by norm_num)
    apply hQr.trans
    nlinarith only [mul_le_mul_of_nonneg_right hcoef hm,
      mul_nonneg (by norm_num : 0 ≤ 1-6*eps) (abs_nonneg (signedBand X n))]
  have hH : 2*(H n*L) ≤ (1+2*eps)*m := by
    have hcancel : H n*L = twin*divFactor n*n := div_mul_cancel₀ _ (sq_pos_of_pos (by linarith : 0 < Real.log (n:ℝ))).ne'
    rw [hcancel]
    linear_combination hfull + eps*hnsmall
  have hpos : 0 ≤ J-(1/100000)/2 := by linarith only [J_range.1]
  have hnum : (J-(1/100000)/2)*(1+2*eps) ≤ J-28*eps := by
    unfold eps
    linarith only [J_range.2]
  have hctl : (2*J-1/100000)*(H n*L) ≤ (J-28*eps)*m := by
    linear_combination (mul_le_mul_of_nonneg_left hH hpos) + (mul_le_mul_of_nonneg_right hnum hm)
  have hbudget : (Qsmall X n - P n + (2*J-1/100000)*H n)*L ≤
      2*|signedBand X n| + |signedOne X n| := by
    linear_combination hQ + hP + hctl + (2*eps)*hm
  apply max_le (by positivity)
  by_cases hd : 0 ≤ Qsmall X n-P n+(2*J-1/100000)*H n
  · exact (le_mul_of_one_le_right hd hL).trans hbudget
  · linarith only [le_of_not_ge hd,abs_nonneg (signedBand X n),abs_nonneg (signedOne X n)]

end
end BalancedRoughCenter


open Finset Filter BalancedRoughProof BalancedRoughCenter

namespace BalancedWindowConclusion
noncomputable section

theorem localized
    (hms : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ mods X →
      ∀ a : ℕ → ℝ, (∀ r ∈ S, 0 ≤ a r ∧ a r ≤ 2) →
      ∑ n ∈ win X, |∑ r ∈ S, a r*(T r n-model (Y X) n/r)|^2 ≤
        C*(X:ℝ)^(11/4-(27/50000:ℝ)/4)) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∃ X₀ : ℕ, 4 ≤ X₀ ∧
      ∀ X ≥ X₀, ∀ y h : ℕ, X ≤ y → y+h ≤ 2*X → X^3 ≤ h^4 →
      ∑ n ∈ (Ioc y (y+h)).filter Even, (max 0 (Qsmall X n-P n+(2*J-1/100000)*H n))^2 ≤
        K*(h:ℝ)*(X:ℝ)^(2-δ) := by
  classical
  obtain ⟨C,hC,hms'⟩ := hms
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hms'.and positive_le_signed)
  let δ : ℝ := (27/50000:ℝ)/4
  refine ⟨δ,10*C,by norm_num [δ],by positivity,max 4 N,le_max_left _ _,?_⟩
  intro X hX y h hXy hyh hh
  have hX4 : 4 ≤ X := (le_max_left ..).trans hX
  obtain ⟨hm,hpos⟩ := hN X ((le_max_right ..).trans hX)
  have hband := hm (frozenBand X) inter_subset_right (frozenWeight X)
    (fun r hr => frozenWeight_bounds (by omega) hr)
  have hone := hm {1} (singleton_subset_iff.mpr (one_mem_mods (by omega))) (fun _ => 1)
    (fun _ _ => by norm_num)
  change ∑ n ∈ win X, |signedBand X n|^2 ≤ _ at hband
  simp only [sum_singleton, Nat.cast_one, div_one, one_mul] at hone
  change ∑ n ∈ win X, |signedOne X n|^2 ≤ _ at hone
  let I := (Ioc y (y+h)).filter Even
  have hsub : I ⊆ win X := by
    intro n hn
    obtain ⟨hh1,hh2⟩ := mem_Ioc.mp (mem_filter.mp hn).1
    exact mem_Ioc.mpr ⟨lt_of_le_of_lt hXy hh1,hh2.trans hyh⟩
  have hpt (n : ℕ) (hn : n ∈ I) :
      (max 0 (Qsmall X n-P n+(2*J-1/100000)*H n))^2 ≤
        8*|signedBand X n|^2 + 2*|signedOne X n|^2 := by
    have ht := pow_le_pow_left₀ (le_max_left 0 _)
      (hpos n (hsub hn) (mem_filter.mp hn).2) 2
    nlinarith only [ht,sq_nonneg (2*|signedBand X n|-|signedOne X n|)]
  have hex : (X:ℝ)^(3/4:ℝ) ≤ (h:ℝ) := by
    have hp : (X:ℝ)^3 ≤ (h:ℝ)^4 := by exact_mod_cast hh
    have hr := Real.rpow_le_rpow (by positivity : 0 ≤ (X:ℝ)^3) hp
      (by norm_num : 0 ≤ (1/4:ℝ))
    rwa [←Real.rpow_natCast_mul (Nat.cast_nonneg X), ←Real.rpow_natCast_mul (Nat.cast_nonneg h),
      show (↑(3:ℕ):ℝ)*(1/4:ℝ)=3/4 by norm_num,
      show (↑(4:ℕ):ℝ)*(1/4:ℝ)=1 by norm_num, Real.rpow_one] at hr
  have hx : 0 < (X:ℝ) := by exact_mod_cast (by omega : 0<X)
  have hp : (X:ℝ)^(11/4-(27/50000:ℝ)/4) ≤ (h:ℝ)*(X:ℝ)^(2-δ) := by
    calc
      _ = (X:ℝ)^(3/4:ℝ)*(X:ℝ)^(2-δ) := by rw [←Real.rpow_add hx]; norm_num [δ]
      _ ≤ _ := mul_le_mul_of_nonneg_right hex (Real.rpow_nonneg hx.le _)
  calc
    _ ≤ ∑ n ∈ I, (8*|signedBand X n|^2 + 2*|signedOne X n|^2) := sum_le_sum hpt
    _ ≤ ∑ n ∈ win X, (8*|signedBand X n|^2 + 2*|signedOne X n|^2) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = _ := by rw [sum_add_distrib,←mul_sum,←mul_sum]
    _ ≤ 10*C*(X:ℝ)^(11/4-(27/50000:ℝ)/4) := by linarith only [hband,hone]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 10*C)).trans_eq (by ring)

end
end BalancedWindowConclusion



theorem Conjectures.Goldbach.BlueBalancedRoughLocalSecondMoment : (by
  classical
  exact
    let eta : ℝ := 1 / (1 + Real.exp 1)
        let kappa : ℝ := 27 / 50000
        let tau : ℝ := 1 / 100000
        let J : ℝ := Real.log ((25027 : ℝ) / 24973)
        let C₂ : ℝ := ∏' ell : Nat.Primes, if 2 < ell.1 then 1 - 1 / ((ell.1 : ℝ) - 1)^2 else 1
        let H : ℕ → ℝ := fun N =>
          C₂ * (∏ ell ∈ N.primeFactors.filter (fun ell => 2 < ell),
            ((ell : ℝ) - 1) / ((ell : ℝ) - 2)) * (N : ℝ) / (Real.log (N : ℝ))^2
        let R : ℕ → ℕ := fun X => ⌊(X : ℝ)^(1 / 2 - kappa)⌋₊
        let P : ℕ → ℝ := fun N => (((Finset.range (N + 1)).filter (fun p => p.Prime ∧ Nat.Prime (N - p))).card : ℝ)
        let Qsmall : ℕ → ℕ → ℝ := fun X N => (((Finset.range (N + 1)).filter (fun p =>
          p.Prime ∧ ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r ≤ q ∧ r * q = N - p ∧
            (r : ℝ) ≥ ((N - p : ℕ) : ℝ)^eta ∧ r ≤ R X)).card : ℝ)
        ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∃ X₀ : ℕ, 4 ≤ X₀ ∧ ∀ X ≥ X₀, ∀ y h : ℕ, X ≤ y → y+h ≤ 2*X → X^3 ≤ h^4 →
    ∑ N ∈ (Finset.Ioc y (y+h)).filter Even, (max 0 (Qsmall X N-P N+(2*J-tau)*H N))^2 ≤ K*(h:ℝ)*(X:ℝ)^(2-δ)) := by
  exact BalancedWindowConclusion.localized BalancedWindowAnalytics.aggregate_mean_square
