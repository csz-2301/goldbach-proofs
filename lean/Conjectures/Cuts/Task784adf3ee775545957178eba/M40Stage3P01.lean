import Mathlib
import Main
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae
import Conjectures.Cuts.Taskc98e29c7c40440bfed306184
import Conjectures.Cuts.Task784adf3ee775545957178eba.M29Stage2B02C04

noncomputable section

namespace T784G4.Stage3

open Finset MeasureTheory intervalIntegral ArithmeticFunction
open T784G4.Const T784G4.Spec
open scoped Interval ArithmeticFunction.zeta ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt

lemma wl_Q56_eq : WheelLarge30.Q56 = Q56 := rfl
lemma wl_B_eq : WheelLarge30.B = B := rfl
lemma wl_wheel_eq : WheelLarge30.wheel = wheel := rfl
lemma wl_DMax_eq : WheelLarge30.DMax = DMax := rfl
lemma wl_alpha37_eq : WheelLarge30.alpha37 = alpha37 := rfl
lemma wl_err37_eq : WheelLarge30.err37 = err37 := rfl

lemma nat_sub_cast_le (a b : ℕ) : (a : ℝ) - (b : ℝ) ≤ ((a - b : ℕ) : ℝ) := by
  rcases le_or_gt b a with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h.le]; push_cast
    linarith [show (a : ℝ) ≤ (b : ℝ) from by exact_mod_cast h.le]

lemma intervalIntegrable_sum_local {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (intervalIntegrable_const : IntervalIntegrable (fun _ => (0 : ℝ)) volume a b)
  | insert i s hi ih =>
    have hsum : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x := by
      ext x; rw [Finset.sum_insert hi]
    rw [hsum]
    exact (hf i (Finset.mem_insert_self i s)).add (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

lemma integral_finset_sum_local {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, (∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegral.integral_zero]
  | insert i s hi ih =>
    have hi_int := hf i (Finset.mem_insert_self i s)
    have hs_int := intervalIntegrable_sum_local s f a b (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    have hsum : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x := by
      ext x; rw [Finset.sum_insert hi]
    rw [hsum, intervalIntegral.integral_add hi_int hs_int,
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)), Finset.sum_insert hi]

abbrev largeFn (n : ℕ) : ℝ :=
  T784.LogSplit.D (T784.LogSplit.rough wheel (ArithmeticFunction.moebius : T784.LogSplit.AF) *
    T784.LogSplit.largeFactors (T784.LogSplit.rough wheel (ArithmeticFunction.zeta : T784.LogSplit.AF)) B) n

theorem psi_ge_shortRamp_add_largeRamp (U : ℕ) (hU : node U < 41 ^ 9) :
    shortRampSum U + largeRampSum U ≤ Chebyshev.psi (node U : ℝ) := by
  have hB1 : 1 ≤ B := by unfold B; norm_num
  have hB2 : 41 ^ 9 < (B + 1) * (B + 1) := by norm_num [B]
  have hU_B2 : node U < (B + 1) * (B + 1) := lt_trans hU hB2
  have hLpos : (0 : ℝ) < (L : ℝ) := by unfold L; norm_num
  obtain ⟨V, hV, hsplit⟩ := T784.LogSplit.rough_vonMangoldt_split wheel B hB1
  have hcomb :
      shortRampSum U + largeRampSum U =
        ∑ n ∈ range (node U + 1),
          T784.LogSplit.rough wheel ArithmeticFunction.vonMangoldt n *
            T784.DeMoivreJensen.ramp (U : ℝ) (L : ℝ) ((M : ℝ) * Real.log (n : ℝ)) := by
    unfold shortRampSum largeRampSum
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn_lt : n < node U + 1 := Finset.mem_range.mp hn
    have h41 : n < 41 ^ 9 := lt_of_le_of_lt (Nat.lt_succ_iff.mp hn_lt) hU
    have hB2n : n < (B + 1) * (B + 1) := lt_of_le_of_lt (Nat.lt_succ_iff.mp hn_lt) hU_B2
    have hsexp := T784.LogSplit.short_expansion B hB1 V hV n h41
    have hwheel : T784.LogSplit.wheel = wheel := rfl
    have hsumk :
        (∑ k ∈ range 8, (-1 : ℝ) ^ k / ((k : ℝ) + 1) * Real.log (n : ℝ) *
          (T784.LogSplit.atoms B ^ (k + 1)) n) =
        (T784.LogSplit.D (T784.LogSplit.shortFactors
          (T784.LogSplit.rough wheel (ArithmeticFunction.zeta : T784.LogSplit.AF)) B) * V) n := by
      rw [← hwheel, ← hsexp]
    have hvn := hsplit n hB2n
    rw [← add_mul, hsumk, ← hvn]
  have hle_rough :
      ∑ n ∈ range (node U + 1),
        T784.LogSplit.rough wheel ArithmeticFunction.vonMangoldt n *
          T784.DeMoivreJensen.ramp (U : ℝ) (L : ℝ) ((M : ℝ) * Real.log (n : ℝ)) ≤
      ∑ n ∈ range (node U + 1), T784.LogSplit.rough wheel ArithmeticFunction.vonMangoldt n := by
    refine Finset.sum_le_sum fun n _ => ?_
    have hr_nonneg : 0 ≤ T784.LogSplit.rough wheel ArithmeticFunction.vonMangoldt n := by
      dsimp [T784.LogSplit.rough]
      split_ifs
      · exact ArithmeticFunction.vonMangoldt_nonneg
      · exact le_rfl
    have hramp_le : T784.DeMoivreJensen.ramp (U : ℝ) (L : ℝ) ((M : ℝ) * Real.log (n : ℝ)) ≤ 1 := by
      have hrb := (T784.DeMoivreJensen.ramp_bounds (U : ℝ) (L : ℝ) ((M : ℝ) * Real.log (n : ℝ)) hLpos).2
      split_ifs at hrb <;> linarith
    simpa using mul_le_mul_of_nonneg_left hramp_le hr_nonneg
  have hsmooth_nonneg :
      0 ≤ ∑ n ∈ (range (node U + 1)).filter (fun n => ¬ n.Coprime wheel),
        ArithmeticFunction.vonMangoldt n :=
    Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hwheel : T784.LogSplit.wheel = wheel := rfl
  have hpsi := T784.LogSplit.psi_nat_eq_rough_add_smooth (node U)
  rw [hwheel] at hpsi
  linarith

lemma ramp_eq_integral_indicator (U u : ℝ) :
    T784.DeMoivreJensen.ramp U (L : ℝ) u =
      (1 / (L : ℝ)) * ∫ t in (U - (L : ℝ))..U, (if u ≤ t then (1 : ℝ) else 0) := by
  have hL : (0 : ℝ) < (L : ℝ) := by unfold L; norm_num
  have hint : ∀ c d : ℝ, c ≤ d →
      IntervalIntegrable (fun t : ℝ => if u ≤ t then (1 : ℝ) else 0) volume c d := by
    intro c d hcd
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcd]
    have hEq : (fun t : ℝ => if u ≤ t then (1 : ℝ) else 0) =
        Set.indicator (Set.Ici u) (fun _ => (1 : ℝ)) := by ext t; simp [Set.indicator]
    rw [hEq]
    exact (integrableOn_const (C := (1 : ℝ)) (hs := by simp)).indicator measurableSet_Ici
  have hmain : ∀ a b : ℝ, a ≤ b →
      ∫ t in a..b, (if u ≤ t then (1 : ℝ) else 0) = max 0 (b - u) - max 0 (a - u) := by
    intro a b hab
    rcases le_total u a with hua | hau
    · have hcongr : ∫ t in a..b, (if u ≤ t then (1 : ℝ) else 0) = ∫ _ in a..b, (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hab] at ht
        simp [hua.trans ht.1]
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one,
        max_eq_right (by linarith), max_eq_right (by linarith)]
      ring
    · rcases le_total b u with hbu | hub
      · have hcongr : ∫ t in a..b, (if u ≤ t then (1 : ℝ) else 0) = ∫ _ in a..b, (0 : ℝ) := by
          apply intervalIntegral.integral_congr_ae
          have hnull : (volume : Measure ℝ) ({b} : Set ℝ) = 0 := Real.volume_singleton
          filter_upwards [compl_mem_ae_iff.mpr hnull] with t htb ht
          rw [Set.uIoc_of_le hab] at ht
          simp [not_le.mpr (lt_of_lt_of_le (lt_of_le_of_ne ht.2 htb) hbu)]
        rw [hcongr, intervalIntegral.integral_zero, max_eq_left (by linarith),
          max_eq_left (by linarith), sub_zero]
      · have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint a u hau) (hint u b hub)
        have hLu : ∫ t in a..u, (if u ≤ t then (1 : ℝ) else 0) = 0 := by
          have hcongr : ∫ t in a..u, (if u ≤ t then (1 : ℝ) else 0) = ∫ _ in a..u, (0 : ℝ) := by
            apply intervalIntegral.integral_congr_ae
            have hnull : (volume : Measure ℝ) ({u} : Set ℝ) = 0 := Real.volume_singleton
            filter_upwards [compl_mem_ae_iff.mpr hnull] with t htu ht
            rw [Set.uIoc_of_le hau] at ht
            simp [not_le.mpr (lt_of_le_of_ne ht.2 htu)]
          rw [hcongr, intervalIntegral.integral_zero]
        have hRu : ∫ t in u..b, (if u ≤ t then (1 : ℝ) else 0) = b - u := by
          have hcongr : ∫ t in u..b, (if u ≤ t then (1 : ℝ) else 0) = ∫ _ in u..b, (1 : ℝ) := by
            apply intervalIntegral.integral_congr
            intro t ht
            rw [Set.uIcc_of_le hub] at ht
            simp [ht.1]
          rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
        rw [← hsplit, hLu, hRu, zero_add, max_eq_right (by linarith), max_eq_left (by linarith), sub_zero]
  rw [hmain (U - (L : ℝ)) U (by linarith)]
  dsimp [T784.DeMoivreJensen.ramp]
  ring

lemma largeRampSum_ge_of_affine_ptwise
    {U : ℕ} (a_lo b_lo : ℝ)
    (hpt : ∀ t ∈ Set.Icc ((U : ℝ) - (L : ℝ)) (U : ℝ),
      a_lo + b_lo * (t - ((U : ℝ) - (L : ℝ) / 2)) ≤
        ∑ n ∈ range (⌊Real.exp (t / (M : ℝ))⌋₊ + 1), largeFn n) :
    a_lo ≤ largeRampSum U := by
  have hL : (0 : ℝ) < (L : ℝ) := by unfold L; norm_num
  have hM : (0 : ℝ) < (M : ℝ) := by unfold M; positivity
  let fsum : ℝ → ℝ := fun t =>
    ∑ n ∈ range (node U + 1), largeFn n * (if (M : ℝ) * Real.log (n : ℝ) ≤ t then (1 : ℝ) else 0)
  have hint_n : ∀ n : ℕ,
      IntervalIntegrable (fun t : ℝ => largeFn n * (if (M : ℝ) * Real.log (n : ℝ) ≤ t then (1 : ℝ) else 0))
        volume ((U : ℝ) - (L : ℝ)) (U : ℝ) := by
    intro n
    have hEq : (fun t : ℝ => if (M : ℝ) * Real.log (n : ℝ) ≤ t then (1 : ℝ) else 0) =
        Set.indicator (Set.Ici ((M : ℝ) * Real.log (n : ℝ))) (fun _ => (1 : ℝ)) := by
      ext t; simp [Set.indicator]
    have hind : IntervalIntegrable (fun t : ℝ => if (M : ℝ) * Real.log (n : ℝ) ≤ t then (1 : ℝ) else 0)
        volume ((U : ℝ) - (L : ℝ)) (U : ℝ) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith), hEq]
      exact (integrableOn_const (C := (1 : ℝ)) (hs := by simp)).indicator measurableSet_Ici
    exact hind.const_mul (largeFn n)
  have hint_fsum : IntervalIntegrable fsum volume ((U : ℝ) - (L : ℝ)) (U : ℝ) :=
    intervalIntegrable_sum_local (range (node U + 1))
      (fun n t => largeFn n * (if (M : ℝ) * Real.log (n : ℝ) ≤ t then (1 : ℝ) else 0))
      ((U : ℝ) - (L : ℝ)) (U : ℝ) (fun n _ => hint_n n)
  have hEq_fsum : ∀ t ∈ Set.Icc ((U : ℝ) - (L : ℝ)) (U : ℝ),
      (∑ n ∈ range (⌊Real.exp (t / (M : ℝ))⌋₊ + 1), largeFn n) = fsum t := by
    intro t ht
    have hleU : ⌊Real.exp (t / (M : ℝ))⌋₊ ≤ node U :=
      Nat.floor_mono (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ht.2 hM.le))
    have hlfn0 : largeFn 0 = 0 := by simp [largeFn, T784.LogSplit.D]
    have hcongr : (∑ n ∈ range (⌊Real.exp (t / (M : ℝ))⌋₊ + 1), largeFn n) =
        ∑ n ∈ range (⌊Real.exp (t / (M : ℝ))⌋₊ + 1),
          largeFn n * (if (M : ℝ) * Real.log (n : ℝ) ≤ t then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn' : n ≤ ⌊Real.exp (t / (M : ℝ))⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      rcases Nat.eq_zero_or_pos n with rfl | hnp
      · simp [hlfn0]
      · have hex : (n : ℝ) ≤ Real.exp (t / (M : ℝ)) := (Nat.le_floor_iff (Real.exp_pos _).le).mp hn'
        have hlog : (M : ℝ) * Real.log (n : ℝ) ≤ t := by
          have := (le_div_iff₀' hM).mp ((Real.log_le_iff_le_exp (Nat.cast_pos.mpr hnp)).mpr hex)
          linarith
        simp [hlog]
    rw [hcongr]
    dsimp [fsum]
    apply Finset.sum_subset (Finset.range_mono (by omega : ⌊Real.exp (t / (M : ℝ))⌋₊ + 1 ≤ node U + 1))
    intro n _ hnot
    have hgt : ⌊Real.exp (t / (M : ℝ))⌋₊ < n := by simp only [Finset.mem_range] at hnot; omega
    have hnp : 0 < n := by omega
    have hnot_ex : ¬ (n : ℝ) ≤ Real.exp (t / (M : ℝ)) := fun hle => by
      have := (Nat.le_floor_iff (Real.exp_pos _).le).mpr hle; omega
    have hnot_log : ¬ (M : ℝ) * Real.log (n : ℝ) ≤ t := fun hle => by
      apply hnot_ex
      rw [← Real.log_le_iff_le_exp (Nat.cast_pos.mpr hnp)]
      exact (le_div_iff₀' hM).mpr hle
    simp [hnot_log]
  have hlarge_eq : largeRampSum U = (1 / (L : ℝ)) * ∫ t in ((U : ℝ) - (L : ℝ))..(U : ℝ), fsum t := by
    dsimp [fsum, largeRampSum]
    rw [integral_finset_sum_local (range (node U + 1)) _ _ _ (fun n _ => hint_n n), Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [intervalIntegral.integral_const_mul, ramp_eq_integral_indicator (U : ℝ) ((M : ℝ) * Real.log (n : ℝ))]
    ring
  have hlin_int : IntervalIntegrable (fun t : ℝ => a_lo + b_lo * (t - ((U : ℝ) - (L : ℝ) / 2)))
      volume ((U : ℝ) - (L : ℝ)) (U : ℝ) :=
    Continuous.intervalIntegrable (by continuity) _ _
  have hlin_eval :
      ∫ t in ((U : ℝ) - (L : ℝ))..(U : ℝ), (a_lo + b_lo * (t - ((U : ℝ) - (L : ℝ) / 2))) =
        a_lo * (L : ℝ) := by
    have hid1 : (fun t : ℝ => a_lo + b_lo * (t - ((U : ℝ) - (L : ℝ) / 2))) =
        fun t : ℝ => (a_lo - b_lo * ((U : ℝ) - (L : ℝ) / 2)) + b_lo * t := by ext t; ring
    rw [hid1]
    have hc : IntervalIntegrable (fun _ : ℝ => a_lo - b_lo * ((U : ℝ) - (L : ℝ) / 2))
        volume ((U : ℝ) - (L : ℝ)) (U : ℝ) := intervalIntegrable_const
    have hx : IntervalIntegrable (fun t : ℝ => b_lo * t)
        volume ((U : ℝ) - (L : ℝ)) (U : ℝ) :=
      (intervalIntegrable_id : IntervalIntegrable (fun t : ℝ => t) _ _ _).const_mul b_lo
    rw [intervalIntegral.integral_add hc hx, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_id]
    have hU2 : (U : ℝ) ^ 2 - ((U : ℝ) - (L : ℝ)) ^ 2 = (L : ℝ) * (2 * (U : ℝ) - (L : ℝ)) := by ring
    rw [smul_eq_mul, show (U : ℝ) - ((U : ℝ) - (L : ℝ)) = (L : ℝ) by ring, hU2]
    ring
  have hmono := intervalIntegral.integral_mono_on (by linarith) hlin_int hint_fsum
    (fun t ht => (hpt t ht).trans_eq (hEq_fsum t ht))
  rw [hlin_eval] at hmono
  rw [hlarge_eq]
  have h1 : (1 / (L : ℝ)) * (a_lo * (L : ℝ)) ≤ (1 / (L : ℝ)) * ∫ t in ((U : ℝ) - (L : ℝ))..(U : ℝ), fsum t :=
    mul_le_mul_of_nonneg_left hmono (by positivity)
  have h2 : (1 / (L : ℝ)) * (a_lo * (L : ℝ)) = a_lo := by field_simp [hL.ne']
  linarith

lemma exp_lower_taylor (u : ℝ) (hu : 0 ≤ u) :
    1 + u + u ^ 2 / 2 ≤ Real.exp u := by
  have h := Real.sum_le_exp_of_nonneg hu 3
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma exp_upper_taylor3 (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp u ≤ 1 + u + u ^ 2 / 2 + u ^ 3 / 4 := by
  have habs : |u| ≤ 1 := by rw [abs_of_nonneg hu0]; linarith
  have h := Real.exp_bound habs (n := 4) (by norm_num)
  simp [Finset.sum_range_succ, Nat.factorial] at h
  have h2 := (abs_le.mp h).2
  rw [abs_of_nonneg hu0] at h2
  have h4 : u ^ 4 * (5 / 96) ≤ u ^ 3 / 12 := by nlinarith only [hu0, hu1, pow_nonneg hu0 3]
  linarith

lemma exp_upper_taylor1 (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp u ≤ 1 + u + u ^ 2 := by
  have h := exp_upper_taylor3 u hu0 hu1
  nlinarith only [hu0, hu1, h, pow_nonneg hu0 2]

lemma exp_mul_sub_one_tangent (m t : ℝ) (hm : 0 ≤ m) :
    Real.exp (m / (M : ℝ)) * (m / (M : ℝ) - 1) +
      Real.exp (m / (M : ℝ)) * (m / (M : ℝ)) * ((t - m) / (M : ℝ)) ≤
      Real.exp (t / (M : ℝ)) * (t / (M : ℝ) - 1) := by
  have hM : (0 : ℝ) < (M : ℝ) := by unfold M; positivity
  let δ : ℝ := (t - m) / (M : ℝ)
  have ht_eq : t / (M : ℝ) = m / (M : ℝ) + δ := by dsimp [δ]; ring
  have hexp : Real.exp (t / (M : ℝ)) = Real.exp (m / (M : ℝ)) * Real.exp δ := by rw [ht_eq, Real.exp_add]
  have h1 : 0 ≤ (m / (M : ℝ)) * (Real.exp δ - 1 - δ) :=
    mul_nonneg (div_nonneg hm hM.le) (by linarith [Real.add_one_le_exp δ])
  have h2 : 0 ≤ 1 - Real.exp δ + δ * Real.exp δ := by
    have hadd := Real.add_one_le_exp (-δ)
    have hmul : 0 ≤ Real.exp δ * (Real.exp (-δ) - (1 + -δ)) :=
      mul_nonneg (Real.exp_pos δ).le (by linarith)
    have hcancel : Real.exp δ * Real.exp (-δ) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith [show Real.exp δ * (Real.exp (-δ) - (1 + -δ)) = 1 - Real.exp δ + δ * Real.exp δ by
      linear_combination hcancel]
  rw [hexp, ht_eq]
  have hid : Real.exp (m / (M : ℝ)) * Real.exp δ * (m / (M : ℝ) + δ - 1) -
      (Real.exp (m / (M : ℝ)) * (m / (M : ℝ) - 1) +
        Real.exp (m / (M : ℝ)) * (m / (M : ℝ)) * δ) =
      Real.exp (m / (M : ℝ)) * ((m / (M : ℝ)) * (Real.exp δ - 1 - δ) +
        (1 - Real.exp δ + δ * Real.exp δ)) := by ring
  have hpos : 0 ≤ Real.exp (m / (M : ℝ)) * ((m / (M : ℝ)) * (Real.exp δ - 1 - δ) +
      (1 - Real.exp δ + δ * Real.exp δ)) :=
    mul_nonneg (Real.exp_pos _).le (add_nonneg h1 h2)
  linarith

lemma exp_mul_lin_tangent (L0 um u : ℝ) (hLm : 0 ≤ L0 + um) :
    Real.exp (um / (M : ℝ)) * (L0 + um) +
      Real.exp (um / (M : ℝ)) * ((L0 + um) / (M : ℝ) + 1) * (u - um) ≤
      Real.exp (u / (M : ℝ)) * (L0 + u) := by
  have hM : (0 : ℝ) < (M : ℝ) := by unfold M; positivity
  let δ : ℝ := (u - um) / (M : ℝ)
  have hu_eq : u / (M : ℝ) = um / (M : ℝ) + δ := by dsimp [δ]; ring
  have hexp : Real.exp (u / (M : ℝ)) = Real.exp (um / (M : ℝ)) * Real.exp δ := by rw [hu_eq, Real.exp_add]
  have h1 : 0 ≤ (L0 + um) * (Real.exp δ - 1 - δ) :=
    mul_nonneg hLm (by linarith [Real.add_one_le_exp δ])
  have h2 : 0 ≤ (M : ℝ) * δ * (Real.exp δ - 1) := by
    have hmul : 0 ≤ δ * (Real.exp δ - 1) := by
      rcases le_total 0 δ with hδ | hδ
      · exact mul_nonneg hδ (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hδ))
      · exact mul_nonneg_of_nonpos_of_nonpos hδ (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hδ))
    exact mul_nonneg (mul_nonneg hM.le (le_refl _)) hmul |> fun _ => by nlinarith only [hM, hmul]
  rw [hexp]
  have hid : Real.exp (um / (M : ℝ)) * Real.exp δ * (L0 + u) -
      (Real.exp (um / (M : ℝ)) * (L0 + um) +
        Real.exp (um / (M : ℝ)) * ((L0 + um) / (M : ℝ) + 1) * (u - um)) =
      Real.exp (um / (M : ℝ)) * ((L0 + um) * (Real.exp δ - 1 - δ) +
        (M : ℝ) * δ * (Real.exp δ - 1)) := by
    dsimp [δ]; field_simp [hM.ne']; ring
  have hpos : 0 ≤ Real.exp (um / (M : ℝ)) * ((L0 + um) * (Real.exp δ - 1 - δ) +
      (M : ℝ) * δ * (Real.exp δ - 1)) :=
    mul_nonneg (Real.exp_pos _).le (add_nonneg h1 h2)
  linarith

lemma exp_mul_sub_one_floor_gap (t : ℝ) (ht : 1 ≤ t / (M : ℝ)) :
    Real.exp (t / (M : ℝ)) * (t / (M : ℝ) - 1) -
      (⌊Real.exp (t / (M : ℝ))⌋₊ : ℝ) * (Real.log (⌊Real.exp (t / (M : ℝ))⌋₊ : ℝ) - 1) ≤
      t / (M : ℝ) := by
  let e : ℝ := Real.exp (t / (M : ℝ))
  let x : ℝ := (⌊e⌋₊ : ℝ)
  have he_pos : 0 < e := Real.exp_pos _
  have he_ge : Real.exp 1 ≤ e := Real.exp_le_exp.mpr ht
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0); linarith
  have hx_ge2 : (2 : ℝ) ≤ x := by
    have h2 : (2 : ℕ) ≤ ⌊e⌋₊ := (Nat.le_floor_iff he_pos.le).mpr (hexp1.trans he_ge)
    dsimp [x]; exact_mod_cast h2
  have hx_pos : 0 < x := by linarith
  have hx_le : x ≤ e := Nat.floor_le he_pos.le
  have he_lt : e - x < 1 := by have := Nat.lt_floor_add_one e; linarith
  have hloge : Real.log e = t / (M : ℝ) := Real.log_exp _
  have hlog_div : Real.log e - Real.log x ≤ (e - x) / x := by
    rw [← Real.log_div he_pos.ne' hx_pos.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos he_pos hx_pos)
    have h2 : e / x - 1 = (e - x) / x := by field_simp [hx_pos.ne']
    linarith
  have hx_log : x * (Real.log e - Real.log x) ≤ e - x := by
    have := mul_le_mul_of_nonneg_left hlog_div hx_pos.le
    rw [mul_div_cancel₀ _ hx_pos.ne'] at this
    exact this
  have hsplit : e * (t / (M : ℝ) - 1) - x * (Real.log x - 1) =
      (e - x) * (Real.log e - 1) + x * (Real.log e - Real.log x) := by rw [hloge]; ring
  have hle1 : (e - x) * (Real.log e - 1) + (e - x) = (e - x) * (t / (M : ℝ)) := by rw [hloge]; ring
  have hle2 : (e - x) * (t / (M : ℝ)) ≤ 1 * (t / (M : ℝ)) :=
    mul_le_mul_of_nonneg_right he_lt.le (by linarith)
  change e * (t / (M : ℝ) - 1) - x * (Real.log x - 1) ≤ t / (M : ℝ)
  linarith

lemma mul_log_sub_one_mono {a b : ℝ} (ha : Real.exp 1 ≤ a) (hab : a ≤ b) :
    a * (Real.log a - 1) ≤ b * (Real.log b - 1) := by
  have ha_pos : 0 < a := lt_of_lt_of_le (Real.exp_pos 1) ha
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
  have hlog_a : 1 ≤ Real.log a := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) ha
  have h1 : a * (Real.log a - 1) ≤ b * (Real.log a - 1) :=
    mul_le_mul_of_nonneg_right hab (sub_nonneg.mpr hlog_a)
  have h2 : b * (Real.log a - 1) ≤ b * (Real.log b - 1) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.log_le_log ha_pos hab) 1) hb_pos.le
  exact h1.trans h2

lemma int_ceil_div_ge (a : ℤ) {b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((-((-a) / (b : ℤ)) : ℤ) : ℝ) := by
  have hbZ : (0 : ℤ) < (b : ℤ) := Int.natCast_pos.mpr hb
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hmod : 0 ≤ (-a) % (b : ℤ) := Int.emod_nonneg (-a) hbZ.ne'
  have hdiv : (b : ℤ) * ((-a) / (b : ℤ)) + (-a) % (b : ℤ) = -a := Int.mul_ediv_add_emod (-a) (b : ℤ)
  have hZ : a ≤ (b : ℤ) * (-((-a) / (b : ℤ))) := by linarith
  exact (div_le_iff₀' hbR).mpr (by exact_mod_cast hZ)

lemma nat_le_cdiv_real (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (cdiv a b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [div_le_iff₀ hbR]
  have h1 : a ≤ cdiv a b * b := by
    dsimp [cdiv]
    have hlt := Nat.mod_lt (a + b - 1) hb
    have hdiv := Nat.div_add_mod (a + b - 1) b
    rw [mul_comm] at hdiv
    omega
  exact_mod_cast h1

def phiSt (wcB logBLo56 : ℕ) (st : WheelLarge30.MobState) (U : ℕ) (t : ℝ) : ℝ :=
  WheelLarge30.alpha37 * ((st.H_lo : ℝ) / (Q56 : ℝ)) * (Real.exp (t / (M : ℝ)) * (t / (M : ℝ) - 1))
  - WheelLarge30.alpha37 * ((st.H_hi : ℝ) / (Q56 : ℝ)) * ((U : ℝ) / (M : ℝ))
  + WheelLarge30.alpha37 * (B : ℝ) * (st.M_int : ℝ)
  - (wcB : ℝ) * ((st.L_hi : ℝ) / (Q56 : ℝ))
  - WheelLarge30.err37 * ((2 * ((U : ℝ) / (M : ℝ)) - (logBLo56 : ℝ) / (Q56 : ℝ)) * (st.A_int : ℝ) - (st.AL_lo : ℝ) / (Q56 : ℝ))

def realLargeLB (wcB : ℕ) (mu : ℕ → ℤ) (D0 : ℕ) (x : ℕ) : ℝ :=
  WheelLarge30.alpha37 * (x : ℝ) * (Real.log (x : ℝ) - 1) * WheelLarge30.H_real mu D0
  + WheelLarge30.alpha37 * (B : ℝ) * WheelLarge30.M_real mu D0
  - (wcB : ℝ) * WheelLarge30.L_real mu D0
  - WheelLarge30.err37 * ((2 * Real.log (x : ℝ) - Real.log (B : ℝ)) * WheelLarge30.A_real mu D0 -
      WheelLarge30.AL_real mu D0)

lemma realLargeLB_ge_phiSt
    {wcB logBLo56 U : ℕ} {st : WheelLarge30.MobState} {t : ℝ}
    (hst : st.Valid WheelLarge30.roughMu) (hD1 : 1 ≤ st.D)
    (htU : t ≤ (U : ℝ)) (htM : 1 ≤ t / (M : ℝ))
    (hlogB : (logBLo56 : ℝ) ≤ (Q56 : ℝ) * Real.log (B : ℝ))
    (hxB : B ≤ ⌊Real.exp (t / (M : ℝ))⌋₊) :
    phiSt wcB logBLo56 st U t ≤
      realLargeLB wcB WheelLarge30.roughMu st.D ⌊Real.exp (t / (M : ℝ))⌋₊ := by
  let x : ℕ := ⌊Real.exp (t / (M : ℝ))⌋₊
  have hQ56 : (0 : ℝ) < (Q56 : ℝ) := by unfold Q56; positivity
  have hM : (0 : ℝ) < (M : ℝ) := by unfold M; positivity
  have ha37 : 0 ≤ WheelLarge30.alpha37 := by unfold WheelLarge30.alpha37; norm_num
  have herr37 : 0 ≤ WheelLarge30.err37 := by unfold WheelLarge30.err37; norm_num
  have hx_ge_B : (B : ℝ) ≤ (x : ℝ) := by exact_mod_cast hxB
  have hB_ge3 : Real.exp 1 ≤ (B : ℝ) :=
    (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3).trans (by norm_num [B])
  have hx_ge_e1 : Real.exp 1 ≤ (x : ℝ) := hB_ge3.trans hx_ge_B
  have hx_pos : (0 : ℝ) < (x : ℝ) := lt_of_lt_of_le (Real.exp_pos 1) hx_ge_e1
  have hlogx_ge1 : 1 ≤ Real.log (x : ℝ) := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx_ge_e1
  have hxlog_nonneg : 0 ≤ (x : ℝ) * (Real.log (x : ℝ) - 1) :=
    mul_nonneg hx_pos.le (sub_nonneg.mpr hlogx_ge1)
  have hQ56_w : (WheelLarge30.Q56 : ℝ) = (Q56 : ℝ) := by rw [wl_Q56_eq]
  have hH_lo : (st.H_lo : ℝ) / (Q56 : ℝ) ≤ WheelLarge30.H_real WheelLarge30.roughMu st.D := by
    simpa [hQ56_w] using hst.2.1
  have hH_hi : WheelLarge30.H_real WheelLarge30.roughMu st.D ≤ (st.H_hi : ℝ) / (Q56 : ℝ) := by
    simpa [hQ56_w] using hst.2.2.1
  have hH_lo_le_hi : (st.H_lo : ℝ) / (Q56 : ℝ) ≤ (st.H_hi : ℝ) / (Q56 : ℝ) := hH_lo.trans hH_hi
  have hgap := exp_mul_sub_one_floor_gap t htM
  have ht_div_le : t / (M : ℝ) ≤ (U : ℝ) / (M : ℝ) := div_le_div_of_nonneg_right htU hM.le
  have hterm1 :
      WheelLarge30.alpha37 * ((st.H_lo : ℝ) / (Q56 : ℝ)) * (Real.exp (t / (M : ℝ)) * (t / (M : ℝ) - 1))
        - WheelLarge30.alpha37 * ((st.H_hi : ℝ) / (Q56 : ℝ)) * ((U : ℝ) / (M : ℝ)) ≤
      WheelLarge30.alpha37 * (x : ℝ) * (Real.log (x : ℝ) - 1) * WheelLarge30.H_real WheelLarge30.roughMu st.D := by
    have h1 := mul_le_mul_of_nonneg_right hH_lo hxlog_nonneg
    have hgap_x : Real.exp (t / (M : ℝ)) * (t / (M : ℝ) - 1) - t / (M : ℝ) ≤
        (x : ℝ) * (Real.log (x : ℝ) - 1) := by dsimp [x]; linarith
    have h2 := mul_le_mul_of_nonneg_left hgap_x (div_nonneg (Nat.cast_nonneg st.H_lo) hQ56.le)
    have h3 : (st.H_lo : ℝ) / (Q56 : ℝ) * (t / (M : ℝ)) ≤ (st.H_hi : ℝ) / (Q56 : ℝ) * ((U : ℝ) / (M : ℝ)) :=
      mul_le_mul hH_lo_le_hi ht_div_le (by linarith) (div_nonneg (Nat.cast_nonneg st.H_hi) hQ56.le)
    have h4 : (st.H_lo : ℝ) / (Q56 : ℝ) * (Real.exp (t / (M : ℝ)) * (t / (M : ℝ) - 1)) -
        (st.H_hi : ℝ) / (Q56 : ℝ) * ((U : ℝ) / (M : ℝ)) ≤
        WheelLarge30.H_real WheelLarge30.roughMu st.D * ((x : ℝ) * (Real.log (x : ℝ) - 1)) := by linarith
    have h5 := mul_le_mul_of_nonneg_left h4 ha37
    linarith
  have hM_eq := hst.2.2.2.1
  have hL_le : WheelLarge30.L_real WheelLarge30.roughMu st.D ≤ (st.L_hi : ℝ) / (Q56 : ℝ) := by
    simpa [hQ56_w] using hst.2.2.2.2.2.1
  have hterm3 := mul_le_mul_of_nonneg_left hL_le (Nat.cast_nonneg wcB)
  have hlogx_le : Real.log (x : ℝ) ≤ (U : ℝ) / (M : ℝ) := by
    have := (Real.log_le_iff_le_exp hx_pos).mpr (Nat.floor_le (Real.exp_pos _).le)
    linarith
  have hlogB_ge : (logBLo56 : ℝ) / (Q56 : ℝ) ≤ Real.log (B : ℝ) := (div_le_iff₀ hQ56).mpr (by linarith)
  have hterm5 :
      (2 * Real.log (x : ℝ) - Real.log (B : ℝ)) * WheelLarge30.A_real WheelLarge30.roughMu st.D -
        WheelLarge30.AL_real WheelLarge30.roughMu st.D ≤
      (2 * ((U : ℝ) / (M : ℝ)) - (logBLo56 : ℝ) / (Q56 : ℝ)) * (st.A_int : ℝ) - (st.AL_lo : ℝ) / (Q56 : ℝ) := by
    rw [hst.2.2.2.2.2.2.1]
    have hmul := mul_le_mul_of_nonneg_right
      (by linarith : 2 * Real.log (x : ℝ) - Real.log (B : ℝ) ≤ 2 * ((U : ℝ) / (M : ℝ)) - (logBLo56 : ℝ) / (Q56 : ℝ))
      (Nat.cast_nonneg st.A_int)
    have hAL_ge : (st.AL_lo : ℝ) / (Q56 : ℝ) ≤ WheelLarge30.AL_real WheelLarge30.roughMu st.D := by
      simpa [hQ56_w] using hst.2.2.2.2.2.2.2
    linarith
  have herr_term := mul_le_mul_of_nonneg_left hterm5 herr37
  dsimp [phiSt, realLargeLB]
  rw [hM_eq]
  linarith

lemma phiSt_mid_le_realLargeLB_tangent
    {wcB logBLo56 U : ℕ} {st : WheelLarge30.MobState} {t : ℝ}
    (hUL : L ≤ U) (htM : 1 ≤ t / (M : ℝ))
    (hst : st.Valid WheelLarge30.roughMu) (hD1 : 1 ≤ st.D)
    (htU : t ≤ (U : ℝ)) (hlogB : (logBLo56 : ℝ) ≤ (Q56 : ℝ) * Real.log (B : ℝ))
    (hxB : B ≤ ⌊Real.exp (t / (M : ℝ))⌋₊) :
    phiSt wcB logBLo56 st U ((U : ℝ) - (L : ℝ) / 2) +
      (WheelLarge30.alpha37 * ((st.H_lo : ℝ) / (Q56 : ℝ)) *
        (Real.exp (((U : ℝ) - (L : ℝ) / 2) / (M : ℝ)) * (((U : ℝ) - (L : ℝ) / 2) / (M : ℝ)) / (M : ℝ))) *
        (t - ((U : ℝ) - (L : ℝ) / 2)) ≤
      realLargeLB wcB WheelLarge30.roughMu st.D ⌊Real.exp (t / (M : ℝ))⌋₊ := by
  have hm0 : 0 ≤ (U : ℝ) - (L : ℝ) / 2 := by
    have : (L : ℝ) ≤ (U : ℝ) := by exact_mod_cast hUL
    linarith [show (0 : ℝ) ≤ (L : ℝ) by unfold L; norm_num]
  have htan := exp_mul_sub_one_tangent ((U : ℝ) - (L : ℝ) / 2) t hm0
  have ha37 : 0 ≤ WheelLarge30.alpha37 := by unfold WheelLarge30.alpha37; norm_num
  have hQ56 : (0 : ℝ) < (Q56 : ℝ) := by unfold Q56; positivity
  have hcoef : 0 ≤ WheelLarge30.alpha37 * ((st.H_lo : ℝ) / (Q56 : ℝ)) :=
    mul_nonneg ha37 (div_nonneg (Nat.cast_nonneg _) hQ56.le)
  have h1 := @realLargeLB_ge_phiSt wcB logBLo56 U st t hst hD1 htU htM hlogB hxB
  have h2 := mul_le_mul_of_nonneg_left htan hcoef
  have hmul_eq :
      (WheelLarge30.alpha37 * ((st.H_lo : ℝ) / (Q56 : ℝ)) *
        (Real.exp (((U : ℝ) - (L : ℝ) / 2) / (M : ℝ)) * (((U : ℝ) - (L : ℝ) / 2) / (M : ℝ)) / (M : ℝ))) *
        (t - ((U : ℝ) - (L : ℝ) / 2)) =
      (WheelLarge30.alpha37 * ((st.H_lo : ℝ) / (Q56 : ℝ))) *
        (Real.exp (((U : ℝ) - (L : ℝ) / 2) / (M : ℝ)) * (((U : ℝ) - (L : ℝ) / 2) / (M : ℝ)) *
          ((t - ((U : ℝ) - (L : ℝ) / 2)) / (M : ℝ))) := by ring
  rw [hmul_eq]
  dsimp [phiSt] at h1 ⊢
  linarith [h1, h2]

lemma largeRampSum_st_mid_lower
    {wcB logBLo56 U : ℕ} {st : WheelLarge30.MobState}
    (hst : st.Valid WheelLarge30.roughMu) (hD1 : 1 ≤ st.D)
    (hjMin : jMin ≤ U) (hjMax : U ≤ jMax)
    (hD_lo : st.D ≤ ⌊Real.exp (((U - L : ℕ) : ℝ) / (M : ℝ))⌋₊ / B)
    (hz : ∀ d, st.D < d → d ≤ node U / B → WheelLarge30.roughMu d = 0)
    (hD_max : node U / B ≤ DMax)
    (hwcB : wcB = Spec.wheelCount wheel (B : ℝ))
    (hlogB : (logBLo56 : ℝ) ≤ (Q56 : ℝ) * Real.log (B : ℝ)) :
    phiSt wcB logBLo56 st U ((U : ℝ) - (L : ℝ) / 2) ≤ largeRampSum U := by
  have hL : (0 : ℝ) < (L : ℝ) := by unfold L; norm_num
  have hM : (0 : ℝ) < (M : ℝ) := by unfold M; positivity
  have hUL : L ≤ U := by
    have h1 : jMin ≤ U := hjMin; dsimp only [L, jMin] at h1 ⊢; omega
  have hUM : M ≤ U - L := by
    have h1 : jMin ≤ U := hjMin; dsimp only [M, L, jMin] at h1 ⊢; omega
  apply largeRampSum_ge_of_affine_ptwise (phiSt wcB logBLo56 st U ((U : ℝ) - (L : ℝ) / 2))
    (WheelLarge30.alpha37 * ((st.H_lo : ℝ) / (Q56 : ℝ)) *
      (Real.exp (((U : ℝ) - (L : ℝ) / 2) / (M : ℝ)) * (((U : ℝ) - (L : ℝ) / 2) / (M : ℝ)) / (M : ℝ)))
  intro t ht
  have htM : 1 ≤ t / (M : ℝ) := by
    have h1 : (M : ℝ) ≤ (U : ℝ) - (L : ℝ) := by exact_mod_cast hUM
    exact (le_div_iff₀ hM).mpr (by linarith [ht.1])
  have hx_ge_lo : ⌊Real.exp (((U - L : ℕ) : ℝ) / (M : ℝ))⌋₊ ≤ ⌊Real.exp (t / (M : ℝ))⌋₊ := by
    apply Nat.floor_mono; apply Real.exp_le_exp.mpr
    rw [Nat.cast_sub hUL]
    exact div_le_div_of_nonneg_right ht.1 hM.le
  have hx_le_hi : ⌊Real.exp (t / (M : ℝ))⌋₊ ≤ node U :=
    Nat.floor_mono (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ht.2 hM.le))
  have hDt_ge : st.D ≤ ⌊Real.exp (t / (M : ℝ))⌋₊ / B := hD_lo.trans (Nat.div_le_div_right hx_ge_lo)
  have hDt_le : ⌊Real.exp (t / (M : ℝ))⌋₊ / B ≤ node U / B := Nat.div_le_div_right hx_le_hi
  have hxB : B ≤ ⌊Real.exp (t / (M : ℝ))⌋₊ := by
    have hmul := Nat.mul_le_mul_right B (hD1.trans hDt_ge)
    have hdm := Nat.div_mul_le_self ⌊Real.exp (t / (M : ℝ))⌋₊ B
    omega
  have hB_w : WheelLarge30.B ≤ ⌊Real.exp (t / (M : ℝ))⌋₊ := by rwa [wl_B_eq]
  have hD_w : ⌊Real.exp (t / (M : ℝ))⌋₊ / WheelLarge30.B ≤ WheelLarge30.DMax := by
    rw [wl_B_eq, wl_DMax_eq]; exact hDt_le.trans hD_max
  have hlarge := WheelLarge30.large_lower_bound (x := ⌊Real.exp (t / (M : ℝ))⌋₊) hB_w hD_w
  have hconst := WheelLarge30.mobius_const_of_zero hDt_ge (fun d hd1 hd2 => hz d hd1 (hd2.trans hDt_le))
  have hrew : realLargeLB wcB WheelLarge30.roughMu st.D ⌊Real.exp (t / (M : ℝ))⌋₊ =
      WheelLarge30.alpha37 * (⌊Real.exp (t / (M : ℝ))⌋₊ : ℝ) *
        (Real.log (⌊Real.exp (t / (M : ℝ))⌋₊ : ℝ) - 1) *
        WheelLarge30.H_real WheelLarge30.roughMu (⌊Real.exp (t / (M : ℝ))⌋₊ / WheelLarge30.B)
      + WheelLarge30.alpha37 * (WheelLarge30.B : ℝ) *
        WheelLarge30.M_real WheelLarge30.roughMu (⌊Real.exp (t / (M : ℝ))⌋₊ / WheelLarge30.B)
      - (WheelLarge30.wheelCount WheelLarge30.wheel (WheelLarge30.B : ℝ) : ℝ) *
        WheelLarge30.L_real WheelLarge30.roughMu (⌊Real.exp (t / (M : ℝ))⌋₊ / WheelLarge30.B)
      - WheelLarge30.err37 * ((2 * Real.log (⌊Real.exp (t / (M : ℝ))⌋₊ : ℝ) - Real.log (WheelLarge30.B : ℝ)) *
          WheelLarge30.A_real WheelLarge30.roughMu (⌊Real.exp (t / (M : ℝ))⌋₊ / WheelLarge30.B) -
          WheelLarge30.AL_real WheelLarge30.roughMu (⌊Real.exp (t / (M : ℝ))⌋₊ / WheelLarge30.B)) := by
    dsimp [realLargeLB]
    rw [wl_B_eq, hconst.1, hconst.2.1, hconst.2.2.1, hconst.2.2.2.1, hconst.2.2.2.2, hwcB, wl_wheel_eq]
    rfl
  have hpt_tan := @phiSt_mid_le_realLargeLB_tangent wcB logBLo56 U st t hUL htM hst hD1 ht.2 hlogB hxB
  rw [hrew] at hpt_tan
  exact hpt_tan.trans hlarge

def tileAffineUpper (wcB logBLo56 M2 M4 j0 K X0_lo X0_hi H_lo H_hi : ℕ)
    (M_int L_hi : ℤ) (A_int AL_lo : ℕ) : ℤ × ℤ :=
  let km := K - 1
  let km2 := Nat.pow km 2
  let poly1 := M2 + M + 1
  let sec1 := 4 * M2 + 2 * M * km + km2
  let c1_c := Int.ofNat (cdiv (840 * 999997036 * X0_hi * poly1) (1000000000 * M))
  let c1_s := Int.ofNat (cdiv (840 * 999997036 * X0_hi * poly1 * sec1) (1000000000 * 4 * M4))
  let sq_lo := Nat.sqrt X0_lo
  let c2_c := -Int.ofNat ((840 * M * 83 * sq_lo) / 100)
  let L0_num := j0 - 3 - M
  let exp2_num := 8 * M2 + 4 * M * km + km2
  let num3_c := 840 * 477757440 * H_lo * X0_lo * (M - 3) * exp2_num * (2 * L0_num * (2 * M - km) - km2)
  let num3_s := 840 * 477757440 * H_lo * X0_lo * (M - 3) * exp2_num * (2 * L0_num + 2 * M + km)
  let c3_c := -Int.ofNat (num3_c / (3212440751 * Q56 * 32 * M4)) +
    Int.ofNat (cdiv (840 * 477757440 * H_hi * (j0 + km)) (3212440751 * Q56))
  let c3_s := -Int.ofNat (num3_s / (3212440751 * Q56 * 16 * M4))
  let num4a := -(Int.ofNat (840 * M * 477757440 * B) * M_int)
  let num4b := Int.ofNat (840 * M * wcB) * L_hi
  let c4_c := -((-num4a) / 3212440751) + (-((-num4b) / Int.ofNat Q56))
  let c5_pos := Int.ofNat (cdiv (840 * 3464 * 2 * (j0 + km) * A_int) 25)
  let c5_neg := Int.ofNat ((840 * M * 3464 * (logBLo56 * A_int + AL_lo)) / (25 * Q56))
  (c1_c + c2_c + c3_c + c4_c + (c5_pos - c5_neg), c1_s + c3_s)

lemma tileAffine_h1_bound
    {M2 M4 j0 K X0_hi i : ℕ}
    (hK1 : 1 ≤ K) (hKmax : K ≤ tileMaxK) (hi : i < K)
    (hX_hi : Real.exp ((j0 : ℝ) / (M : ℝ)) ≤ (X0_hi : ℝ))
    (hM2 : M2 = M ^ 2) (hM4 : M4 = M2 ^ 2) :
    let km := K - 1
    (840 : ℝ) * (M : ℝ) * ((1 - 2964e-9 : ℝ) * (node (j0 + i + 1) : ℝ)) ≤
      (cdiv (840 * 999997036 * X0_hi * (M2 + M + 1)) (1000000000 * M) : ℝ) +
      (cdiv (840 * 999997036 * X0_hi * (M2 + M + 1) * (4 * M2 + 2 * M * km + Nat.pow km 2))
        (1000000000 * 4 * M4) : ℝ) * (i : ℝ) := by
  intro km
  have hM : (0 : ℝ) < (M : ℝ) := by unfold M; positivity
  have hM2R : (M2 : ℝ) = (M : ℝ) ^ 2 := by rw [hM2]; push_cast; rfl
  have hM4R : (M4 : ℝ) = (M : ℝ) ^ 4 := by rw [hM4, hM2]; push_cast; ring
  have hikm : i ≤ km := by omega
  have hkm_max : km ≤ 1023 := by dsimp only [km, tileMaxK] at hKmax ⊢; omega
  have hnode_le : (node (j0 + i + 1) : ℝ) ≤
      (X0_hi : ℝ) * Real.exp (1 / (M : ℝ)) * Real.exp ((i : ℝ) / (M : ℝ)) := by
    have harg : ((j0 + i + 1 : ℕ) : ℝ) / (M : ℝ) =
        (j0 : ℝ) / (M : ℝ) + 1 / (M : ℝ) + (i : ℝ) / (M : ℝ) := by push_cast; ring
    have hn : (node (j0 + i + 1) : ℝ) ≤
        Real.exp ((j0 : ℝ) / (M : ℝ)) * Real.exp (1 / (M : ℝ)) * Real.exp ((i : ℝ) / (M : ℝ)) := by
      calc (node (j0 + i + 1) : ℝ) ≤ Real.exp (((j0 + i + 1 : ℕ) : ℝ) / (M : ℝ)) :=
          Nat.floor_le (Real.exp_pos _).le
        _ = _ := by rw [harg, Real.exp_add, Real.exp_add]
    have hmul1 := mul_le_mul_of_nonneg_right hX_hi (Real.exp_pos (1 / (M : ℝ))).le
    exact hn.trans (mul_le_mul_of_nonneg_right hmul1 (Real.exp_pos ((i : ℝ) / (M : ℝ))).le)
  have hexp1 : Real.exp (1 / (M : ℝ)) ≤ ((M2 + M + 1 : ℕ) : ℝ) / ((M : ℝ) ^ 2) := by
    have ht := exp_upper_taylor1 (1 / (M : ℝ)) (by positivity) (by unfold M; norm_num)
    have hid : ((M2 + M + 1 : ℕ) : ℝ) / (M : ℝ) ^ 2 = 1 + 1 / (M : ℝ) + (1 / (M : ℝ)) ^ 2 := by
      push_cast; rw [hM2R]; field_simp [hM.ne']
    linarith
  have hexpi : Real.exp ((i : ℝ) / (M : ℝ)) ≤
      1 + ((4 * M2 + 2 * M * km + Nat.pow km 2 : ℕ) : ℝ) / (4 * (M : ℝ) ^ 3) * (i : ℝ) := by
    rcases Nat.eq_zero_or_pos km with hkm0 | hkm_pos
    · have hi0 : i = 0 := by omega
      subst hi0; simp
    · have hkmR : (0 : ℝ) < (km : ℝ) := Nat.cast_pos.mpr hkm_pos
      have hi_le_R : (i : ℝ) ≤ (km : ℝ) := by exact_mod_cast hikm
      have h1_sub : 0 ≤ 1 - (i : ℝ) / (km : ℝ) := sub_nonneg.mpr ((div_le_one hkmR).mpr hi_le_R)
      have hconv := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ ((km : ℝ) / (M : ℝ)))
        h1_sub (by positivity) (by ring : (1 - (i : ℝ) / (km : ℝ)) + (i : ℝ) / (km : ℝ) = 1)
      have hkm_le : (1 - (i : ℝ) / (km : ℝ)) * 0 + ((i : ℝ) / (km : ℝ)) * ((km : ℝ) / (M : ℝ)) =
          (i : ℝ) / (M : ℝ) := by field_simp [hkmR.ne']; ring
      simp only [smul_eq_mul, hkm_le, Real.exp_zero, mul_one] at hconv
      have ht3 := exp_upper_taylor3 ((km : ℝ) / (M : ℝ)) (by positivity)
        (by rw [div_le_iff₀ hM]; have hkr : (km : ℝ) ≤ 1023 := by exact_mod_cast hkm_max
            unfold M; linarith)
      have hcord : (Real.exp ((km : ℝ) / (M : ℝ)) - 1) / (km : ℝ) ≤
          ((4 * M2 + 2 * M * km + Nat.pow km 2 : ℕ) : ℝ) / (4 * (M : ℝ) ^ 3) := by
        have hid : ((4 * M2 + 2 * M * km + Nat.pow km 2 : ℕ) : ℝ) / (4 * (M : ℝ) ^ 3) * (km : ℝ) =
            ((km : ℝ) / (M : ℝ)) + ((km : ℝ) / (M : ℝ)) ^ 2 / 2 + ((km : ℝ) / (M : ℝ)) ^ 3 / 4 := by
          rw [show Nat.pow km 2 = km ^ 2 from rfl]; push_cast; rw [hM2R]; field_simp [hM.ne']; ring
        rw [div_le_iff₀ hkmR]; linarith
      have hlin : (1 - (i : ℝ) / (km : ℝ)) + (i : ℝ) / (km : ℝ) * Real.exp ((km : ℝ) / (M : ℝ)) =
          1 + (Real.exp ((km : ℝ) / (M : ℝ)) - 1) / (km : ℝ) * (i : ℝ) := by
        field_simp [hkmR.ne']; ring
      have hmul := mul_le_mul_of_nonneg_right hcord (Nat.cast_nonneg i)
      rw [hlin] at hconv
      linarith
  have hprod_le : (X0_hi : ℝ) * Real.exp (1 / (M : ℝ)) * Real.exp ((i : ℝ) / (M : ℝ)) ≤
      (X0_hi : ℝ) * (((M2 + M + 1 : ℕ) : ℝ) / (M : ℝ) ^ 2) *
        (1 + ((4 * M2 + 2 * M * km + Nat.pow km 2 : ℕ) : ℝ) / (4 * (M : ℝ) ^ 3) * (i : ℝ)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hexp1 (Nat.cast_nonneg _)) hexpi
      (Real.exp_pos _).le (mul_nonneg (Nat.cast_nonneg _) (by positivity))
  have h999 : (1 - 2964e-9 : ℝ) = (999997036 : ℝ) / 1000000000 := by norm_num
  have hstep1 :
      (840 : ℝ) * (M : ℝ) * ((1 - 2964e-9 : ℝ) * (node (j0 + i + 1) : ℝ)) ≤
        ((840 * 999997036 * X0_hi * (M2 + M + 1) : ℕ) : ℝ) / ((1000000000 * M : ℕ) : ℝ) +
        ((840 * 999997036 * X0_hi * (M2 + M + 1) * (4 * M2 + 2 * M * km + Nat.pow km 2) : ℕ) : ℝ) /
          ((1000000000 * 4 * M4 : ℕ) : ℝ) * (i : ℝ) := by
    have hcomb := mul_le_mul_of_nonneg_left (hnode_le.trans hprod_le)
      (by positivity : 0 ≤ (840 : ℝ) * (M : ℝ) * (1 - 2964e-9 : ℝ))
    rw [h999, mul_assoc] at hcomb
    rw [h999]
    refine hcomb.trans_eq ?_
    rw [show Nat.pow km 2 = km ^ 2 from rfl]; push_cast; rw [hM4R]; field_simp [hM.ne']; ring
  have hc1a := nat_le_cdiv_real (840 * 999997036 * X0_hi * (M2 + M + 1))
    (by unfold M; positivity : 0 < 1000000000 * M)
  have hc1b := nat_le_cdiv_real (840 * 999997036 * X0_hi * (M2 + M + 1) *
      (4 * M2 + 2 * M * km + Nat.pow km 2))
    (by rw [hM4, hM2]; unfold M; positivity : 0 < 1000000000 * 4 * M4)
  have hmul_b := mul_le_mul_of_nonneg_right hc1b (Nat.cast_nonneg i)
  linarith

lemma tileAffine_h2_bound
    {j0 X0_lo i : ℕ}
    (hX_lo : (X0_lo : ℝ) ≤ Real.exp ((j0 : ℝ) / (M : ℝ))) :
    ((840 * M * 83 * Nat.sqrt X0_lo / 100 : ℕ) : ℝ) ≤
      (840 : ℝ) * (M : ℝ) * (0.83 * Real.sqrt (node (j0 + i) : ℝ)) := by
  have hM : (0 : ℝ) < (M : ℝ) := by unfold M; positivity
  have hX_le_node : X0_lo ≤ node (j0 + i) := by
    have h0 : (X0_lo : ℝ) ≤ Real.exp (((j0 + i : ℕ) : ℝ) / (M : ℝ)) :=
      hX_lo.trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_add_right j0 i) hM.le))
    exact (Nat.le_floor_iff (Real.exp_pos _).le).mpr h0
  have hsq : (Nat.sqrt X0_lo : ℝ) ≤ Real.sqrt (node (j0 + i) : ℝ) := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg (Nat.sqrt X0_lo))]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (Nat.sqrt_le' X0_lo).trans hX_le_node)
  have hdiv : ((840 * M * 83 * Nat.sqrt X0_lo / 100 : ℕ) : ℝ) ≤
      (840 : ℝ) * (M : ℝ) * (83 / 100 : ℝ) * (Nat.sqrt X0_lo : ℝ) := by
    have h0 : ((840 * M * 83 * Nat.sqrt X0_lo / 100 : ℕ) : ℝ) ≤
        ((840 * M * 83 * Nat.sqrt X0_lo : ℕ) : ℝ) / (100 : ℝ) := Nat.cast_div_le
    refine h0.trans_eq ?_
    push_cast; ring
  have h83 : (0.83 : ℝ) = 83 / 100 := by norm_num
  have hmul_sq : (840 : ℝ) * (M : ℝ) * (83 / 100 : ℝ) * (Nat.sqrt X0_lo : ℝ) ≤
      (840 : ℝ) * (M : ℝ) * (0.83 * Real.sqrt (node (j0 + i) : ℝ)) := by
    rw [h83]
    have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (840 : ℝ) * (M : ℝ) * (83 / 100 : ℝ))
    linarith
  exact hdiv.trans hmul_sq

lemma tileAffine_h4_bound
    {wcB : ℕ} {st : WheelLarge30.MobState} :
    (840 : ℝ) * (M : ℝ) * (-(WheelLarge30.alpha37 * (B : ℝ) * (st.M_int : ℝ)) +
      (wcB : ℝ) * ((st.L_hi : ℝ) / (Q56 : ℝ))) ≤
      ((-(-(-(Int.ofNat (840 * M * 477757440 * B) * st.M_int)) / 3212440751) +
        -(-(Int.ofNat (840 * M * wcB) * st.L_hi) / Int.ofNat Q56) : ℤ) : ℝ) := by
  have hQ56 : (0 : ℝ) < (Q56 : ℝ) := by unfold Q56; positivity
  have ha37_eq : WheelLarge30.alpha37 = (477757440 : ℝ) / 3212440751 := rfl
  have ha := int_ceil_div_ge (-(Int.ofNat (840 * M * 477757440 * B) * st.M_int))
    (by decide : 0 < 3212440751)
  have hb := int_ceil_div_ge (Int.ofNat (840 * M * wcB) * st.L_hi)
    (by exact Nat.cast_pos.mp hQ56 : 0 < Q56)
  have hrew1 : ((840 : ℝ) * (M : ℝ) * (-(WheelLarge30.alpha37 * (B : ℝ) * (st.M_int : ℝ)))) =
      ((-(Int.ofNat (840 * M * 477757440 * B) * st.M_int) : ℤ) : ℝ) / ((3212440751 : ℕ) : ℝ) := by
    rw [ha37_eq]; simp only [Int.ofNat_eq_natCast]; push_cast; ring
  have hrew2 : ((840 : ℝ) * (M : ℝ) * ((wcB : ℝ) * ((st.L_hi : ℝ) / (Q56 : ℝ)))) =
      ((Int.ofNat (840 * M * wcB) * st.L_hi : ℤ) : ℝ) / (Q56 : ℝ) := by
    simp only [Int.ofNat_eq_natCast]; push_cast; ring
  have hq_coe : (Q56 : ℤ) = Int.ofNat Q56 := rfl
  rw [Int.cast_add, ← hq_coe]
  linarith

lemma tileAffine_h5_bound
    {logBLo56 j0 km i : ℕ} {st : WheelLarge30.MobState} (hikm : i ≤ km) :
    (840 : ℝ) * (M : ℝ) * (WheelLarge30.err37 * ((2 * (((j0 + i : ℕ) : ℝ) / (M : ℝ)) -
      (logBLo56 : ℝ) / (Q56 : ℝ)) * (st.A_int : ℝ) - (st.AL_lo : ℝ) / (Q56 : ℝ))) ≤
      (Int.ofNat (cdiv (840 * 3464 * 2 * (j0 + km) * st.A_int) 25) -
        Int.ofNat ((840 * M * 3464 * (logBLo56 * st.A_int + st.AL_lo)) / (25 * Q56)) : ℝ) := by
  have hM : (0 : ℝ) < (M : ℝ) := by unfold M; positivity
  have hQ56 : (0 : ℝ) < (Q56 : ℝ) := by unfold Q56; positivity
  have herr37_eq : WheelLarge30.err37 = (3464 : ℝ) / 25 := rfl
  have h5a1 : (840 : ℝ) * (M : ℝ) * ((3464 : ℝ) / 25 * (2 * (((j0 + i : ℕ) : ℝ) / (M : ℝ)) * (st.A_int : ℝ))) ≤
      ((840 * 3464 * 2 * (j0 + km) * st.A_int : ℕ) : ℝ) / (25 : ℝ) := by
    have hle_j : ((j0 + i : ℕ) : ℝ) ≤ ((j0 + km : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_left hikm j0
    have hmul := mul_le_mul_of_nonneg_left hle_j
      (by positivity : 0 ≤ (840 : ℝ) * ((3464 : ℝ) / 25) * 2 * (st.A_int : ℝ))
    refine (le_of_eq ?_).trans hmul |>.trans (le_of_eq ?_)
    · field_simp [hM.ne']
    · push_cast; ring
  have h5a := h5a1.trans (nat_le_cdiv_real _ (by decide : 0 < 25))
  have h5b1 : ((840 * M * 3464 * (logBLo56 * st.A_int + st.AL_lo) / (25 * Q56) : ℕ) : ℝ) ≤
      ((840 * M * 3464 * (logBLo56 * st.A_int + st.AL_lo) : ℕ) : ℝ) / ((25 * Q56 : ℕ) : ℝ) :=
    Nat.cast_div_le
  have h5b_eq : ((840 * M * 3464 * (logBLo56 * st.A_int + st.AL_lo) : ℕ) : ℝ) / ((25 * Q56 : ℕ) : ℝ) =
      (840 : ℝ) * (M : ℝ) * ((3464 : ℝ) / 25 * ((logBLo56 : ℝ) / (Q56 : ℝ) * (st.A_int : ℝ) +
        (st.AL_lo : ℝ) / (Q56 : ℝ))) := by
    push_cast; field_simp [hQ56.ne']
  have h5c1 : (Int.ofNat (cdiv (840 * 3464 * 2 * (j0 + km) * st.A_int) 25) : ℝ) =
      ((cdiv (840 * 3464 * 2 * (j0 + km) * st.A_int) 25 : ℕ) : ℝ) := rfl
  have h5c2 : (Int.ofNat ((840 * M * 3464 * (logBLo56 * st.A_int + st.AL_lo)) / (25 * Q56)) : ℝ) =
      (((840 * M * 3464 * (logBLo56 * st.A_int + st.AL_lo)) / (25 * Q56) : ℕ) : ℝ) := rfl
  rw [herr37_eq, h5c1, h5c2]
  linarith

lemma tileAffine_h3_div_lo
    {M2 M4 j0 X0_lo km i : ℕ} {st : WheelLarge30.MobState}
    (hkm_max : km ≤ 1023) (hjMin : jMin ≤ j0)
    (hX_lo : (X0_lo : ℝ) ≤ Real.exp ((j0 : ℝ) / (M : ℝ)))
    (hM2 : M2 = M ^ 2) (hM4 : M4 = M2 ^ 2) :
    (((840 * 477757440 * st.H_lo * X0_lo * (M - 3) * (8 * M2 + 4 * M * km + Nat.pow km 2) *
        (2 * (j0 - 3 - M) * (2 * M - km) - Nat.pow km 2)) / (3212440751 * Q56 * 32 * M4) : ℕ) : ℝ) +
    (((840 * 477757440 * st.H_lo * X0_lo * (M - 3) * (8 * M2 + 4 * M * km + Nat.pow km 2) *
        (2 * (j0 - 3 - M) + 2 * M + km)) / (3212440751 * Q56 * 16 * M4) : ℕ) : ℝ) * (i : ℝ) ≤
    (840 : ℝ) * (M : ℝ) * (WheelLarge30.alpha37 * ((st.H_lo : ℝ) / (Q56 : ℝ)) *
      (Real.exp (((j0 + i : ℕ) - (L : ℝ) / 2) / (M : ℝ)) *
        (((j0 + i : ℕ) - (L : ℝ) / 2) / (M : ℝ) - 1))) := by
  have hM : (0 : ℝ) < (M : ℝ) := by unfold M; positivity
  have hQ56 : (0 : ℝ) < (Q56 : ℝ) := by unfold Q56; positivity
  have hL6 : (L : ℝ) = 6 := by unfold L; norm_num
  have ha37_eq : WheelLarge30.alpha37 = (477757440 : ℝ) / 3212440751 := rfl
  have hM2R : (M2 : ℝ) = (M : ℝ) ^ 2 := by rw [hM2]; push_cast; rfl
  have hM4R : (M4 : ℝ) = (M : ℝ) ^ 4 := by rw [hM4, hM2]; push_cast; ring
  have hm_ge : (3 : ℕ) + M ≤ j0 := by dsimp only [M, jMin] at hjMin ⊢; omega
  have hL0_ge : M ≤ j0 - 3 - M := by dsimp only [M, jMin] at hjMin ⊢; omega
  have hM_ge3 : 3 ≤ M := by dsimp only [M]; decide
  have hkm_lt2M : km ≤ 2 * M := by dsimp only [M]; omega
  have hkm2_le : Nat.pow km 2 ≤ 2 * (j0 - 3 - M) * (2 * M - km) := by
    have hkm_sq : Nat.pow km 2 ≤ 1023 * 1023 := by
      rw [show Nat.pow km 2 = km ^ 2 from rfl, sq]; exact Nat.mul_le_mul hkm_max hkm_max
    have hmul_big : M * M ≤ (j0 - 3 - M) * (2 * M - km) :=
      Nat.mul_le_mul hL0_ge (by dsimp only [M]; omega)
    have hM2_val : 1023 * 1023 ≤ 2 * (M * M) := by unfold M; decide
    have h2_mul : 2 * (M * M) ≤ 2 * ((j0 - 3 - M) * (2 * M - km)) := Nat.mul_le_mul_left 2 hmul_big
    calc Nat.pow km 2 ≤ 1023 * 1023 := hkm_sq
      _ ≤ 2 * (M * M) := hM2_val
      _ ≤ 2 * ((j0 - 3 - M) * (2 * M - km)) := h2_mul
      _ = 2 * (j0 - 3 - M) * (2 * M - km) := (mul_assoc _ _ _).symm
  have harg_eq : (((j0 + i : ℕ) : ℝ) - (L : ℝ) / 2) / (M : ℝ) =
      (j0 : ℝ) / (M : ℝ) + (-3 : ℝ) / (M : ℝ) + (i : ℝ) / (M : ℝ) := by
    rw [hL6]; push_cast; ring
  have hsub1_eq : (((j0 + i : ℕ) : ℝ) - (L : ℝ) / 2) / (M : ℝ) - 1 =
      (((j0 - 3 - M : ℕ) : ℝ) + (i : ℝ)) / (M : ℝ) := by
    rw [hL6, Nat.sub_sub, Nat.cast_sub hm_ge]; push_cast; field_simp [hM.ne']; ring
  have hexp_m3 : ((M - 3 : ℕ) : ℝ) / (M : ℝ) ≤ Real.exp ((-3 : ℝ) / (M : ℝ)) := by
    rw [Nat.cast_sub hM_ge3]
    have := Real.add_one_le_exp ((-3 : ℝ) / (M : ℝ))
    linarith [show 1 + (-3 : ℝ) / (M : ℝ) = ((M : ℝ) - 3) / (M : ℝ) by field_simp [hM.ne']; ring]
  have htan := exp_mul_lin_tangent ((j0 - 3 - M : ℕ) : ℝ) ((km : ℝ) / 2) (i : ℝ) (by positivity)
  have hexp_um : ((8 * M2 + 4 * M * km + Nat.pow km 2 : ℕ) : ℝ) / (8 * (M : ℝ) ^ 2) ≤
      Real.exp (((km : ℝ) / 2) / (M : ℝ)) := by
    have ht := exp_lower_taylor (((km : ℝ) / 2) / (M : ℝ)) (by positivity)
    have hid : ((8 * M2 + 4 * M * km + Nat.pow km 2 : ℕ) : ℝ) / (8 * (M : ℝ) ^ 2) =
        1 + ((km : ℝ) / 2) / (M : ℝ) + (((km : ℝ) / 2) / (M : ℝ)) ^ 2 / 2 := by
      rw [show Nat.pow km 2 = km ^ 2 from rfl]; push_cast; rw [hM2R]; field_simp [hM.ne']; ring
    linarith
  have hlin_comb :
      (((8 * M2 + 4 * M * km + Nat.pow km 2 : ℕ) : ℝ) / (8 * (M : ℝ) ^ 2)) / (4 * (M : ℝ)) *
        (((2 * (j0 - 3 - M) * (2 * M - km) - Nat.pow km 2 : ℕ) : ℝ) +
          2 * ((2 * (j0 - 3 - M) + 2 * M + km : ℕ) : ℝ) * (i : ℝ)) ≤
        Real.exp ((i : ℝ) / (M : ℝ)) * (((j0 - 3 - M : ℕ) : ℝ) + (i : ℝ)) := by
    have hid_tan :
        Real.exp (((km : ℝ) / 2) / (M : ℝ)) * (((j0 - 3 - M : ℕ) : ℝ) + (km : ℝ) / 2) +
          Real.exp (((km : ℝ) / 2) / (M : ℝ)) *
            ((((j0 - 3 - M : ℕ) : ℝ) + (km : ℝ) / 2) / (M : ℝ) + 1) * ((i : ℝ) - (km : ℝ) / 2) =
        (Real.exp (((km : ℝ) / 2) / (M : ℝ)) / (4 * (M : ℝ))) *
          (((2 * (j0 - 3 - M) * (2 * M - km) - Nat.pow km 2 : ℕ) : ℝ) +
            2 * ((2 * (j0 - 3 - M) + 2 * M + km : ℕ) : ℝ) * (i : ℝ)) := by
      rw [Nat.cast_sub hkm2_le, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hkm_lt2M, show Nat.pow km 2 = km ^ 2 from rfl]
      push_cast; field_simp [hM.ne']; ring
    have hpos_coeff : 0 ≤ ((2 * (j0 - 3 - M) * (2 * M - km) - Nat.pow km 2 : ℕ) : ℝ) +
        2 * ((2 * (j0 - 3 - M) + 2 * M + km : ℕ) : ℝ) * (i : ℝ) := by positivity
    have hmul_exp := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hexp_um (by positivity : 0 ≤ 4 * (M : ℝ))) hpos_coeff
    linarith
  have hmain_prod :
      (X0_lo : ℝ) * (((M - 3 : ℕ) : ℝ) / (M : ℝ)) *
        ((((8 * M2 + 4 * M * km + Nat.pow km 2 : ℕ) : ℝ) / (8 * (M : ℝ) ^ 2)) / (4 * (M : ℝ)) *
          (((2 * (j0 - 3 - M) * (2 * M - km) - Nat.pow km 2 : ℕ) : ℝ) +
            2 * ((2 * (j0 - 3 - M) + 2 * M + km : ℕ) : ℝ) * (i : ℝ))) / (M : ℝ) ≤
      Real.exp (((j0 + i : ℕ) - (L : ℝ) / 2) / (M : ℝ)) *
        (((j0 + i : ℕ) - (L : ℝ) / 2) / (M : ℝ) - 1) := by
    have h1 : (X0_lo : ℝ) * (((M - 3 : ℕ) : ℝ) / (M : ℝ)) ≤
        Real.exp ((j0 : ℝ) / (M : ℝ)) * Real.exp ((-3 : ℝ) / (M : ℝ)) :=
      mul_le_mul hX_lo hexp_m3 (by positivity) (Real.exp_pos _).le
    have h2 := mul_le_mul h1 hlin_comb (by positivity) (by positivity)
    have h3 := div_le_div_of_nonneg_right h2 hM.le
    refine h3.trans_eq ?_
    rw [hsub1_eq, harg_eq, Real.exp_add, Real.exp_add]
    ring
  have hfloor1 : (((840 * 477757440 * st.H_lo * X0_lo * (M - 3) * (8 * M2 + 4 * M * km + Nat.pow km 2) *
      (2 * (j0 - 3 - M) * (2 * M - km) - Nat.pow km 2)) / (3212440751 * Q56 * 32 * M4) : ℕ) : ℝ) ≤
      ((840 * 477757440 * st.H_lo * X0_lo * (M - 3) * (8 * M2 + 4 * M * km + Nat.pow km 2) *
        (2 * (j0 - 3 - M) * (2 * M - km) - Nat.pow km 2) : ℕ) : ℝ) / ((3212440751 * Q56 * 32 * M4 : ℕ) : ℝ) :=
    Nat.cast_div_le
  have hfloor2 : (((840 * 477757440 * st.H_lo * X0_lo * (M - 3) * (8 * M2 + 4 * M * km + Nat.pow km 2) *
      (2 * (j0 - 3 - M) + 2 * M + km)) / (3212440751 * Q56 * 16 * M4) : ℕ) : ℝ) ≤
      ((840 * 477757440 * st.H_lo * X0_lo * (M - 3) * (8 * M2 + 4 * M * km + Nat.pow km 2) *
        (2 * (j0 - 3 - M) + 2 * M + km) : ℕ) : ℝ) / ((3212440751 * Q56 * 16 * M4 : ℕ) : ℝ) :=
    Nat.cast_div_le
  have hmul_c : (840 : ℝ) * (M : ℝ) * (WheelLarge30.alpha37 * ((st.H_lo : ℝ) / (Q56 : ℝ))) ≥ 0 := by
    rw [ha37_eq]; positivity
  have hcomb := mul_le_mul_of_nonneg_left hmain_prod hmul_c
  have hid_exact :
      (840 : ℝ) * (M : ℝ) * (WheelLarge30.alpha37 * ((st.H_lo : ℝ) / (Q56 : ℝ))) *
        ((X0_lo : ℝ) * (((M - 3 : ℕ) : ℝ) / (M : ℝ)) *
          ((((8 * M2 + 4 * M * km + Nat.pow km 2 : ℕ) : ℝ) / (8 * (M : ℝ) ^ 2)) / (4 * (M : ℝ)) *
            (((2 * (j0 - 3 - M) * (2 * M - km) - Nat.pow km 2 : ℕ) : ℝ) +
              2 * ((2 * (j0 - 3 - M) + 2 * M + km : ℕ) : ℝ) * (i : ℝ))) / (M : ℝ)) =
      ((840 * 477757440 * st.H_lo * X0_lo * (M - 3) * (8 * M2 + 4 * M * km + Nat.pow km 2) *
        (2 * (j0 - 3 - M) * (2 * M - km) - Nat.pow km 2) : ℕ) : ℝ) / ((3212440751 * Q56 * 32 * M4 : ℕ) : ℝ) +
      ((840 * 477757440 * st.H_lo * X0_lo * (M - 3) * (8 * M2 + 4 * M * km + Nat.pow km 2) *
        (2 * (j0 - 3 - M) + 2 * M + km) : ℕ) : ℝ) / ((3212440751 * Q56 * 16 * M4 : ℕ) : ℝ) * (i : ℝ) := by
    have hsub : ((2 * (j0 - 3 - M) * (2 * M - km) - Nat.pow km 2 : ℕ) : ℝ) =
        (2 : ℝ) * ((j0 - 3 - M : ℕ) : ℝ) * ((2 : ℝ) * (M : ℝ) - (km : ℝ)) - (km : ℝ) ^ 2 := by
      rw [Nat.cast_sub hkm2_le, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hkm_lt2M, show Nat.pow km 2 = km ^ 2 from rfl]
      push_cast; ring
    simp only [Nat.cast_mul, Nat.cast_add]
    rw [ha37_eq, hsub, Nat.cast_sub hM_ge3, show Nat.pow km 2 = km ^ 2 from rfl, hM4R]
    push_cast; field_simp [hM.ne', hQ56.ne']; ring
  have hmul_f2 := mul_le_mul_of_nonneg_right hfloor2 (Nat.cast_nonneg i)
  linarith

lemma tileAffine_h3_bound
    {M2 M4 j0 X0_lo km i : ℕ} {st : WheelLarge30.MobState}
    (hikm : i ≤ km) (hkm_max : km ≤ 1023) (hjMin : jMin ≤ j0)
    (hX_lo : (X0_lo : ℝ) ≤ Real.exp ((j0 : ℝ) / (M : ℝ)))
    (hM2 : M2 = M ^ 2) (hM4 : M4 = M2 ^ 2) :
    (Int.ofNat ((840 * 477757440 * st.H_lo * X0_lo * (M - 3) * (8 * M2 + 4 * M * km + Nat.pow km 2) *
        (2 * (j0 - 3 - M) * (2 * M - km) - Nat.pow km 2)) / (3212440751 * Q56 * 32 * M4)) : ℝ) +
    (Int.ofNat ((840 * 477757440 * st.H_lo * X0_lo * (M - 3) * (8 * M2 + 4 * M * km + Nat.pow km 2) *
        (2 * (j0 - 3 - M) + 2 * M + km)) / (3212440751 * Q56 * 16 * M4)) : ℝ) * (i : ℝ) -
    (cdiv (840 * 477757440 * st.H_hi * (j0 + km)) (3212440751 * Q56) : ℝ) ≤
    (840 : ℝ) * (M : ℝ) * (WheelLarge30.alpha37 * ((st.H_lo : ℝ) / (Q56 : ℝ)) *
      (Real.exp (((j0 + i : ℕ) - (L : ℝ) / 2) / (M : ℝ)) *
        (((j0 + i : ℕ) - (L : ℝ) / 2) / (M : ℝ) - 1)) -
      WheelLarge30.alpha37 * ((st.H_hi : ℝ) / (Q56 : ℝ)) * (((j0 + i : ℕ) : ℝ) / (M : ℝ))) := by
  have hM : (0 : ℝ) < (M : ℝ) := by unfold M; positivity
  have hQ56 : (0 : ℝ) < (Q56 : ℝ) := by unfold Q56; positivity
  have ha37_eq : WheelLarge30.alpha37 = (477757440 : ℝ) / 3212440751 := rfl
  have hdiv_hi :
      (840 : ℝ) * (M : ℝ) * (WheelLarge30.alpha37 * ((st.H_hi : ℝ) / (Q56 : ℝ)) * (((j0 + i : ℕ) : ℝ) / (M : ℝ))) ≤
        (cdiv (840 * 477757440 * st.H_hi * (j0 + km)) (3212440751 * Q56) : ℝ) := by
    have hle_j : ((j0 + i : ℕ) : ℝ) ≤ ((j0 + km : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_left hikm j0
    have h1 : (840 : ℝ) * (M : ℝ) * (((477757440 : ℝ) / 3212440751) * ((st.H_hi : ℝ) / (Q56 : ℝ)) *
          (((j0 + i : ℕ) : ℝ) / (M : ℝ))) ≤
        ((840 * 477757440 * st.H_hi * (j0 + km) : ℕ) : ℝ) / ((3212440751 * Q56 : ℕ) : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hle_j
        (by positivity : 0 ≤ (840 : ℝ) * ((477757440 : ℝ) / 3212440751) * ((st.H_hi : ℝ) / (Q56 : ℝ)))
      refine (le_of_eq ?_).trans hmul |>.trans (le_of_eq ?_)
      · field_simp [hM.ne', hQ56.ne']
      · push_cast; field_simp [hQ56.ne']; ring
    rw [ha37_eq]
    exact h1.trans (nat_le_cdiv_real _ (by unfold Q56; positivity))
  have hdiv_lo := @tileAffine_h3_div_lo M2 M4 j0 X0_lo km i st hkm_max hjMin hX_lo hM2 hM4
  have hc3_1 : (Int.ofNat ((840 * 477757440 * st.H_lo * X0_lo * (M - 3) * (8 * M2 + 4 * M * km + Nat.pow km 2) *
      (2 * (j0 - 3 - M) * (2 * M - km) - Nat.pow km 2)) / (3212440751 * Q56 * 32 * M4)) : ℝ) =
      (((840 * 477757440 * st.H_lo * X0_lo * (M - 3) * (8 * M2 + 4 * M * km + Nat.pow km 2) *
        (2 * (j0 - 3 - M) * (2 * M - km) - Nat.pow km 2)) / (3212440751 * Q56 * 32 * M4) : ℕ) : ℝ) := rfl
  have hc3_2 : (Int.ofNat ((840 * 477757440 * st.H_lo * X0_lo * (M - 3) * (8 * M2 + 4 * M * km + Nat.pow km 2) *
      (2 * (j0 - 3 - M) + 2 * M + km)) / (3212440751 * Q56 * 16 * M4)) : ℝ) =
      (((840 * 477757440 * st.H_lo * X0_lo * (M - 3) * (8 * M2 + 4 * M * km + Nat.pow km 2) *
        (2 * (j0 - 3 - M) + 2 * M + km)) / (3212440751 * Q56 * 16 * M4) : ℕ) : ℝ) := rfl
  rw [hc3_1, hc3_2]
  linarith

lemma tileAffine_c1_c2_c3_c4_c5
    {wcB logBLo56 M2 M4 j0 K X0_lo X0_hi i : ℕ} {st : WheelLarge30.MobState}
    (hK1 : 1 ≤ K) (hKmax : K ≤ tileMaxK) (hi : i < K)
    (hjMin : jMin ≤ j0)
    (hX_lo : (X0_lo : ℝ) ≤ Real.exp ((j0 : ℝ) / (M : ℝ)))
    (hX_hi : Real.exp ((j0 : ℝ) / (M : ℝ)) ≤ (X0_hi : ℝ))
    (hM2 : M2 = M ^ 2) (hM4 : M4 = M2 ^ 2) :
    let U := j0 + i
    ((commonScale : ℝ) * (M : ℝ)) * ((1 - 2964e-9 : ℝ) * (node (U + 1) : ℝ) -
      0.83 * Real.sqrt (node U : ℝ) - phiSt wcB logBLo56 st U ((U : ℝ) - (L : ℝ) / 2)) ≤
      (((tileAffineUpper wcB logBLo56 M2 M4 j0 K X0_lo X0_hi st.H_lo st.H_hi
          st.M_int st.L_hi st.A_int st.AL_lo).1 +
        (tileAffineUpper wcB logBLo56 M2 M4 j0 K X0_lo X0_hi st.H_lo st.H_hi
          st.M_int st.L_hi st.A_int st.AL_lo).2 * (i : ℤ) : ℤ) : ℝ) := by
  have hS840 : (commonScale : ℝ) = 840 := by unfold commonScale; norm_num
  let km : ℕ := K - 1
  have hikm : i ≤ km := by omega
  have hkm_max : km ≤ 1023 := by dsimp only [km, tileMaxK] at hKmax ⊢; omega
  have h1_bound := @tileAffine_h1_bound M2 M4 j0 K X0_hi i hK1 hKmax hi hX_hi hM2 hM4
  have h2_bound := @tileAffine_h2_bound j0 X0_lo i hX_lo
  have h3_bound := @tileAffine_h3_bound M2 M4 j0 X0_lo km i st hikm hkm_max hjMin hX_lo hM2 hM4
  have h4_bound := @tileAffine_h4_bound wcB st
  have h5_bound := @tileAffine_h5_bound logBLo56 j0 km i st hikm
  have htau : tileAffineUpper wcB logBLo56 M2 M4 j0 K X0_lo X0_hi st.H_lo st.H_hi
      st.M_int st.L_hi st.A_int st.AL_lo =
      (Int.ofNat (cdiv (840 * 999997036 * X0_hi * (M2 + M + 1)) (1000000000 * M)) +
        (-Int.ofNat ((840 * M * 83 * Nat.sqrt X0_lo) / 100)) +
        (-Int.ofNat ((840 * 477757440 * st.H_lo * X0_lo * (M - 3) * (8 * M2 + 4 * M * km + Nat.pow km 2) *
          (2 * (j0 - 3 - M) * (2 * M - km) - Nat.pow km 2)) / (3212440751 * Q56 * 32 * M4)) +
          Int.ofNat (cdiv (840 * 477757440 * st.H_hi * (j0 + km)) (3212440751 * Q56))) +
        (-((-(-(Int.ofNat (840 * M * 477757440 * B) * st.M_int)) / 3212440751)) +
          (-((-(Int.ofNat (840 * M * wcB) * st.L_hi)) / Int.ofNat Q56))) +
        (Int.ofNat (cdiv (840 * 3464 * 2 * (j0 + km) * st.A_int) 25) -
          Int.ofNat ((840 * M * 3464 * (logBLo56 * st.A_int + st.AL_lo)) / (25 * Q56))),
       Int.ofNat (cdiv (840 * 999997036 * X0_hi * (M2 + M + 1) * (4 * M2 + 2 * M * km + Nat.pow km 2))
          (1000000000 * 4 * M4)) +
        (-Int.ofNat ((840 * 477757440 * st.H_lo * X0_lo * (M - 3) * (8 * M2 + 4 * M * km + Nat.pow km 2) *
          (2 * (j0 - 3 - M) + 2 * M + km)) / (3212440751 * Q56 * 16 * M4)))) := rfl
  rw [htau]
  dsimp only [phiSt]
  simp only [Int.ofNat_eq_natCast, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast] at h3_bound h4_bound h5_bound ⊢
  rw [hS840]
  linarith

def crossPenUpper (wcB logBLo56 logBHi56 U X_hi d llo lhi : ℕ) : ℕ :=
  let diffAB := Int.ofNat (3212440751 * wcB) - Int.ofNat (477757440 * B)
  let absAB := if 0 ≤ diffAB then diffAB.toNat else (-diffAB).toNat
  let tA := cdiv (840 * M * absAB * (logBHi56 + lhi)) (3212440751 * Q56)
  let lb_num := logBLo56 + llo
  let drift_num := X_hi * (U - M) * Q56 - B * d * (M * lb_num - M * Q56)
  let tB := cdiv (840 * 477757440 * drift_num) (3212440751 * d * Q56)
  let tC := cdiv (840 * 3464 * (2 * U * Q56 - M * lb_num)) (25 * Q56)
  tA + tB + tC

lemma realLargeLB_diff_cross
    {wcB logBLo56 logBHi56 U X0_hi d llo lhi : ℕ}
    (st0 : WheelLarge30.MobState)
    (hd1 : 1 ≤ d) (hMU : M ≤ U)
    (hmu : WheelLarge30.roughMu d = 1 ∨ WheelLarge30.roughMu d = -1)
    (hlogNat : (llo : ℝ) ≤ (Q56 : ℝ) * Real.log (d : ℝ) ∧ (Q56 : ℝ) * Real.log (d : ℝ) ≤ (lhi : ℝ))
    (hlogB : (logBLo56 : ℝ) ≤ (Q56 : ℝ) * Real.log (B : ℝ) ∧ (Q56 : ℝ) * Real.log (B : ℝ) ≤ (logBHi56 : ℝ))
    (hQ56_logB : Q56 ≤ logBLo56)
    {x : ℕ} (hx_bd : B * d ≤ x) (hx_U : (x : ℝ) ≤ (X0_hi : ℝ)) (hlogx : Real.log (x : ℝ) ≤ (U : ℝ) / (M : ℝ))
    (hM_eq : WheelLarge30.M_real WheelLarge30.roughMu d - WheelLarge30.M_real WheelLarge30.roughMu st0.D =
      (WheelLarge30.roughMu d : ℝ))
    (hH_eq : WheelLarge30.H_real WheelLarge30.roughMu d - WheelLarge30.H_real WheelLarge30.roughMu st0.D =
      (WheelLarge30.roughMu d : ℝ) / (d : ℝ))
    (hL_eq : WheelLarge30.L_real WheelLarge30.roughMu d - WheelLarge30.L_real WheelLarge30.roughMu st0.D =
      (WheelLarge30.roughMu d : ℝ) * (Real.log (B : ℝ) + Real.log (d : ℝ)))
    (hA_eq : WheelLarge30.A_real WheelLarge30.roughMu d - WheelLarge30.A_real WheelLarge30.roughMu st0.D = 1)
    (hAL_eq : WheelLarge30.AL_real WheelLarge30.roughMu d - WheelLarge30.AL_real WheelLarge30.roughMu st0.D =
      Real.log (d : ℝ)) :
    realLargeLB wcB WheelLarge30.roughMu st0.D x -
      realLargeLB wcB WheelLarge30.roughMu d x ≤
        (crossPenUpper wcB logBLo56 logBHi56 U X0_hi d llo lhi : ℝ) / ((commonScale : ℝ) * (M : ℝ)) := by
  have hM : (0 : ℝ) < (M : ℝ) := by unfold M; positivity
  have hQ56 : (0 : ℝ) < (Q56 : ℝ) := by unfold Q56; positivity
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hS840 : (commonScale : ℝ) = 840 := by unfold commonScale; norm_num
  have ha37_eq : WheelLarge30.alpha37 = (477757440 : ℝ) / 3212440751 := rfl
  have herr37_eq : WheelLarge30.err37 = (3464 : ℝ) / 25 := rfl
  have hdiff_eq :
      realLargeLB wcB WheelLarge30.roughMu st0.D x - realLargeLB wcB WheelLarge30.roughMu d x =
      -(WheelLarge30.roughMu d : ℝ) *
        (WheelLarge30.alpha37 * (x : ℝ) * (Real.log (x : ℝ) - 1) / (d : ℝ) +
          WheelLarge30.alpha37 * (B : ℝ) - (wcB : ℝ) * (Real.log (B : ℝ) + Real.log (d : ℝ))) +
      WheelLarge30.err37 * (2 * Real.log (x : ℝ) - Real.log (B : ℝ) - Real.log (d : ℝ)) := by
    dsimp [realLargeLB]
    linear_combination -WheelLarge30.alpha37 * (x : ℝ) * (Real.log (x : ℝ) - 1) * hH_eq -
      WheelLarge30.alpha37 * (B : ℝ) * hM_eq + (wcB : ℝ) * hL_eq +
      WheelLarge30.err37 * ((2 * Real.log (x : ℝ) - Real.log (B : ℝ)) * hA_eq - hAL_eq)
  have hx_bdR : (B : ℝ) * (d : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx_bd
  have hB3 : Real.exp 1 ≤ (B : ℝ) * (d : ℝ) := by
    have h3 : (3 : ℝ) ≤ (B : ℝ) := by norm_num [B]
    exact (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3).trans
      (by nlinarith only [h3, show (1 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd1])
  have hDx_nonneg : 0 ≤ (x : ℝ) * (Real.log (x : ℝ) - 1) -
      (B : ℝ) * (d : ℝ) * (Real.log ((B : ℝ) * (d : ℝ)) - 1) :=
    sub_nonneg.mpr (mul_log_sub_one_mono hB3 hx_bdR)
  have hlog_mul : Real.log ((B : ℝ) * (d : ℝ)) = Real.log (B : ℝ) + Real.log (d : ℝ) :=
    Real.log_mul (by unfold B; positivity) hdR.ne'
  have hmain_id :
      WheelLarge30.alpha37 * (x : ℝ) * (Real.log (x : ℝ) - 1) / (d : ℝ) +
        WheelLarge30.alpha37 * (B : ℝ) - (wcB : ℝ) * (Real.log (B : ℝ) + Real.log (d : ℝ)) =
      (WheelLarge30.alpha37 * (B : ℝ) - (wcB : ℝ)) * (Real.log (B : ℝ) + Real.log (d : ℝ)) +
        WheelLarge30.alpha37 * ((x : ℝ) * (Real.log (x : ℝ) - 1) -
          (B : ℝ) * (d : ℝ) * (Real.log ((B : ℝ) * (d : ℝ)) - 1)) / (d : ℝ) := by
    rw [hlog_mul]; field_simp [hdR.ne']; ring
  let diffAB := Int.ofNat (3212440751 * wcB) - Int.ofNat (477757440 * B)
  let absAB := if 0 ≤ diffAB then diffAB.toNat else (-diffAB).toNat
  have habs_AB : |WheelLarge30.alpha37 * (B : ℝ) - (wcB : ℝ)| ≤ (absAB : ℝ) / 3212440751 := by
    have heq : (absAB : ℝ) = |(3212440751 : ℝ) * (wcB : ℝ) - (477757440 : ℝ) * (B : ℝ)| := by
      dsimp [absAB]
      split_ifs with h
      · have hR : (0 : ℝ) ≤ ((3212440751 : ℝ) * (wcB : ℝ) - (477757440 : ℝ) * (B : ℝ)) := by
          have h0 : (0 : ℝ) ≤ (diffAB : ℝ) := by exact_mod_cast h
          dsimp [diffAB] at h0; push_cast at h0; exact h0
        have hZ : (diffAB.toNat : ℝ) = (diffAB : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h
        rw [abs_of_nonneg hR, hZ]; dsimp [diffAB]; push_cast; ring
      · have hle : diffAB ≤ 0 := by omega
        have hneg : 0 ≤ -diffAB := by omega
        have hR : ((3212440751 : ℝ) * (wcB : ℝ) - (477757440 : ℝ) * (B : ℝ)) ≤ 0 := by
          have h0 : (diffAB : ℝ) ≤ 0 := by exact_mod_cast hle
          dsimp [diffAB] at h0; push_cast at h0; exact h0
        have hZ : ((-diffAB).toNat : ℝ) = -(diffAB : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hneg
        rw [abs_of_nonpos hR, hZ]; dsimp [diffAB]; push_cast; ring
    rw [ha37_eq, heq]
    have hid : (477757440 : ℝ) / 3212440751 * (B : ℝ) - (wcB : ℝ) =
        -((3212440751 * (wcB : ℝ) - 477757440 * (B : ℝ)) / 3212440751) := by ring
    rw [hid, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3212440751)]
  have hlogB_d1 : (logBLo56 : ℝ) / (Q56 : ℝ) ≤ Real.log (B : ℝ) := (div_le_iff₀' hQ56).mpr hlogB.1
  have hlogB_d2 : Real.log (B : ℝ) ≤ (logBHi56 : ℝ) / (Q56 : ℝ) := (le_div_iff₀' hQ56).mpr hlogB.2
  have hlogN_d1 : (llo : ℝ) / (Q56 : ℝ) ≤ Real.log (d : ℝ) := (div_le_iff₀' hQ56).mpr hlogNat.1
  have hlogN_d2 : Real.log (d : ℝ) ≤ (lhi : ℝ) / (Q56 : ℝ) := (le_div_iff₀' hQ56).mpr hlogNat.2
  have hlogBd_lo : ((logBLo56 + llo : ℕ) : ℝ) / (Q56 : ℝ) ≤ Real.log (B : ℝ) + Real.log (d : ℝ) := by
    push_cast; rw [add_div]; linarith
  have hlogBd_hi : Real.log (B : ℝ) + Real.log (d : ℝ) ≤ ((logBHi56 + lhi : ℕ) : ℝ) / (Q56 : ℝ) := by
    push_cast; rw [add_div]; linarith
  have hlogBd_pos : 0 ≤ Real.log (B : ℝ) + Real.log (d : ℝ) :=
    (Real.log_nonneg (by unfold B; norm_num : (1 : ℝ) ≤ B)).trans
      (by linarith [Real.log_nonneg (by exact_mod_cast hd1 : (1 : ℝ) ≤ d)])
  have htA_bound :
      |WheelLarge30.alpha37 * (B : ℝ) - (wcB : ℝ)| * (Real.log (B : ℝ) + Real.log (d : ℝ)) ≤
        (cdiv (840 * M * absAB * (logBHi56 + lhi)) (3212440751 * Q56) : ℝ) / (840 * (M : ℝ)) := by
    have h1 := mul_le_mul habs_AB hlogBd_hi hlogBd_pos (by positivity)
    have h2 : (840 * (M : ℝ)) * ((absAB : ℝ) / 3212440751 * (((logBHi56 + lhi : ℕ) : ℝ) / (Q56 : ℝ))) =
        ((840 * M * absAB * (logBHi56 + lhi) : ℕ) : ℝ) / ((3212440751 * Q56 : ℕ) : ℝ) := by
      push_cast; ring
    have hQ56N : 0 < Q56 := by exact Nat.cast_pos.mp hQ56
    have hc := nat_le_cdiv_real (840 * M * absAB * (logBHi56 + lhi)) (b := 3212440751 * Q56) (by positivity)
    have h1_scaled := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 840 * (M : ℝ))
    rw [h2] at h1_scaled
    exact (le_div_iff₀' (by positivity : 0 < 840 * (M : ℝ))).mpr (h1_scaled.trans hc)
  have hDx_hi :
      (x : ℝ) * (Real.log (x : ℝ) - 1) - (B : ℝ) * (d : ℝ) * (Real.log ((B : ℝ) * (d : ℝ)) - 1) ≤
        ((X0_hi * (U - M) * Q56 - B * d * (M * (logBLo56 + llo) - M * Q56) : ℕ) : ℝ) / ((M : ℝ) * (Q56 : ℝ)) := by
    have hxlog_u : (x : ℝ) * (Real.log (x : ℝ) - 1) ≤ (X0_hi : ℝ) * (((U - M : ℕ) : ℝ) / (M : ℝ)) := by
      have hlog1 : Real.log (x : ℝ) - 1 ≤ ((U - M : ℕ) : ℝ) / (M : ℝ) := by
        have hid : ((U - M : ℕ) : ℝ) / (M : ℝ) = (U : ℝ) / (M : ℝ) - 1 := by
          rw [Nat.cast_sub hMU]; field_simp [hM.ne']
        linarith
      have hlog1_ge : 0 ≤ Real.log (x : ℝ) - 1 := by
        have h1 : Real.exp 1 ≤ (x : ℝ) := hB3.trans hx_bdR
        rw [← Real.log_exp 1]; linarith [Real.log_le_log (Real.exp_pos 1) h1]
      exact mul_le_mul hx_U hlog1 hlog1_ge (Nat.cast_nonneg _)
    have hbd_l : (B : ℝ) * (d : ℝ) * ((((logBLo56 + llo : ℕ) : ℝ) / (Q56 : ℝ)) - 1) ≤
        (B : ℝ) * (d : ℝ) * (Real.log ((B : ℝ) * (d : ℝ)) - 1) := by
      rw [hlog_mul]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hdiff_R :
        (X0_hi : ℝ) * (((U - M : ℕ) : ℝ) / (M : ℝ)) -
          (B : ℝ) * (d : ℝ) * ((((logBLo56 + llo : ℕ) : ℝ) / (Q56 : ℝ)) - 1) =
        (((X0_hi * (U - M) * Q56 : ℕ) : ℝ) - ((B * d * (M * (logBLo56 + llo) - M * Q56) : ℕ) : ℝ)) /
          ((M : ℝ) * (Q56 : ℝ)) := by
      have hsub1 : M * Q56 ≤ M * (logBLo56 + llo) :=
        Nat.mul_le_mul_left M (hQ56_logB.trans (Nat.le_add_right _ _))
      simp only [Nat.cast_mul]; rw [Nat.cast_sub hsub1]; push_cast; field_simp [hM.ne', hQ56.ne']
    have hnat_sub := nat_sub_cast_le (X0_hi * (U - M) * Q56) (B * d * (M * (logBLo56 + llo) - M * Q56))
    linarith [div_le_div_of_nonneg_right hnat_sub (by positivity : 0 ≤ (M : ℝ) * (Q56 : ℝ))]
  have htB_bound :
      WheelLarge30.alpha37 * ((x : ℝ) * (Real.log (x : ℝ) - 1) -
        (B : ℝ) * (d : ℝ) * (Real.log ((B : ℝ) * (d : ℝ)) - 1)) / (d : ℝ) ≤
        (cdiv (840 * 477757440 * (X0_hi * (U - M) * Q56 - B * d * (M * (logBLo56 + llo) - M * Q56)))
          (3212440751 * d * Q56) : ℝ) / (840 * (M : ℝ)) := by
    have hQ56N : 0 < Q56 := by exact Nat.cast_pos.mp hQ56
    have ha_nn : 0 ≤ WheelLarge30.alpha37 := by rw [ha37_eq]; norm_num
    have h1 := mul_le_mul_of_nonneg_left hDx_hi ha_nn
    have h2 := div_le_div_of_nonneg_right h1 hdR.le
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 840 * (M : ℝ))
    have heq : 840 * (M : ℝ) * (WheelLarge30.alpha37 *
        (((X0_hi * (U - M) * Q56 - B * d * (M * (logBLo56 + llo) - M * Q56) : ℕ) : ℝ) /
          ((M : ℝ) * (Q56 : ℝ))) / (d : ℝ)) =
        ((840 * 477757440 * (X0_hi * (U - M) * Q56 - B * d * (M * (logBLo56 + llo) - M * Q56)) : ℕ) : ℝ) /
          ((3212440751 * d * Q56 : ℕ) : ℝ) := by
      rw [ha37_eq]; push_cast; field_simp [hM.ne', hdR.ne', hQ56.ne']; ring
    have hc := nat_le_cdiv_real (840 * 477757440 * (X0_hi * (U - M) * Q56 - B * d * (M * (logBLo56 + llo) - M * Q56)))
      (b := 3212440751 * d * Q56) (by positivity)
    rw [heq] at h3
    exact (le_div_iff₀' (by positivity : 0 < 840 * (M : ℝ))).mpr (h3.trans hc)
  have htC_bound :
      WheelLarge30.err37 * (2 * Real.log (x : ℝ) - Real.log (B : ℝ) - Real.log (d : ℝ)) ≤
        (cdiv (840 * 3464 * (2 * U * Q56 - M * (logBLo56 + llo))) (25 * Q56) : ℝ) / (840 * (M : ℝ)) := by
    have h1 : 2 * Real.log (x : ℝ) - Real.log (B : ℝ) - Real.log (d : ℝ) ≤
        ((2 * U * Q56 - M * (logBLo56 + llo) : ℕ) : ℝ) / ((M : ℝ) * (Q56 : ℝ)) := by
      have hlin : 2 * ((U : ℝ) / (M : ℝ)) - ((logBLo56 + llo : ℕ) : ℝ) / (Q56 : ℝ) =
          (((2 * U * Q56 : ℕ) : ℝ) - ((M * (logBLo56 + llo) : ℕ) : ℝ)) / ((M : ℝ) * (Q56 : ℝ)) := by
        push_cast; field_simp [hM.ne', hQ56.ne']
      have hnat_sub := nat_sub_cast_le (2 * U * Q56) (M * (logBLo56 + llo))
      linarith [div_le_div_of_nonneg_right hnat_sub (by positivity : 0 ≤ (M : ℝ) * (Q56 : ℝ))]
    have herr_nn : 0 ≤ WheelLarge30.err37 := by rw [herr37_eq]; norm_num
    have hQ56N : 0 < Q56 := by exact Nat.cast_pos.mp hQ56
    have h2 := mul_le_mul_of_nonneg_left h1 herr_nn
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 840 * (M : ℝ))
    have heq : 840 * (M : ℝ) * (WheelLarge30.err37 *
        (((2 * U * Q56 - M * (logBLo56 + llo) : ℕ) : ℝ) / ((M : ℝ) * (Q56 : ℝ)))) =
        ((840 * 3464 * (2 * U * Q56 - M * (logBLo56 + llo)) : ℕ) : ℝ) / ((25 * Q56 : ℕ) : ℝ) := by
      rw [herr37_eq]; push_cast; field_simp [hM.ne', hQ56.ne']; ring
    have hc := nat_le_cdiv_real (840 * 3464 * (2 * U * Q56 - M * (logBLo56 + llo))) (b := 25 * Q56) (by positivity)
    rw [heq] at h3
    exact (le_div_iff₀' (by positivity : 0 < 840 * (M : ℝ))).mpr (h3.trans hc)
  have hmain_bound :
      -(WheelLarge30.roughMu d : ℝ) *
        (WheelLarge30.alpha37 * (x : ℝ) * (Real.log (x : ℝ) - 1) / (d : ℝ) +
          WheelLarge30.alpha37 * (B : ℝ) - (wcB : ℝ) * (Real.log (B : ℝ) + Real.log (d : ℝ))) ≤
      (cdiv (840 * M * absAB * (logBHi56 + lhi)) (3212440751 * Q56) : ℝ) / (840 * (M : ℝ)) +
      (cdiv (840 * 477757440 * (X0_hi * (U - M) * Q56 - B * d * (M * (logBLo56 + llo) - M * Q56)))
        (3212440751 * d * Q56) : ℝ) / (840 * (M : ℝ)) := by
    rw [hmain_id]
    have habs_t1 : -((WheelLarge30.alpha37 * (B : ℝ) - (wcB : ℝ)) * (Real.log (B : ℝ) + Real.log (d : ℝ))) ≤
        |WheelLarge30.alpha37 * (B : ℝ) - (wcB : ℝ)| * (Real.log (B : ℝ) + Real.log (d : ℝ)) := by
      have hle := neg_le_abs ((WheelLarge30.alpha37 * (B : ℝ) - (wcB : ℝ)) * (Real.log (B : ℝ) + Real.log (d : ℝ)))
      rwa [abs_mul, abs_of_nonneg hlogBd_pos] at hle
    have habs_t2 : (WheelLarge30.alpha37 * (B : ℝ) - (wcB : ℝ)) * (Real.log (B : ℝ) + Real.log (d : ℝ)) ≤
        |WheelLarge30.alpha37 * (B : ℝ) - (wcB : ℝ)| * (Real.log (B : ℝ) + Real.log (d : ℝ)) := by
      have hle := le_abs_self ((WheelLarge30.alpha37 * (B : ℝ) - (wcB : ℝ)) * (Real.log (B : ℝ) + Real.log (d : ℝ)))
      rwa [abs_mul, abs_of_nonneg hlogBd_pos] at hle
    have hB_nn : 0 ≤ WheelLarge30.alpha37 * ((x : ℝ) * (Real.log (x : ℝ) - 1) -
        (B : ℝ) * (d : ℝ) * (Real.log ((B : ℝ) * (d : ℝ)) - 1)) / (d : ℝ) := by
      rw [ha37_eq]; exact div_nonneg (mul_nonneg (by norm_num) hDx_nonneg) hdR.le
    rcases hmu with hmu1 | hmu_m1
    · rw [hmu1]; norm_num; linarith
    · rw [hmu_m1]; norm_num; linarith
  have hpen_id : crossPenUpper wcB logBLo56 logBHi56 U X0_hi d llo lhi =
      cdiv (840 * M * absAB * (logBHi56 + lhi)) (3212440751 * Q56) +
      cdiv (840 * 477757440 * (X0_hi * (U - M) * Q56 - B * d * (M * (logBLo56 + llo) - M * Q56)))
        (3212440751 * d * Q56) +
      cdiv (840 * 3464 * (2 * U * Q56 - M * (logBLo56 + llo))) (25 * Q56) := rfl
  rw [hpen_id, hS840, hdiff_eq]
  simp only [Nat.cast_add, add_div]
  linarith

theorem tileAffineUpper_spec
    {wcB logBLo56 M2 M4 j0 K X0_lo X0_hi : ℕ}
    (hK1 : 1 ≤ K) (hKmax : K ≤ tileMaxK)
    (hjMin : jMin ≤ j0) (hjMax : j0 + (K - 1) ≤ jMax)
    (hX_lo : (X0_lo : ℝ) ≤ Real.exp ((j0 : ℝ) / (M : ℝ)))
    (hX_hi : Real.exp ((j0 : ℝ) / (M : ℝ)) ≤ (X0_hi : ℝ))
    {st : WheelLarge30.MobState} (hst : st.Valid WheelLarge30.roughMu)
    (hD1 : 1 ≤ st.D)
    (hD_lo : st.D ≤ ⌊Real.exp (((j0 - L : ℕ) : ℝ) / (M : ℝ))⌋₊ / B)
    (hD_hi : ∀ d, st.D < d → d ≤ node (j0 + (K - 1)) / B → WheelLarge30.roughMu d = 0)
    (hD_max : node (j0 + (K - 1)) / B ≤ DMax)
    (hwcB : wcB = Spec.wheelCount wheel (B : ℝ))
    (hlogB : (logBLo56 : ℝ) ≤ (Q56 : ℝ) * Real.log (B : ℝ))
    (hM2 : M2 = M ^ 2) (hM4 : M4 = M2 ^ 2) :
    ∀ i < K,
      ((commonScale : ℝ) * (M : ℝ)) *
        ((1 - 2964e-9 : ℝ) * (node (j0 + i + 1) : ℝ) -
          0.83 * Real.sqrt (node (j0 + i) : ℝ) - largeRampSum (j0 + i)) ≤
        (((tileAffineUpper wcB logBLo56 M2 M4 j0 K X0_lo X0_hi st.H_lo st.H_hi
            st.M_int st.L_hi st.A_int st.AL_lo).1 +
          (tileAffineUpper wcB logBLo56 M2 M4 j0 K X0_lo X0_hi st.H_lo st.H_hi
            st.M_int st.L_hi st.A_int st.AL_lo).2 * (i : ℤ) : ℤ) : ℝ) := by
  intro i hi
  have hU_min : jMin ≤ j0 + i := by omega
  have hU_max : j0 + i ≤ jMax := by omega
  have hM : (0 : ℝ) < (M : ℝ) := by unfold M; positivity
  have hD_lo_i : st.D ≤ ⌊Real.exp (((j0 + i - L : ℕ) : ℝ) / (M : ℝ))⌋₊ / B := by
    refine hD_lo.trans (Nat.div_le_div_right (Nat.floor_mono (Real.exp_le_exp.mpr ?_)))
    exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : j0 - L ≤ j0 + i - L)) hM.le
  have hD_hi_i : ∀ d, st.D < d → d ≤ node (j0 + i) / B → WheelLarge30.roughMu d = 0 := by
    intro d hd1 hd2
    apply hD_hi d hd1
    refine hd2.trans (Nat.div_le_div_right (Nat.floor_mono (Real.exp_le_exp.mpr ?_)))
    exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : j0 + i ≤ j0 + (K - 1))) hM.le
  have hD_max_i : node (j0 + i) / B ≤ DMax := by
    refine (Nat.div_le_div_right (Nat.floor_mono (Real.exp_le_exp.mpr ?_))).trans hD_max
    exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : j0 + i ≤ j0 + (K - 1))) hM.le
  have hlarge := @largeRampSum_st_mid_lower wcB logBLo56 (j0 + i) st hst hD1 hU_min hU_max hD_lo_i hD_hi_i hD_max_i hwcB hlogB
  have haff := @tileAffine_c1_c2_c3_c4_c5 wcB logBLo56 M2 M4 j0 K X0_lo X0_hi i st
    hK1 hKmax hi hjMin hX_lo hX_hi hM2 hM4
  have hscale : (0 : ℝ) ≤ (commonScale : ℝ) * (M : ℝ) := by positivity
  nlinarith only [hlarge, haff, hscale]

end T784G4.Stage3

end
