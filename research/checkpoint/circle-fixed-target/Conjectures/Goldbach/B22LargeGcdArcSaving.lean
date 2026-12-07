import Conjectures.Goldbach.B22ExtendedExteriorReduction

open Finset MeasureTheory Filter
open GoldbachTransitionSquare GoldbachBandExponent
open Conjectures.Goldbach.B22ExtendedExteriorReduction_aux
open Conjectures.Goldbach.AnalyticLargeSieve_aux
open scoped Topology

namespace Conjectures.Goldbach.B22LargeGcdArcSaving_aux

noncomputable section

/-- A common divisor of the denominators improves the separation of the centers. -/
theorem fraction_gap {d D q r a b : ℕ} (hq : 0 < q) (hr : 0 < r)
    (hqD : q ≤ D) (hrD : r ≤ D) (hdq : d ∣ q) (hdr : d ∣ r)
    (hne : (a : ℝ) / q ≠ (b : ℝ) / r) :
    (d : ℝ) / (D : ℝ)^2 ≤ |(a : ℝ) / q - (b : ℝ) / r| := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hrr : (0 : ℝ) < r := by exact_mod_cast hr
  have hfrac : (a : ℝ) / q - (b : ℝ) / r =
      ((a : ℝ) * r - (b : ℝ) * q) / ((q : ℝ) * r) := by
    field_simp [hqr.ne', hrr.ne']
  obtain ⟨u, hu⟩ := hdq
  obtain ⟨v, hv⟩ := hdr
  let z : ℤ := (a : ℤ) * v - (b : ℤ) * u
  have hz : (a : ℝ) * r - (b : ℝ) * q = (d : ℝ) * (z : ℝ) := by
    change _ = (d : ℝ) * (((a : ℤ) * (v : ℤ) - (b : ℤ) * (u : ℤ) : ℤ) : ℝ)
    rw [hu, hv]
    push_cast
    ring
  have hz0 : z ≠ 0 := by
    intro he
    apply hne
    apply sub_eq_zero.mp
    rw [hfrac, hz, he]
    simp
  have hz1 : (1 : ℤ) ≤ |z| := by
    rcases lt_or_gt_of_ne hz0 with h | h
    · rw [abs_of_neg h]
      omega
    · rw [abs_of_pos h]
      omega
  have hz1r : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast hz1
  have hd := Nat.cast_nonneg d (α := ℝ)
  have hdenom : (q : ℝ) * r ≤ (D : ℝ)^2 := by
    rw [sq]
    exact mul_le_mul (by exact_mod_cast hqD) (by exact_mod_cast hrD) hrr.le (Nat.cast_nonneg D)
  rw [hfrac, hz, abs_div, abs_of_pos (mul_pos hqr hrr), abs_mul, abs_of_nonneg hd]
  calc
    _ ≤ (d : ℝ) / ((q : ℝ) * r) := div_le_div_of_nonneg_left hd (mul_pos hqr hrr) hdenom
    _ ≤ _ := div_le_div_of_nonneg_right (le_mul_of_one_le_right hd hz1r) (mul_nonneg hqr.le hrr.le)

private theorem contact_window_bound (grid : Finset ℝ) (g : ℝ → ℝ) {r K : ℝ}
    (hr : 0 ≤ r) (hg : Continuous g) (hpos : ∀ t, 0 ≤ g t)
    (hshift : ∀ t, (∑ c ∈ grid, g (c + t)) ≤ K)
    (s : Set ℝ) (hs : MeasurableSet s) (hunit : s ⊆ Set.Icc 0 1)
    (hcover : ∀ t ∈ s, ∃ c ∈ grid, |t - c| ≤ r) :
    (∫ t in s, g t) ≤ 2 * r * K := by
  classical
  let cells (c : ℝ) := Set.Icc (c-r) (c+r)
  have hcell (c : ℝ) : MeasurableSet (cells c) := measurableSet_Icc
  have intcell (c : ℝ) : Integrable ((cells c).indicator g) :=
    hg.continuousOn.integrableOn_Icc.integrable_indicator (hcell c)
  have hInt : IntegrableOn g s := hg.continuousOn.integrableOn_Icc.mono_set hunit
  have heq : (∑ c ∈ grid, ∫ t in cells c, g t) =
      ∫ t, ∑ c ∈ grid, (cells c).indicator g t := by
    rw [integral_finsetSum grid (fun c _ => intcell c)]
    exact sum_congr rfl (fun c _ => (integral_indicator (hcell c)).symm)
  have hmass : (∫ t in s, g t) ≤ ∑ c ∈ grid, ∫ t in cells c, g t := by
    rw [← integral_indicator hs, heq]
    apply integral_mono (hInt.integrable_indicator hs) (integrable_finsetSum _ (fun c _ => intcell c))
    intro t
    by_cases ht : t ∈ s
    · obtain ⟨c, hc, hdist⟩ := hcover t ht
      obtain ⟨hleft, hright⟩ := abs_le.mp hdist
      have hmem : t ∈ cells c := ⟨by linarith, by linarith⟩
      rw [Set.indicator_of_mem ht]
      calc
        g t = (cells c).indicator g t := (Set.indicator_of_mem hmem g).symm
        _ ≤ _ := single_le_sum (s := grid) (f := fun b => (cells b).indicator g t)
          (fun _ _ => Set.indicator_nonneg (fun x _ => hpos x) t) hc
    · rw [Set.indicator_of_notMem ht]
      exact sum_nonneg (fun b _ => Set.indicator_nonneg (fun x _ => hpos x) t)
  have htrans (c : ℝ) : (∫ t in cells c, g t) = ∫ t in -r..r, g (c+t) := by
    change (∫ t in Set.Icc (c-r) (c+r), g t) = _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : c-r ≤ c+r)]
    simpa only [sub_eq_add_neg] using
      (intervalIntegral.integral_comp_add_left g c (a := -r) (b := r)).symm
  have hcont (c : ℝ) : Continuous (fun t => g (c+t)) := hg.comp (continuous_const.add continuous_id)
  simp_rw [htrans] at hmass
  rw [← intervalIntegral.integral_finsetSum (fun c _ => (hcont c).intervalIntegrable (-r) r)] at hmass
  apply hmass.trans
  have bound := intervalIntegral.integral_mono_on (μ := volume) (neg_le_self hr)
    ((continuous_finsetSum grid (fun c _ => hcont c)).intervalIntegrable (-r) r)
    (intervalIntegrable_const (c := K)) (fun t _ => hshift t)
  refine bound.trans_eq ?_
  rw [intervalIntegral.integral_const, smul_eq_mul]
  ring

private theorem spectrum_eq_modes (N : ℕ) (w : ℕ → ℂ) (t : ℝ) :
    GoldbachB22Band.spectrum N w t =
      ∑ k ∈ range N, w k * DyadicMixedB4Fourier.mode (k : ℤ) t := by
  unfold GoldbachB22Band.spectrum
  refine sum_congr rfl (fun k _ => ?_)
  rw [Ex, DyadicMixedB4Fourier.mode, DyadicMixedB4Fourier.frequency]
  congr 2
  push_cast
  ring

set_option maxHeartbeats 900000 in
theorem separated_window_energy (N : ℕ) (w : ℕ → ℂ) (grid : Finset ℝ)
    {ρ r : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hr : 0 ≤ r)
    (hgrid : (grid : Set ℝ) ⊆ Set.Icc 0 1)
    (hsep : (grid : Set ℝ).Pairwise (fun x y => 2*ρ ≤ |x-y|))
    (s : Set ℝ) (hs : MeasurableSet s) (hunit : s ⊆ Set.Icc 0 1)
    (hcover : ∀ t ∈ s, ∃ c ∈ grid, |t-c| ≤ r) :
    (∫ t in s, ‖GoldbachB22Band.spectrum N w t‖^2) ≤
      2*r * ((3/(2*ρ)+6*(1+2*Real.pi*N)) * ∑ k ∈ range N, ‖w k‖^2) := by
  let K := (3/(2*ρ)+6*(1+2*Real.pi*N)) * ∑ k ∈ range N, ‖w k‖^2
  have hsample (t : ℝ) : (∑ x ∈ grid, ‖GoldbachB22Band.spectrum N w (x+t)‖^2) ≤ K := by
    let shifted (k : ℕ) := w k * Ex ((k : ℝ)*t)
    have hshift (x : ℝ) : GoldbachB22Band.spectrum N w (x+t) = GoldbachB22Band.spectrum N shifted x := by
      unfold GoldbachB22Band.spectrum
      refine sum_congr rfl (fun k _ => ?_)
      rw [mul_add, Ex_add]
      dsimp only [shifted]
      ring
    have hnorm (k : ℕ) : ‖shifted k‖ = ‖w k‖ := by simp only [shifted, norm_mul, norm_Ex, mul_one]
    calc
      _ = ∑ x ∈ grid, ‖∑ k ∈ range N, shifted k * DyadicMixedB4Fourier.mode (k : ℤ) x‖^2 := by
        refine sum_congr rfl (fun x _ => ?_)
        rw [hshift x, spectrum_eq_modes N shifted x]
      _ ≤ K := by
        unfold K
        exact (DyadicMixedB4Fourier.additive_large_sieve N shifted grid hρ hρ1 hgrid hsep).trans_eq (by
          simp only [hnorm])
  exact contact_window_bound grid (fun t => ‖GoldbachB22Band.spectrum N w t‖^2) hr
    ((GoldbachB22Band.spectrum_continuous N w).norm.pow 2) (fun _ => sq_nonneg _) hsample s hs hunit hcover

def divisorRows (lo hi d : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (GoldbachB22Band.samples hi).filter (fun i => lo < i.1 ∧ d ∣ i.1)

def divisorCenters (lo hi d : ℕ) : Finset ℝ := by
  classical
  exact (divisorRows lo hi d).image GoldbachB22Band.center

def cellRadius (n H q : ℕ) : ℝ := (H : ℝ)/((q : ℝ)*n)

def divisorArcs (n H lo hi d : ℕ) : Set ℝ :=
  ⋃ i ∈ divisorRows lo hi d,
    Set.Icc (GoldbachB22Band.center i - cellRadius n H i.1)
      (GoldbachB22Band.center i + cellRadius n H i.1)

theorem divisorArcs_measurable (n H lo hi d : ℕ) : MeasurableSet (divisorArcs n H lo hi d) := by
  unfold divisorArcs
  exact MeasurableSet.biUnion (divisorRows lo hi d).countable_toSet (fun _ _ => measurableSet_Icc)

private theorem row_info {lo hi d : ℕ} {i : Σ _ : ℕ, ℕ} (hiMem : i ∈ divisorRows lo hi d) :
    1 ≤ i.1 ∧ i.1 ≤ hi ∧ lo < i.1 ∧ i.2 < i.1 ∧ i.2.Coprime i.1 ∧ d ∣ i.1 := by
  obtain ⟨hsamples, hlo, hd⟩ := mem_filter.mp hiMem
  obtain ⟨hden, hnum⟩ := mem_sigma.mp hsamples
  obtain ⟨hq1, hqhi⟩ := mem_Icc.mp hden
  obtain ⟨ha, hc⟩ := mem_filter.mp hnum
  exact ⟨hq1, hqhi, hlo, mem_range.mp ha, hc, hd⟩

theorem divisorCenters_subset_unit (lo hi d : ℕ) :
    (divisorCenters lo hi d : Set ℝ) ⊆ Set.Icc 0 1 := by
  classical
  intro t ht
  obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
  obtain ⟨hq, _, _, ha, _, _⟩ := row_info hi
  change 0 ≤ (i.2 : ℝ)/i.1 ∧ (i.2 : ℝ)/i.1 ≤ 1
  exact ⟨by positivity, (div_le_one (by exact_mod_cast (show 0 < i.1 by omega))).mpr
    (by exact_mod_cast ha.le)⟩

theorem divisorCenters_separated (lo hi d : ℕ) :
    (divisorCenters lo hi d : Set ℝ).Pairwise (fun x y => (d : ℝ)/(hi : ℝ)^2 ≤ |x-y|) := by
  classical
  intro x hx y hy hne
  obtain ⟨i, him, rfl⟩ := mem_image.mp hx
  obtain ⟨j, hjm, rfl⟩ := mem_image.mp hy
  obtain ⟨hip, hih, _, _, _, hid⟩ := row_info him
  obtain ⟨hjp, hjh, _, _, _, hjd⟩ := row_info hjm
  exact fraction_gap (by omega) (by omega) hih hjh hid hjd hne

private theorem divisorArcs_cover {n H lo hi d : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : t ∈ divisorArcs n H lo hi d) :
    ∃ c ∈ divisorCenters lo hi d, |t - c| ≤ cellRadius n H (lo+1) := by
  classical
  simp only [divisorArcs, Set.mem_iUnion] at ht
  obtain ⟨i, him, hx⟩ := ht
  obtain ⟨_, _, hlo, _, _, _⟩ := row_info him
  refine ⟨GoldbachB22Band.center i, mem_image.mpr ⟨i, him, rfl⟩, ?_⟩
  have ht' : |t - GoldbachB22Band.center i| ≤ cellRadius n H i.1 :=
    abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  apply ht'.trans
  unfold cellRadius
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg H) (by positivity)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (show lo+1 ≤ i.1 by omega)) (Nat.cast_nonneg n))

/-- The energy on the arcs with one common denominator divisor. -/
theorem divisorArcs_energy (n H lo hi d : ℕ) (hn : 0 < n) (hd : 0 < d) (hdhi : d ≤ hi)
    (w : ℕ → ℝ) :
    (∫ t in (Set.Ioc (0 : ℝ) 1 ∩ divisorArcs n H lo hi d), ‖fourierSum n w t‖^2) ≤
      2 * cellRadius n H (lo+1) *
        ((3 * (hi : ℝ)^2 / d + 6*(1+2*Real.pi*(n+1 : ℕ))) *
          ∑ k ∈ range (n+1), (w k)^2) := by
  let s := Set.Ioc (0 : ℝ) 1 ∩ divisorArcs n H lo hi d
  let ρ := (d : ℝ)/(2*(hi : ℝ)^2)
  have hhi : (0 : ℝ) < hi := by exact_mod_cast (show 0 < hi by omega)
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hρ : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := by
    unfold ρ
    apply (div_le_one (by positivity)).mpr
    have hh : (1 : ℝ) ≤ hi := by exact_mod_cast (show 1 ≤ hi by omega)
    have hdh : (d : ℝ) ≤ hi := by exact_mod_cast hdhi
    nlinarith [mul_nonneg (show 0 ≤ (hi : ℝ)-1 by linarith) hhi.le]
  have hmul : 2 * ρ = (d : ℝ)/(hi : ℝ)^2 := by dsimp [ρ]; ring
  have hsep : (divisorCenters lo hi d : Set ℝ).Pairwise (fun x y => 2*ρ ≤ |x-y|) := by
    rw [hmul]
    exact divisorCenters_separated lo hi d
  have hM : MeasurableSet s := measurableSet_Ioc.inter (divisorArcs_measurable ..)
  have hunit : s ⊆ Set.Icc 0 1 := fun _ h => ⟨h.1.1.le, h.1.2⟩
  have hc : ∀ t ∈ s, ∃ c ∈ divisorCenters lo hi d, |t-c| ≤ cellRadius n H (lo+1) :=
    fun _ h => divisorArcs_cover hn h.2
  have h := separated_window_energy (n+1) (fun k => (w k : ℂ)) (divisorCenters lo hi d)
    hρ hρ1 (by unfold cellRadius; positivity) (divisorCenters_subset_unit ..) hsep s hM hunit hc
  change (∫ t in s, ‖fourierSum n w t‖^2) ≤ _
  have hspectrum (t : ℝ) : GoldbachB22Band.spectrum (n+1) (fun k => (w k : ℂ)) t = fourierSum n w t := rfl
  have hdivide : 3/(2*ρ) = 3*(hi : ℝ)^2/d := by rw [hmul]; field_simp [hdr.ne', hhi.ne']
  simpa only [hspectrum, hdivide, Complex.norm_real, Real.norm_eq_abs, sq_abs] using h

def largeDivisors (n : ℕ) : Finset ℕ :=
  n.divisors.filter (fun d => d ≤ dirichletDenom n ∧ (n : ℝ)^(1/24 : ℝ) < (d : ℝ))

def largeGcdArcs (n : ℕ) : Set ℝ :=
  ⋃ d ∈ largeDivisors n, divisorArcs n (height n) (extendedDenom n) (dirichletDenom n) d

theorem largeGcdArcs_measurable (n : ℕ) : MeasurableSet (largeGcdArcs n) := by
  unfold largeGcdArcs
  exact MeasurableSet.biUnion (largeDivisors n).countable_toSet (fun _ _ => divisorArcs_measurable ..)

def largeGcdValue (n : ℕ) : ℂ :=
  pairIntegral (exterior n ∩ largeGcdArcs n) n (interiorWeight n) (interiorWeight n)

def smallGcdValue (n : ℕ) : ℂ :=
  pairIntegral (exterior n \ largeGcdArcs n) n (interiorWeight n) (interiorWeight n)

theorem interiorExterior_split (n : ℕ) :
    interiorExteriorValue n = largeGcdValue n + smallGcdValue n := by
  have hE : MeasurableSet (exterior n) := (wide_measurable ..).compl
  have split : exterior n \ (exterior n ∩ largeGcdArcs n) = exterior n \ largeGcdArcs n := by
    ext t
    simp only [Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  have h := pairIntegral_diff_split n (interiorWeight n) (A := ∅)
    (B := exterior n ∩ largeGcdArcs n) (C := exterior n) MeasurableSet.empty
    (hE.inter (largeGcdArcs_measurable n)) hE (Set.empty_subset _) Set.inter_subset_left
  simpa only [Set.sdiff_empty, split, interiorExteriorValue, largeGcdValue, smallGcdValue] using h

private theorem energy_sum_cover (s : Set ℝ) (hs : MeasurableSet s) (hu : s ⊆ Set.Icc 0 1)
    (F : Finset ℕ) (A : ℕ → Set ℝ) (hA : ∀ d, MeasurableSet (A d))
    (hAu : ∀ d, A d ⊆ Set.Icc 0 1) (hcover : ∀ t ∈ s, ∃ d ∈ F, t ∈ A d)
    (g : ℝ → ℝ) (hg : Continuous g) (hnonneg : ∀ t, 0 ≤ g t) :
    (∫ t in s, g t) ≤ ∑ d ∈ F, ∫ t in A d, g t := by
  have hmain : Integrable (s.indicator g) :=
    (hg.continuousOn.integrableOn_Icc.mono_set hu).integrable_indicator hs
  have hparts (d : ℕ) : Integrable ((A d).indicator g) :=
    (hg.continuousOn.integrableOn_Icc.mono_set (hAu d)).integrable_indicator (hA d)
  have heq : (∑ d ∈ F, ∫ t in A d, g t) = ∫ t, ∑ d ∈ F, (A d).indicator g t := by
    rw [integral_finsetSum F (fun d _ => hparts d)]
    exact sum_congr rfl (fun d _ => (integral_indicator (hA d)).symm)
  rw [← integral_indicator hs, heq]
  apply integral_mono hmain (integrable_finsetSum _ (fun d _ => hparts d))
  intro t
  by_cases ht : t ∈ s
  · obtain ⟨d, hd, hinside⟩ := hcover t ht
    rw [Set.indicator_of_mem ht]
    calc
      _ = (A d).indicator g t := (Set.indicator_of_mem hinside g).symm
      _ ≤ _ := single_le_sum (s := F) (f := fun r => (A r).indicator g t)
        (fun _ _ => Set.indicator_nonneg (fun x _ => hnonneg x) t) hd
  · rw [Set.indicator_of_notMem ht]
    exact sum_nonneg (fun _ _ => Set.indicator_nonneg (fun x _ => hnonneg x) t)

theorem largeGcdValue_bound {n : ℕ} (hn : 0 < n) :
    ‖largeGcdValue n‖ ≤
      ∑ d ∈ largeDivisors n, 2 * cellRadius n (height n) (extendedDenom n+1) *
        ((3 * (dirichletDenom n : ℝ)^2 / d + 6*(1+2*Real.pi*(n+1 : ℕ))) *
          ∑ k ∈ range (n+1), (interiorWeight n k)^2) := by
  let S := exterior n ∩ largeGcdArcs n
  let g := fun t : ℝ => ‖fourierSum n (interiorWeight n) t‖^2
  let A := fun d => Set.Ioc (0 : ℝ) 1 ∩ divisorArcs n (height n) (extendedDenom n) (dirichletDenom n) d
  let s := Set.Ioc (0 : ℝ) 1 ∩ S
  have hS : MeasurableSet S := (wide_measurable ..).compl.inter (largeGcdArcs_measurable n)
  have hs : MeasurableSet s := measurableSet_Ioc.inter hS
  have hun : s ⊆ Set.Icc 0 1 := fun _ h => ⟨h.1.1.le,h.1.2⟩
  have hb (d : ℕ) : MeasurableSet (A d) := measurableSet_Ioc.inter (divisorArcs_measurable ..)
  have hbu (d : ℕ) : A d ⊆ Set.Icc 0 1 := fun _ h => ⟨h.1.1.le,h.1.2⟩
  have hcover : ∀ t ∈ s, ∃ d ∈ largeDivisors n, t ∈ A d := by
    intro t ht
    have h := ht.2.2
    simp only [largeGcdArcs, Set.mem_iUnion] at h
    obtain ⟨d,hd,hb⟩ := h
    exact ⟨d,hd,ht.1,hb⟩
  have hcont : Continuous g := (continuous_fourierSum n (interiorWeight n)).norm.pow 2
  have hmass := energy_sum_cover s hs hun (largeDivisors n) A hb hbu hcover g hcont (fun _ => sq_nonneg _)
  change ‖intervalIntegral (S.indicator _) 0 1 volume‖ ≤ _
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator hS]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul, norm_phase, mul_one, norm_pow, ← pow_two]
  change (∫ t in s, g t) ≤ _
  refine hmass.trans (sum_le_sum fun d hd => ?_)
  have hprop := mem_filter.mp hd
  exact divisorArcs_energy n (height n) (extendedDenom n) (dirichletDenom n) d hn
    (Nat.pos_of_mem_divisors hprop.1) hprop.2.1 (interiorWeight n)

private theorem interior_energy {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ range (n+1), (interiorWeight n k)^2) ≤ (n : ℝ) * (logScale n)^5 := by
  calc
    _ ≤ ∑ k ∈ range (n+1), (weight n k)^2 := by
      apply sum_le_sum
      intro k _
      by_cases hk : endpointLimit n < k
      · simp [interiorWeight, hk]
      · simpa [interiorWeight, hk] using sq_nonneg (weight n k)
    _ ≤ _ := GoldbachB22Band.full_weight_log_energy n _ _ _ hn

private theorem radius_le_height_square {n : ℕ} (hn : 2 ≤ n) :
    cellRadius n (height n) (extendedDenom n+1) ≤
      (height n : ℝ)^2 * (logScale n)^6 / (n : ℝ)^2 := by
  let L := logScale n
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hH : (0 : ℝ) < height n := by exact_mod_cast height_pos hn
  have hL : 0 < L := zero_lt_one.trans_le (logScale_ge_one (by omega))
  let a := (n : ℝ) / ((height n : ℝ)*L^6)
  have ha : 0 < a := by positivity
  have hF : (⌊a⌋₊ : ℝ) ≤ (extendedDenom n : ℝ) := by
    exact_mod_cast (show ⌊a⌋₊ ≤ extendedDenom n from le_max_right ..)
  have hA : a ≤ ((extendedDenom n+1 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.lt_floor_add_one a]
  unfold cellRadius
  calc
    _ ≤ (height n : ℝ)/(a*n) := div_le_div_of_nonneg_left hH.le (mul_pos ha hn')
      (mul_le_mul_of_nonneg_right hA hn'.le)
    _ = _ := by
      change (height n : ℝ)/(a*n) = (height n : ℝ)^2*L^6/(n : ℝ)^2
      dsimp only [a]
      field_simp [hH.ne', hL.ne', hn'.ne']

private theorem dirichletDenom_le {n : ℕ} (hn : 2 ≤ n) (hHn : height n ≤ n) :
    (dirichletDenom n : ℝ) ≤ 2 * (n : ℝ) / (height n : ℝ) := by
  have hH : (0 : ℝ) < height n := by exact_mod_cast height_pos hn
  have hHn' : (height n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hHn
  have hone : 1 ≤ (n : ℝ) / (height n : ℝ) := (one_le_div hH).mpr hHn'
  have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ (n : ℝ)/(height n : ℝ))
  unfold dirichletDenom
  rw [Nat.cast_max, Nat.cast_one, mul_div_assoc]
  exact max_le (by linarith) (by linarith)

private theorem radius_budget {n : ℕ} (hn : 2 ≤ n) (hHn : height n ≤ n) :
    let r := cellRadius n (height n) (extendedDenom n+1)
    r * (n : ℝ) ≤ (4096 : ℝ)^2 * (logScale n)^10 * (n : ℝ)^(-(1/3 : ℝ)) ∧
      r * (dirichletDenom n : ℝ)^2 ≤ 4 * (logScale n)^6 := by
  let L := logScale n
  let r := cellRadius n (height n) (extendedDenom n+1)
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hH : (0 : ℝ) < height n := by exact_mod_cast height_pos hn
  have hL : 0 < L := zero_lt_one.trans_le (logScale_ge_one (by omega))
  have hr : 0 ≤ r := by unfold r cellRadius; positivity
  have hRad := radius_le_height_square hn
  have hHt := height_bound hn
  have hHd := dirichletDenom_le hn hHn
  constructor
  · calc
      r * (n : ℝ) ≤ ((height n : ℝ)^2*L^6/(n : ℝ)^2) * n :=
        mul_le_mul_of_nonneg_right hRad hn'.le
      _ = (height n : ℝ)^2*L^6/n := by field_simp [hn'.ne']
      _ ≤ (4096*(n : ℝ)^(1/3 : ℝ)*L^2)^2*L^6/n := by gcongr
      _ = _ := by
        have hpow : ((n : ℝ)^(1/3 : ℝ))^2 = (n : ℝ)^(2/3 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]
          norm_num
        change _ = (4096 : ℝ)^2 * L^10 * (n : ℝ)^(-(1/3 : ℝ))
        have hexp : (n : ℝ)^(2/3 : ℝ) / (n : ℝ) = (n : ℝ)^(-(1/3 : ℝ)) := by
          calc
            _ = (n : ℝ)^(2/3 : ℝ) / (n : ℝ)^(1 : ℝ) := by rw [Real.rpow_one]
            _ = _ := by rw [← Real.rpow_sub hn']; norm_num
        calc
          _ = (4096 : ℝ)^2 * L^10 * ((n : ℝ)^(2/3 : ℝ) / (n : ℝ)) := by
            rw [mul_pow, mul_pow, hpow]
            ring
          _ = _ := by rw [hexp]
  · calc
      r * (dirichletDenom n : ℝ)^2 ≤
          ((height n : ℝ)^2*L^6/(n : ℝ)^2) * (2*(n : ℝ)/(height n : ℝ))^2 := by gcongr
      _ = _ := by
        change _ = 4*L^6
        field_simp [hn'.ne', hH.ne']
        ring

def shellBudget (n : ℕ) : ℝ :=
  204 * (4096 : ℝ)^2 * (logScale n)^15 * (n : ℝ)^(-(1/3 : ℝ)) +
    24 * (logScale n)^11 * (n : ℝ)^(-(1/24 : ℝ))

private theorem divisor_budget {n d : ℕ} (hn : 2 ≤ n) (hHn : height n ≤ n)
    (hd : d ∈ largeDivisors n) :
    2 * cellRadius n (height n) (extendedDenom n+1) *
        ((3 * (dirichletDenom n : ℝ)^2 / d + 6*(1+2*Real.pi*(n+1 : ℕ))) *
          ∑ k ∈ range (n+1), (interiorWeight n k)^2) ≤
      (n : ℝ) * shellBudget n := by
  let L := logScale n
  let C := dirichletDenom n
  let r := cellRadius n (height n) (extendedDenom n+1)
  let X := (n : ℝ)^(1/24 : ℝ)
  have hn1 : 1 ≤ n := by omega
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hL : 0 < L := zero_lt_one.trans_le (logScale_ge_one hn1)
  have hr : 0 ≤ r := by unfold r cellRadius; positivity
  have hX : 0 < X := Real.rpow_pos_of_pos (zero_lt_one.trans_le hnr) _
  have hXd : X < (d : ℝ) := (mem_filter.mp hd).2.2
  have hE := interior_energy hn1
  obtain ⟨hrn,hrC⟩ := radius_budget hn hHn
  have hpi : 6*(1+2*Real.pi*(n+1 : ℕ)) ≤ 102*(n : ℝ) := by
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr Real.pi_lt_four.le) (show 0 ≤ (n : ℝ)+1 by positivity)]
  have hdpos : (0 : ℝ) < d := hX.trans hXd
  have hdiv : (3 * (r * (C : ℝ)^2)) / d ≤ 3 * (4 * L^6) / X :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hrC (by norm_num)) hX hXd.le
  calc
    _ ≤ 2*r*((3*(C : ℝ)^2/d+102*(n : ℝ))*((n : ℝ)*L^5)) := by
      gcongr
    _ = (n : ℝ) * (2 * L^5 * ((3*(r*(C : ℝ)^2))/d+102*(r*(n : ℝ)))) := by ring
    _ ≤ (n : ℝ) * (2 * L^5 * (3*(4*L^6)/X+102*((4096 : ℝ)^2*L^10*(n : ℝ)^(-(1/3 : ℝ))))) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
      exact mul_le_mul_of_nonneg_left (add_le_add hdiv (mul_le_mul_of_nonneg_left hrn (by norm_num)))
        (by positivity)
    _ = _ := by
      unfold shellBudget
      change _ = (n : ℝ) * (204*(4096 : ℝ)^2*L^15*(n : ℝ)^(-(1/3 : ℝ)) +
        24*L^11*(n : ℝ)^(-(1/24 : ℝ)))
      rw [Real.rpow_neg (Nat.cast_nonneg n) (1/24 : ℝ)]
      change _ = (n : ℝ) * (204*(4096 : ℝ)^2*L^15*(n : ℝ)^(-(1/3 : ℝ)) + 24*L^11*X⁻¹)
      ring

theorem largeGcdValue_card_bound {n : ℕ} (hn : 2 ≤ n) (hHn : height n ≤ n) :
    ‖largeGcdValue n‖ ≤ (n.divisors.card : ℝ) * ((n : ℝ) * shellBudget n) := by
  calc
    _ ≤ ∑ d ∈ largeDivisors n, 2 * cellRadius n (height n) (extendedDenom n+1) *
          ((3 * (dirichletDenom n : ℝ)^2 / d + 6*(1+2*Real.pi*(n+1 : ℕ))) *
            ∑ k ∈ range (n+1), (interiorWeight n k)^2) := largeGcdValue_bound (by omega)
    _ ≤ ∑ _d ∈ largeDivisors n, (n : ℝ) * shellBudget n :=
      sum_le_sum (fun d hd => divisor_budget hn hHn hd)
    _ = ((largeDivisors n).card : ℝ) * ((n : ℝ) * shellBudget n) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      have hlog : 0 ≤ logScale n := zero_le_one.trans (logScale_ge_one (by omega))
      apply mul_le_mul_of_nonneg_right _ (by unfold shellBudget; positivity)
      exact_mod_cast card_le_card (filter_subset _ _)

def logRoot (n : ℕ) : ℝ := (n : ℝ)^(1/384 : ℝ)

private theorem logRoot_pow (n k : ℕ) : (logRoot n)^k = (n : ℝ)^((k : ℝ)/384) := by
  unfold logRoot
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
  congr 1
  ring

private theorem logRoot_tendsto : Tendsto logRoot atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/384)).comp tendsto_natCast_atTop_atTop

private theorem logRoot_one {n : ℕ} (hn : 1 ≤ n) : 1 ≤ logRoot n :=
  Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)

private theorem logScale_root {n : ℕ} (hn : 1 ≤ n) : logScale n ≤ 385 * logRoot n := by
  have h := Real.log_le_rpow_div (x := (n : ℝ)) (Nat.cast_nonneg n) (by norm_num : (0 : ℝ) < 1/384)
  have hroot := logRoot_one hn
  unfold logRoot at hroot ⊢
  unfold logScale
  linarith

private theorem eventually_height_le : ∀ᶠ n : ℕ in atTop, height n ≤ n := by
  let C : ℝ := 4096 * 385^2
  filter_upwards [eventually_ge_atTop (2 : ℕ), tendsto_atTop.mp logRoot_tendsto C] with n hn hc
  have hn1 : 1 ≤ n := by omega
  have hX := logRoot_one hn1
  have hL := logScale_root hn1
  have h128 : (logRoot n)^128 = (n : ℝ)^(1/3 : ℝ) := by rw [logRoot_pow]; norm_num
  have h384 : (logRoot n)^384 = (n : ℝ) := by rw [logRoot_pow]; norm_num
  have h : (height n : ℝ) ≤ n := calc
    _ ≤ 4096 * (n : ℝ)^(1/3 : ℝ) * (logScale n)^2 := height_bound hn
    _ ≤ 4096 * (logRoot n)^128 * (385*logRoot n)^2 := by
      rw [h128]
      gcongr
      exact zero_le_one.trans (logScale_ge_one hn1)
    _ = C * (logRoot n)^130 := by dsimp only [C]; ring
    _ ≤ logRoot n * (logRoot n)^130 := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (logRoot n)^131 := by ring
    _ ≤ (logRoot n)^384 := pow_le_pow_right₀ hX (by decide)
    _ = _ := h384
  exact_mod_cast h

theorem largeGcdValue_eventually_power :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ‖largeGcdValue n‖ ≤ (n : ℝ) * (K * (n : ℝ)^(-(1/96 : ℝ))) := by
  obtain ⟨A, hA, hDiv⟩ := divisorPower 384 (by decide)
  let K₁ : ℝ := 204*(4096 : ℝ)^2*385^15
  let K₂ : ℝ := 24*385^11
  refine ⟨A*(K₁+K₂), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_height_le] with n hn hHn
  have hnpos : 0 < n := by omega
  have hn1 : 1 ≤ n := by omega
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hp : (0 : ℝ) < n := zero_lt_one.trans_le hnr
  have hX := logRoot_one hn1
  have h384 : (logRoot n)^384 = (n : ℝ) := by rw [logRoot_pow]; norm_num
  have hAp : A ≤ A^384 := by
    calc
      _ = A^1 := by simp
      _ ≤ _ := pow_le_pow_right₀ hA (by decide)
  have hpCard : (n.divisors.card : ℝ)^384 ≤ (A * logRoot n)^384 := by
    rw [mul_pow, h384]
    exact (hDiv n hnpos).trans (mul_le_mul_of_nonneg_right hAp hp.le)
  have hCard : (n.divisors.card : ℝ) ≤ A * logRoot n :=
    le_of_pow_le_pow_left₀ (by decide : 384 ≠ 0) (by positivity) hpCard
  have hL := logScale_root hn1
  have hL0 : 0 ≤ logScale n := zero_le_one.trans (logScale_ge_one hn1)
  have hpow1 : (logRoot n)^16*(n : ℝ)^(-(1/3 : ℝ)) ≤ (n : ℝ)^(-(1/96 : ℝ)) := by
    rw [logRoot_pow, ← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le hnr (by norm_num)
  have hpow2 : (logRoot n)^12*(n : ℝ)^(-(1/24 : ℝ)) = (n : ℝ)^(-(1/96 : ℝ)) := by
    rw [logRoot_pow, ← Real.rpow_add hp]
    norm_num
  calc
    _ ≤ (n.divisors.card : ℝ) * ((n : ℝ) * shellBudget n) := largeGcdValue_card_bound hn hHn
    _ ≤ (A*logRoot n) * ((n : ℝ) * (
        204*(4096 : ℝ)^2*(385*logRoot n)^15*(n : ℝ)^(-(1/3 : ℝ)) +
        24*(385*logRoot n)^11*(n : ℝ)^(-(1/24 : ℝ)))) := by
      unfold shellBudget
      gcongr
    _ = (n : ℝ) * (A * (K₁ * ((logRoot n)^16*(n : ℝ)^(-(1/3 : ℝ))) +
        K₂ * ((logRoot n)^12*(n : ℝ)^(-(1/24 : ℝ))))) := by dsimp only [K₁,K₂]; ring
    _ ≤ (n : ℝ) * (A * (K₁ * (n : ℝ)^(-(1/96 : ℝ)) + K₂ * (n : ℝ)^(-(1/96 : ℝ)))) := by
      rw [hpow2]
      gcongr
    _ = _ := by ring

theorem largeGcd_eventually_small (e : ℝ) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ‖largeGcdValue n‖ ≤ e * (n : ℝ) := by
  obtain ⟨K, _, hK⟩ := largeGcdValue_eventually_power
  have hp : Tendsto (fun n : ℕ => (n : ℝ)^(-(1/96 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => K * (n : ℝ)^(-(1/96 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := K)).mul hp
  filter_upwards [hK,(tendsto_order.mp hlim).2 e he] with n hn ht
  rw [mul_comm e]
  exact hn.trans (mul_le_mul_of_nonneg_left ht.le (Nat.cast_nonneg n))

theorem interiorExterior_iff_smallGcd : smallEven interiorExteriorValue ↔ smallEven smallGcdValue := by
  have h (e : ℝ) (he : 0 < e) : ∀ᶠ n : ℕ in atTop,
      ‖interiorExteriorValue n - smallGcdValue n‖ ≤ e * (n : ℝ) := by
    filter_upwards [largeGcd_eventually_small e he] with n hn
    rw [interiorExterior_split, add_sub_cancel_right]
    exact hn
  constructor
  · apply smallEven_transfer
    intro e he
    filter_upwards [h e he] with n hn
    rwa [norm_sub_rev]
  · exact smallEven_transfer h

/-- Every admissible fraction on the surviving mask has a small common divisor. -/
theorem retained_denominator_gcd_le {n q a : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht : t ∈ exterior n \ largeGcdArcs n) (hqlo : extendedDenom n < q)
    (hqhi : q ≤ dirichletDenom n) (ha : a ≤ q) (hcop : a.Coprime q)
    (hnear : |t-(a : ℝ)/q| ≤ cellRadius n (height n) q) :
    (q.gcd n : ℝ) ≤ (n : ℝ)^(1/24 : ℝ) := by
  by_contra! hlarge
  let d := q.gcd n
  have hq : 0 < q := (Nat.zero_le _).trans_lt hqlo
  have hdq : d ∣ q := Nat.gcd_dvd_left _ _
  have hdn : d ∣ n := Nat.gcd_dvd_right _ _
  have hdq' : d ≤ q := Nat.le_of_dvd hq hdq
  have hlt : a < q := by
    rcases lt_or_eq_of_le ha with ha' | heq
    · exact ha'
    · have hq1 : q = 1 := by simpa [heq] using hcop
      have hd1 : (d : ℝ) ≤ 1 := by exact_mod_cast (hdq'.trans (le_of_eq hq1))
      have hX : 1 ≤ (n : ℝ)^(1/24 : ℝ) :=
        Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
      exact False.elim (not_lt_of_ge (hd1.trans hX) hlarge)
  have hdiv : d ∈ largeDivisors n := mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨hdn, by omega⟩, hdq'.trans hqhi, hlarge⟩
  let i : Σ _ : ℕ, ℕ := ⟨q, a⟩
  have hi : i ∈ divisorRows (extendedDenom n) (dirichletDenom n) d := mem_filter.mpr
    ⟨mem_sigma.mpr ⟨mem_Icc.mpr ⟨hq, hqhi⟩, mem_filter.mpr ⟨mem_range.mpr hlt, hcop⟩⟩,
      hqlo, hdq⟩
  apply ht.2
  simp only [largeGcdArcs, divisorArcs, Set.mem_iUnion]
  refine ⟨d, hdiv, i, hi, ?_⟩
  change t ∈ Set.Icc ((a : ℝ)/q - cellRadius n (height n) q)
    ((a : ℝ)/q + cellRadius n (height n) q)
  exact ⟨by linarith [(abs_le.mp hnear).1], by linarith [(abs_le.mp hnear).2]⟩

theorem retained_angle_has_small_gcd_fraction {n : ℕ} (hn : 2 ≤ n) {t : ℝ}
    (htunit : t ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ exterior n \ largeGcdArcs n) :
    ∃ q a : ℕ, extendedDenom n < q ∧ q ≤ dirichletDenom n ∧ a ≤ q ∧ a.Coprime q ∧
      |t-(a : ℝ)/q| ≤ cellRadius n (height n) q ∧
      (q.gcd n : ℝ) ≤ (n : ℝ)^(1/24 : ℝ) := by
  obtain ⟨q,a,hlo,hhi,ha,hcop,hnear⟩ := exterior_denominator_window hn htunit ht.1
  exact ⟨q,a,hlo,hhi,ha,hcop,hnear,retained_denominator_gcd_le (by omega) ht hlo hhi ha hcop hnear⟩

theorem full_iff_smallGcd : smallEven fullValue ↔ smallEven smallGcdValue :=
  full_iff_interior_exterior.trans interiorExterior_iff_smallGcd

end
end Conjectures.Goldbach.B22LargeGcdArcSaving_aux

open Conjectures.Goldbach.B22LargeGcdArcSaving_aux in
set_option maxHeartbeats 1200000 in
theorem Conjectures.Goldbach.B22LargeGcdArcSaving_aux.frozen_iff_smallGcd :
    (let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I);
    let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t));
    let Q := fun n : ℕ => (Nat.log 2 (n+2))^2;
    let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊;
    let H := fun n : ℕ => 256 * Q₁ n * Q n;
    let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))};
    let Λ := ArithmeticFunction.vonMangoldt;
    let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ);
    let U := fun n : ℕ => ⌊(n:ℝ)^(1/16:ℝ)⌋₊;
    let B₁ := fun n : ℕ => ⌊(n:ℝ)^(1/4:ℝ)⌋₊;
    let B₂ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊;
    let τ₂ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => B₁ n < a ∧ a ≤ B₂ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a);
    let Jdeep := fun (n : ℕ) (u v : ℕ → ℝ) => intervalIntegral (fun t => (wideArcs n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n:ℝ)*x)) t) (0:ℝ) 1 MeasureTheory.volume;
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → ‖Jdeep n (τ₂ n) (τ₂ n)‖ ≤ e * (n : ℝ)) ↔ smallEven smallGcdValue :=
  Conjectures.Goldbach.B22ExtendedExteriorReduction_aux.frozen_iff_interior_exterior.trans
    interiorExterior_iff_smallGcd

open Conjectures.Goldbach.B22LargeGcdArcSaving_aux in
/-- The large common divisor portion of the final B22 denominator window has a power saving. -/
theorem Conjectures.Goldbach.B22LargeGcdArcSaving :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ‖largeGcdValue n‖ ≤ (n : ℝ) * (K * (n : ℝ)^(-(1/96 : ℝ))) :=
  largeGcdValue_eventually_power
