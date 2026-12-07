import Conjectures.QuadraticPrimes.MiddlePrimeSaving

/-!
Confidential dyadic prime-divisor refinement.
Analytic inputs: verified LpfBaseline and MiddlePrimeSaving community modules.
Source snapshot: 55d60f0c2dbeacd090c79923c2aba3445e9ed486.
New step: retain 512 half-windows and refine only old cells 211 through 242,
retaining the 64/48/48 inner grids and the verified coarse bound elsewhere.
Exact arithmetic uses 64 new half-cell and 32 selected coarse-cell certificates.
Downstream budgets use saving 4/125 after the block-count error.
Attribution and full source audit are retained with the local delivery receipt.
-/

section

namespace DyadicRefinement

open Conjectures.QuadraticPrimes.LpfBaselineDensity

def cellCount : ℕ := 512

noncomputable def left (i : ℕ) : ℝ := ((11200 + i : ℕ) : ℝ) / 9600

noncomputable def right (i : ℕ) : ℝ := ((11201 + i : ℕ) : ℝ) / 9600

def cell (i : ℕ) : RecursiveGridCell :=
  let S := switchingGridScale
  let low := (11200 + i) * S / 9600
  let high := roundQuotientUp ((11201 + i) * S) 9600
  ⟨low, high, roundQuotientUp (5 * S - 4 * low) 3, (5 * S - 4 * high) / 3 - 1,
    (3 * S / 2 - high) / 2 - 1, roundQuotientUp (3 * S / 2 - low) 2,
    low - S, 3 * S / 2 - high - 1, (high - S + 1, (2 * S - high) / 3 - 1)⟩

def saving (i : ℕ) : ℕ :=
  let S := switchingGridScale
  let g := cell i
  let logLow := (gridLogBracket g.gammaHigh g.tauLow 18).1
  let logHigh := (gridLogBracket g.gammaLow g.tauHigh 18).2
  let base := gridMulUpper S (gridDivUpper S g.high g.gammaLow)
    (max (gridBasePolynomialUpper logLow) (gridBasePolynomialUpper logHigh))
  let a₃ := gridTripleIntegralLower g.gammaHigh g.tauLow g.band
  let tail := gridTailIntegralLower g.gammaLow g.gammaHigh g.tauHigh g.aLow g.xiLow g.band
  4 * g.low + gridMulLower S g.low (a₃ + tail) - base

end DyadicRefinement

end

section

namespace DyadicRefinement

open Conjectures.QuadraticPrimes.LpfBaselineDensity
open Filter Finset MeasureTheory Set
open scoped Classical SchwartzMap Topology

noncomputable section

theorem refined_cell_affine_bounds {i : ℕ} (hi : i < 512) {α ν : ℝ}
    (hα : α ∈ Set.Icc (left i) (right i))
    (hν₀ : 0 ≤ ν) (hν : 4 * ν ≤ gridUnit switchingGridScale 1) :
    let g := cell i
    let u := gridUnit switchingGridScale
    u g.low ≤ α ∧ α ≤ u g.high ∧
      u g.gammaLow ≤ (5 - 4 * α) / 3 - 4 * ν ∧ (5 - 4 * α) / 3 - 4 * ν ≤ u g.gammaHigh ∧
      u g.tauLow ≤ (3 / 2 - α - 3 * ν) / 2 ∧ (3 / 2 - α - 3 * ν) / 2 ≤ u g.tauHigh ∧
      u g.aLow ≤ α - 1 ∧ u g.xiLow ≤ 3 / 2 - α - 3 * ν ∧
      α - 1 + 3 * ν ≤ u g.band.1 ∧ u g.band.2 ≤ (2 - α) / 3 - 2 * ν := by
  let S := switchingGridScale
  let low := (11200 + i) * S / 9600
  let high := roundQuotientUp ((11201 + i) * S) 9600
  have hS : 0 < S := by decide
  have hlo : gridUnit S low ≤ α := by
    have h := (grid_unit_integer_division_bounds S ((11200 + i) * S) (k := 9600) (by decide)).1
    rw [grid_unit_nat_mul, gridUnit_one hS, mul_one] at h
    exact h.trans hα.1
  have hhi : α ≤ gridUnit S high := by
    have h := (grid_unit_integer_division_bounds S ((11201 + i) * S) (k := 9600) (by decide)).2
    rw [grid_unit_nat_mul, gridUnit_one hS, mul_one] at h
    exact hα.2.trans h
  have hlow : S ≤ low := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < (9600 : ℕ))).2
    have h := Nat.mul_le_mul_right S (show (9600 : ℕ) ≤ 11200 + i by omega)
    simpa only [mul_comm S 9600] using h
  have hsmall : low ≤ high := by
    have h := hlo.trans hhi
    change (low : ℝ) / (S : ℝ) ≤ (high : ℝ) / (S : ℝ) at h
    exact_mod_cast (div_le_div_iff_of_pos_right (show (0 : ℝ) < S by exact_mod_cast hS)).mp h
  have hWide : high ≤ 1220000000000 := by
    apply roundQuotientUp_le (by decide : 0 < (9600 : ℕ))
    have h₁ : 11201 + i ≤ 11712 := by omega
    exact (Nat.mul_le_mul_right S h₁).trans (by decide)
  exact recursive_grid_affine_bracket hlo hhi hlow hsmall hWide hν₀ hν

theorem refined_parameter_checks :
    ∀ i : Fin 512,
      let g := cell i
      0 < g.gammaLow ∧ 0 < g.gammaHigh ∧ g.gammaHigh ≤ g.tauLow ∧
      g.gammaLow ≤ g.tauHigh ∧ g.tauLow ≤ 9 * g.gammaHigh ∧ g.tauHigh ≤ 9 * g.gammaLow ∧
      0 < switchingGridScale / 2 - (g.tauLow + g.tauLow) - 1 ∧
      0 < switchingGridScale / 2 - (g.aLow + g.aLow) - 1 ∧ g.aLow ≤ 9 * g.gammaLow := by
  decide +kernel

theorem refined_observed_parameter_checks :
    ∀ i : Fin 512, let g := cell i
      31250000000 ≤ g.gammaLow ∧ g.gammaLow ≤ g.gammaHigh ∧
        6 * g.tauLow ≤ switchingGridScale ∧ g.aLow ≤ switchingGridScale := by
  decide +kernel

theorem refined_grid_recursive_saving_of_components (g : RecursiveGridCell) {α A T B : ℝ}
    (hα : gridUnit switchingGridScale g.low ≤ α)
    (hA : gridUnit switchingGridScale (gridTripleIntegralLower g.gammaHigh g.tauLow g.band) ≤ A)
    (hT : gridUnit switchingGridScale (gridTailIntegralLower g.gammaLow g.gammaHigh g.tauHigh g.aLow g.xiLow g.band) ≤ T)
    (hB : B ≤ gridUnit switchingGridScale (gridBaseCoefficientUpper g)) :
    gridUnit switchingGridScale
      (4 * g.low + gridMulLower switchingGridScale g.low
        (gridTripleIntegralLower g.gammaHigh g.tauLow g.band +
          gridTailIntegralLower g.gammaLow g.gammaHigh g.tauHigh g.aLow g.xiLow g.band) -
        gridBaseCoefficientUpper g) ≤ max 0 (4 * α + α * (A + T) - B) := by
  let S := switchingGridScale
  let LA := gridTripleIntegralLower g.gammaHigh g.tauLow g.band
  let LT := gridTailIntegralLower g.gammaLow g.gammaHigh g.tauHigh g.aLow g.xiLow g.band
  let UB := gridBaseCoefficientUpper g
  have hS : 0 < S := by decide
  have hAT : gridUnit S (LA + LT) ≤ A + T := by
    rw [gridUnit_add]
    exact add_le_add hA hT
  have hα₀ := (gridUnit_nonneg S g.low).trans hα
  have hM := (grid_multiplication_bounds hS g.low (LA + LT)).1.trans
    (mul_le_mul hα hAT (gridUnit_nonneg S _) hα₀)
  have h4 : gridUnit S (4 * g.low) ≤ 4 * α := by
    rw [grid_unit_nat_mul, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left hα (by norm_num)
  change gridUnit S (4 * g.low + gridMulLower S g.low (LA + LT) - UB) ≤ _
  apply gridUnit_sub_le_of_nonneg _ _ _ (le_max_left _ _)
  rw [gridUnit_add]
  exact (sub_le_sub (add_le_add h4 hM) hB).trans (le_max_right _ _)

theorem refined_saving_of_components (i : ℕ) {α A T B : ℝ}
    (hα : gridUnit switchingGridScale (cell i).low ≤ α)
    (hA : let g := cell i
      gridUnit switchingGridScale (gridTripleIntegralLower g.gammaHigh g.tauLow g.band) ≤ A)
    (hT : let g := cell i
      gridUnit switchingGridScale
        (gridTailIntegralLower g.gammaLow g.gammaHigh g.tauHigh g.aLow g.xiLow g.band) ≤ T)
    (hB : B ≤ gridUnit switchingGridScale (gridBaseCoefficientUpper (cell i))) :
    gridUnit switchingGridScale (saving i) ≤ max 0 (4 * α + α * (A + T) - B) := by
  exact refined_grid_recursive_saving_of_components (cell i) hα hA hT hB

theorem refined_observed_window_saving (w : 𝓢(ℝ, ℂ)) (hw : ∀ t, 0 ≤ (w t).re)
    (hSupport : Function.support (w : ℝ → ℂ) ⊆ Ioc 1 2)
    {r d ν η : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2) (hd : 0 < d)
    (hν : 0 < ν) (hν' : ν ≤ 1 / 1000) (hνg : 4 * ν ≤ gridUnit switchingGridScale 1)
    (hη : 0 < η) (hI : 0 < ∫ t, (w t).re)
    (hTypeI : ∀ᶠ x : ℝ in atTop, ∀ α ∈ Icc (1 : ℝ) (5 / 4),
      smoothRootTypeIDiscrepancy w x r (x ^ α) ((∫ t, (w t).re) * x) ⌊x ^ (1 / 2 - ν)⌋₊ ≤ x ^ (1 - d))
    (hTypeII : ∀ᶠ x : ℝ in atTop,
      FundamentalSourceTypeII (fun k => (realRootWindowError w x ((∫ t, (w t).re) * x) k : ℂ)) x ν 1 (x ^ (1 - d)))
    {i : ℕ} (hi : i < 512) :
    ∀ᶠ n : ℕ in atTop, ∀ α ∈ Icc (left i) (right i),
      0 < saving i →
      let P := (n : ℝ) ^ α
      let W (k : ℕ) := observedTailPrimeWeight w n r P k / ((∫ t, (w t).re) * n)
      let Z := ⌊(n : ℝ) ^ recursiveLowerBand α ν⌋₊ + 1
      weightedRoughSum W ⌊2 * P⌋₊ 1 Z ≤ (4 * α - gridUnit switchingGridScale (saving i)) *
        Real.log r + η := by
  let S := switchingGridScale
  let g := cell i
  let e := η / 3
  let A := gridUnit S (gridTripleIntegralLower g.gammaHigh g.tauLow g.band)
  let T := gridUnit S (gridTailIntegralLower g.gammaLow g.gammaHigh g.tauHigh g.aLow g.xiLow g.band)
  have hS : 0 < S := by decide
  have he : 0 < e := by unfold e; positivity
  have hνu : ν ≤ gridUnit S 1 := by linarith only [hνg,hν]
  obtain ⟨hg₀,hg₁,hgt,hgτ,hRat₀,hRat₁,hGap₀,hGap₁,hRatT⟩ := refined_parameter_checks ⟨i,hi⟩
  obtain ⟨hGLN,hGG,hTLN,hTopN⟩ := refined_observed_parameter_checks ⟨i,hi⟩
  have hGL : 1 / 32 ≤ gridUnit S g.gammaLow := by
    have h := gridUnit_mono S hGLN
    norm_num [S,gridUnit,switchingGridScale] at h ⊢
    exact h
  have hGH : 1 / 32 ≤ gridUnit S g.gammaHigh := hGL.trans (gridUnit_mono S hGG)
  have hTL : gridUnit S g.tauLow ≤ 1 / 6 := by
    have h := gridUnit_mono S hTLN
    rw [grid_unit_nat_mul,Nat.cast_ofNat,gridUnit_one hS] at h
    linarith only [h]
  have hAL : gridUnit S g.aLow ≤ 1 := (gridUnit_mono S hTopN).trans_eq (gridUnit_one hS)
  have hThree := recursive_grid_triple_observed_lower w hw hSupport hr hr₂ hd hν (hν'.trans (by norm_num)) hνu he hI
    hTypeI hTypeII hgt hGH hTL hGap₀ g.band
  have hTail := recursive_grid_tail_observed_lower w hw hSupport hr hr₂ hd hν hν' hνu he hI hTypeI hTypeII
    (ξLo := g.xiLow) hGL hGG hgτ hRatT hAL hGap₁ g.band
  have hBase := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (recursive_fixed_bases_observed_eventually w hr hr₂ hν hν' hd he hI hTypeI hTypeII)
  filter_upwards [eventually_gt_atTop (1 : ℕ),hThree,hTail,hBase] with n hn hThree hTail hBase
  intro α hα hs P W Z
  have hx : (1 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hαL,hαU,hγL,hγU,hτL,hτU,hEnd,hξ,hLo,hHi⟩ := refined_cell_affine_bounds hi hα hν.le hνg
  have hα₀ : α ∈ Icc (7 / 6 : ℝ) (61 / 50) := by
    constructor
    · have h := hα.1
      dsimp only [left] at h
      push_cast at h
      linarith only [h,(show (0 : ℝ) ≤ (i : ℝ) from Nat.cast_nonneg i)]
    · have h := hα.2
      dsimp only [right] at h
      push_cast at h
      have hI : (i : ℝ) ≤ 511 := by exact_mod_cast (show i ≤ 511 by omega)
      linarith only [h,hI]
  let γ := recursiveGamma α ν
  let τ := recursiveTau α ν
  let a := recursiveLowerBand α ν
  let Z₀ := ⌊(n : ℝ) ^ γ⌋₊ + 1
  let Zτ := ⌊(n : ℝ) ^ τ⌋₊ + 1
  let X := ⌊2 * P⌋₊
  let B := α / γ * recursiveBasePolynomial (Real.log (τ / γ))
  have hΓ : γ ∈ Icc (gridUnit S g.gammaLow) (gridUnit S g.gammaHigh) := ⟨hγL,hγU⟩
  have hΤ : τ ∈ Icc (gridUnit S g.tauLow) (gridUnit S g.tauHigh) := ⟨hτL,hτU⟩
  have hEnd' : gridUnit S g.aLow ≤ a := by unfold a recursiveLowerBand; linarith only [hEnd,hν]
  have hW (k : ℕ) : 0 ≤ W k :=
    div_nonneg (observed_tail_prime_weight_nonneg w hw (zero_lt_one.trans hn) hSupport hr P k)
      (mul_nonneg hI.le (Nat.cast_nonneg _))
  have hLowerT := hTail α hα₀ hΓ hΤ.2 hEnd' hξ hLo hHi
  have hCut₀ : Z₀ ≤ recursivePrimeGridCut n g.gammaHigh :=
    Nat.succ_le_succ (Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le hx.le hΓ.2))
  have hCutτ : recursivePrimeGridCut n g.tauLow ≤ Zτ :=
    Nat.succ_le_succ (Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le hx.le hΤ.1))
  have hLowerA := (hThree α hα₀ hLo hHi).trans
    (recursive_grid_triple_descendant_enlargement W hW X Z₀ Zτ _ _ hCut₀ hCutτ)
  have hBvalid := grid_base_coefficient_upper_valid g hg₀ hg₁ hgt hgτ hRat₀ hRat₁ hαU hΓ hΤ
  have hSave := refined_saving_of_components i hαL (le_rfl : A ≤ A) (le_rfl : T ≤ T) hBvalid
  change gridUnit S (saving i) ≤ max 0 (4 * α + α * (A + T) - B) at hSave
  have hPos : 0 < gridUnit S (saving i) := gridUnit_pos hS hs
  have hBudget : gridUnit S (saving i) ≤ 4 * α + α * (A + T) - B := by
    rcases le_total (4 * α + α * (A + T) - B) 0 with h | h
    · rw [max_eq_left h] at hSave
      exact False.elim (hPos.not_ge hSave)
    · simpa only [max_eq_right h] using hSave
  have hαsc := recursive_fixed_interval_scales hα₀ (show ν ∈ Icc (0 : ℝ) (1 / 1000) from ⟨hν.le,hν'⟩)
  have hz₀ : Z₀ ≤ Zτ := Nat.succ_le_succ
    (Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le hx.le hαsc.2.2.1))
  have hzτ : Zτ ≤ Z := Nat.succ_le_succ
    (Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le hx.le hαsc.2.2.2.2.2.1))
  let C₀ := weightedRoughSum W X 1 Z₀
  let C₁ := earlyOneFixed W X Z₀ Zτ
  let C₂ := earlyTwoFixed W X Z₀ Zτ
  have hLedger := weightedRoughSum_recursive_budget W hW X 1 hz₀ hzτ (le_refl Z) (le_refl Z)
    C₀ C₁ C₂ ((α * Real.log r) * A - e) ((α * Real.log r) * T - e) 0
    le_rfl (by simp only [C₁,earlyOneFixed,earlyPrimeEdges,one_mul,le_refl])
    (by simp only [C₂,earlyTwoFixed,earlyPrimeEdges,one_mul,le_refl])
    (by simpa only [A,earlyPrimeEdges,one_mul] using hLowerA)
    (by simpa only [T,earlyPrimeEdges,one_mul] using hLowerT) (by simp)
  have hB := (hBase α hα₀).1
  change C₀ - C₁ + C₂ ≤ α / γ * Real.log r * recursiveBasePolynomial (Real.log (τ / γ)) + e at hB
  have hC : C₀ - C₁ + C₂ ≤ B * Real.log r + e := by unfold B; nlinarith only [hB]
  have hL := mul_le_mul_of_nonneg_right hBudget (Real.log_nonneg hr.le)
  have hE : 3 * e = η := by unfold e; ring
  nlinarith only [hLedger,hL,hC,hE]

end

end DyadicRefinement

end

section

namespace DyadicRefinement

open Conjectures.QuadraticPrimes.LpfBaselineDensity

def chosenPair (j : ℕ) : Prop := 211 ≤ j ∧ j ≤ 242

instance chosenPairDecidable (j : ℕ) : Decidable (chosenPair j) :=
  inferInstanceAs (Decidable (211 ≤ j ∧ j ≤ 242))

def chosenSaving (i : ℕ) : ℕ :=
  if chosenPair (i / 2) then saving i else recursiveGridCellSaving (i / 2)

end DyadicRefinement

end

section

namespace DyadicRefinement

open Conjectures.QuadraticPrimes
open LpfBaselineAux LpfBaselineRootPhases LpfBaselineDensity
open Filter Finset MeasureTheory Set
open scoped Classical SchwartzMap Topology

noncomputable section

theorem hybrid_half_interval_subset (i : ℕ) :
    Icc (left i) (right i) ⊆
      Icc (recursiveGridLeft (i / 2)) (recursiveGridRight (i / 2)) := by
  have hLo : (2 : ℝ) * ((i / 2 : ℕ) : ℝ) ≤ (i : ℝ) := by
    exact_mod_cast (show 2 * (i / 2) ≤ i by omega)
  have hHi : (i : ℝ) + 1 ≤ 2 * (((i / 2 : ℕ) : ℝ) + 1) := by
    exact_mod_cast (show i + 1 ≤ 2 * (i / 2 + 1) by omega)
  have hLeft : recursiveGridLeft (i / 2) ≤ left i := by
    unfold recursiveGridLeft left
    push_cast
    linarith only [hLo]
  have hRight : right i ≤ recursiveGridRight (i / 2) := by
    unfold right recursiveGridRight
    push_cast
    linarith only [hHi]
  intro α hα
  exact ⟨hLeft.trans hα.1, hα.2.trans hRight⟩

theorem hybrid_observed_window_saving (w : 𝓢(ℝ, ℂ)) (hw : ∀ t, 0 ≤ (w t).re)
    (hSupport : Function.support (w : ℝ → ℂ) ⊆ Ioc 1 2)
    {r d ν η : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2) (hd : 0 < d)
    (hν : 0 < ν) (hν' : ν ≤ 1 / 1000) (hνg : 4 * ν ≤ gridUnit switchingGridScale 1)
    (hη : 0 < η) (hI : 0 < ∫ t, (w t).re)
    (hTypeI : ∀ᶠ x : ℝ in atTop, ∀ α ∈ Icc (1 : ℝ) (5 / 4),
      smoothRootTypeIDiscrepancy w x r (x ^ α) ((∫ t, (w t).re) * x) ⌊x ^ (1 / 2 - ν)⌋₊ ≤ x ^ (1 - d))
    (hTypeII : ∀ᶠ x : ℝ in atTop,
      FundamentalSourceTypeII (fun k => (realRootWindowError w x ((∫ t, (w t).re) * x) k : ℂ)) x ν 1 (x ^ (1 - d)))
    {i : ℕ} (hi : i < 512) :
    ∀ᶠ n : ℕ in atTop, ∀ α ∈ Icc (left i) (right i),
      0 < chosenSaving i →
      let P := (n : ℝ) ^ α
      let W (k : ℕ) := observedTailPrimeWeight w n r P k / ((∫ t, (w t).re) * n)
      let Z := ⌊(n : ℝ) ^ recursiveLowerBand α ν⌋₊ + 1
      weightedRoughSum W ⌊2 * P⌋₊ 1 Z ≤ (4 * α - gridUnit switchingGridScale (chosenSaving i)) *
        Real.log r + η := by
  by_cases hc : chosenPair (i / 2)
  · simpa only [chosenSaving, if_pos hc] using
      (refined_observed_window_saving w hw hSupport hr hr₂ hd hν hν' hνg hη hI
        hTypeI hTypeII hi)
  · have hiCoarse : i / 2 < 256 := by omega
    filter_upwards [recursive_grid_observed_window_saving w hw hSupport hr hr₂ hd
      hν hν' hνg hη hI hTypeI hTypeII hiCoarse] with n hn
    intro α hα hSave
    have hSaveCoarse : 0 < recursiveGridCellSaving (i / 2) := by
      simpa only [chosenSaving, if_neg hc] using hSave
    have hBound := hn α (hybrid_half_interval_subset i hα) hSaveCoarse
    simpa only [chosenSaving, if_neg hc] using hBound

end

end DyadicRefinement

end

section

namespace DyadicRefinement

open Conjectures.QuadraticPrimes.LpfBaselineDensity

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_422 : saving 422 = 368646950490 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_423 : saving 423 = 366101699064 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_424 : saving 424 = 363693681673 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_425 : saving 425 = 356309661731 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_426 : saving 426 = 353704914407 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_427 : saving 427 = 350928853458 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_428 : saving 428 = 348255228874 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_429 : saving 429 = 345527506473 := by
  decide +kernel

end DyadicRefinement

end

section

namespace DyadicRefinement

open Conjectures.QuadraticPrimes.LpfBaselineDensity

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_430 : saving 430 = 342904701767 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_431 : saving 431 = 332989137634 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_432 : saving 432 = 330228884718 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_433 : saving 433 = 327500611435 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_434 : saving 434 = 324625059109 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_435 : saving 435 = 321795940869 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_436 : saving 436 = 312125181218 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_437 : saving 437 = 309174647699 := by
  decide +kernel

end DyadicRefinement

end

section

namespace DyadicRefinement

open Conjectures.QuadraticPrimes.LpfBaselineDensity

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_438 : saving 438 = 306166008431 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_439 : saving 439 = 303195613610 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_440 : saving 440 = 299960569080 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_441 : saving 441 = 291729340031 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_442 : saving 442 = 288711614987 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_443 : saving 443 = 285385851733 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_444 : saving 444 = 280060174942 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_445 : saving 445 = 275839888501 := by
  decide +kernel

end DyadicRefinement

end

section

namespace DyadicRefinement

open Conjectures.QuadraticPrimes.LpfBaselineDensity

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_446 : saving 446 = 264321850441 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_447 : saving 447 = 260181160051 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_448 : saving 448 = 256568067959 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_449 : saving 449 = 252957388016 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_450 : saving 450 = 248304310086 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_451 : saving 451 = 243851512608 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_452 : saving 452 = 232773731696 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_453 : saving 453 = 228270914895 := by
  decide +kernel

end DyadicRefinement

end

section

namespace DyadicRefinement

open Conjectures.QuadraticPrimes.LpfBaselineDensity

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_454 : saving 454 = 224397749361 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_455 : saving 455 = 220437332507 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_456 : saving 456 = 216890288783 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_457 : saving 457 = 207546967187 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_458 : saving 458 = 200732230300 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_459 : saving 459 = 196775404997 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_460 : saving 460 = 193100207302 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_461 : saving 461 = 188857233467 := by
  decide +kernel

end DyadicRefinement

end

section

namespace DyadicRefinement

open Conjectures.QuadraticPrimes.LpfBaselineDensity

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_462 : saving 462 = 176981878793 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_463 : saving 463 = 172799915370 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_464 : saving 464 = 168752454230 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_465 : saving 465 = 164150246110 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_466 : saving 466 = 159882197945 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_467 : saving 467 = 155433721602 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_468 : saving 468 = 142351566237 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_469 : saving 469 = 137815904666 := by
  decide +kernel

end DyadicRefinement

end

section

namespace DyadicRefinement

open Conjectures.QuadraticPrimes.LpfBaselineDensity

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_470 : saving 470 = 132826959634 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_471 : saving 471 = 128181075932 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_472 : saving 472 = 123267084759 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_473 : saving 473 = 118215411168 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_474 : saving 474 = 107560724845 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_475 : saving 475 = 102728389953 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_476 : saving 476 = 97770878021 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_477 : saving 477 = 93036560790 := by
  decide +kernel

end DyadicRefinement

end

section

namespace DyadicRefinement

open Conjectures.QuadraticPrimes.LpfBaselineDensity

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_478 : saving 478 = 87710525306 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_479 : saving 479 = 74132279434 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_480 : saving 480 = 68704167803 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_481 : saving 481 = 63002715908 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_482 : saving 482 = 57645025218 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_483 : saving 483 = 51708019539 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_484 : saving 484 = 46312543039 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_fine_value_485 : saving 485 = 32134397055 := by
  decide +kernel

end DyadicRefinement

end

section

namespace DyadicRefinement

open Conjectures.QuadraticPrimes.LpfBaselineDensity

set_option maxRecDepth 8192 in
theorem hybrid_old_value_211 : recursiveGridCellSaving 211 = 335942712495 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_old_value_212 : recursiveGridCellSaving 212 = 330484059329 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_old_value_213 : recursiveGridCellSaving 213 = 320008325817 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_old_value_214 : recursiveGridCellSaving 214 = 313460850637 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_old_value_215 : recursiveGridCellSaving 215 = 301021717114 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_old_value_216 : recursiveGridCellSaving 216 = 294964369286 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_old_value_217 : recursiveGridCellSaving 217 = 288686918122 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_old_value_218 : recursiveGridCellSaving 218 = 275430717882 := by
  decide +kernel

end DyadicRefinement

end

section

namespace DyadicRefinement

open Conjectures.QuadraticPrimes.LpfBaselineDensity

set_option maxRecDepth 8192 in
theorem hybrid_old_value_219 : recursiveGridCellSaving 219 = 268837871526 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_old_value_220 : recursiveGridCellSaving 220 = 256853737946 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_old_value_221 : recursiveGridCellSaving 221 = 249734148277 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_old_value_222 : recursiveGridCellSaving 222 = 239562873311 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_old_value_223 : recursiveGridCellSaving 223 = 223191717832 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_old_value_224 : recursiveGridCellSaving 224 = 215566113524 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_old_value_225 : recursiveGridCellSaving 225 = 205759826311 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_old_value_226 : recursiveGridCellSaving 226 = 190633410641 := by
  decide +kernel

end DyadicRefinement

end

section

namespace DyadicRefinement

open Conjectures.QuadraticPrimes.LpfBaselineDensity

set_option maxRecDepth 8192 in
theorem hybrid_old_value_227 : recursiveGridCellSaving 227 = 180694921784 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_old_value_228 : recursiveGridCellSaving 228 = 165998282231 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_old_value_229 : recursiveGridCellSaving 229 = 155531823084 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_old_value_230 : recursiveGridCellSaving 230 = 146843141370 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_old_value_231 : recursiveGridCellSaving 231 = 129995971262 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_old_value_232 : recursiveGridCellSaving 232 = 120652815008 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_old_value_233 : recursiveGridCellSaving 233 = 110223583594 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_old_value_234 : recursiveGridCellSaving 234 = 92473831235 := by
  decide +kernel

end DyadicRefinement

end

section

namespace DyadicRefinement

open Conjectures.QuadraticPrimes.LpfBaselineDensity

set_option maxRecDepth 8192 in
theorem hybrid_old_value_235 : recursiveGridCellSaving 235 = 82579693169 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_old_value_236 : recursiveGridCellSaving 236 = 72120634097 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_old_value_237 : recursiveGridCellSaving 237 = 55654971917 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_old_value_238 : recursiveGridCellSaving 238 = 44906017749 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_old_value_239 : recursiveGridCellSaving 239 = 33833940443 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_old_value_240 : recursiveGridCellSaving 240 = 13387377662 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_old_value_241 : recursiveGridCellSaving 241 = 997340620 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem hybrid_old_value_242 : recursiveGridCellSaving 242 = 0 := by
  decide +kernel

end DyadicRefinement

end

section

namespace DyadicRefinement

open Conjectures.QuadraticPrimes.LpfBaselineDensity
open Finset

theorem hybrid_grid_list_sum_eq_sum (n : ℕ) (f : ℕ → ℕ) :
    gridListSum n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [gridListSum]
  | succ n ih =>
    change (List.range (n + 1)).foldl (fun total i => total + f i) 0 = _
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Finset.sum_range_succ]
    exact congrArg (fun total : ℕ => total + f n) ih

theorem hybrid_sum_range_pairs (n : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ Finset.range (2 * n), f i) =
      ∑ j ∈ Finset.range n, (f (2 * j) + f (2 * j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ac_rfl

theorem hybrid_selected_sum (f : ℕ → ℕ) :
    (∑ j ∈ Finset.range 256, if chosenPair j then f j else 0) =
      ∑ k ∈ Finset.range 32, f (211 + k) := by
  let masked (j : ℕ) := if chosenPair j then f j else 0
  have hPrefix : (∑ j ∈ Finset.range 211, masked j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hj' : j < 211 := Finset.mem_range.mp hj
    change (if chosenPair j then f j else 0) = 0
    rw [if_neg (show ¬ chosenPair j by unfold chosenPair; omega)]
  have hMiddle : (∑ k ∈ Finset.range 32, masked (211 + k)) =
      ∑ k ∈ Finset.range 32, f (211 + k) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k < 32 := Finset.mem_range.mp hk
    change (if chosenPair (211 + k) then f (211 + k) else 0) = f (211 + k)
    rw [if_pos (show chosenPair (211 + k) by unfold chosenPair; omega)]
  have hSuffix : (∑ k ∈ Finset.range 13, masked (211 + (32 + k))) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    change (if chosenPair (211 + (32 + k)) then f (211 + (32 + k)) else 0) = 0
    rw [if_neg (show ¬ chosenPair (211 + (32 + k)) by unfold chosenPair; omega)]
  have hSplit : (∑ j ∈ Finset.range 256, masked j) =
      (∑ j ∈ Finset.range 211, masked j) +
        ((∑ k ∈ Finset.range 32, masked (211 + k)) +
          ∑ k ∈ Finset.range 13, masked (211 + (32 + k))) := by
    calc
      (∑ j ∈ Finset.range 256, masked j) =
          (∑ j ∈ Finset.range 211, masked j) +
            ∑ k ∈ Finset.range 45, masked (211 + k) :=
        Finset.sum_range_add masked 211 45
      _ = _ := by
        rw [Finset.sum_range_add (fun k => masked (211 + k)) 32 13]
  change (∑ j ∈ Finset.range 256, masked j) = _
  rw [hSplit, hPrefix, hMiddle, hSuffix, zero_add, add_zero]

theorem hybrid_pair_balance (j : ℕ) :
    (chosenSaving (2 * j) + chosenSaving (2 * j + 1)) +
        (if chosenPair j then 2 * recursiveGridCellSaving j else 0) =
      2 * recursiveGridCellSaving j +
        (if chosenPair j then saving (2 * j) + saving (2 * j + 1) else 0) := by
  have hEven : (2 * j) / 2 = j := by omega
  have hOdd : (2 * j + 1) / 2 = j := by omega
  by_cases h : chosenPair j
  · simp only [chosenSaving, hEven, hOdd, if_pos h]
    exact Nat.add_comm _ _
  · simp only [chosenSaving, hEven, hOdd, if_neg h, add_zero]
    exact (two_mul _).symm

private def hybrid_old_table : ℕ → ℕ
  | 0 => 335942712495
  | 1 => 330484059329
  | 2 => 320008325817
  | 3 => 313460850637
  | 4 => 301021717114
  | 5 => 294964369286
  | 6 => 288686918122
  | 7 => 275430717882
  | 8 => 268837871526
  | 9 => 256853737946
  | 10 => 249734148277
  | 11 => 239562873311
  | 12 => 223191717832
  | 13 => 215566113524
  | 14 => 205759826311
  | 15 => 190633410641
  | 16 => 180694921784
  | 17 => 165998282231
  | 18 => 155531823084
  | 19 => 146843141370
  | 20 => 129995971262
  | 21 => 120652815008
  | 22 => 110223583594
  | 23 => 92473831235
  | 24 => 82579693169
  | 25 => 72120634097
  | 26 => 55654971917
  | 27 => 44906017749
  | 28 => 33833940443
  | 29 => 13387377662
  | 30 => 997340620
  | 31 => 0
  | _ => 0

private theorem hybrid_old_lookup (k : ℕ) (hk : k < 32) :
    recursiveGridCellSaving (211 + k) = hybrid_old_table k := by
  interval_cases k
  · change recursiveGridCellSaving 211 = 335942712495
    exact hybrid_old_value_211
  · change recursiveGridCellSaving 212 = 330484059329
    exact hybrid_old_value_212
  · change recursiveGridCellSaving 213 = 320008325817
    exact hybrid_old_value_213
  · change recursiveGridCellSaving 214 = 313460850637
    exact hybrid_old_value_214
  · change recursiveGridCellSaving 215 = 301021717114
    exact hybrid_old_value_215
  · change recursiveGridCellSaving 216 = 294964369286
    exact hybrid_old_value_216
  · change recursiveGridCellSaving 217 = 288686918122
    exact hybrid_old_value_217
  · change recursiveGridCellSaving 218 = 275430717882
    exact hybrid_old_value_218
  · change recursiveGridCellSaving 219 = 268837871526
    exact hybrid_old_value_219
  · change recursiveGridCellSaving 220 = 256853737946
    exact hybrid_old_value_220
  · change recursiveGridCellSaving 221 = 249734148277
    exact hybrid_old_value_221
  · change recursiveGridCellSaving 222 = 239562873311
    exact hybrid_old_value_222
  · change recursiveGridCellSaving 223 = 223191717832
    exact hybrid_old_value_223
  · change recursiveGridCellSaving 224 = 215566113524
    exact hybrid_old_value_224
  · change recursiveGridCellSaving 225 = 205759826311
    exact hybrid_old_value_225
  · change recursiveGridCellSaving 226 = 190633410641
    exact hybrid_old_value_226
  · change recursiveGridCellSaving 227 = 180694921784
    exact hybrid_old_value_227
  · change recursiveGridCellSaving 228 = 165998282231
    exact hybrid_old_value_228
  · change recursiveGridCellSaving 229 = 155531823084
    exact hybrid_old_value_229
  · change recursiveGridCellSaving 230 = 146843141370
    exact hybrid_old_value_230
  · change recursiveGridCellSaving 231 = 129995971262
    exact hybrid_old_value_231
  · change recursiveGridCellSaving 232 = 120652815008
    exact hybrid_old_value_232
  · change recursiveGridCellSaving 233 = 110223583594
    exact hybrid_old_value_233
  · change recursiveGridCellSaving 234 = 92473831235
    exact hybrid_old_value_234
  · change recursiveGridCellSaving 235 = 82579693169
    exact hybrid_old_value_235
  · change recursiveGridCellSaving 236 = 72120634097
    exact hybrid_old_value_236
  · change recursiveGridCellSaving 237 = 55654971917
    exact hybrid_old_value_237
  · change recursiveGridCellSaving 238 = 44906017749
    exact hybrid_old_value_238
  · change recursiveGridCellSaving 239 = 33833940443
    exact hybrid_old_value_239
  · change recursiveGridCellSaving 240 = 13387377662
    exact hybrid_old_value_240
  · change recursiveGridCellSaving 241 = 997340620
    exact hybrid_old_value_241
  · change recursiveGridCellSaving 242 = 0
    exact hybrid_old_value_242

private theorem hybrid_old_table_total :
    (∑ k ∈ Finset.range 32, hybrid_old_table k) = 5716033715275 := by
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero,
    hybrid_old_table, Nat.reduceAdd]

theorem hybrid_old_selected_total :
    (∑ k ∈ Finset.range 32, recursiveGridCellSaving (211 + k)) =
      5716033715275 := by
  calc
    _ = ∑ k ∈ Finset.range 32, hybrid_old_table k := by
      apply Finset.sum_congr rfl
      intro k hk
      exact hybrid_old_lookup k (Finset.mem_range.mp hk)
    _ = _ := hybrid_old_table_total

private def hybrid_fine_pair_table : ℕ → ℕ
  | 0 => 368646950490 + 366101699064
  | 1 => 363693681673 + 356309661731
  | 2 => 353704914407 + 350928853458
  | 3 => 348255228874 + 345527506473
  | 4 => 342904701767 + 332989137634
  | 5 => 330228884718 + 327500611435
  | 6 => 324625059109 + 321795940869
  | 7 => 312125181218 + 309174647699
  | 8 => 306166008431 + 303195613610
  | 9 => 299960569080 + 291729340031
  | 10 => 288711614987 + 285385851733
  | 11 => 280060174942 + 275839888501
  | 12 => 264321850441 + 260181160051
  | 13 => 256568067959 + 252957388016
  | 14 => 248304310086 + 243851512608
  | 15 => 232773731696 + 228270914895
  | 16 => 224397749361 + 220437332507
  | 17 => 216890288783 + 207546967187
  | 18 => 200732230300 + 196775404997
  | 19 => 193100207302 + 188857233467
  | 20 => 176981878793 + 172799915370
  | 21 => 168752454230 + 164150246110
  | 22 => 159882197945 + 155433721602
  | 23 => 142351566237 + 137815904666
  | 24 => 132826959634 + 128181075932
  | 25 => 123267084759 + 118215411168
  | 26 => 107560724845 + 102728389953
  | 27 => 97770878021 + 93036560790
  | 28 => 87710525306 + 74132279434
  | 29 => 68704167803 + 63002715908
  | 30 => 57645025218 + 51708019539
  | 31 => 46312543039 + 32134397055
  | _ => 0

private theorem hybrid_add_eq_explicit (a b c d : ℕ)
    (ha : a = c) (hb : b = d) : a + b = c + d := by
  cases ha
  cases hb
  rfl

private theorem hybrid_fine_pair_lookup_generic (f : ℕ → ℕ)
    (h0 : f 422 + f 423 = 368646950490 + 366101699064)
    (h1 : f 424 + f 425 = 363693681673 + 356309661731)
    (h2 : f 426 + f 427 = 353704914407 + 350928853458)
    (h3 : f 428 + f 429 = 348255228874 + 345527506473)
    (h4 : f 430 + f 431 = 342904701767 + 332989137634)
    (h5 : f 432 + f 433 = 330228884718 + 327500611435)
    (h6 : f 434 + f 435 = 324625059109 + 321795940869)
    (h7 : f 436 + f 437 = 312125181218 + 309174647699)
    (h8 : f 438 + f 439 = 306166008431 + 303195613610)
    (h9 : f 440 + f 441 = 299960569080 + 291729340031)
    (h10 : f 442 + f 443 = 288711614987 + 285385851733)
    (h11 : f 444 + f 445 = 280060174942 + 275839888501)
    (h12 : f 446 + f 447 = 264321850441 + 260181160051)
    (h13 : f 448 + f 449 = 256568067959 + 252957388016)
    (h14 : f 450 + f 451 = 248304310086 + 243851512608)
    (h15 : f 452 + f 453 = 232773731696 + 228270914895)
    (h16 : f 454 + f 455 = 224397749361 + 220437332507)
    (h17 : f 456 + f 457 = 216890288783 + 207546967187)
    (h18 : f 458 + f 459 = 200732230300 + 196775404997)
    (h19 : f 460 + f 461 = 193100207302 + 188857233467)
    (h20 : f 462 + f 463 = 176981878793 + 172799915370)
    (h21 : f 464 + f 465 = 168752454230 + 164150246110)
    (h22 : f 466 + f 467 = 159882197945 + 155433721602)
    (h23 : f 468 + f 469 = 142351566237 + 137815904666)
    (h24 : f 470 + f 471 = 132826959634 + 128181075932)
    (h25 : f 472 + f 473 = 123267084759 + 118215411168)
    (h26 : f 474 + f 475 = 107560724845 + 102728389953)
    (h27 : f 476 + f 477 = 97770878021 + 93036560790)
    (h28 : f 478 + f 479 = 87710525306 + 74132279434)
    (h29 : f 480 + f 481 = 68704167803 + 63002715908)
    (h30 : f 482 + f 483 = 57645025218 + 51708019539)
    (h31 : f 484 + f 485 = 46312543039 + 32134397055)
    (k : ℕ) (hk : k < 32) :
    f (2 * (211 + k)) + f (2 * (211 + k) + 1) =
      hybrid_fine_pair_table k := by
  interval_cases k
  · change f 422 + f 423 = 368646950490 + 366101699064
    exact h0
  · change f 424 + f 425 = 363693681673 + 356309661731
    exact h1
  · change f 426 + f 427 = 353704914407 + 350928853458
    exact h2
  · change f 428 + f 429 = 348255228874 + 345527506473
    exact h3
  · change f 430 + f 431 = 342904701767 + 332989137634
    exact h4
  · change f 432 + f 433 = 330228884718 + 327500611435
    exact h5
  · change f 434 + f 435 = 324625059109 + 321795940869
    exact h6
  · change f 436 + f 437 = 312125181218 + 309174647699
    exact h7
  · change f 438 + f 439 = 306166008431 + 303195613610
    exact h8
  · change f 440 + f 441 = 299960569080 + 291729340031
    exact h9
  · change f 442 + f 443 = 288711614987 + 285385851733
    exact h10
  · change f 444 + f 445 = 280060174942 + 275839888501
    exact h11
  · change f 446 + f 447 = 264321850441 + 260181160051
    exact h12
  · change f 448 + f 449 = 256568067959 + 252957388016
    exact h13
  · change f 450 + f 451 = 248304310086 + 243851512608
    exact h14
  · change f 452 + f 453 = 232773731696 + 228270914895
    exact h15
  · change f 454 + f 455 = 224397749361 + 220437332507
    exact h16
  · change f 456 + f 457 = 216890288783 + 207546967187
    exact h17
  · change f 458 + f 459 = 200732230300 + 196775404997
    exact h18
  · change f 460 + f 461 = 193100207302 + 188857233467
    exact h19
  · change f 462 + f 463 = 176981878793 + 172799915370
    exact h20
  · change f 464 + f 465 = 168752454230 + 164150246110
    exact h21
  · change f 466 + f 467 = 159882197945 + 155433721602
    exact h22
  · change f 468 + f 469 = 142351566237 + 137815904666
    exact h23
  · change f 470 + f 471 = 132826959634 + 128181075932
    exact h24
  · change f 472 + f 473 = 123267084759 + 118215411168
    exact h25
  · change f 474 + f 475 = 107560724845 + 102728389953
    exact h26
  · change f 476 + f 477 = 97770878021 + 93036560790
    exact h27
  · change f 478 + f 479 = 87710525306 + 74132279434
    exact h28
  · change f 480 + f 481 = 68704167803 + 63002715908
    exact h29
  · change f 482 + f 483 = 57645025218 + 51708019539
    exact h30
  · change f 484 + f 485 = 46312543039 + 32134397055
    exact h31

private theorem hybrid_fine_pair_value_0 :
    saving 422 + saving 423 = 368646950490 + 366101699064 :=
  hybrid_add_eq_explicit (saving 422) (saving 423)
    368646950490 366101699064
    hybrid_fine_value_422 hybrid_fine_value_423

private theorem hybrid_fine_pair_value_1 :
    saving 424 + saving 425 = 363693681673 + 356309661731 :=
  hybrid_add_eq_explicit (saving 424) (saving 425)
    363693681673 356309661731
    hybrid_fine_value_424 hybrid_fine_value_425

private theorem hybrid_fine_pair_value_2 :
    saving 426 + saving 427 = 353704914407 + 350928853458 :=
  hybrid_add_eq_explicit (saving 426) (saving 427)
    353704914407 350928853458
    hybrid_fine_value_426 hybrid_fine_value_427

private theorem hybrid_fine_pair_value_3 :
    saving 428 + saving 429 = 348255228874 + 345527506473 :=
  hybrid_add_eq_explicit (saving 428) (saving 429)
    348255228874 345527506473
    hybrid_fine_value_428 hybrid_fine_value_429

private theorem hybrid_fine_pair_value_4 :
    saving 430 + saving 431 = 342904701767 + 332989137634 :=
  hybrid_add_eq_explicit (saving 430) (saving 431)
    342904701767 332989137634
    hybrid_fine_value_430 hybrid_fine_value_431

private theorem hybrid_fine_pair_value_5 :
    saving 432 + saving 433 = 330228884718 + 327500611435 :=
  hybrid_add_eq_explicit (saving 432) (saving 433)
    330228884718 327500611435
    hybrid_fine_value_432 hybrid_fine_value_433

private theorem hybrid_fine_pair_value_6 :
    saving 434 + saving 435 = 324625059109 + 321795940869 :=
  hybrid_add_eq_explicit (saving 434) (saving 435)
    324625059109 321795940869
    hybrid_fine_value_434 hybrid_fine_value_435

private theorem hybrid_fine_pair_value_7 :
    saving 436 + saving 437 = 312125181218 + 309174647699 :=
  hybrid_add_eq_explicit (saving 436) (saving 437)
    312125181218 309174647699
    hybrid_fine_value_436 hybrid_fine_value_437

private theorem hybrid_fine_pair_value_8 :
    saving 438 + saving 439 = 306166008431 + 303195613610 :=
  hybrid_add_eq_explicit (saving 438) (saving 439)
    306166008431 303195613610
    hybrid_fine_value_438 hybrid_fine_value_439

private theorem hybrid_fine_pair_value_9 :
    saving 440 + saving 441 = 299960569080 + 291729340031 :=
  hybrid_add_eq_explicit (saving 440) (saving 441)
    299960569080 291729340031
    hybrid_fine_value_440 hybrid_fine_value_441

private theorem hybrid_fine_pair_value_10 :
    saving 442 + saving 443 = 288711614987 + 285385851733 :=
  hybrid_add_eq_explicit (saving 442) (saving 443)
    288711614987 285385851733
    hybrid_fine_value_442 hybrid_fine_value_443

private theorem hybrid_fine_pair_value_11 :
    saving 444 + saving 445 = 280060174942 + 275839888501 :=
  hybrid_add_eq_explicit (saving 444) (saving 445)
    280060174942 275839888501
    hybrid_fine_value_444 hybrid_fine_value_445

private theorem hybrid_fine_pair_value_12 :
    saving 446 + saving 447 = 264321850441 + 260181160051 :=
  hybrid_add_eq_explicit (saving 446) (saving 447)
    264321850441 260181160051
    hybrid_fine_value_446 hybrid_fine_value_447

private theorem hybrid_fine_pair_value_13 :
    saving 448 + saving 449 = 256568067959 + 252957388016 :=
  hybrid_add_eq_explicit (saving 448) (saving 449)
    256568067959 252957388016
    hybrid_fine_value_448 hybrid_fine_value_449

private theorem hybrid_fine_pair_value_14 :
    saving 450 + saving 451 = 248304310086 + 243851512608 :=
  hybrid_add_eq_explicit (saving 450) (saving 451)
    248304310086 243851512608
    hybrid_fine_value_450 hybrid_fine_value_451

private theorem hybrid_fine_pair_value_15 :
    saving 452 + saving 453 = 232773731696 + 228270914895 :=
  hybrid_add_eq_explicit (saving 452) (saving 453)
    232773731696 228270914895
    hybrid_fine_value_452 hybrid_fine_value_453

private theorem hybrid_fine_pair_value_16 :
    saving 454 + saving 455 = 224397749361 + 220437332507 :=
  hybrid_add_eq_explicit (saving 454) (saving 455)
    224397749361 220437332507
    hybrid_fine_value_454 hybrid_fine_value_455

private theorem hybrid_fine_pair_value_17 :
    saving 456 + saving 457 = 216890288783 + 207546967187 :=
  hybrid_add_eq_explicit (saving 456) (saving 457)
    216890288783 207546967187
    hybrid_fine_value_456 hybrid_fine_value_457

private theorem hybrid_fine_pair_value_18 :
    saving 458 + saving 459 = 200732230300 + 196775404997 :=
  hybrid_add_eq_explicit (saving 458) (saving 459)
    200732230300 196775404997
    hybrid_fine_value_458 hybrid_fine_value_459

private theorem hybrid_fine_pair_value_19 :
    saving 460 + saving 461 = 193100207302 + 188857233467 :=
  hybrid_add_eq_explicit (saving 460) (saving 461)
    193100207302 188857233467
    hybrid_fine_value_460 hybrid_fine_value_461

private theorem hybrid_fine_pair_value_20 :
    saving 462 + saving 463 = 176981878793 + 172799915370 :=
  hybrid_add_eq_explicit (saving 462) (saving 463)
    176981878793 172799915370
    hybrid_fine_value_462 hybrid_fine_value_463

private theorem hybrid_fine_pair_value_21 :
    saving 464 + saving 465 = 168752454230 + 164150246110 :=
  hybrid_add_eq_explicit (saving 464) (saving 465)
    168752454230 164150246110
    hybrid_fine_value_464 hybrid_fine_value_465

private theorem hybrid_fine_pair_value_22 :
    saving 466 + saving 467 = 159882197945 + 155433721602 :=
  hybrid_add_eq_explicit (saving 466) (saving 467)
    159882197945 155433721602
    hybrid_fine_value_466 hybrid_fine_value_467

private theorem hybrid_fine_pair_value_23 :
    saving 468 + saving 469 = 142351566237 + 137815904666 :=
  hybrid_add_eq_explicit (saving 468) (saving 469)
    142351566237 137815904666
    hybrid_fine_value_468 hybrid_fine_value_469

private theorem hybrid_fine_pair_value_24 :
    saving 470 + saving 471 = 132826959634 + 128181075932 :=
  hybrid_add_eq_explicit (saving 470) (saving 471)
    132826959634 128181075932
    hybrid_fine_value_470 hybrid_fine_value_471

private theorem hybrid_fine_pair_value_25 :
    saving 472 + saving 473 = 123267084759 + 118215411168 :=
  hybrid_add_eq_explicit (saving 472) (saving 473)
    123267084759 118215411168
    hybrid_fine_value_472 hybrid_fine_value_473

private theorem hybrid_fine_pair_value_26 :
    saving 474 + saving 475 = 107560724845 + 102728389953 :=
  hybrid_add_eq_explicit (saving 474) (saving 475)
    107560724845 102728389953
    hybrid_fine_value_474 hybrid_fine_value_475

private theorem hybrid_fine_pair_value_27 :
    saving 476 + saving 477 = 97770878021 + 93036560790 :=
  hybrid_add_eq_explicit (saving 476) (saving 477)
    97770878021 93036560790
    hybrid_fine_value_476 hybrid_fine_value_477

private theorem hybrid_fine_pair_value_28 :
    saving 478 + saving 479 = 87710525306 + 74132279434 :=
  hybrid_add_eq_explicit (saving 478) (saving 479)
    87710525306 74132279434
    hybrid_fine_value_478 hybrid_fine_value_479

private theorem hybrid_fine_pair_value_29 :
    saving 480 + saving 481 = 68704167803 + 63002715908 :=
  hybrid_add_eq_explicit (saving 480) (saving 481)
    68704167803 63002715908
    hybrid_fine_value_480 hybrid_fine_value_481

private theorem hybrid_fine_pair_value_30 :
    saving 482 + saving 483 = 57645025218 + 51708019539 :=
  hybrid_add_eq_explicit (saving 482) (saving 483)
    57645025218 51708019539
    hybrid_fine_value_482 hybrid_fine_value_483

private theorem hybrid_fine_pair_value_31 :
    saving 484 + saving 485 = 46312543039 + 32134397055 :=
  hybrid_add_eq_explicit (saving 484) (saving 485)
    46312543039 32134397055
    hybrid_fine_value_484 hybrid_fine_value_485

private theorem hybrid_fine_pair_lookup (k : ℕ) (hk : k < 32) :
    saving (2 * (211 + k)) + saving (2 * (211 + k) + 1) =
      hybrid_fine_pair_table k :=
  hybrid_fine_pair_lookup_generic saving
    hybrid_fine_pair_value_0 hybrid_fine_pair_value_1 hybrid_fine_pair_value_2 hybrid_fine_pair_value_3
    hybrid_fine_pair_value_4 hybrid_fine_pair_value_5 hybrid_fine_pair_value_6 hybrid_fine_pair_value_7
    hybrid_fine_pair_value_8 hybrid_fine_pair_value_9 hybrid_fine_pair_value_10 hybrid_fine_pair_value_11
    hybrid_fine_pair_value_12 hybrid_fine_pair_value_13 hybrid_fine_pair_value_14 hybrid_fine_pair_value_15
    hybrid_fine_pair_value_16 hybrid_fine_pair_value_17 hybrid_fine_pair_value_18 hybrid_fine_pair_value_19
    hybrid_fine_pair_value_20 hybrid_fine_pair_value_21 hybrid_fine_pair_value_22 hybrid_fine_pair_value_23
    hybrid_fine_pair_value_24 hybrid_fine_pair_value_25 hybrid_fine_pair_value_26 hybrid_fine_pair_value_27
    hybrid_fine_pair_value_28 hybrid_fine_pair_value_29 hybrid_fine_pair_value_30 hybrid_fine_pair_value_31
    k hk

private theorem hybrid_fine_pair_table_total :
    (∑ k ∈ Finset.range 32, hybrid_fine_pair_table k) = 14084632714947 := by
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero,
    hybrid_fine_pair_table, Nat.reduceAdd]

private theorem hybrid_fine_selected_total_generic (f : ℕ → ℕ)
    (h : ∀ k : ℕ, k < 32 →
      f (2 * (211 + k)) + f (2 * (211 + k) + 1) = hybrid_fine_pair_table k) :
    (∑ k ∈ Finset.range 32,
      (f (2 * (211 + k)) + f (2 * (211 + k) + 1))) =
      14084632714947 := by
  calc
    _ = ∑ k ∈ Finset.range 32, hybrid_fine_pair_table k := by
      apply Finset.sum_congr rfl
      intro k hk
      exact h k (Finset.mem_range.mp hk)
    _ = _ := hybrid_fine_pair_table_total

theorem hybrid_fine_selected_total :
    (∑ k ∈ Finset.range 32,
      (saving (2 * (211 + k)) + saving (2 * (211 + k) + 1))) =
      14084632714947 :=
  hybrid_fine_selected_total_generic saving hybrid_fine_pair_lookup

private theorem hybrid_sum_twice (n : ℕ) (f : ℕ → ℕ) :
    (∑ j ∈ Finset.range n, 2 * f j) = 2 * ∑ j ∈ Finset.range n, f j :=
  (Finset.mul_sum (Finset.range n) f 2).symm

theorem hybrid_old_doubled_total :
    (∑ j ∈ Finset.range 256, 2 * recursiveGridCellSaving j) =
      305046926119566 := by
  have hOld : (∑ j ∈ Finset.range 256, recursiveGridCellSaving j) =
      152523463059783 :=
    (hybrid_grid_list_sum_eq_sum 256 recursiveGridCellSaving).symm.trans
      recursive_grid_sum_unscaled
  exact (hybrid_sum_twice 256 recursiveGridCellSaving).trans
    (congrArg (fun total : ℕ => 2 * total) hOld)

private theorem hybrid_eq_trans_explicit (a b c : ℕ)
    (hab : a = b) (hbc : b = c) : a = c := by
  cases hab
  exact hbc

private theorem hybrid_double_eq_explicit (a b : ℕ)
    (h : a = b) : 2 * a = 2 * b := by
  cases h
  rfl

private theorem hybrid_old_correction_total_generic (f : ℕ → ℕ) (subtotal : ℕ)
    (h : (∑ k ∈ Finset.range 32, f (211 + k)) = subtotal) :
    (∑ j ∈ Finset.range 256, if chosenPair j then 2 * f j else 0) =
      2 * subtotal := by
  have hDouble : (∑ k ∈ Finset.range 32, 2 * f (211 + k)) = 2 * subtotal :=
    hybrid_eq_trans_explicit
      (∑ k ∈ Finset.range 32, 2 * f (211 + k))
      (2 * ∑ k ∈ Finset.range 32, f (211 + k))
      (2 * subtotal)
      (hybrid_sum_twice 32 (fun k => f (211 + k)))
      (hybrid_double_eq_explicit
        (∑ k ∈ Finset.range 32, f (211 + k)) subtotal h)
  exact hybrid_eq_trans_explicit
    (∑ j ∈ Finset.range 256, if chosenPair j then 2 * f j else 0)
    (∑ k ∈ Finset.range 32, 2 * f (211 + k))
    (2 * subtotal)
    (hybrid_selected_sum (fun j => 2 * f j)) hDouble

private theorem hybrid_old_correction_total :
    (∑ j ∈ Finset.range 256,
      if chosenPair j then 2 * recursiveGridCellSaving j else 0) =
      11432067430550 :=
  hybrid_old_correction_total_generic recursiveGridCellSaving 5716033715275
    hybrid_old_selected_total

private theorem hybrid_fine_correction_total :
    (∑ j ∈ Finset.range 256,
      if chosenPair j then saving (2 * j) + saving (2 * j + 1) else 0) =
      14084632714947 :=
  (hybrid_selected_sum (fun j => saving (2 * j) + saving (2 * j + 1))).trans
    hybrid_fine_selected_total

private theorem hybrid_sum_add_balance (n : ℕ) (a b c d : ℕ → ℕ)
    (h : ∀ j, a j + b j = c j + d j) :
    (∑ j ∈ Finset.range n, a j) + (∑ j ∈ Finset.range n, b j) =
      (∑ j ∈ Finset.range n, c j) + (∑ j ∈ Finset.range n, d j) := by
  calc
    _ = ∑ j ∈ Finset.range n, (a j + b j) := Finset.sum_add_distrib.symm
    _ = ∑ j ∈ Finset.range n, (c j + d j) := by
      apply Finset.sum_congr rfl
      intro j _
      exact h j
    _ = _ := Finset.sum_add_distrib

private theorem hybrid_close_balance (total : ℕ)
    (h : total + 11432067430550 = 305046926119566 + 14084632714947) :
    total = 307699491403963 := by
  omega

private theorem hybrid_final_assembly_generic
    (listTotal rangeTotal pairedTotal oldCorrection oldTotal fineCorrection : ℕ)
    (hList : listTotal = rangeTotal)
    (hPairs : rangeTotal = pairedTotal)
    (hBalance : pairedTotal + oldCorrection = oldTotal + fineCorrection)
    (hOldCorrection : oldCorrection = 11432067430550)
    (hOldTotal : oldTotal = 305046926119566)
    (hFineCorrection : fineCorrection = 14084632714947) :
    listTotal = 307699491403963 := by
  have hLeft : pairedTotal + oldCorrection = rangeTotal + 11432067430550 :=
    hybrid_add_eq_explicit pairedTotal oldCorrection rangeTotal 11432067430550
      (@Eq.symm ℕ rangeTotal pairedTotal hPairs) hOldCorrection
  have hRight : oldTotal + fineCorrection = 305046926119566 + 14084632714947 :=
    hybrid_add_eq_explicit oldTotal fineCorrection 305046926119566 14084632714947
      hOldTotal hFineCorrection
  have hBalanced : pairedTotal + oldCorrection =
      305046926119566 + 14084632714947 :=
    hybrid_eq_trans_explicit
      (pairedTotal + oldCorrection) (oldTotal + fineCorrection)
      (305046926119566 + 14084632714947) hBalance hRight
  have hRange : rangeTotal + 11432067430550 =
      305046926119566 + 14084632714947 :=
    hybrid_eq_trans_explicit
      (rangeTotal + 11432067430550) (pairedTotal + oldCorrection)
      (305046926119566 + 14084632714947)
      (@Eq.symm ℕ (pairedTotal + oldCorrection)
        (rangeTotal + 11432067430550) hLeft) hBalanced
  have hTotal : rangeTotal = 307699491403963 :=
    hybrid_close_balance rangeTotal hRange
  exact hybrid_eq_trans_explicit listTotal rangeTotal 307699491403963 hList hTotal

private theorem hybrid_pairs_512 (f : ℕ → ℕ) :
    (∑ i ∈ Finset.range 512, f i) =
      ∑ j ∈ Finset.range 256, (f (2 * j) + f (2 * j + 1)) :=
  hybrid_sum_range_pairs 256 f

private theorem hybrid_function_final_assembly
    (old fine chosen : ℕ → ℕ)
    (hPair : ∀ j : ℕ,
      (chosen (2 * j) + chosen (2 * j + 1)) +
          (if chosenPair j then 2 * old j else 0) =
        2 * old j + (if chosenPair j then fine (2 * j) + fine (2 * j + 1) else 0))
    (hOldCorrection : (∑ j ∈ Finset.range 256,
      if chosenPair j then 2 * old j else 0) = 11432067430550)
    (hOldTotal : (∑ j ∈ Finset.range 256, 2 * old j) = 305046926119566)
    (hFineCorrection : (∑ j ∈ Finset.range 256,
      if chosenPair j then fine (2 * j) + fine (2 * j + 1) else 0) = 14084632714947) :
    gridListSum 512 chosen = 307699491403963 := by
  have hList : gridListSum 512 chosen =
      (∑ i ∈ Finset.range 512, chosen i) :=
    hybrid_grid_list_sum_eq_sum 512 chosen
  have hPairs : (∑ i ∈ Finset.range 512, chosen i) =
      (∑ j ∈ Finset.range 256, (chosen (2 * j) + chosen (2 * j + 1))) :=
    hybrid_pairs_512 chosen
  have hBalance :
      (∑ j ∈ Finset.range 256, (chosen (2 * j) + chosen (2 * j + 1))) +
          (∑ j ∈ Finset.range 256, if chosenPair j then 2 * old j else 0) =
        (∑ j ∈ Finset.range 256, 2 * old j) +
          (∑ j ∈ Finset.range 256,
            if chosenPair j then fine (2 * j) + fine (2 * j + 1) else 0) :=
    hybrid_sum_add_balance 256
      (fun j => chosen (2 * j) + chosen (2 * j + 1))
      (fun j => if chosenPair j then 2 * old j else 0)
      (fun j => 2 * old j)
      (fun j => if chosenPair j then fine (2 * j) + fine (2 * j + 1) else 0)
      hPair
  exact hybrid_final_assembly_generic
    (gridListSum 512 chosen)
    (∑ i ∈ Finset.range 512, chosen i)
    (∑ j ∈ Finset.range 256, (chosen (2 * j) + chosen (2 * j + 1)))
    (∑ j ∈ Finset.range 256, if chosenPair j then 2 * old j else 0)
    (∑ j ∈ Finset.range 256, 2 * old j)
    (∑ j ∈ Finset.range 256,
      if chosenPair j then fine (2 * j) + fine (2 * j + 1) else 0)
    hList hPairs hBalance hOldCorrection hOldTotal hFineCorrection

theorem hybrid_saving_total :
    gridListSum 512 chosenSaving = 307699491403963 :=
  hybrid_function_final_assembly
    recursiveGridCellSaving saving chosenSaving
    hybrid_pair_balance
    hybrid_old_correction_total
    hybrid_old_doubled_total
    hybrid_fine_correction_total

end DyadicRefinement

end

section

noncomputable section

namespace DyadicRefinement

open Conjectures.QuadraticPrimes
open LpfBaselineAux LpfBaselineRootPhases LpfBaselineDensity LpfBaselineMatrices
open Filter Finset MeasureTheory Set
open scoped Classical SchwartzMap Topology ContDiff

def RefinedMiddleBandUpper : Prop :=
  ∀ w : 𝓢(ℝ, ℂ), (∀ t, (w t).im = 0 ∧ (w t).re ∈ Icc (0 : ℝ) 1) →
    (∀ t ∉ Ioo (1 : ℝ) 2, w t = 0) → (0 < ∫ t : ℝ, (w t).re) →
    ∀ᶠ x : ℕ in atTop,
      primeMass x (fun n => (w ((n : ℝ) / x)).re)
        (fun p => (x : ℝ) ^ (7 / 6 : ℝ) < (p : ℝ) ∧
          (p : ℝ) ≤ (x : ℝ) ^ (5 / 4 : ℝ)) ≤
        (29 / 72 - 5979 / 100000 - 4 / 125 + 1 / 300000 : ℝ) *
          ((∫ t : ℝ, (w t).re) * (x : ℝ) * Real.log (x : ℝ))

theorem refined_middle_band_upper_of_saving (blockSaving : ℕ → ℝ)
    (hSave : ∀ᶠ x : ℕ in atTop, (4 / 125 : ℝ) ≤ blockSaving x)
    (hEst : ∀ w : 𝓢(ℝ, ℂ), (∀ t, (w t).im = 0 ∧ (w t).re ∈ Icc (0 : ℝ) 1) →
      (∀ t ∉ Ioo (1 : ℝ) 2, w t = 0) → (0 < ∫ t : ℝ, (w t).re) →
      ∃ e : ℕ → ℝ, (∀ᶠ x : ℕ in atTop, e x ≤ 1 / 300000) ∧
        ∀ᶠ x : ℕ in atTop,
          primeMass x (fun n => (w ((n : ℝ) / x)).re)
            (fun p => (x : ℝ) ^ (7 / 6 : ℝ) < (p : ℝ) ∧
              (p : ℝ) ≤ (x : ℝ) ^ (5 / 4 : ℝ)) ≤
            (29 / 72 - 5979 / 100000 - blockSaving x + e x) *
              ((∫ t : ℝ, (w t).re) * (x : ℝ) * Real.log (x : ℝ))) :
    RefinedMiddleBandUpper := by
  intro w hw hSupp hI
  obtain ⟨e, he, hMass⟩ := hEst w hw hSupp hI
  filter_upwards [hSave, he, hMass, eventually_ge_atTop (1 : ℕ)]
    with x hS hE hB hx
  have hM : 0 ≤ (∫ t : ℝ, (w t).re) * (x : ℝ) * Real.log (x : ℝ) :=
    mul_nonneg (mul_nonneg hI.le (Nat.cast_nonneg _))
      (Real.log_nonneg (by exact_mod_cast hx : (1 : ℝ) ≤ x))
  exact hB.trans (mul_le_mul_of_nonneg_right (by linarith only [hS, hE]) hM)

theorem refined_full_band_budget {saving err : ℝ}
    (hsave : 4 / 125 ≤ saving) (he : err ≤ 1 / 300000) :
    (1 / 6 + 2862 / 100000 + 8608 / 100000 + 3102 / 100000 + 35 / 100000 + err) +
      (29 / 72 - 5979 / 100000 - saving + err) +
      (2 * ((13231 / 10000 : ℝ) ^ 2 - (5 / 4 : ℝ) ^ 2) + err) ≤
        1 - 1 / 40000 := by
  linarith only [hsave, he]

private theorem refined_tail_fixed_sieve_margin {ν ε : ℝ} (hν : 0 ≤ ν) (hν' : ν ≤ 1 / 100)
    (hε : ε ≤ ν) :
    ((1 + ε) / (1 / 4 - ν / 2)) * (((13231 / 10000 : ℝ) ^ 2 - (5 / 4 : ℝ) ^ 2) / 2) ≤
      2 * ((13231 / 10000 : ℝ) ^ 2 - (5 / 4 : ℝ) ^ 2) + 2 * ν := by
  have hDen : 0 < (1 / 4 : ℝ) - ν / 2 := by linarith only [hν']
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hDen).mpr
  have hSq : ν ^ 2 ≤ ν / 100 := by nlinarith only [mul_nonneg hν (sub_nonneg.mpr hν')]
  nlinarith only [hSq, hν, hε]

private theorem refined_tail_modulus_window_scale_bounds {x r : ℝ} (hx : 1 < x) (hr : 1 < r)
    (hMesh : Real.log r / Real.log x ≤ 1 / 8) {j : ℕ}
    (hj : j ∈ tailModulusCoverIndices (5 / 4) (13231 / 10000) (Real.log r / Real.log x)) :
    x ≤ r ^ j ∧ r ^ j ≤ x ^ (13231 / 10000 : ℝ) := by
  let δ := Real.log r / Real.log x
  have hx₀ := zero_lt_one.trans hx
  have hr₀ := zero_lt_one.trans hr
  have hLogX := Real.log_pos hx
  have hδ : 0 < δ := div_pos (Real.log_pos hr) hLogX
  have hδSmall : δ ≤ 1 / 8 := hMesh
  let m := ⌊(5 / 4 : ℝ) / δ⌋₊
  let n := ⌊(13231 / 10000 : ℝ) / δ⌋₊
  have hm : 1 ≤ m := Nat.le_floor (by
    rw [Nat.cast_one, le_div_iff₀ hδ, one_mul]
    linarith only [hδSmall])
  have hJ : m - 1 ≤ j ∧ j ≤ n := Finset.mem_Icc.mp hj
  have hRight : (j : ℝ) * δ ≤ (13231 / 10000 : ℝ) := by
    have h := (Nat.le_floor_iff (by positivity : 0 ≤ (13231 / 10000 : ℝ) / δ)).mp hJ.2
    exact (le_div_iff₀ hδ).mp h
  have hFloor : (5 / 4 : ℝ) < ((j : ℝ) + 2) * δ := by
    have hCast : ((m : ℝ) + 1) ≤ (j : ℝ) + 2 := by
      have h := (show m + 1 ≤ j + 2 by omega)
      exact_mod_cast h
    exact ((div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one ((5 / 4 : ℝ) / δ))).trans_le
      (mul_le_mul_of_nonneg_right hCast hδ.le)
  have hLeft : (1 : ℝ) ≤ (j : ℝ) * δ := by
    rw [add_mul] at hFloor
    linarith only [hFloor, hδSmall]
  have hI : ((j : ℝ) * δ) * Real.log x = (j : ℝ) * Real.log r := by
    unfold δ
    rw [mul_assoc, div_mul_cancel₀ _ hLogX.ne']
  constructor
  · apply (Real.log_le_log_iff hx₀ (pow_pos hr₀ _)).mp
    rw [Real.log_pow]
    simpa only [one_mul, hI] using mul_le_mul_of_nonneg_right hLeft hLogX.le
  · apply (Real.log_le_log_iff (pow_pos hr₀ _) (Real.rpow_pos_of_pos hx₀ _)).mp
    rw [Real.log_pow, Real.log_rpow hx₀]
    simpa only [hI] using mul_le_mul_of_nonneg_right hRight hLogX.le

private theorem refined_tail_sieve_coefficient_eventually_upper {r ν ε : ℝ} (hr : 1 < r)
    (hν : 0 < ν) (hν' : ν ≤ 1 / 100) (hε : 0 ≤ ε) (hεν : ε ≤ ν) :
    ∀ᶠ x : ℝ in atTop,
      let δ := Real.log r / Real.log x
      let z := ⌊x ^ ((1 / 2 - ν) / 2)⌋₊
      ((1 + ε) / (Real.log (z : ℝ) / Real.log x)) *
        (∑ j ∈ tailModulusCoverIndices (5 / 4) (13231 / 10000) δ,
          (∫ t in (1 : ℝ)..r ^ 2, (LpfBaselineRootPhases.smoothModulusWeight r t / t) *
            Real.log (r ^ j * t)) / Real.log x ^ 2) ≤
        2 * ((13231 / 10000 : ℝ) ^ 2 - (5 / 4 : ℝ) ^ 2) + 3 * ν := by
  let a : ℝ := 5 / 4
  let b : ℝ := 13231 / 10000
  let β : ℝ := (1 / 2 - ν) / 2
  let z (x : ℝ) := ⌊x ^ β⌋₊
  let δ (x : ℝ) := Real.log r / Real.log x
  let M := (b ^ 2 - a ^ 2) / 2
  have hβ : 0 < β := by unfold β; linarith only [hν']
  have hMesh : Tendsto δ atTop (nhds 0) := by
    simpa only [δ, div_eq_mul_inv, Function.comp_apply, mul_zero] using
      (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (Real.log r)
  have hMesh' : ∀ᶠ x : ℝ in atTop, δ x ≤ a :=
    (hMesh.eventually_lt_const (by norm_num [a] : (0 : ℝ) < a)).mono fun _ h => h.le
  have hFloor : Tendsto (fun x => Real.log (z x : ℝ) / Real.log x) atTop (nhds β) :=
    tendsto_log_integer_sieve_cutoff_ratio hβ
  have hFloorPos : ∀ᶠ x : ℝ in atTop, 0 < Real.log (z x : ℝ) / Real.log x :=
    hFloor.eventually_const_lt hβ
  have hMain : Tendsto (fun x => M + 6 * b * δ x + 6 * (δ x) ^ 2) atTop (nhds M) := by
    simpa only [mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] using
      (tendsto_const_nhds.add (hMesh.const_mul (6 * b))).add ((hMesh.pow 2).const_mul 6)
  have hLim := ((tendsto_const_nhds (x := (1 + ε))).div hFloor hβ.ne').mul hMain
  have hCoef : ((1 + ε) / β) * M ≤ 2 * (b ^ 2 - a ^ 2) + 2 * ν := by
    have hEq : β = 1 / 4 - ν / 2 := by unfold β; ring
    rw [hEq]
    exact refined_tail_fixed_sieve_margin hν.le hν' hεν
  have hSmall : ((1 + ε) / β) * M < 2 * (b ^ 2 - a ^ 2) + 3 * ν :=
    hCoef.trans_lt (by linarith only [hν])
  filter_upwards [eventually_gt_atTop (1 : ℝ), hMesh', hFloorPos, hLim.eventually_lt_const hSmall]
    with x hx hδa hZ he
  have hCover := tail_complete_modulus_window_mass_sum hx hr (by norm_num : 0 ≤ a)
    (by norm_num [a, b] : a ≤ b) hδa
  exact (mul_le_mul_of_nonneg_left hCover (div_nonneg (by linarith only [hε]) hZ.le)).trans he.le

private theorem refined_tail_prime_mass_le_smooth_windows (w : 𝓢(ℝ, ℂ))
    (hw : ∀ t, (w t).im = 0 ∧ 0 ≤ (w t).re) {x : ℕ} (hx : 1 < x)
    (hSupport : Function.support (w : ℝ → ℂ) ⊆ Set.Ioc 1 2)
    {r : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2) {z : ℕ} (hz : z ≤ x)
    (hMesh : Real.log r / Real.log (x : ℝ) ≤ 1 / 8) :
    let a : ℝ := 5 / 4
    let b : ℝ := 13231 / 10000
    let δ := Real.log r / Real.log (x : ℝ)
    LpfBaselineAux.primeMass x (fun n => (w ((n : ℝ) / (x : ℝ))).re)
      (fun p => (x : ℝ) ^ a < (p : ℝ) ∧ (p : ℝ) ≤ (x : ℝ) ^ b) ≤
      ∑ j ∈ tailModulusCoverIndices a b δ,
        ∑ p ∈ (Finset.Ioc ⌊r ^ j⌋₊ ⌊2 * r ^ j⌋₊).filter (fun p => p.Prime ∧ z ≤ p),
          observedTailPrimeWeight w (x : ℝ) r (r ^ j) p := by
  intro a b δ
  classical
  let keep := fun (p : ℕ) => (x : ℝ) ^ a < (p : ℝ) ∧ (p : ℝ) ≤ (x : ℝ) ^ b
  let P := LpfBaselineRootPhases.primeModuli x keep
  let J := tailModulusCoverIndices a b δ
  let W (p : ℕ) := (LpfBaselineRootPhases.smoothedCount w (x : ℝ) p).re * Real.log (p : ℝ)
  have hP_iff (p : ℕ) : p ∈ P ↔ p ∈ Finset.Ioc x ((2 * x) ^ 2 + 1) ∧ p.Prime ∧ keep p := by
    unfold P LpfBaselineRootPhases.primeModuli
    simp only [Finset.mem_filter]
  have hx₀ : 0 < x := Nat.zero_lt_one.trans hx
  have hxR : (1 : ℝ) < x := by exact_mod_cast hx
  have hW : LpfBaselineAux.primeMass x (fun n => (w ((n : ℝ) / (x : ℝ))).re) keep = ∑ p ∈ P, W p := by
    have h := LpfBaselineRootPhases.primeMass_eq_modulus_sum w hx₀
      (fun n => (w ((n : ℝ) / (x : ℝ))).re) keep hSupport (fun n _ => by
        apply Complex.ext
        · simp
        · simp only [Complex.ofReal_im, (hw _).1])
    have hR := congrArg Complex.re h
    simpa only [Complex.ofReal_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero, W] using hR
  have hPart (p : ℕ) (hp : p ∈ P) :
      W p = ∑ j ∈ J, observedTailPrimeWeight w (x : ℝ) r (r ^ j) p := by
    have hpA : keep p := ((hP_iff p).mp hp).2.2
    have hCover := tail_modulus_windows_cover hxR hr (by norm_num : (0 : ℝ) ≤ 5 / 4)
      (by norm_num : (5 / 4 : ℝ) ≤ 13231 / 10000) (by linarith only [hMesh]) hpA.1.le hpA.2
    change (∑ j ∈ J, LpfBaselineRootPhases.smoothModulusWeight r ((p : ℝ) / r ^ j)) = 1 at hCover
    calc
      _ = (∑ j ∈ J, LpfBaselineRootPhases.smoothModulusWeight r ((p : ℝ) / r ^ j)) * W p := by
        rw [hCover, one_mul]
      _ = _ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by unfold W observedTailPrimeWeight; ring
  rw [hW]
  calc
    _ = ∑ j ∈ J, ∑ p ∈ P, observedTailPrimeWeight w (x : ℝ) r (r ^ j) p := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl hPart
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      let Q := Finset.Ioc ⌊r ^ j⌋₊ ⌊2 * r ^ j⌋₊
      let f := observedTailPrimeWeight w (x : ℝ) r (r ^ j)
      have hPpos : 0 < r ^ j := pow_pos (zero_lt_one.trans hr) _
      have hPnonneg (p : ℕ) : 0 ≤ f p :=
        observed_tail_prime_weight_nonneg w (fun t => (hw t).2) hx₀ hSupport hr (r ^ j) p
      have hSum : (∑ p ∈ P, f p) = ∑ p ∈ P.filter (fun p => p ∈ Q), f p := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro p hp hn
        exact observed_tail_prime_weight_zero_outside w (x : ℝ) hPpos hr hr₂
          (fun h => hn (Finset.mem_filter.mpr ⟨hp, h⟩))
      rw [hSum]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => hPnonneg p)
      intro p hp
      obtain ⟨hpP, hpQ⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpI, hpPrime, _⟩ := (hP_iff p).mp hpP
      exact Finset.mem_filter.mpr ⟨hpQ, hpPrime, hz.trans ((Finset.mem_Ioc.mp hpI).1.le)⟩

theorem refined_tail_prime_mass_of_uniform_typeI (w : 𝓢(ℝ, ℂ))
    (hw : ∀ t, (w t).im = 0 ∧ 0 ≤ (w t).re)
    (hSupport : Function.support (w : ℝ → ℂ) ⊆ Set.Ioc 1 2)
    (hI : 0 < ∫ t, (w t).re) {r ν η : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2)
    (hν : 0 < ν) (hν' : ν ≤ 1 / 100) (hη : 0 < η)
    (e : ℝ → ℝ) (he : Tendsto e atTop (nhds 0))
    (hType : ∀ᶠ x : ℕ in atTop, ∀ P : ℝ, (x : ℝ) ≤ P → P ≤ (x : ℝ) ^ (13231 / 10000 : ℝ) →
      tailWindowTypeIDiscrepancy w (x : ℝ) r P ((∫ t, (w t).re) * x)
        ⌊(x : ℝ) ^ ((1 / 2 - ν) / 2)⌋₊ ≤ (x : ℝ) * e x) :
    ∀ᶠ x : ℕ in atTop,
      LpfBaselineAux.primeMass x (fun n => (w ((n : ℝ) / (x : ℝ))).re)
        (fun p => (x : ℝ) ^ (5 / 4 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ (x : ℝ) ^ (13231 / 10000 : ℝ)) ≤
      (2 * ((13231 / 10000 : ℝ) ^ 2 - (5 / 4 : ℝ) ^ 2) + 3 * ν + η) *
        ((∫ t, (w t).re) * (x : ℝ) * Real.log (x : ℝ)) := by
  let a : ℝ := 5 / 4
  let b : ℝ := 13231 / 10000
  let β : ℝ := (1 / 2 - ν) / 2
  let I := ∫ t, (w t).re
  let z (x : ℝ) := ⌊x ^ β⌋₊
  let δ (x : ℝ) := Real.log r / Real.log x
  let K := (b - a + 3) / Real.log r
  have hK : 0 < K := div_pos (by norm_num [a, b]) (Real.log_pos hr)
  have ha : 0 ≤ a := by norm_num [a]
  have hab : a ≤ b := by norm_num [a, b]
  have hb : 0 ≤ b := by norm_num [b]
  have hβ : 0 < β := by unfold β; linarith only [hν']
  have hzT : Tendsto z atTop atTop := tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop hβ)
  have hδ : Tendsto δ atTop (nhds 0) := Real.tendsto_log_atTop.const_div_atTop (Real.log r)
  obtain ⟨C, hC, hWin⟩ := tail_observed_window_sieve_bound hr hr₂ hν (show (0 : ℝ) < 1 / 32 by norm_num)
  let err (x : ℝ) := |e x| + (C * I) * ((1 + b * Real.log x) * x ^ (-7 / 64 : ℝ))
  have herr : Tendsto err atTop (nhds 0) := by
    simpa only [abs_zero, mul_zero, add_zero] using
      he.abs.add ((tendsto_tail_model_error_factor b).const_mul (C * I))
  have hErrSmall : ∀ᶠ x : ℝ in atTop, err x < η * I / K := herr.eventually_lt_const
    (div_pos (mul_pos hη hI) hK)
  let hc := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_gt_atTop (1 : ℕ), hc.eventually (hδ.eventually_lt_const
    (show (0 : ℝ) < 1 / 8 by norm_num)), hc.eventually (hzT.eventually_ge_atTop 2),
    hc.eventually (hzT.eventually hWin), hType, hc.eventually hErrSmall,
    hc.eventually (refined_tail_sieve_coefficient_eventually_upper hr hν hν' hν.le le_rfl)]
    with x hx hδSmall hz₀ hW hT hE hCoefficient
  let X : ℝ := x
  let Xb := I * X
  let Z := z X
  let J := tailModulusCoverIndices a b (δ X)
  let U (j : ℕ) := ∫ t in (1 : ℝ)..r ^ 2,
    (LpfBaselineRootPhases.smoothModulusWeight r t / t) * Real.log (r ^ j * t)
  have hxR : (1 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hx₀ : 0 < X := zero_lt_one.trans hxR
  have hLog := Real.log_pos hxR
  have hTwoZ : 2 ≤ Z := hz₀
  have hLogZ : 0 < Real.log (Z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Z by omega))
  have hXb : 0 ≤ Xb := mul_nonneg hI.le hx₀.le
  have hZBound := tail_sieve_level_bounds hxR.le hν.le hν'
  have hzLE : Z ≤ x := by
    have hZ' : (Z : ℝ) ≤ (x : ℝ) := hZBound.1
    exact_mod_cast hZ'
  have hzSq : ((Z ^ 2 : ℕ) : ℝ) ≤ X ^ (1 / 2 : ℝ) := hZBound.2
  have hδx : 0 < δ X := div_pos (Real.log_pos hr) hLog
  have hCard0 : (J.card : ℝ) * δ X ≤ b - a + 3 :=
    tail_modulus_cover_card_le ha hab hδx
      (hδSmall.le.trans (by norm_num [a])) (hδSmall.le.trans (by norm_num))
  have hCard : (J.card : ℝ) ≤ K * Real.log X := by
    rw [show K * Real.log X = (b - a + 3) / δ X by
      unfold δ K
      field_simp [hLog.ne', (Real.log_pos hr).ne'] <;> ring]
    exact (le_div_iff₀ hδx).mpr hCard0
  have hWindow (j : ℕ) (hj : j ∈ J) :
      (∑ p ∈ (Finset.Ioc ⌊r ^ j⌋₊ ⌊2 * r ^ j⌋₊).filter (fun p => p.Prime ∧ Z ≤ p),
        observedTailPrimeWeight w X r (r ^ j) p) ≤
      Xb * U j * (1 + ν) / Real.log (Z : ℝ) + X * err X := by
    let P := r ^ j
    have hP := refined_tail_modulus_window_scale_bounds hxR hr hδSmall.le hj
    have hCut : ((Z ^ 2 : ℕ) : ℝ) ≤ P := hzSq.trans ((by
      simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le hxR.le (by norm_num : (1 / 2 : ℝ) ≤ 1))
      : X ^ (1 / 2 : ℝ) ≤ X).trans hP.1)
    have h₁ := hW w (fun t => (hw t).2) hSupport (Nat.zero_lt_one.trans hx) P Xb (X * e X)
      (hxR.le.trans hP.1) hCut hXb (hT P hP.1 hP.2)
    have hLogP : Real.log P ≤ b * Real.log X := by
      have h := Real.log_le_log (hx₀.trans_le hP.1) hP.2
      rwa [Real.log_rpow hx₀] at h
    have hLogP₀ : 0 ≤ 1 + Real.log P := by
      linarith only [Real.log_nonneg (hxR.le.trans hP.1)]
    have hPow := tail_model_error_power_bound hxR.le hP.1 hzSq
    have hModel : C * Xb * (1 + Real.log P) * P ^ (-1 / 4 : ℝ) *
        ((Z ^ 2 : ℕ) : ℝ) ^ (1 / 4 + 1 / 32 : ℝ) ≤
        X * ((C * I) * ((1 + b * Real.log X) * X ^ (-7 / 64 : ℝ))) := by
      have hLogMajor : 1 + Real.log P ≤ 1 + b * Real.log X := by linarith only [hLogP]
      have hQ := mul_le_mul hLogMajor hPow
        (mul_nonneg (Real.rpow_nonneg (zero_lt_one.trans_le (hxR.le.trans hP.1)).le _)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (by linarith only [mul_nonneg hb hLog.le] : 0 ≤ 1 + b * Real.log X)
      calc
        _ = (C * Xb) * ((1 + Real.log P) * (P ^ (-1 / 4 : ℝ) *
            ((Z ^ 2 : ℕ) : ℝ) ^ (1 / 4 + 1 / 32 : ℝ))) := by ring
        _ ≤ (C * Xb) * ((1 + b * Real.log X) * X ^ (-7 / 64 : ℝ)) :=
          mul_le_mul_of_nonneg_left hQ (mul_nonneg hC.le hXb)
        _ = _ := by unfold Xb; ring
    have hE₁ : X * e X ≤ X * |e X| := mul_le_mul_of_nonneg_left (le_abs_self _) hx₀.le
    refine h₁.trans ?_
    change Xb * U j * (1 + ν) / Real.log ↑Z + X * e X + _ ≤
      Xb * U j * (1 + ν) / Real.log ↑Z + X * err X
    unfold err
    rw [mul_add]
    linarith only [hModel, hE₁]
  have hMain : (∑ j ∈ J, Xb * U j * (1 + ν) / Real.log (Z : ℝ)) ≤
      (2 * (b ^ 2 - a ^ 2) + 3 * ν) * (Xb * Real.log X) := by
    have hIdentity : (∑ j ∈ J, Xb * U j * (1 + ν) / Real.log (Z : ℝ)) =
        (((1 + ν) / (Real.log (Z : ℝ) / Real.log X)) * (∑ j ∈ J, U j / Real.log X ^ 2)) *
          (Xb * Real.log X) := by
      have hLogX : Real.log X ≠ 0 := hLog.ne'
      simp only [← Finset.sum_div, ← Finset.sum_mul, ← Finset.mul_sum]
      field_simp [hLogX, hLogZ.ne'] <;> ring_nf <;>
        rw [mul_assoc, mul_inv_cancel₀ hLogX, mul_one]
    rw [hIdentity]
    exact mul_le_mul_of_nonneg_right hCoefficient (mul_nonneg hXb hLog.le)
  have hErr₀ : 0 ≤ err X := add_nonneg (abs_nonneg _)
    (mul_nonneg (mul_nonneg hC.le hI.le)
      (mul_nonneg (by linarith only [mul_nonneg hb hLog.le]) (Real.rpow_nonneg hx₀.le _)))
  have hErrSum : (J.card : ℝ) * (X * err X) ≤ η * (Xb * Real.log X) := by
    calc
      _ ≤ (K * Real.log X) * (X * err X) :=
        mul_le_mul_of_nonneg_right hCard (mul_nonneg hx₀.le hErr₀)
      _ ≤ (K * Real.log X) * (X * (η * I / K)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE.le hx₀.le) (mul_nonneg hK.le hLog.le)
      _ = _ := by unfold Xb; field_simp [hK.ne'] <;> ring
  calc
    _ ≤ ∑ j ∈ J, ∑ p ∈ (Finset.Ioc ⌊r ^ j⌋₊ ⌊2 * r ^ j⌋₊).filter (fun p => p.Prime ∧ Z ≤ p),
        observedTailPrimeWeight w X r (r ^ j) p := refined_tail_prime_mass_le_smooth_windows w hw hx hSupport hr hr₂ hzLE hδSmall.le
    _ ≤ ∑ j ∈ J, (Xb * U j * (1 + ν) / Real.log (Z : ℝ) + X * err X) :=
      Finset.sum_le_sum hWindow
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, add_mul]
      exact add_le_add hMain hErrSum

private theorem refined_early_and_tail_upper (w : 𝓢(ℝ, ℂ))
    (hw : ∀ t, (w t).im = 0 ∧ (w t).re ∈ Icc (0 : ℝ) 1)
    (hSupp : ∀ t ∉ Ioo (1 : ℝ) 2, w t = 0)
    (hI : 0 < ∫ t : ℝ, (w t).re) :
    ∀ᶠ x : ℕ in atTop,
      let W (n : ℕ) := (w ((n : ℝ) / x)).re
      let M := (∫ t : ℝ, (w t).re) * (x : ℝ) * Real.log (x : ℝ)
      primeMass x W (fun p => (p : ℝ) ≤ (x : ℝ) ^ (7 / 6 : ℝ)) ≤
        (1 / 6 + 2862 / 100000 + 8608 / 100000 + 3102 / 100000 +
          35 / 100000 + 1 / 300000 : ℝ) * M ∧
      primeMass x W (fun p => (x : ℝ) ^ (5 / 4 : ℝ) < (p : ℝ) ∧
          (p : ℝ) ≤ (x : ℝ) ^ (13231 / 10000 : ℝ)) ≤
        (2 * ((13231 / 10000 : ℝ) ^ 2 - (5 / 4 : ℝ) ^ 2) + 1 / 300000) * M := by
  let r : ℝ := 5 / 4
  let ν : ℝ := 1 / 10 ^ 20
  let η : ℝ := 1 / 1000000
  have hr : 1 < r := by norm_num [r]
  have hr₂ : r ^ 2 ≤ 2 := by norm_num [r]
  have hν : 0 < ν := by norm_num [ν]
  have hν₀ : ν ≤ 1 / 100 := by norm_num [ν]
  have hd : 0 < ν / 16 := by positivity
  have hη : 0 < η := by norm_num [η]
  have hSupp' : Function.support (w : ℝ → ℂ) ⊆ Ioc 1 2 := by
    intro t ht
    exact Ioo_subset_Ioc_self (by
      by_contra h
      exact ht (hSupp t h))
  obtain ⟨hTypeI, hTypeII⟩ := mps_uniform_analytic_power hr hr₂ hν hν₀ w
    (fun t => (hw t).1) (hSupp'.trans Ioc_subset_Icc_self)
  have hTypeI' : ∀ᶠ x : ℝ in atTop, ∀ α ∈ Icc (1 : ℝ) (5 / 4),
      smoothRootTypeIDiscrepancy w x r (x ^ α) ((∫ t, (w t).re) * x)
        ⌊x ^ (1 / 2 - ν)⌋₊ ≤ x ^ (1 - ν / 16) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hTypeI] with x hx hT
    intro α hα
    apply hT (x ^ α)
    · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx hα.1
    · exact Real.rpow_le_rpow_of_exponent_le hx (hα.2.trans (by norm_num))
  have hEarly := early_prime_band_of_uniform_analytic_power w hw hSupp' hr hr₂ hν
    (by norm_num [ν] : ν ≤ 1 / (5 * 10 ^ 12)) hd hη hI hTypeI' hTypeII
  have hTailType : ∀ᶠ x : ℕ in atTop, ∀ P : ℝ,
      (x : ℝ) ≤ P → P ≤ (x : ℝ) ^ (13231 / 10000 : ℝ) →
      tailWindowTypeIDiscrepancy w (x : ℝ) r P ((∫ t, (w t).re) * x)
        ⌊(x : ℝ) ^ ((1 / 2 - ν) / 2)⌋₊ ≤
          (x : ℝ) * (x : ℝ) ^ (-(ν / 16)) := by
    filter_upwards [eventually_gt_atTop (1 : ℕ),
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hTypeI] with x hx hT
    intro P hP hUP
    have hx₁ : (1 : ℝ) < x := by exact_mod_cast hx
    have hx₀ := zero_lt_one.trans hx₁
    refine (tail_window_typei_of_smooth_typei w hx₀).trans
      ((hT P hP hUP).trans_eq ?_)
    rw [show 1 - ν / 16 = 1 + (-(ν / 16)) by ring,
      Real.rpow_add hx₀, Real.rpow_one]
  have hTail := refined_tail_prime_mass_of_uniform_typeI w
    (fun t => ⟨(hw t).1, (hw t).2.1⟩) hSupp' hI hr hr₂ hν hν₀ hη
    (fun x : ℝ => x ^ (-(ν / 16))) (tendsto_rpow_neg_atTop hd) hTailType
  filter_upwards [hEarly, hTail, eventually_ge_atTop (1 : ℕ)] with x hA hC hx
  let M := (∫ t : ℝ, (w t).re) * (x : ℝ) * Real.log (x : ℝ)
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg hI.le (Nat.cast_nonneg _))
    (Real.log_nonneg (by exact_mod_cast hx : (1 : ℝ) ≤ x))
  refine ⟨hA.trans (mul_le_mul_of_nonneg_right ?_ hM),
    hC.trans (mul_le_mul_of_nonneg_right ?_ hM)⟩ <;> norm_num [ν, η]

theorem refined_smooth_upper_of_middle_band (hMiddle : RefinedMiddleBandUpper) :
    ∀ w : 𝓢(ℝ, ℂ), (∀ t, (w t).im = 0 ∧ (w t).re ∈ Icc (0 : ℝ) 1) →
      (∀ t ∉ Ioo (1 : ℝ) 2, w t = 0) → (0 < ∫ t : ℝ, (w t).re) →
      ∀ᶠ x : ℕ in atTop,
        primeMass x (fun n => (w ((n : ℝ) / x)).re)
          (fun p => (p : ℝ) ≤ (x : ℝ) ^ (13231 / 10000 : ℝ)) ≤
          (1 - 1 / 40000 : ℝ) *
            ((∫ t : ℝ, (w t).re) * (x : ℝ) * Real.log (x : ℝ)) := by
  intro w hw hSupp hInt
  filter_upwards [refined_early_and_tail_upper w hw hSupp hInt,
    hMiddle w hw hSupp hInt, eventually_gt_atTop (1 : ℕ)] with x hAC hB hx
  let W (n : ℕ) := (w ((n : ℝ) / x)).re
  let M := (∫ t : ℝ, (w t).re) * (x : ℝ) * Real.log (x : ℝ)
  let a := (x : ℝ) ^ (7 / 6 : ℝ)
  let b := (x : ℝ) ^ (5 / 4 : ℝ)
  let c := (x : ℝ) ^ (13231 / 10000 : ℝ)
  have hx₁ : (1 : ℝ) ≤ x := by exact_mod_cast hx.le
  have ha : a ≤ b := Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num)
  have hb : b ≤ c := Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num)
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg hInt.le (Nat.cast_nonneg _))
    (Real.log_nonneg hx₁)
  have hSplit₁ := primeMass_partition_boundary x W
    (fun p => (p : ℝ) ≤ c) (fun p => (p : ℝ) ≤ b)
  have hSplit₂ := primeMass_partition_boundary x W
    (fun p => (p : ℝ) ≤ b) (fun p => (p : ℝ) ≤ a)
  have hLeft {p : ℕ} : ((p : ℝ) ≤ c ∧ (p : ℝ) ≤ b) ↔ (p : ℝ) ≤ b :=
    ⟨fun h => h.2, fun h => ⟨h.trans hb, h⟩⟩
  have hMid {p : ℕ} : ((p : ℝ) ≤ b ∧ (p : ℝ) ≤ a) ↔ (p : ℝ) ≤ a :=
    ⟨fun h => h.2, fun h => ⟨h.trans ha, h⟩⟩
  have h12 (z : ℝ) : (fun p : ℕ => (p : ℝ) ≤ z ∧ ¬(p : ℝ) ≤ a) =
      (fun p : ℕ => a < (p : ℝ) ∧ (p : ℝ) ≤ z) := by
    funext p
    exact propext (by rw [not_le]; exact and_comm)
  have h13 : (fun p : ℕ => (p : ℝ) ≤ c ∧ ¬(p : ℝ) ≤ b) =
      (fun p : ℕ => b < (p : ℝ) ∧ (p : ℝ) ≤ c) := by
    funext p
    exact propext (by rw [not_le]; exact and_comm)
  simp only [hLeft, h13] at hSplit₁
  simp only [hMid, h12] at hSplit₂
  change primeMass x W (fun p => (p : ℝ) ≤ c) ≤ (1 - 1 / 40000 : ℝ) * M
  rw [hSplit₁, hSplit₂]
  obtain ⟨hA, hC⟩ := hAC
  refine (add_le_add (add_le_add hA hB) hC).trans ?_
  have hCoeff := refined_full_band_budget (saving := (4 / 125 : ℝ))
    (err := (1 / 300000 : ℝ)) le_rfl le_rfl
  simpa only [add_mul] using mul_le_mul_of_nonneg_right hCoeff hM

theorem refined_fixed_upper_of_smooth
    (hupper : ∀ w : 𝓢(ℝ, ℂ), (∀ t, (w t).im = 0 ∧ (w t).re ∈ Set.Icc 0 1) →
      (∀ t ∉ Set.Ioo (1 : ℝ) 2, w t = 0) → (0 < ∫ t : ℝ, (w t).re) →
      ∀ᶠ x : ℕ in atTop,
        primeMass x (fun n => (w ((n : ℝ) / x)).re)
          (fun p => (p : ℝ) ≤ (x : ℝ) ^ (13231 / 10000 : ℝ)) ≤
          ((1 : ℝ) - 1 / 40000) * ((∫ t : ℝ, (w t).re) * (x : ℝ) * Real.log (x : ℝ))) :
    ∀ᶠ x : ℕ in atTop,
      primeMass x (fun _ => 1)
        (fun p => (p : ℝ) ≤ (x : ℝ)^(13231 / 10000 : ℝ)) ≤
        (1-1/50000 : ℝ)*(x : ℝ)*Real.log (x : ℝ) := by
  let δ : ℝ := 1/100000000
  have hδ : 0 < δ := by norm_num [δ]
  have hδ' : δ ≤ 1/4 := by norm_num [δ]
  have hCD : ContDiff ℝ ∞ (smoothWindow δ) := by unfold smoothWindow; fun_prop
  let w := (smooth_window_hasCompactSupport hδ).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hCD)
  have hwReal (t : ℝ) : (w t).re = smoothWindow δ t := by
    change (Complex.ofReal (smoothWindow δ t)).re = _
    simp
  have hI : (∫ t : ℝ, (w t).re) = ∫ t : ℝ, smoothWindow δ t :=
    integral_congr_ae (Eventually.of_forall hwReal)
  obtain ⟨hLow, hUp⟩ := smooth_window_integral_bounds hδ hδ'
  have hw : ∀ t, (w t).im = 0 ∧ (w t).re ∈ Icc (0 : ℝ) 1 := by
    intro t
    refine ⟨rfl, ?_⟩
    rw [hwReal]
    exact smooth_window_mem_unit δ t
  have hSupp : ∀ t ∉ Ioo (1 : ℝ) 2, w t = 0 := by
    intro t ht
    change Complex.ofReal (smoothWindow δ t) = 0
    rw [smooth_window_eq_zero hδ ht, Complex.ofReal_zero]
  have hInt : 0 < ∫ t : ℝ, (w t).re := by rw [hI]; norm_num [δ] at hLow; linarith
  filter_upwards [hupper w hw hSupp hInt,
    eventually_ge_atTop (4000000 : ℕ)] with x hu hx
  have hx3 : 3 ≤ x := by omega
  have hx0 : 0 < x := by omega
  have hxR : (4000000 : ℝ) ≤ x := by exact_mod_cast hx
  have hxL : 0 ≤ Real.log (x : ℝ) := Real.log_natCast_nonneg x
  have hmiss := smooth_window_sample_loss hδ (by norm_num [δ]) hx0
  have hcount := MiddlePrimeSavingAux.primeMass_cut_weight_loss hx3 (fun n => (w ((n : ℝ)/x)).re)
    (fun p => (p : ℝ) ≤ (x : ℝ)^(13231 / 10000 : ℝ))
    (fun n _ => (hw _).2.2)
  simp_rw [← hwReal] at hmiss
  have hcost : (2*δ*(x : ℝ)+2)*(4*Real.log (x : ℝ)) ≤
      (1/200000 : ℝ)*(x : ℝ)*Real.log (x : ℝ) := by
    have hc : (2*δ*(x : ℝ)+2)*4 ≤ (1/200000 : ℝ)*(x : ℝ) := by
      dsimp only [δ]
      nlinarith only [hxR]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hc hxL
  have hcost' := (mul_le_mul_of_nonneg_right hmiss (by positivity : 0 ≤ 4*Real.log (x : ℝ))).trans hcost
  have hm : (∫ t : ℝ, (w t).re)*(x : ℝ)*Real.log (x : ℝ) ≤
      (x : ℝ)*Real.log (x : ℝ) := by
    rw [hI]
    simpa using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hUp (by positivity : (0 : ℝ) ≤ x)) hxL
  have hu' := hu.trans (mul_le_mul_of_nonneg_left hm
    (by norm_num : (0 : ℝ) ≤ 1-1/40000))
  linarith only [hu', hcount, hcost']

theorem fixed_upper_of_refined_middle (hMiddle : RefinedMiddleBandUpper) :
    ∀ᶠ x : ℕ in atTop,
      primeMass x (fun _ => 1)
        (fun p => (p : ℝ) ≤ (x : ℝ) ^ (13231 / 10000 : ℝ)) ≤
        (1 - 1 / 50000 : ℝ) * (x : ℝ) * Real.log (x : ℝ) :=
  refined_fixed_upper_of_smooth (refined_smooth_upper_of_middle_band hMiddle)

end DyadicRefinement

end

end

section

namespace DyadicRefinement

open Conjectures.QuadraticPrimes
open LpfBaselineAux LpfBaselineRootPhases LpfBaselineDensity LpfBaselineMatrices
open Filter Finset MeasureTheory Set
open scoped Classical SchwartzMap Topology

noncomputable section

private theorem hybrid_block_error_saving_lt (target err cap mass value : ℝ)
    (hErrLower : -err ≤ value - mass) (hErr : err < cap)
    (hSlack : target + cap < mass) : target < value := by
  linarith only [hErrLower, hErr, hSlack]

private theorem hybrid_weighted_block_lower
    (J : Finset ℕ) (l u W : ℕ → ℝ) (δ mass target cap : ℝ)
    (hδ : 0 < δ) (hWeights : ∀ j ∈ J, 0 ≤ l j ∧ l j ≤ u j)
    (hMass : (∑ j ∈ J, W j * (u j - l j)) = mass)
    (hsmall : δ * (∑ j ∈ J, |W j|) < cap)
    (hSlack : target + cap < mass) :
    target < ∑ j ∈ J, W j *
      (((logarithmicBlockIndices (l j) (u j) δ).card : ℝ) * δ) := by
  have hErrLower : -(δ * (∑ j ∈ J, |W j|)) ≤
      (∑ j ∈ J, W j *
        (((logarithmicBlockIndices (l j) (u j) δ).card : ℝ) * δ)) - mass := by
    have h := (abs_le.mp (weighted_logarithmic_block_count_error J l u W hδ hWeights)).1
    rwa [hMass] at h
  exact hybrid_block_error_saving_lt _ _ _ _ _ hErrLower hsmall hSlack

private theorem hybrid_weighted_blocks_eventually_lower
    (J : Finset ℕ) (l u W : ℕ → ℝ) (δ : ℕ → ℝ) (mass target cap : ℝ)
    (hWeights : ∀ j ∈ J, 0 ≤ l j ∧ l j ≤ u j)
    (hMass : (∑ j ∈ J, W j * (u j - l j)) = mass)
    (hδ : Tendsto δ atTop (nhds 0))
    (hδpos : ∀ᶠ x : ℕ in atTop, 0 < δ x)
    (hcap : 0 < cap) (hSlack : target + cap < mass) :
    ∀ᶠ x : ℕ in atTop, target < ∑ j ∈ J, W j *
      (((logarithmicBlockIndices (l j) (u j) (δ x)).card : ℝ) * δ x) := by
  have hErr : Tendsto (fun x => δ x * (∑ j ∈ J, |W j|)) atTop (nhds 0) := by
    simpa only [zero_mul] using hδ.mul tendsto_const_nhds
  filter_upwards [hδpos, hErr.eventually_lt_const hcap] with x hx hsmall
  exact hybrid_weighted_block_lower J l u W (δ x) mass target cap
    hx hWeights hMass hsmall hSlack

private theorem hybrid_grid_logarithmic_blocks_eventually_lower_generic
    (save : ℕ → ℕ) (hTotal : gridListSum 512 save = 307699491403963)
    {r : ℝ} (hr : 1 < r) :
    ∀ᶠ x : ℕ in atTop,
      let δ := Real.log r / Real.log (x : ℝ)
      (4 : ℝ) / 125 <
        ∑ j ∈ Finset.range 512, gridUnit switchingGridScale (save j) *
          ((logarithmicBlockIndices (((11200 + j : ℕ) : ℝ) / 9600)
            (((11201 + j : ℕ) : ℝ) / 9600) δ).card * δ) := by
  let S := switchingGridScale
  let δ (x : ℕ) := Real.log r / Real.log (x : ℝ)
  let J := Finset.range 512
  let W (i : ℕ) := gridUnit S (save i)
  let l (i : ℕ) := ((11200 + i : ℕ) : ℝ) / 9600
  let u (i : ℕ) := ((11201 + i : ℕ) : ℝ) / 9600
  have hWeights : ∀ j ∈ J, 0 ≤ l j ∧ l j ≤ u j := by
    intro j _
    unfold l u
    push_cast
    constructor
    · positivity
    · linarith
  have hCell (j : ℕ) : u j - l j = 1 / 9600 := by
    unfold u l
    push_cast
    ring
  have hExact := grid_unit_list_sum S 512 save
  rw [hTotal] at hExact
  have hMass : (∑ j ∈ J, W j * (u j - l j)) = (307699491403963 : ℝ) / (9600 * S) := by
    simp only [hCell, ← Finset.sum_mul]
    change (∑ j ∈ Finset.range 512, gridUnit S (save j)) * (1 / 9600) = _
    rw [← hExact]
    simp only [gridUnit, Nat.cast_ofNat]
    ring
  have hδ : Tendsto δ atTop (nhds 0) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop (Real.log r)
  have hδpos : ∀ᶠ x : ℕ in atTop, 0 < δ x := by
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with x hx
    have hxR : (1 : ℝ) < x := by exact_mod_cast hx
    exact div_pos (Real.log_pos hr) (Real.log_pos hxR)
  have hSlack : (4 : ℝ) / 125 + 1 / 20000 <
      (307699491403963 : ℝ) / (9600 * S) := by norm_num [S, switchingGridScale]
  exact hybrid_weighted_blocks_eventually_lower J l u W δ
    ((307699491403963 : ℝ) / (9600 * S)) (4 / 125) (1 / 20000)
    hWeights hMass hδ hδpos (by norm_num) hSlack

theorem hybrid_grid_logarithmic_blocks_eventually_lower {r : ℝ} (hr : 1 < r) :
    ∀ᶠ x : ℕ in atTop,
      let δ := Real.log r / Real.log (x : ℝ)
      (4 : ℝ) / 125 <
        ∑ j ∈ Finset.range 512, gridUnit switchingGridScale (chosenSaving j) *
          ((logarithmicBlockIndices (((11200 + j : ℕ) : ℝ) / 9600)
            (((11201 + j : ℕ) : ℝ) / 9600) δ).card * δ) :=
  hybrid_grid_logarithmic_blocks_eventually_lower_generic
    chosenSaving hybrid_saving_total hr

noncomputable def hybridEndpointBlockSaving (r : ℝ) (x : ℕ) : ℝ :=
  let δ := Real.log r / Real.log (x : ℝ)
  ∑ i ∈ Finset.range 512, gridUnit switchingGridScale (chosenSaving i) *
    ((logarithmicBlockIndices (left i) (right i) δ).card * δ)

theorem hybrid_endpoint_block_saving_eventually_lower {r : ℝ} (hr : 1 < r) :
    ∀ᶠ x : ℕ in atTop, (4 : ℝ) / 125 < hybridEndpointBlockSaving r x := by
  simpa only [hybridEndpointBlockSaving, left, right] using
    hybrid_grid_logarithmic_blocks_eventually_lower hr

def hybridGridWindowWeight (δ : ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range 512, if j ∈ logarithmicBlockIndices (left i) (right i) δ
    then gridUnit switchingGridScale (chosenSaving i) else 0

theorem hybrid_grid_window_endpoints {i : ℕ} (hi : i < 512) :
    7 / 6 ≤ left i ∧ left i ≤ right i ∧ right i ≤ 61 / 50 := by
  have hi₀ : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have hi₁ : (i : ℝ) ≤ 511 := by exact_mod_cast (show i ≤ 511 by omega)
  unfold left right
  push_cast
  exact ⟨by linarith only [hi₀],by linarith,by linarith only [hi₁]⟩

theorem hybrid_grid_window_subset {δ : ℝ} (hδ : 0 < δ) {i : ℕ} (hi : i < 512) :
    logarithmicBlockIndices (left i) (right i) δ ⊆
      logarithmicBlockIndices (7 / 6) (5 / 4) δ := by
  obtain ⟨h₁,h₂,h₃⟩ := hybrid_grid_window_endpoints hi
  intro j hj
  have h := (mem_logarithmic_block_indices ((by norm_num : (0 : ℝ) ≤ 7 / 6).trans h₁) h₂ hδ j).mp hj
  exact (mem_logarithmic_block_indices (by norm_num) (by norm_num) hδ j).mpr
    ⟨h₁.trans_lt h.1, h.2.trans (h₃.trans (by norm_num))⟩

theorem hybrid_grid_window_unique {δ : ℝ} (hδ : 0 < δ) {i k j : ℕ} (hi : i < 512) (hk : k < 512)
    (hj : j ∈ logarithmicBlockIndices (left i) (right i) δ)
    (hj' : j ∈ logarithmicBlockIndices (left k) (right k) δ) : i = k := by
  have hlt (a b : ℕ) (hab : a < b) : right a ≤ left b := by
    unfold right left
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show 11201 + a ≤ 11200 + b by omega)) (by norm_num)
  obtain ⟨h₁,h₂,_⟩ := hybrid_grid_window_endpoints hi
  obtain ⟨h₃,h₄,_⟩ := hybrid_grid_window_endpoints hk
  have h := (mem_logarithmic_block_indices ((by norm_num : (0 : ℝ) ≤ 7 / 6).trans h₁) h₂ hδ j).mp hj
  have h' := (mem_logarithmic_block_indices ((by norm_num : (0 : ℝ) ≤ 7 / 6).trans h₃) h₄ hδ j).mp hj'
  rcases lt_trichotomy i k with hlt' | rfl | hlt'
  · exact False.elim ((not_lt_of_ge (h.2.trans (hlt _ _ hlt'))) h'.1)
  · rfl
  · exact False.elim ((not_lt_of_ge (h'.2.trans (hlt _ _ hlt'))) h.1)

theorem hybrid_grid_window_weight_value {δ : ℝ} (hδ : 0 < δ) {i j : ℕ} (hi : i < 512)
    (hj : j ∈ logarithmicBlockIndices (left i) (right i) δ) :
    hybridGridWindowWeight δ j = gridUnit switchingGridScale (chosenSaving i) := by
  unfold hybridGridWindowWeight
  rw [Finset.sum_eq_single i]
  · rw [if_pos hj]
  · intro k hk hne
    exact if_neg (fun h => hne (hybrid_grid_window_unique hδ (Finset.mem_range.mp hk) hi h hj))
  · intro hn
    exact False.elim (hn (Finset.mem_range.mpr hi))

theorem hybrid_grid_window_total {r : ℝ} (hr : 1 < r) {x : ℕ} (hx : 1 < x) (J : Finset ℕ)
    (hJ : logarithmicBlockIndices (7 / 6) (5 / 4) (Real.log r / Real.log (x : ℝ)) ⊆ J) :
    let δ := Real.log r / Real.log (x : ℝ)
    δ * (∑ j ∈ J, hybridGridWindowWeight δ j) = hybridEndpointBlockSaving r x := by
  intro δ
  have hx' : (1 : ℝ) < x := by exact_mod_cast hx
  have hδ : 0 < δ := div_pos (Real.log_pos hr) (Real.log_pos hx')
  unfold hybridGridWindowWeight hybridEndpointBlockSaving
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_filter]
  let T := logarithmicBlockIndices (left i) (right i) δ
  have hSub : T ⊆ J := (hybrid_grid_window_subset hδ (Finset.mem_range.mp hi)).trans hJ
  have hF : (J.filter fun j => j ∈ T) = T := by
    ext j
    exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨hSub h,h⟩⟩
  change δ * (∑ j ∈ J.filter (fun j => j ∈ T), gridUnit switchingGridScale (chosenSaving i)) = _
  rw [hF, Finset.sum_const, nsmul_eq_mul]
  change δ * ((T.card : ℝ) * _) = _ * ((T.card : ℝ) * δ)
  ring

theorem hybrid_observed_windows_saving (w : 𝓢(ℝ, ℂ)) (hw : ∀ t, 0 ≤ (w t).re)
    (hSupport : Function.support (w : ℝ → ℂ) ⊆ Ioc 1 2)
    {r d ν η : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2) (hd : 0 < d)
    (hν : 0 < ν) (hν' : ν ≤ 1 / 1000) (hνg : 4 * ν ≤ gridUnit switchingGridScale 1)
    (hη : 0 < η) (hI : 0 < ∫ t, (w t).re)
    (hTypeI : ∀ᶠ x : ℝ in atTop, ∀ α ∈ Icc (1 : ℝ) (5 / 4),
      smoothRootTypeIDiscrepancy w x r (x ^ α) ((∫ t, (w t).re) * x) ⌊x ^ (1 / 2 - ν)⌋₊ ≤ x ^ (1 - d))
    (hTypeII : ∀ᶠ x : ℝ in atTop,
      FundamentalSourceTypeII (fun k => (realRootWindowError w x ((∫ t, (w t).re) * x) k : ℂ)) x ν 1 (x ^ (1 - d)))
    : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Finset.range 512, ∀ α ∈ Icc (left i) (right i),
      0 < chosenSaving i →
      let P := (n : ℝ) ^ α
      let W (k : ℕ) := observedTailPrimeWeight w n r P k / ((∫ t, (w t).re) * n)
      let Z := ⌊(n : ℝ) ^ recursiveLowerBand α ν⌋₊ + 1
      weightedRoughSum W ⌊2 * P⌋₊ 1 Z ≤ (4 * α - gridUnit switchingGridScale (chosenSaving i)) *
        Real.log r + η := by
  exact (eventually_all_finset (Finset.range 512)).2 (fun i hi =>
    hybrid_observed_window_saving w hw hSupport hr hr₂ hd hν hν' hνg hη hI
      hTypeI hTypeII (Finset.mem_range.mp hi))

theorem hybrid_middle_geometric_sum_with_grid_reduction {r Xb A E F : ℝ} (hr : 1 < r) {x : ℕ} (hx : 1 < x)
    {J : Finset ℕ} (hJ : logarithmicBlockIndices (7 / 6) (5 / 4) (Real.log r / Real.log (x : ℝ)) ⊆ J)
    (P U R H : ℕ → ℝ)
    (hWin : ∀ j ∈ J, P j ≤ U j + R j - H j - Xb * Real.log r *
      hybridGridWindowWeight (Real.log r / Real.log (x : ℝ)) j)
    (hMain : (∑ j ∈ J, U j) ≤ A * (Xb * Real.log (x : ℝ)))
    (hErr : (∑ j ∈ J, R j) ≤ E * (Xb * Real.log (x : ℝ)))
    (hSub : F * (Xb * Real.log (x : ℝ)) ≤ ∑ j ∈ J, H j) :
    (∑ j ∈ J, P j) ≤ (A - F - hybridEndpointBlockSaving r x + E) * (Xb * Real.log (x : ℝ)) := by
  have hx' : (1 : ℝ) < x := by exact_mod_cast hx
  have hLog := (Real.log_pos hx').ne'
  let δ := Real.log r / Real.log (x : ℝ)
  have hGrid := hybrid_grid_window_total hr hx J hJ
  have he : (∑ j ∈ J, Xb * Real.log r * hybridGridWindowWeight δ j) =
      hybridEndpointBlockSaving r x * (Xb * Real.log (x : ℝ)) := by
    rw [← Finset.mul_sum, ← hGrid]
    dsimp only [δ]
    field_simp [hLog] <;> ring
  have h := Finset.sum_le_sum hWin
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib] at h
  change _ ≤ (∑ j ∈ J, U j) + (∑ j ∈ J, R j) - (∑ j ∈ J, H j) -
    (∑ j ∈ J, Xb * Real.log r * hybridGridWindowWeight δ j) at h
  rw [he] at h
  linarith only [h,hMain,hErr,hSub]

theorem hybrid_middle_grid_observed_block_reduction (w : 𝓢(ℝ, ℂ)) (hw : ∀ t, 0 ≤ (w t).re)
    {x : ℕ} (hx : 1 < x) {r ν e Xb U E : ℝ} (hr : 1 < r) (hν : 0 ≤ ν) (hν' : ν ≤ 1 / 100)
    (hE : 0 ≤ E) (he : 0 ≤ e) (hXb : 0 < Xb) (hXb' : Xb = (∫ t, (w t).re) * (x : ℝ))
    (hBig : 2 ≤ (x : ℝ) ^ (1 / 6 : ℝ)) (hZ : 2 ≤ ⌊(x : ℝ) ^ (1 / 6 : ℝ)⌋₊) (j : ℕ)
    (hU : U = ∫ t in (1 : ℝ)..r ^ 2, (smoothModulusWeight r t / t) * Real.log (r ^ j * t))
    (hGrid : ∀ i < 512, ∀ α ∈ Icc (left i) (right i),
      0 < chosenSaving i →
      let P := (x : ℝ) ^ α
      let W (k : ℕ) := observedTailPrimeWeight w x r P k / Xb
      let Z := ⌊(x : ℝ) ^ recursiveLowerBand α ν⌋₊ + 1
      weightedRoughSum W ⌊2 * P⌋₊ 1 Z ≤
        (4 * α - gridUnit switchingGridScale (chosenSaving i)) * Real.log r + e) :
    let δ := Real.log r / Real.log (x : ℝ)
    let E₆ := if j ∈ logarithmicBlockIndices (7 / 6) (5 / 4) δ then sixthBranchObservedBlock w x r ν j else 0
    let P := r ^ j
    let V := Xb * U * (2 / (3 - 6 * ν) + ν) / Real.log (⌊(x : ℝ) ^ (1 / 6 : ℝ)⌋₊ : ℕ)
    let A := ∑ p ∈ (Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊).filter Nat.Prime, observedTailPrimeWeight w x r P p
    A ≤ V + E - E₆ →
      A ≤ V + (E + Xb * e) - E₆ - Xb * Real.log r * hybridGridWindowWeight δ j := by
  intro δ E₆ P V A hBasic
  have hxR : (1 : ℝ) < x := by exact_mod_cast hx
  have hδ : 0 < δ := div_pos (Real.log_pos hr) (Real.log_pos hxR)
  by_cases h : ∃ i < 512, j ∈ logarithmicBlockIndices (left i) (right i) δ
  · obtain ⟨i,hi,hi'⟩ := h
    rw [hybrid_grid_window_weight_value hδ hi hi']
    by_cases hSave : 0 < chosenSaving i
    · let α := (j : ℝ) * δ
      obtain ⟨hL,hLR,hR⟩ := hybrid_grid_window_endpoints hi
      have hCell := (mem_logarithmic_block_indices ((by norm_num : (0 : ℝ) ≤ 7 / 6).trans hL) hLR hδ j).mp hi'
      have hα : α ∈ Icc (left i) (right i) := ⟨hCell.1.le,hCell.2⟩
      have hα₀ : 0 ≤ α := (by norm_num : (0 : ℝ) ≤ 7 / 6).trans (hL.trans hα.1)
      have hP : (x : ℝ) ^ α = P := fsix_geometric_scale hxR hr j
      have hType := hGrid i hi α hα hSave
      have hR' := hybrid_grid_window_subset hδ hi hi'
      have hPrime := middle_prime_window_from_lower_typeii_edge w hw hxR hr hν hν' hBig j hR'
      let Z := ⌊(x : ℝ) ^ recursiveLowerBand α ν⌋₊ + 1
      let W := observedTailPrimeWeight w (x : ℝ) r P
      have hNorm : weightedRoughSum (fun k => W k / Xb) ⌊2 * P⌋₊ 1 Z =
          weightedRoughSum W ⌊2 * P⌋₊ 1 Z / Xb := by simp only [weightedRoughSum,Finset.sum_div]
      dsimp only at hType
      rw [hP,hNorm,div_le_iff₀ hXb] at hType
      have hLJ : α * Real.log (x : ℝ) * Real.log r ≤ U := by
        rw [hU,← Real.log_rpow (zero_lt_one.trans hxR),hP]
        exact middle_smooth_log_mass_lower hr (pow_pos (zero_lt_one.trans hr) j)
      have hV := mul_le_mul_of_nonneg_left (middle_sieve_baseline_ge_four hr hxR hν hν' hα₀ hZ hLJ) hXb.le
      have hV' : Xb * (4 * α * Real.log r) ≤ V := by
        simpa only [V,mul_div_assoc,mul_assoc] using hV
      change A ≤ weightedRoughSum W ⌊2 * P⌋₊ 1 Z - sixthBranchObservedBlock w x r ν j at hPrime
      rw [show E₆ = sixthBranchObservedBlock w x r ν j from if_pos hR']
      nlinarith only [hPrime,hV',hType,hE]
    · have hz : chosenSaving i = 0 := Nat.eq_zero_of_not_pos hSave
      simp only [hz,gridUnit,Nat.cast_zero,zero_div,mul_zero,sub_zero]
      linarith only [hBasic,mul_nonneg hXb.le he]
  · have hz : hybridGridWindowWeight δ j = 0 := by
      unfold hybridGridWindowWeight
      exact Finset.sum_eq_zero (fun i hi => if_neg (fun hi' => h ⟨i,Finset.mem_range.mp hi,hi'⟩))
    rw [hz,mul_zero,sub_zero]
    linarith only [hBasic,mul_nonneg hXb.le he]

theorem hybrid_middle_prime_band_of_uniform_typeI_typeII_and_grid (w : 𝓢(ℝ, ℂ))
    (hw : ∀ t, (w t).im = 0 ∧ 0 ≤ (w t).re)
    (hSupport : Function.support (w : ℝ → ℂ) ⊆ Set.Ioc 1 2)
    (hI : 0 < ∫ t, (w t).re) {r ν d η : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2)
    (hν : 0 < ν) (hν' : ν ≤ 1 / (10 : ℝ) ^ 20) (hd : 0 < d) (hη : 0 < η)
    (e : ℝ → ℝ) (he : Tendsto e atTop (nhds 0))
    (hTypeI : ∀ᶠ x : ℕ in atTop, ∀ P : ℝ, (x : ℝ) ≤ P → P ≤ (x : ℝ) ^ (5 / 4 : ℝ) →
      smoothRootTypeIDiscrepancy w (x : ℝ) r P ((∫ t, (w t).re) * x)
        ⌊(x : ℝ) ^ (1 / 2 - ν)⌋₊ ≤ (x : ℝ) * e x)
    (hTypeII : ∀ᶠ x : ℝ in atTop,
      SixthBranchTypeII w x ((∫ t, (w t).re) * x) ν (x ^ (1 - d)))
    (hGrid : ∀ᶠ x : ℕ in atTop, ∀ i ∈ Finset.range 512, ∀ α ∈ Icc (left i) (right i),
      0 < chosenSaving i →
      let P := (x : ℝ) ^ α
      let W (k : ℕ) := observedTailPrimeWeight w x r P k / ((∫ t, (w t).re) * (x : ℝ))
      let Z := ⌊(x : ℝ) ^ recursiveLowerBand α ν⌋₊ + 1
      weightedRoughSum W ⌊2 * P⌋₊ 1 Z ≤
        (4 * α - gridUnit switchingGridScale (chosenSaving i)) * Real.log r +
          η / (2 * (((5 / 4 : ℝ) - 7 / 6 + 3) / Real.log r))) :
    ∀ᶠ x : ℕ in atTop,
      LpfBaselineAux.primeMass x (fun n => (w ((n : ℝ) / (x : ℝ))).re)
        (fun p => (x : ℝ) ^ (7 / 6 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ (x : ℝ) ^ (5 / 4 : ℝ)) ≤
      (29 / 72 - 5979 / 100000 + 3 * ν + η - hybridEndpointBlockSaving r x) * ((∫ t, (w t).re) * (x : ℝ) * Real.log (x : ℝ)) := by
  let a : ℝ := 7 / 6
  let b : ℝ := 5 / 4
  let s : ℝ := 3 - 6 * ν
  let I := ∫ t, (w t).re
  let z (x : ℝ) := ⌊x ^ (1 / 6 : ℝ)⌋₊
  let δ (x : ℝ) := Real.log r / Real.log x
  let K := (b - a + 3) / Real.log r
  let eG := η / (2 * K)
  have hb : 0 ≤ b := by norm_num [b]
  have ha : 0 ≤ a := by norm_num [a]
  have hab : a ≤ b := by norm_num [a, b]
  have hK : 0 < K := div_pos (by linarith only [hab]) (Real.log_pos hr)
  have hνsmall : ν ≤ 1 / 100 := hν'.trans (by norm_num)
  have hs : 3 / 2 ≤ s := by unfold s; linarith only [hνsmall]
  have hs' : s ≤ 3 := by unfold s; linarith only [hν]
  have hzT : Tendsto z atTop atTop := tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop (by norm_num))
  have hδ : Tendsto δ atTop (nhds 0) := Real.tendsto_log_atTop.const_div_atTop (Real.log r)
  obtain ⟨C, hC, hWin⟩ := middle_observed_rough_window_sieve_bound hr hr₂ hν
    (show (0 : ℝ) < 1 / 32 by norm_num) hs hs'
  let err (x : ℝ) := |e x| + (C * I) * ((1 + b * Real.log x) * x ^ (-7 / 64 : ℝ))
  have herr : Tendsto err atTop (nhds 0) := by
    simpa only [abs_zero, mul_zero, add_zero] using
      he.abs.add ((tendsto_tail_model_error_factor b).const_mul (C * I))
  have hErrSmall := herr.eventually_lt_const (div_pos (mul_pos (show 0 < η / 2 by positivity) hI) hK)
  let hc := tendsto_natCast_atTop_atTop (R := ℝ)
  have hSix := sixth_branch_geometric_sum_of_source_typeII w (fun t => (hw t).2) hI hr hr₂ hν hν' hd hTypeII
  filter_upwards [eventually_gt_atTop (1 : ℕ),
    hc.eventually (hδ.eventually_lt_const (show (0 : ℝ) < 1 / 12 by norm_num)),
    hc.eventually (hzT.eventually_ge_atTop 2), hc.eventually (hzT.eventually hWin), hTypeI,
    hc.eventually hErrSmall, hc.eventually (middle_rough_coefficient_eventually_upper hr hν hνsmall),
    hc.eventually hSix, hGrid, hc.eventually ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 6 by norm_num)).eventually_ge_atTop 2)]
    with x hx hδSmall hz₀ hW hT hE hCoefficient hF hGrid hBig
  let X : ℝ := x
  let Xb := I * X
  let Z := z X
  let D := ⌊(Z : ℝ) ^ s⌋₊
  let J := tailModulusCoverIndices a b (δ X)
  let R := logarithmicBlockIndices a b (δ X)
  let F (j : ℕ) := sixthBranchObservedBlock w X r ν j
  let U (j : ℕ) := ∫ t in (1 : ℝ)..r ^ 2,
    (LpfBaselineRootPhases.smoothModulusWeight r t / t) * Real.log (r ^ j * t)
  have hxR : (1 : ℝ) < X := by
    dsimp only [X]
    exact_mod_cast hx
  have hx₀ := zero_lt_one.trans hxR
  have hLog := Real.log_pos hxR
  have hTwoZ : 2 ≤ Z := hz₀
  have hLogZ : 0 < Real.log (Z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Z by omega))
  have hXb : 0 ≤ Xb := mul_nonneg hI.le hx₀.le
  have hD : (D : ℝ) ≤ X ^ (1 / 2 - ν) := middle_rough_fixed_level_le hxR.le hνsmall
  have hDL : D ≤ ⌊X ^ (1 / 2 - ν)⌋₊ := Nat.le_floor hD
  have hDhalf : (D : ℝ) ≤ X ^ (1 / 2 : ℝ) :=
    hD.trans (Real.rpow_le_rpow_of_exponent_le hxR.le (by linarith only [hν]))
  have hδx : 0 < δ X := div_pos (Real.log_pos hr) hLog
  have hδa : δ X ≤ a := hδSmall.le.trans (by norm_num [a])
  have hCard0 : (J.card : ℝ) * δ X ≤ b - a + 3 :=
    tail_modulus_cover_card_le ha hab hδx hδa (hδSmall.le.trans (by norm_num))
  have hCard : (J.card : ℝ) ≤ K * Real.log X := by
    rw [show K * Real.log X = (b - a + 3) / δ X by
      unfold δ K
      field_simp [hLog.ne', (Real.log_pos hr).ne'] <;> ring]
    exact (le_div_iff₀ hδx).mpr hCard0
  have hWindow (j : ℕ) (hj : j ∈ J) :
      (∑ p ∈ (Finset.Ioc ⌊r ^ j⌋₊ ⌊2 * r ^ j⌋₊).filter Nat.Prime, observedTailPrimeWeight w X r (r ^ j) p) ≤
      Xb * U j * (2 / s + ν) / Real.log (Z : ℝ) + X * err X - (if j ∈ R then F j else 0) := by
    let P := r ^ j
    have hP := middle_modulus_window_scale_bounds hxR hr hδSmall.le hj
    have hCut : (D : ℝ) ≤ P := hDhalf.trans ((by
      simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le hxR.le (by norm_num : (1 / 2 : ℝ) ≤ 1))
      : X ^ (1 / 2 : ℝ) ≤ X).trans hP.1)
    have hTlocal : smoothRootTypeIDiscrepancy w X r P Xb D ≤ X * e X := by
      refine le_trans ?_ (hT P hP.1 hP.2)
      unfold smoothRootTypeIDiscrepancy
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun n hn => Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hn).1, (Finset.mem_Ioc.mp hn).2.trans hDL⟩)
        (fun _ _ _ => abs_nonneg _)
    have h₁ := hW w (fun t => (hw t).2) hx₀ P Xb (X * e X)
      (hxR.le.trans hP.1) hCut hXb hTlocal
    have hLogP : Real.log P ≤ b * Real.log X := by
      have h := Real.log_le_log (hx₀.trans_le hP.1) hP.2
      rwa [Real.log_rpow hx₀] at h
    have hPow := tail_model_error_power_bound hxR.le hP.1 hDhalf
    have hModel : C * Xb * (1 + Real.log P) * P ^ (-1 / 4 : ℝ) * (D : ℝ) ^ (1 / 4 + 1 / 32 : ℝ) ≤
        X * ((C * I) * ((1 + b * Real.log X) * X ^ (-7 / 64 : ℝ))) := by
      have hLogMajor : 1 + Real.log P ≤ 1 + b * Real.log X := by linarith only [hLogP]
      have hQ := mul_le_mul hLogMajor hPow
        (mul_nonneg (Real.rpow_nonneg (hx₀.trans_le hP.1).le _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (by linarith only [mul_nonneg hb hLog.le] : 0 ≤ 1 + b * Real.log X)
      calc
        _ = (C * Xb) * ((1 + Real.log P) * (P ^ (-1 / 4 : ℝ) * (D : ℝ) ^ (1 / 4 + 1 / 32 : ℝ))) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hQ (mul_nonneg hC.le hXb)).trans_eq (by unfold Xb; ring)
    refine (middle_prime_window_with_sixth_branch w (fun t => (hw t).2) hxR hr hν.le hBig j hP.1).trans
      (sub_le_sub_right (h₁.trans ?_) _)
    change Xb * U j * (2 / s + ν) / Real.log ↑Z + X * e X + _ ≤
      Xb * U j * (2 / s + ν) / Real.log ↑Z + X * err X
    have hE₁ := mul_le_mul_of_nonneg_left (le_abs_self (e X)) hx₀.le
    unfold err
    rw [mul_add]
    linarith only [hModel, hE₁]
  have hMain : (∑ j ∈ J, Xb * U j * (2 / s + ν) / Real.log (Z : ℝ)) ≤
      (29 / 72 + 3 * ν) * (Xb * Real.log X) := by
    have hIdentity : (∑ j ∈ J, Xb * U j * (2 / s + ν) / Real.log (Z : ℝ)) =
        (((2 / s + ν) / (Real.log (Z : ℝ) / Real.log X)) * (∑ j ∈ J, U j / Real.log X ^ 2)) *
          (Xb * Real.log X) := by
      simp only [← Finset.sum_div, ← Finset.sum_mul, ← Finset.mul_sum]
      field_simp [hLog.ne', hLogZ.ne'] <;> ring_nf <;>
        rw [mul_assoc, mul_inv_cancel₀ hLog.ne', mul_one]
    rw [hIdentity]
    exact mul_le_mul_of_nonneg_right hCoefficient (mul_nonneg hXb hLog.le)
  have hErr₀ : 0 ≤ err X := add_nonneg (abs_nonneg _)
    (mul_nonneg (mul_nonneg hC.le hI.le)
      (mul_nonneg (by linarith only [mul_nonneg hb hLog.le]) (Real.rpow_nonneg hx₀.le _)))
  have hErrSum : (J.card : ℝ) * (X * err X) ≤ (η / 2) * (Xb * Real.log X) := by
    calc
      _ ≤ (K * Real.log X) * (X * err X) :=
        mul_le_mul_of_nonneg_right hCard (mul_nonneg hx₀.le hErr₀)
      _ ≤ (K * Real.log X) * (X * ((η / 2) * I / K)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE.le hx₀.le) (mul_nonneg hK.le hLog.le)
      _ = _ := by unfold Xb; field_simp [hK.ne'] <;> ring
  have hSub : (∑ j ∈ J, if j ∈ R then F j else 0) = ∑ j ∈ R, F j := by
    rw [← Finset.sum_filter]
    congr 1
    ext j
    exact ⟨fun h => (Finset.mem_filter.mp h).2,
      fun h => Finset.mem_filter.mpr ⟨logarithmic_block_subset_cover a b (δ X) h, h⟩⟩
  have heG : 0 ≤ eG := by unfold eG; positivity
  have hAdj : (J.card : ℝ) * (Xb * eG) ≤ (η / 2) * (Xb * Real.log X) := by
    refine (mul_le_mul_of_nonneg_right hCard (mul_nonneg hXb heG)).trans_eq ?_
    unfold eG
    field_simp [hK.ne'] <;> ring
  have hAllErr : (∑ j ∈ J, (X * err X + Xb * eG)) ≤ η * (Xb * Real.log X) := by
    simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
    linarith only [hErrSum,hAdj]
  let Prime (j : ℕ) := ∑ p ∈ (Finset.Ioc ⌊r ^ j⌋₊ ⌊2 * r ^ j⌋₊).filter Nat.Prime,
    observedTailPrimeWeight w X r (r ^ j) p
  let Base (j : ℕ) := Xb * U j * (2 / s + ν) / Real.log (Z : ℝ)
  let H (j : ℕ) := if j ∈ R then F j else 0
  have hWindow' (j : ℕ) (hj : j ∈ J) :
      Prime j ≤ Base j + (X * err X + Xb * eG) - H j - Xb * Real.log r * hybridGridWindowWeight (δ X) j := by
    exact hybrid_middle_grid_observed_block_reduction w (fun t => (hw t).2) hx hr hν.le hνsmall
      (mul_nonneg hx₀.le hErr₀) heG (mul_pos hI hx₀) rfl hBig hTwoZ j rfl
      (fun i hi => hGrid i (Finset.mem_range.mpr hi)) (hWindow j hj)
  have hSix : (5979 : ℝ) / 100000 * (Xb * Real.log X) ≤ ∑ j ∈ J, H j := by
    change _ ≤ ∑ j ∈ J, (if j ∈ R then F j else 0)
    rw [hSub]
    exact hF
  have hSum := hybrid_middle_geometric_sum_with_grid_reduction hr hx (logarithmic_block_subset_cover a b (δ X))
    Prime Base (fun _ => X * err X + Xb * eG) H hWindow' hMain hAllErr hSix
  have hCover := prime_band_mass_le_smooth_windows w hw hx hSupport hr hr₂ (Nat.zero_le x) ha hab hδa
  simp only [zero_le,and_true] at hCover
  exact hCover.trans (hSum.trans_eq (by push_cast; ring))

private theorem hybrid_fixed_saving_eventually
    (quantity saving mass : ℕ → ℝ) (coefficient target : ℝ)
    (hMiddle : ∀ᶠ x : ℕ in atTop, quantity x ≤ (coefficient - saving x) * mass x)
    (hSaving : ∀ᶠ x : ℕ in atTop, target < saving x)
    (hMass : ∀ᶠ x : ℕ in atTop, 0 ≤ mass x) :
    ∀ᶠ x : ℕ in atTop, quantity x ≤ (coefficient - target) * mass x := by
  filter_upwards [hMiddle, hSaving, hMass] with x hMiddle hSaving hMass
  exact hMiddle.trans
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hSaving.le coefficient) hMass)

private theorem hybrid_normalized_mass_eventually_nonneg (I : ℝ) (hI : 0 ≤ I) :
    ∀ᶠ x : ℕ in atTop, 0 ≤ I * (x : ℝ) * Real.log (x : ℝ) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with x hx
  have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx
  exact mul_nonneg (mul_nonneg hI (Nat.cast_nonneg _)) (Real.log_nonneg hxR)

theorem hybrid_middle_prime_band_of_uniform_typeI_typeII_and_grid_saving (w : 𝓢(ℝ, ℂ))
    (hw : ∀ t, (w t).im = 0 ∧ 0 ≤ (w t).re)
    (hSupport : Function.support (w : ℝ → ℂ) ⊆ Set.Ioc 1 2)
    (hI : 0 < ∫ t, (w t).re) {r ν d η : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2)
    (hν : 0 < ν) (hν' : ν ≤ 1 / (10 : ℝ) ^ 20) (hd : 0 < d) (hη : 0 < η)
    (e : ℝ → ℝ) (he : Tendsto e atTop (nhds 0))
    (hTypeI : ∀ᶠ x : ℕ in atTop, ∀ P : ℝ, (x : ℝ) ≤ P → P ≤ (x : ℝ) ^ (5 / 4 : ℝ) →
      smoothRootTypeIDiscrepancy w (x : ℝ) r P ((∫ t, (w t).re) * x)
        ⌊(x : ℝ) ^ (1 / 2 - ν)⌋₊ ≤ (x : ℝ) * e x)
    (hTypeII : ∀ᶠ x : ℝ in atTop,
      SixthBranchTypeII w x ((∫ t, (w t).re) * x) ν (x ^ (1 - d)))
    (hGrid : ∀ᶠ x : ℕ in atTop, ∀ i ∈ Finset.range 512, ∀ α ∈ Icc (left i) (right i),
      0 < chosenSaving i →
      let P := (x : ℝ) ^ α
      let W (k : ℕ) := observedTailPrimeWeight w x r P k / ((∫ t, (w t).re) * (x : ℝ))
      let Z := ⌊(x : ℝ) ^ recursiveLowerBand α ν⌋₊ + 1
      weightedRoughSum W ⌊2 * P⌋₊ 1 Z ≤
        (4 * α - gridUnit switchingGridScale (chosenSaving i)) * Real.log r +
          η / (2 * (((5 / 4 : ℝ) - 7 / 6 + 3) / Real.log r))) :
    ∀ᶠ x : ℕ in atTop,
      LpfBaselineAux.primeMass x (fun n => (w ((n : ℝ) / (x : ℝ))).re)
        (fun p => (x : ℝ) ^ (7 / 6 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ (x : ℝ) ^ (5 / 4 : ℝ)) ≤
      (29 / 72 - 5979 / 100000 + 3 * ν + η - 4 / 125) * ((∫ t, (w t).re) * (x : ℝ) * Real.log (x : ℝ)) := by
  exact hybrid_fixed_saving_eventually
    (fun x => LpfBaselineAux.primeMass x (fun n => (w ((n : ℝ) / (x : ℝ))).re)
      (fun p => (x : ℝ) ^ (7 / 6 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ (x : ℝ) ^ (5 / 4 : ℝ)))
    (hybridEndpointBlockSaving r)
    (fun x => (∫ t, (w t).re) * (x : ℝ) * Real.log (x : ℝ))
    (29 / 72 - 5979 / 100000 + 3 * ν + η) (4 / 125)
    (hybrid_middle_prime_band_of_uniform_typeI_typeII_and_grid
      w hw hSupport hI hr hr₂ hν hν' hd hη e he hTypeI hTypeII hGrid)
    (hybrid_endpoint_block_saving_eventually_lower hr)
    (hybrid_normalized_mass_eventually_nonneg (∫ t, (w t).re) hI.le)

theorem refined_middle_band_upper : RefinedMiddleBandUpper := by
  intro w hw hSupp hI
  let r : ℝ := 5 / 4
  let ν : ℝ := 1 / 10 ^ 20
  let η : ℝ := 1 / 1000000
  let d : ℝ := ν / 16
  let K : ℝ := ((5 / 4 : ℝ) - 7 / 6 + 3) / Real.log r
  let eG : ℝ := η / (2 * K)
  have hr : 1 < r := by norm_num [r]
  have hr₂ : r ^ 2 ≤ 2 := by norm_num [r]
  have hν : 0 < ν := by norm_num [ν]
  have hν' : ν ≤ 1 / (10 : ℝ) ^ 20 := le_rfl
  have hνs : ν ≤ 1 / 1000 := by norm_num [ν]
  have hνg : 4 * ν ≤ gridUnit switchingGridScale 1 := by
    norm_num [ν, gridUnit, switchingGridScale]
  have hd : 0 < d := by dsimp only [d]; positivity
  have hη : 0 < η := by norm_num [η]
  have hK : 0 < K := div_pos (by norm_num) (Real.log_pos hr)
  have heG : 0 < eG := div_pos hη (mul_pos (by norm_num) hK)
  have hSupp' : Function.support (w : ℝ → ℂ) ⊆ Ioc 1 2 := by
    intro t ht
    exact Ioo_subset_Ioc_self (by
      by_contra h
      exact ht (hSupp t h))
  obtain ⟨hTypeI, hTypeII⟩ := mps_uniform_analytic_power hr hr₂ hν
    (hνs.trans (by norm_num)) w (fun t => (hw t).1)
    (hSupp'.trans Ioc_subset_Icc_self)
  have hTypeI' : ∀ᶠ x : ℝ in atTop, ∀ α ∈ Icc (1 : ℝ) (5 / 4),
      smoothRootTypeIDiscrepancy w x r (x ^ α) ((∫ t, (w t).re) * x)
        ⌊x ^ (1 / 2 - ν)⌋₊ ≤ x ^ (1 - d) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hTypeI] with x hx hT
    intro α hα
    apply hT (x ^ α)
    · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx hα.1
    · exact Real.rpow_le_rpow_of_exponent_le hx (hα.2.trans (by norm_num))
  have hGrid := hybrid_observed_windows_saving w (fun t => (hw t).2.1)
    hSupp' hr hr₂ hd hν hνs hνg heG hI hTypeI' hTypeII
  have hTypeINat : ∀ᶠ x : ℕ in atTop, ∀ P : ℝ,
      (x : ℝ) ≤ P → P ≤ (x : ℝ) ^ (5 / 4 : ℝ) →
      smoothRootTypeIDiscrepancy w x r P ((∫ t, (w t).re) * x)
        ⌊(x : ℝ) ^ (1 / 2 - ν)⌋₊ ≤ (x : ℝ) * (x : ℝ) ^ (-d) := by
    filter_upwards [eventually_gt_atTop (1 : ℕ),
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hTypeI] with x hx hT
    intro P hP hUP
    have hx₁ : (1 : ℝ) < x := by exact_mod_cast hx
    exact (hT P hP (hUP.trans
      (Real.rpow_le_rpow_of_exponent_le hx₁.le (by norm_num)))).trans_eq (by
        rw [show 1 - ν / 16 = 1 + (-d) by dsimp only [d]; ring,
          Real.rpow_add (zero_lt_one.trans hx₁), Real.rpow_one])
  have hSix : ∀ᶠ x : ℝ in atTop,
      SixthBranchTypeII w x ((∫ t, (w t).re) * x) ν (x ^ (1 - d)) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), hTypeII] with x hx hT
    exact sixth_branch_typeII_of_common_source w hx hν.le
      (hνs.trans (by norm_num)) hT
  have hMiddle := hybrid_middle_prime_band_of_uniform_typeI_typeII_and_grid_saving
    w (fun t => ⟨(hw t).1, (hw t).2.1⟩) hSupp' hI hr hr₂ hν hν'
    hd hη (fun x : ℝ => x ^ (-d)) (tendsto_rpow_neg_atTop hd)
    hTypeINat hSix hGrid
  filter_upwards [hMiddle, eventually_ge_atTop (1 : ℕ)] with x hB hx
  have hM : 0 ≤ (∫ t, (w t).re) * (x : ℝ) * Real.log (x : ℝ) :=
    mul_nonneg (mul_nonneg hI.le (Nat.cast_nonneg _))
      (Real.log_nonneg (by exact_mod_cast hx : (1 : ℝ) ≤ x))
  apply hB.trans
  apply mul_le_mul_of_nonneg_right _ hM
  have hError : 3 * ν + η ≤ (1 : ℝ) / 300000 := by norm_num [ν, η]
  linarith only [hError]

end

end DyadicRefinement

end

section

noncomputable section

namespace DyadicRefinement

open Filter
open Conjectures.QuadraticPrimes

private theorem fixed_cutoff_of_pow_le {x p : ℕ}
    (h : p ^ 10000 ≤ x ^ 13231) :
    (p : ℝ) ≤ (x : ℝ) ^ (13231 / 10000 : ℝ) := by
  have hreal : (p : ℝ) ^ 10000 ≤ (x : ℝ) ^ 13231 := by
    exact_mod_cast h
  have hpow : ((x : ℝ) ^ (13231 / 10000 : ℝ)) ^ (10000 : ℕ) =
      (x : ℝ) ^ (13231 : ℕ) := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg x)]
    norm_num [Real.rpow_natCast]
  exact le_of_pow_le_pow_left₀ (by norm_num : (10000 : ℕ) ≠ 0)
    (Real.rpow_nonneg (Nat.cast_nonneg x) _) (hreal.trans_eq hpow.symm)

private theorem log_factorization_split (x n : ℕ) :
    Real.log ((n : ℝ) ^ 2 + 1) =
      ((n ^ 2 + 1).primeFactors.filter (fun p => p ≤ x)).sum
        (fun p => ((n ^ 2 + 1).factorization p : ℝ) * Real.log (p : ℝ)) +
      ((n ^ 2 + 1).primeFactors.filter (fun p => x < p)).sum
        (fun p => ((n ^ 2 + 1).factorization p : ℝ) * Real.log (p : ℝ)) := by
  classical
  have hfac := Real.log_nat_eq_sum_factorization (n ^ 2 + 1)
  simp only [Finsupp.sum, Nat.support_factorization,
    Nat.cast_add, Nat.cast_pow, Nat.cast_one] at hfac
  rw [hfac]
  symm
  simpa only [not_le] using
    (Finset.sum_filter_add_sum_filter_not (n ^ 2 + 1).primeFactors
      (fun p => p ≤ x)
      (fun p => ((n ^ 2 + 1).factorization p : ℝ) * Real.log (p : ℝ)))

theorem endpoint_of_fixed_upper
    (hfixed : ∀ᶠ x : ℕ in atTop,
      LpfBaselineAux.primeMass x (fun _ => 1)
        (fun p => (p : ℝ) ≤ (x : ℝ) ^ (13231 / 10000 : ℝ)) ≤
        (1 - 1 / 50000 : ℝ) * (x : ℝ) * Real.log (x : ℝ)) :
    ∀ X : ℕ, ∃ x n p : ℕ,
      X < x ∧ x ≤ n ∧ n ≤ 2 * x ∧ Nat.Prime p ∧ p ∣ n ^ 2 + 1 ∧
        x ^ 13231 < p ^ 10000 := by
  classical
  intro X
  obtain ⟨F, hF⟩ := Filter.eventually_atTop.mp hfixed
  obtain ⟨S, hS⟩ := SmallPrimeMass (1 / 400000 : ℝ) (by norm_num)
  let x : ℕ := max (max F S) (max 1600000 (X + 1))
  have hFx : F ≤ x := (le_max_left F S).trans (le_max_left _ _)
  have hSx : S ≤ x := (le_max_right F S).trans (le_max_left _ _)
  have hxlarge : 1600000 ≤ x :=
    (le_max_left 1600000 (X + 1)).trans (le_max_right _ _)
  have hXx : X < x := by
    have h : X + 1 ≤ x :=
      (le_max_right 1600000 (X + 1)).trans (le_max_right _ _)
    omega
  have hx3 : 3 ≤ x := by omega
  have hx1 : 1 ≤ x := by omega
  have hsharp := hF x hFx
  have hsmall := hS x hSx
  suffices ∃ n p : ℕ, x ≤ n ∧ n ≤ 2 * x ∧ Nat.Prime p ∧
      p ∣ n ^ 2 + 1 ∧ x ^ 13231 < p ^ 10000 by
    obtain ⟨n, p, hxn, hnx, hp, hdvd, hpow⟩ := this
    exact ⟨x, n, p, hXx, hxn, hnx, hp, hdvd, hpow⟩
  by_contra hnone
  have hpow (n p : ℕ) (hn : n ∈ Finset.Ioc x (2 * x))
      (hp : p ∈ (n ^ 2 + 1).primeFactors) : p ^ 10000 ≤ x ^ 13231 := by
    apply le_of_not_gt
    intro hgt
    obtain ⟨hpp, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
    exact hnone ⟨n, p, (Finset.mem_Ioc.mp hn).1.le,
      (Finset.mem_Ioc.mp hn).2, hpp, hdvd, hgt⟩
  let weighted (n p : ℕ) : ℝ :=
    ((n ^ 2 + 1).factorization p : ℝ) * Real.log (p : ℝ)
  let small (n : ℕ) : ℝ :=
    ((n ^ 2 + 1).primeFactors.filter (fun p => p ≤ x)).sum (weighted n)
  let large (n : ℕ) : ℝ :=
    ((n ^ 2 + 1).primeFactors.filter (fun p => x < p)).sum (weighted n)
  change (∑ n ∈ Finset.Ioc x (2 * x), small n) ≤
    (1 + 1 / 400000 : ℝ) * (x : ℝ) * Real.log (x : ℝ) at hsmall
  have hcut_sets (n : ℕ) (hn : n ∈ Finset.Ioc x (2 * x)) :
      (n ^ 2 + 1).primeFactors.filter (fun p => x < p) =
        (n ^ 2 + 1).primeFactors.filter
          (fun p => x < p ∧ p ^ 10000 ≤ x ^ 13231) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp, hpx⟩
      exact ⟨hp, hpx, hpow n p hn hp⟩
    · rintro ⟨hp, hpx, _⟩
      exact ⟨hp, hpx⟩
  have hweighted := MiddlePrimeSavingAux.weighted_cut_le_fixed_add_repeat hx1
    (fun (_ : ℕ) (p : ℕ) => p ^ 10000 ≤ x ^ 13231)
    (fun p => (p : ℝ) ≤ (x : ℝ) ^ (13231 / 10000 : ℝ))
    (fun _ _ _ hp => fixed_cutoff_of_pow_le hp)
  have hlarge : (∑ n ∈ Finset.Ioc x (2 * x), large n) ≤
      LpfBaselineAux.primeMass x (fun _ => 1)
        (fun p => (p : ℝ) ≤ (x : ℝ) ^ (13231 / 10000 : ℝ)) +
        Real.log (((2 * x) ^ 2 + 1 : ℕ) : ℝ) := by
    calc
      (∑ n ∈ Finset.Ioc x (2 * x), large n) =
          ∑ n ∈ Finset.Ioc x (2 * x),
            ((n ^ 2 + 1).primeFactors.filter
              (fun p => x < p ∧ p ^ 10000 ≤ x ^ 13231)).sum (weighted n) := by
        apply Finset.sum_congr rfl
        intro n hn
        dsimp only [large]
        rw [hcut_sets n hn]
      _ ≤ _ := hweighted
  have htotal_split :
      (∑ n ∈ Finset.Ioc x (2 * x), Real.log ((n : ℝ) ^ 2 + 1)) =
        (∑ n ∈ Finset.Ioc x (2 * x), small n) +
          ∑ n ∈ Finset.Ioc x (2 * x), large n := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    exact log_factorization_split x n
  have hrepeat := MiddlePrimeSavingAux.repeat_log_bound hx3
  have hxreal : (1600000 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hxlarge
  have hlog : 0 ≤ Real.log (x : ℝ) := Real.log_natCast_nonneg x
  have hcost : 4 * Real.log (x : ℝ) ≤
      (1 / 400000 : ℝ) * (x : ℝ) * Real.log (x : ℝ) := by
    have hc : (4 : ℝ) ≤ (1 / 400000 : ℝ) * (x : ℝ) := by
      nlinarith only [hxreal]
    exact mul_le_mul_of_nonneg_right hc hlog
  have hmass : 0 ≤ (x : ℝ) * Real.log (x : ℝ) :=
    mul_nonneg (Nat.cast_nonneg x) hlog
  have hlarge_final : (∑ n ∈ Finset.Ioc x (2 * x), large n) ≤
      ((1 - 1 / 50000 : ℝ) + 1 / 400000) * (x : ℝ) * Real.log (x : ℝ) := by
    calc
      _ ≤ LpfBaselineAux.primeMass x (fun _ => 1)
          (fun p => (p : ℝ) ≤ (x : ℝ) ^ (13231 / 10000 : ℝ)) +
            Real.log (((2 * x) ^ 2 + 1 : ℕ) : ℝ) := hlarge
      _ ≤ (1 - 1 / 50000 : ℝ) * (x : ℝ) * Real.log (x : ℝ) +
          (1 / 400000 : ℝ) * (x : ℝ) * Real.log (x : ℝ) :=
        by exact add_le_add hsharp (hrepeat.trans hcost)
      _ = _ := by ring
  have htotal_upper :
      (∑ n ∈ Finset.Ioc x (2 * x), Real.log ((n : ℝ) ^ 2 + 1)) ≤
        2 * (x : ℝ) * Real.log (x : ℝ) := by
    rw [htotal_split]
    calc
      _ ≤ (1 + 1 / 400000 : ℝ) * (x : ℝ) * Real.log (x : ℝ) +
          ((1 - 1 / 50000 : ℝ) + 1 / 400000) * (x : ℝ) * Real.log (x : ℝ) :=
        by exact add_le_add hsmall hlarge_final
      _ ≤ _ := by
        have hcoeff : (1 + 1 / 400000 : ℝ) +
            ((1 - 1 / 50000 : ℝ) + 1 / 400000) ≤ 2 := by norm_num
        simpa only [add_mul, mul_assoc] using
          mul_le_mul_of_nonneg_right hcoeff hmass
  exact (not_lt_of_ge htotal_upper) (TotalMassLower x (by omega : 2 ≤ x))

end DyadicRefinement

end

end

section

theorem Conjectures.QuadraticPrimes.DyadicPrimeDivisor :
    (∀ X : ℕ, ∃ x n p : ℕ, X < x ∧ x ≤ n ∧ n ≤ 2 * x ∧ Nat.Prime p ∧
      p ∣ n ^ 2 + 1 ∧ x ^ 13231 < p ^ 10000) := by
  exact DyadicRefinement.endpoint_of_fixed_upper
    (DyadicRefinement.fixed_upper_of_refined_middle
      DyadicRefinement.refined_middle_band_upper)

end
