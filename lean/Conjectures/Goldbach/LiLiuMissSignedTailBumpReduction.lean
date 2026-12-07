import Mathlib
import Conjectures.Goldbach.LiLiuHypothesisSRefutation

open scoped BigOperators ComplexConjugate Topology ContDiff ComplexInnerProductSpace
open MeasureTheory Set

namespace LiLiuBumpRedAux

private noncomputable def rhoAux (u : ℝ) : ℝ :=
  if 0 < u ∧ u < 1 then Real.exp (-1 / (u * (1 - u))) else 0

private lemma rhoAux_eq_glue (u : ℝ) :
    rhoAux u = expNegInvGlue u * expNegInvGlue (1 - u) := by
  unfold rhoAux
  by_cases hu : 0 < u ∧ u < 1
  · rw [ite_eq_left hu]
    have h1 : expNegInvGlue u = Real.exp (-u⁻¹) := by
      rw [expNegInvGlue, ite_eq_right (not_le.mpr hu.1)]
    have h2 : expNegInvGlue (1 - u) = Real.exp (-(1 - u)⁻¹) := by
      rw [expNegInvGlue, ite_eq_right (not_le.mpr (by linarith [hu.2]))]
    rw [h1, h2, ← Real.exp_add]
    congr 1
    have hu0 : u ≠ 0 := hu.1.ne'
    have hu1 : 1 - u ≠ 0 := by linarith [hu.2]
    field_simp
    ring
  · rw [ite_eq_right hu]
    by_cases h0 : u ≤ 0
    · rw [expNegInvGlue.zero_of_nonpos h0, zero_mul]
    · have h1 : 1 - u ≤ 0 := by
        have hpos : 0 < u := lt_of_not_ge h0
        have hge : 1 ≤ u := not_lt.mp (fun hlt => hu ⟨hpos, hlt⟩)
        linarith
      rw [expNegInvGlue.zero_of_nonpos h1, mul_zero]

private lemma rhoAux_contDiff : ContDiff ℝ ∞ rhoAux := by
  have heq : rhoAux = fun u => expNegInvGlue u * expNegInvGlue (1 - u) :=
    funext rhoAux_eq_glue
  rw [heq]
  exact expNegInvGlue.contDiff.mul
    (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

private lemma rhoAux_support : Function.support rhoAux ⊆ Ioo (0 : ℝ) 1 := by
  intro u hu
  by_contra h
  have h' : ¬(0 < u ∧ u < 1) := h
  exact hu (by unfold rhoAux; rw [ite_eq_right h'])

private lemma rhoAux_sq_integrable : Integrable (fun u : ℝ => rhoAux u ^ 2) := by
  have hcont : Continuous (fun u : ℝ => rhoAux u ^ 2) := rhoAux_contDiff.continuous.pow 2
  have hsupp : HasCompactSupport (fun u : ℝ => rhoAux u ^ 2) := by
    apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    intro u hu
    have h0 : rhoAux u ≠ 0 := by intro hz; exact hu (by simp [hz])
    exact Ioo_subset_Icc_self (rhoAux_support h0)
  exact hcont.integrable_of_hasCompactSupport hsupp

private lemma rhoAux_mass_pos : 0 < ∫ u : ℝ, rhoAux u ^ 2 := by
  have hcont : Continuous (fun u : ℝ => rhoAux u ^ 2) := rhoAux_contDiff.continuous.pow 2
  have hsupp : HasCompactSupport (fun u : ℝ => rhoAux u ^ 2) := by
    apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    intro u hu
    have h0 : rhoAux u ≠ 0 := by intro hz; exact hu (by simp [hz])
    exact Ioo_subset_Icc_self (rhoAux_support h0)
  have hne : rhoAux (1 / 2) ^ 2 ≠ 0 := by
    have hr : rhoAux (1 / 2) = Real.exp (-1 / ((1 / 2 : ℝ) * (1 - 1 / 2))) := by
      unfold rhoAux; rw [ite_eq_left (by norm_num)]
    rw [hr]
    positivity
  exact hcont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hsupp (fun _ => sq_nonneg _) hne

private noncomputable def massAux : ℝ := ∫ u : ℝ, rhoAux u ^ 2

private noncomputable def bumpAux (l : ℕ) (i : Fin (2 * l)) (u : ℝ) : ℝ :=
  let w : ℝ := 1 / (16 * (l : ℝ))
  let a : ℝ := 3 / 8 + (i.val : ℝ) * w
  (rhoAux ((u - a) / w) + rhoAux ((1 - u - a) / w)) / Real.sqrt (2 * w * massAux)

private lemma bumpAux_symm (l : ℕ) (i : Fin (2 * l)) (u : ℝ) :
    bumpAux l i (1 - u) = bumpAux l i u := by
  unfold bumpAux
  dsimp only
  rw [show 1 - (1 - u) - (3 / 8 + (i.val : ℝ) * (1 / (16 * (l : ℝ)))) =
    u - (3 / 8 + (i.val : ℝ) * (1 / (16 * (l : ℝ)))) by ring, add_comm]

private lemma bumpAux_lobes_disjoint {l : ℕ} (hl : 1 ≤ l) (i : Fin (2 * l)) (u : ℝ) :
    let w : ℝ := 1 / (16 * (l : ℝ))
    let a : ℝ := 3 / 8 + (i.val : ℝ) * w
    rhoAux ((u - a) / w) * rhoAux ((1 - u - a) / w) = 0 := by
  intro w a
  have hlpos : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hwpos : 0 < w := by dsimp [w]; positivity
  have hi_le : ((i.val : ℝ) + 1) ≤ 2 * (l : ℝ) := by
    exact_mod_cast (show i.val + 1 ≤ 2 * l by omega)
  have haw : a + w ≤ 1 / 2 := by
    dsimp [a, w]
    have hmul : ((i.val : ℝ) + 1) / (16 * (l : ℝ)) ≤ 1 / 8 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have heq : (i.val : ℝ) * (1 / (16 * (l : ℝ))) + 1 / (16 * (l : ℝ)) =
        ((i.val : ℝ) + 1) / (16 * (l : ℝ)) := by ring
    linarith
  by_contra hne
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hne
  have hs1 := rhoAux_support h1
  have hs2 := rhoAux_support h2
  have hu1 : u < a + w := by
    have := (div_lt_iff₀ hwpos).mp hs1.2
    linarith
  have hu2 : 1 - a - w < u := by
    have := (div_lt_iff₀ hwpos).mp hs2.2
    linarith
  linarith

private noncomputable def bumpAux_weight {l : ℕ} (hl : 1 ≤ l) (i : Fin (2 * l)) :
    ConditionalGoldbach.FiniteModelWeight (bumpAux l i) := by
  have hlpos : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  let w : ℝ := 1 / (16 * (l : ℝ))
  let a : ℝ := 3 / 8 + (i.val : ℝ) * w
  have hwpos : 0 < w := by dsimp [w]; positivity
  have ha_ge : 3 / 8 ≤ a := by
    dsimp [a]
    have : 0 ≤ (i.val : ℝ) * w := mul_nonneg (Nat.cast_nonneg _) hwpos.le
    linarith
  have hi_le : ((i.val : ℝ) + 1) ≤ 2 * (l : ℝ) := by
    exact_mod_cast (show i.val + 1 ≤ 2 * l by omega)
  have haw : a + w ≤ 1 / 2 := by
    dsimp [a, w]
    have hmul : ((i.val : ℝ) + 1) / (16 * (l : ℝ)) ≤ 1 / 8 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have heq : (i.val : ℝ) * (1 / (16 * (l : ℝ))) + 1 / (16 * (l : ℝ)) =
        ((i.val : ℝ) + 1) / (16 * (l : ℝ)) := by ring
    linarith
  refine ⟨?_, 3 / 8, 5 / 8, by norm_num, by norm_num, by norm_num, ?_⟩
  · have hc1 : ContDiff ℝ 6 (fun u : ℝ => rhoAux ((u - a) / w)) :=
      (rhoAux_contDiff.of_le (by norm_num)).comp ((contDiff_id.sub contDiff_const).div_const w)
    have hc2 : ContDiff ℝ 6 (fun u : ℝ => rhoAux ((1 - u - a) / w)) :=
      (rhoAux_contDiff.of_le (by norm_num)).comp
        (((contDiff_const.sub contDiff_id).sub contDiff_const).div_const w)
    exact (hc1.add hc2).div_const _
  · intro u hu
    have hsum : rhoAux ((u - a) / w) + rhoAux ((1 - u - a) / w) ≠ 0 := by
      intro hz
      exact hu (by unfold bumpAux; dsimp only; rw [hz, zero_div])
    by_cases h1 : rhoAux ((u - a) / w) ≠ 0
    · have hs := rhoAux_support h1
      have hlo : a < u := by
        have := (lt_div_iff₀ hwpos).mp hs.1; linarith
      have hhi : u < a + w := by
        have := (div_lt_iff₀ hwpos).mp hs.2; linarith
      exact ⟨by linarith, by linarith⟩
    · push Not at h1
      have h2 : rhoAux ((1 - u - a) / w) ≠ 0 := by
        intro h2z; exact hsum (by rw [h1, h2z, add_zero])
      have hs := rhoAux_support h2
      have hlo : 1 - a - w < u := by
        have := (div_lt_iff₀ hwpos).mp hs.2; linarith
      have hhi : u < 1 - a := by
        have := (lt_div_iff₀ hwpos).mp hs.1; linarith
      exact ⟨by linarith, by linarith⟩

private lemma bumpAux_l2_norm {l : ℕ} (hl : 1 ≤ l) (i : Fin (2 * l)) :
    ∫ u : ℝ, bumpAux l i u ^ 2 = 1 := by
  have hlpos : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  let w : ℝ := 1 / (16 * (l : ℝ))
  let a : ℝ := 3 / 8 + (i.val : ℝ) * w
  have hwpos : 0 < w := by dsimp [w]; positivity
  have hmpos : 0 < massAux := rhoAux_mass_pos
  have hden_pos : 0 < 2 * w * massAux := by positivity
  have hpoint : ∀ u : ℝ, bumpAux l i u ^ 2 =
      (rhoAux ((u - a) / w) ^ 2 + rhoAux ((1 - u - a) / w) ^ 2) / (2 * w * massAux) := by
    intro u
    unfold bumpAux
    dsimp only
    rw [div_pow, Real.sq_sqrt hden_pos.le]
    congr 1
    have hdisj := bumpAux_lobes_disjoint hl i u
    dsimp only [a, w] at hdisj ⊢
    nlinarith
  simp_rw [hpoint]
  rw [integral_div]
  have hI1 : ∫ u : ℝ, rhoAux ((u - a) / w) ^ 2 = w * massAux := by
    have hshift : (∫ u : ℝ, rhoAux ((u - a) / w) ^ 2) = ∫ u : ℝ, rhoAux (u / w) ^ 2 := by
      simpa using integral_sub_right_eq_self (fun u : ℝ => rhoAux (u / w) ^ 2) a
    rw [hshift]
    have hscale := Measure.integral_comp_div (fun t : ℝ => rhoAux t ^ 2) w
    rw [hscale, abs_of_pos hwpos, smul_eq_mul]
    rfl
  have hI2 : ∫ u : ℝ, rhoAux ((1 - u - a) / w) ^ 2 = w * massAux := by
    have hrefl : (∫ u : ℝ, rhoAux ((1 - u - a) / w) ^ 2) =
        ∫ u : ℝ, rhoAux ((u - a) / w) ^ 2 := by
      simpa using integral_sub_left_eq_self (fun u : ℝ => rhoAux ((u - a) / w) ^ 2) volume (1 : ℝ)
    rw [hrefl, hI1]
  have hint1 : Integrable (fun u : ℝ => rhoAux ((u - a) / w) ^ 2) := by
    have h1 := rhoAux_sq_integrable.comp_div hwpos.ne'
    simpa [Function.comp_def] using h1.comp_sub_right a
  have hint2 : Integrable (fun u : ℝ => rhoAux ((1 - u - a) / w) ^ 2) := by
    simpa [Function.comp_def] using hint1.comp_sub_left (1 : ℝ)
  rw [integral_add hint1 hint2, hI1, hI2]
  field_simp
  ring

private lemma signedConvolution_bumpAux_tsum (N : ℕ) {l : ℕ} (hl : 1 ≤ l) (i : Fin (2 * l)) :
    (∑' j : ℕ, (ConditionalGoldbach.singularSeries ((j + 1) * N) : ℂ) *
      (ConditionalGoldbach.signedConvolution (bumpAux l i) (((j + 1 : ℕ) : ℝ) / (1 : ℕ)) : ℂ)) =
      -(GoldbachSpectral.singular N : ℂ) := by
  let f := bumpAux l i
  let sf : ConditionalGoldbach.FiniteModelWeight f := bumpAux_weight hl i
  have hdiff0 : ∀ j : ℕ, ConditionalGoldbach.differenceConvolution f (j + 1 : ℝ) = 0 := by
    intro j
    by_contra hne
    have hmem := ConditionalGoldbach.FiniteModel.differenceConvolution_support f sf hne
    have hup : sf.upper - sf.lower ≤ 1 / 4 := by
      change (5 / 8 : ℝ) - 3 / 8 ≤ 1 / 4; norm_num
    have hge : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    linarith [hmem.2]
  have hsum0 : ∀ j : ℕ, j ≠ 0 → ConditionalGoldbach.sumConvolution f (j + 1 : ℝ) = 0 := by
    intro j hj
    by_contra hne
    have hmem := ConditionalGoldbach.FiniteModel.sumConvolution_support f sf hne
    have hup : 2 * sf.upper = 5 / 4 := by change 2 * (5 / 8 : ℝ) = 5 / 4; norm_num
    have hge : (2 : ℝ) ≤ (j : ℝ) + 1 := by
      have : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
      linarith
    linarith [hmem.2]
  rw [tsum_eq_single 0]
  · simp only [Nat.zero_add, one_mul, Nat.cast_one, div_one]
    rw [GoldbachSpectral435.original_series]
    have hsc : ConditionalGoldbach.signedConvolution f 1 = -1 := by
      unfold ConditionalGoldbach.signedConvolution
      have hd0 : ConditionalGoldbach.differenceConvolution f 1 = 0 := by
        simpa using hdiff0 0
      rw [hd0, mul_zero, zero_sub]
      congr 1
      unfold ConditionalGoldbach.sumConvolution
      have hsym : ∀ u : ℝ, f u * f (1 - u) = f u ^ 2 := fun u => by
        dsimp only [f]
        rw [bumpAux_symm l i u, sq]
      simp_rw [hsym]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      · exact bumpAux_l2_norm hl i
      · intro u hu
        have hle : u ≤ 0 := by simpa only [mem_Ioi, not_lt] using hu
        rw [sf.eq_zero_of_nonpos hle, zero_pow (by decide : 2 ≠ 0)]
    rw [hsc]
    push_cast
    ring
  · intro j hj
    simp only [Nat.cast_add, Nat.cast_one, div_one]
    have hsc : ConditionalGoldbach.signedConvolution f ((j : ℝ) + 1) = 0 := by
      unfold ConditionalGoldbach.signedConvolution
      rw [hdiff0 j, hsum0 j hj]
      ring
    rw [hsc, Complex.ofReal_zero, mul_zero]

private lemma density_companion_aux {f : ℝ → ℝ} (hf : Differentiable ℝ f) {u : ℝ} (hu : 0 < u) :
    ConditionalGoldbach.derivativeWeight f u = Real.sqrt u * (f u / 2 - u * deriv f u) := by
  have de := (Real.hasDerivAt_sqrt hu.ne').mul (hf u).hasDerivAt
  have sq := Real.sq_sqrt hu.le
  unfold ConditionalGoldbach.derivativeWeight ConditionalGoldbach.companion
  have d : deriv (fun v => Real.sqrt v * f v) u =
      1 / (2 * Real.sqrt u) * f u + Real.sqrt u * deriv f u := de.deriv
  rw [d]
  field_simp
  nlinarith only [sq,
    show Real.sqrt u ^ 2 * f u = u * f u by rw [sq],
    show Real.sqrt u ^ 2 * u * deriv f u = u * u * deriv f u by rw [sq]]

private lemma testVector_riesz_aux (N : ℕ) [NeZero N] (hLarge : Real.exp 10 < (N : ℝ))
    (f : ℝ → ℝ) (sf : ConditionalGoldbach.FiniteModelWeight f) :
    let hm : 0 < 1 * N := by have := NeZero.pos N; omega
    let x := GoldbachSpectral435.testVector N (1 * N) hm f sf
    Filter.EventuallyEq (MeasureTheory.ae (ConditionalGoldbach.hardyMeasure (ConditionalGoldbach.alpha N) ConditionalGoldbach.beta))
      (fun τ : ℝ => x τ)
      (fun τ : ℝ =>
        let u := Real.exp (-τ) / (N : ℝ)
        (↑(Real.sqrt u * (f u / 2 - u * deriv f u) /
          (Real.sqrt (2 * Real.pi) * ConditionalGoldbach.hardyWeight (ConditionalGoldbach.alpha N) ConditionalGoldbach.beta τ)) : ℂ)) := by
  intro hm x
  have hlog : (10 : ℝ) < Real.log (N : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos 10) hLarge
    rwa [Real.log_exp] at this
  have hσ_lo : ConditionalGoldbach.alpha N < (1 / 9 : ℝ) := by
    unfold ConditionalGoldbach.alpha
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hab : (1 / 9 : ℝ) ∈ Ioo (ConditionalGoldbach.alpha N) ConditionalGoldbach.beta :=
    ⟨hσ_lo, by unfold ConditionalGoldbach.beta; norm_num⟩
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  let g : ℝ → ℝ := fun τ => c * ConditionalGoldbach.mellinD (ConditionalGoldbach.companion f)
    (Real.exp (-τ) / ((1 * N : ℕ) : ℝ))
  have cf : ContDiff ℝ 3 (ConditionalGoldbach.companion f) :=
    (ConditionalGoldbach.FiniteModel.companion_contDiff sf).of_le (by norm_num)
  have hsupp := ConditionalGoldbach.FiniteModel.companion_support_subset sf
  have cg : Continuous g := by
    apply Continuous.const_mul
    apply (ConditionalGoldbach.mellinD_contDiff_finite 2 cf).continuous.comp
    fun_prop
  have gs : HasCompactSupport g :=
    (ConditionalGoldbach.finite_derivativeDensity_hasCompactSupport (1 * N) hm _ _ _
      sf.lower_pos hsupp).mul_left
  let v := ConditionalGoldbach.weightedTestVector (ConditionalGoldbach.alpha N) ConditionalGoldbach.beta g cg gs
  have hsame : x = v := by
    apply ext_inner_right ℂ
    intro ψ
    change ConditionalGoldbach.paperInner ψ x = ConditionalGoldbach.paperInner ψ v
    rw [← GoldbachSpectral435.testVector_rep N (1 * N) hm f sf (1 / 9) (by norm_num) hab ψ]
    rw [ConditionalGoldbach.finiteFunctionalValue_density (1 * N) hm _ cf _ _ hsupp (1 / 9) (by norm_num) hab]
    dsimp only [v]
    rw [ConditionalGoldbach.weightedTestVector_pairing]
    dsimp [g, c]
    push_cast
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with τ
    ring
  rw [hsame]
  have hcoe := (ConditionalGoldbach.weighted_test_memLp (ConditionalGoldbach.alpha N) ConditionalGoldbach.beta g cg gs).coeFn_toLp
  filter_upwards [hcoe] with τ hτ
  dsimp only [v, ConditionalGoldbach.weightedTestVector]
  rw [hτ]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hu : 0 < Real.exp (-τ) / (N : ℝ) := div_pos (Real.exp_pos _) hNpos
  have hdiff : Differentiable ℝ f := sf.smooth.differentiable (by norm_num)
  congr 1
  dsimp only [g, c]
  simp only [one_mul]
  change (Real.sqrt (2 * Real.pi))⁻¹ * ConditionalGoldbach.derivativeWeight f (Real.exp (-τ) / (N : ℝ)) /
      ConditionalGoldbach.hardyWeight (ConditionalGoldbach.alpha N) ConditionalGoldbach.beta τ = _
  rw [density_companion_aux hdiff hu]
  ring

private lemma projected_sub_diag_eq_neg_bump (N : ℕ) [NeZero N] (hEven : Even N) (hN4 : 4 ≤ N)
    {l : ℕ} (hl : 1 ≤ l) (i : Fin (2 * l)) :
    let f := bumpAux l i
    let sf := bumpAux_weight hl i
    let M := 1 * N
    ((2 / (N.totient : ℂ)) * ∑ χ ∈ ConditionalGoldbach.oddCharacters N,
      GoldbachSpectral435.characterSample χ M (ConditionalGoldbach.companion f) *
      GoldbachSpectral435.characterSample (star χ) M (ConditionalGoldbach.companion f)) -
    (∑' j : ℕ, GoldbachSpectral435.diagCoeff N j *
      (ConditionalGoldbach.companion f ((j + 1 : ℕ) / (M : ℝ)) : ℂ) ^ 2) =
    -(((∑ m ∈ Finset.range N,
      if Nat.Coprime m N then
        ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (N - m) *
          f ((m : ℝ) / N) ^ 2
      else 0) / (N : ℝ) : ℝ) : ℂ) := by
  intro f sf M
  have hNpos : 0 < N := NeZero.pos N
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hM : M = N := one_mul N
  simp only [hM]
  rw [GoldbachSpectral435.gram_projected N N hEven hN4 hNpos f f sf sf]
  let A : ℕ → ℂ := fun n => (GoldbachSpectral435.sampleValue N n f : ℂ)
  have hA0 : A 0 = 0 := by
    simp [A, GoldbachSpectral435.sampleValue, ConditionalGoldbach.mangoldt]
  have hinner : ∀ m ∈ Finset.range N,
      (∑ n ∈ Finset.range N, A m * A n * GoldbachSpectral435.selectOdd N n m) =
        (if m.Coprime N then A m ^ 2 else 0) -
        (if m.Coprime N then A m * A (N - m) else 0) := by
    intro m hm
    have hm_lt : m < N := Finset.mem_range.mp hm
    by_cases hm0 : m = 0
    · subst m
      simp [hA0]
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      have hterm : ∀ n ∈ Finset.range N,
          A m * A n * GoldbachSpectral435.selectOdd N n m =
            if m.Coprime N then
              (if n = m then A m * A n else 0) - (if n = N - m then A m * A n else 0)
            else 0 := by
        intro n hn
        have hn_lt : n < N := Finset.mem_range.mp hn
        by_cases hn0 : n = 0
        · subst n
          have hnm1 : (0 : ℕ) ≠ m := Ne.symm hm0
          have hnm2 : (0 : ℕ) ≠ N - m := by omega
          simp [hA0, hnm1, hnm2]
        · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
          unfold GoldbachSpectral435.selectOdd
          rw [ConditionalGoldbach.lemma_3_1_odd_orthogonality N hEven hN4 n m]
          have heq1 : ((n : ZMod N) = (m : ZMod N)) ↔ n = m := by
            rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hn_lt, Nat.mod_eq_of_lt hm_lt]
          have heq2 : ((n : ZMod N) = -(m : ZMod N)) ↔ n = N - m := by
            rw [← add_eq_zero_iff_eq_neg, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
            constructor
            · rintro ⟨q, hq⟩
              have hq1 : q = 1 := by
                by_contra hne
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · have : q = 0 := by omega
                  subst q; simp at hq; omega
                · have : 2 ≤ q := by omega
                  have := Nat.mul_le_mul_left N this
                  omega
              subst q; omega
            · intro h
              exact ⟨1, by omega⟩
          simp only [heq1, heq2, Nat.coprime_mul_iff_left]
          by_cases hmc : m.Coprime N
          · rw [ite_eq_left hmc]
            by_cases hnc : n.Coprime N
            · rw [ite_eq_left ⟨hnc, hmc⟩]
              split_ifs <;> ring
            · rw [ite_eq_right (fun h => hnc h.1), mul_zero]
              have hne1 : n ≠ m := fun h => hnc (h ▸ hmc)
              have hne2 : n ≠ N - m := fun h =>
                hnc (h ▸ (Nat.coprime_self_sub_left hm_lt.le).mpr hmc)
              simp [hne1, hne2]
          · rw [ite_eq_right hmc, ite_eq_right (fun h => hmc h.2), mul_zero]
      rw [Finset.sum_congr rfl hterm]
      by_cases hmc : m.Coprime N
      · simp only [ite_eq_left hmc, Finset.sum_sub_distrib, Finset.sum_ite_eq',
          Finset.mem_range.mpr hm_lt, Finset.mem_range.mpr (show N - m < N by omega), ite_true, sq]
      · simp [hmc]
  have hproj : GoldbachSpectral435.projected N N A A =
      (∑ m ∈ Finset.range N, if m.Coprime N then A m ^ 2 else 0) -
      (∑ m ∈ Finset.range N, if m.Coprime N then A m * A (N - m) else 0) := by
    unfold GoldbachSpectral435.projected
    rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib]
  have hdiag : (∑' j : ℕ, GoldbachSpectral435.diagCoeff N j *
      (ConditionalGoldbach.companion f ((j + 1 : ℕ) / (N : ℝ)) : ℂ) ^ 2) =
      ∑ m ∈ Finset.range N, if m.Coprime N then A m ^ 2 else 0 := by
    have htsum : (∑' j : ℕ, GoldbachSpectral435.diagCoeff N j *
        (ConditionalGoldbach.companion f ((j + 1 : ℕ) / (N : ℝ)) : ℂ) ^ 2) =
        ∑ j ∈ Finset.range (N - 1), GoldbachSpectral435.diagCoeff N j *
          (ConditionalGoldbach.companion f ((j + 1 : ℕ) / (N : ℝ)) : ℂ) ^ 2 := by
      apply tsum_eq_sum
      intro j hj
      have hge : N - 1 ≤ j := by simpa using hj
      have h1 : 1 ≤ ((j + 1 : ℕ) : ℝ) / (N : ℝ) :=
        (one_le_div hNreal).mpr (by exact_mod_cast (show N ≤ j + 1 by omega))
      have hfz : f (((j + 1 : ℕ) : ℝ) / (N : ℝ)) = 0 := by
        by_contra hne
        exact (not_lt_of_ge h1) (sf.mem_support_unit hne).2
      rw [ConditionalGoldbach.companion, hfz, mul_zero, Complex.ofReal_zero,
        zero_pow (by decide : 2 ≠ 0), mul_zero]
    rw [htsum]
    have hsplit : ∑ m ∈ Finset.range N, (if m.Coprime N then A m ^ 2 else 0) =
        (∑ j ∈ Finset.range (N - 1), if (j + 1).Coprime N then A (j + 1) ^ 2 else 0) +
          (if (0 : ℕ).Coprime N then A 0 ^ 2 else 0) := by
      have hN1 : N = (N - 1) + 1 := by omega
      nth_rw 1 [hN1]
      exact Finset.sum_range_succ' (fun m => if m.Coprime N then A m ^ 2 else 0) (N - 1)
    rw [hsplit]
    simp only [hA0, zero_pow (by decide : 2 ≠ 0), ite_self, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold GoldbachSpectral435.diagCoeff ConditionalGoldbach.companion
    by_cases hc : (j + 1).Coprime N
    · rw [ite_eq_left hc, ite_eq_left hc]
      have hjpos : (0 : ℝ) < (j + 1 : ℕ) := by positivity
      have hdivpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) / (N : ℝ) := div_pos hjpos hNreal
      have hsq : Real.sqrt (((j + 1 : ℕ) : ℝ) / (N : ℝ)) ^ 2 = ((j + 1 : ℕ) : ℝ) / (N : ℝ) :=
        Real.sq_sqrt hdivpos.le
      have hsqN : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNreal.le
      dsimp only [A, GoldbachSpectral435.sampleValue, ConditionalGoldbach.mangoldt]
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow]
      have hreal : (ArithmeticFunction.vonMangoldt (j + 1) ^ 2 / ((j + 1 : ℕ) : ℝ)) *
          (Real.sqrt (((j + 1 : ℕ) : ℝ) / (N : ℝ)) * f (((j + 1 : ℕ) : ℝ) / (N : ℝ))) ^ 2 =
          (ArithmeticFunction.vonMangoldt (j + 1) * f (((j + 1 : ℕ) : ℝ) / (N : ℝ)) / Real.sqrt (N : ℝ)) ^ 2 := by
        rw [mul_pow, hsq, div_pow, mul_pow, hsqN]
        field_simp [hjpos.ne', hNreal.ne']
      have hcplx := congrArg (fun r : ℝ => (r : ℂ)) hreal
      simpa [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow] using hcplx
    · simp [hc]
  have hoff : (∑ m ∈ Finset.range N, if m.Coprime N then A m * A (N - m) else 0) =
      (((∑ m ∈ Finset.range N,
        if Nat.Coprime m N then
          ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (N - m) *
            f ((m : ℝ) / N) ^ 2
        else 0) / (N : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_lt : m < N := Finset.mem_range.mp hm
    by_cases hc : m.Coprime N
    · rw [ite_eq_left hc, ite_eq_left hc]
      dsimp only [A, GoldbachSpectral435.sampleValue, ConditionalGoldbach.mangoldt]
      have hsym : f (((N - m : ℕ) : ℝ) / (N : ℝ)) = f ((m : ℝ) / (N : ℝ)) := by
        have hsub : ((N - m : ℕ) : ℝ) / (N : ℝ) = 1 - (m : ℝ) / (N : ℝ) := by
          rw [Nat.cast_sub hm_lt.le, sub_div, div_self hNreal.ne']
        dsimp only [f]
        rw [hsub, bumpAux_symm l i]
      rw [hsym, ← Complex.ofReal_mul, ← Complex.ofReal_div]
      congr 1
      have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNreal.le
      calc (ArithmeticFunction.vonMangoldt m * f ((m : ℝ) / (N : ℝ)) / Real.sqrt (N : ℝ)) *
            (ArithmeticFunction.vonMangoldt (N - m) * f ((m : ℝ) / (N : ℝ)) / Real.sqrt (N : ℝ))
          = (ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (N - m) *
              f ((m : ℝ) / (N : ℝ)) ^ 2) / (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
        _ = _ := by rw [hsqN]
    · simp [hc]
  rw [hproj, hdiag, hoff]
  ring

end LiLiuBumpRedAux


theorem Conjectures.Goldbach.LiLiuMissSignedTailBumpReduction : (by
  classical
  exact
    let alpha : ℕ → ℝ := fun N => 1 / Real.log N
    let beta : ℝ := 1 / 8
    let strip : ℕ → Set ℂ := fun N => {s | alpha N < s.re ∧ s.re < beta}
    let hardyWeight : ℕ → ℝ → ℝ := fun N τ =>
      Real.exp (2 * alpha N * τ) + Real.exp (2 * beta * τ)
    let measure : ℕ → MeasureTheory.Measure ℝ := fun N =>
      MeasureTheory.Measure.withDensity MeasureTheory.volume
        (fun τ => ENNReal.ofReal (hardyWeight N τ))
    let H : ℕ → Type := fun N => MeasureTheory.Lp ℂ 2 (measure N)
    let evalIntegrand : (N : ℕ) → H N → ℂ → ℝ → ℂ :=
      fun N v s τ => v τ * Complex.exp (s * τ)
    let eval : (N : ℕ) → H N → ℂ → ℂ := fun N v s =>
      (↑(Real.sqrt (2 * Real.pi)) : ℂ)⁻¹ * ∫ τ : ℝ, evalIntegrand N v s τ
    let twin : ℕ → ℝ := fun p =>
      if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
    let sigma : ℕ → ℝ := fun N => 2 * (∏' p : ℕ, twin p) *
      ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))
    let localGRH : ℕ → Prop := fun N =>
      ∀ (d : ℕ) (_ : NeZero d), d ∣ N → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2
    let diagonal : ℕ → ℂ → ℕ → ℂ := fun N w n =>
      if 0 < n ∧ Nat.Coprime n N then
        (↑(ArithmeticFunction.vonMangoldt n) : ℂ) ^ 2 / (n : ℂ) ^ (1 + w) else 0
    let euler : ℕ → ℂ → ℕ → ℂ := fun N w p =>
      if p.Prime ∧ 2 < p ∧ ¬ p ∣ N then 1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2) else 1
    let gammaRatio : ℂ → ℂ := fun s =>
      Complex.Gamma ((3 / 2 - s) / 2) / Complex.Gamma ((3 / 2 + s) / 2)
    let logDeriv : (N : ℕ) → [NeZero N] → DirichletCharacter ℂ N → ℂ → ℂ :=
      fun _ _ χ s => deriv χ.LFunction (1 / 2 + s) / χ.LFunction (1 / 2 + s)
    let kernel : (N : ℕ) → [NeZero N] → ℂ → ℂ → ℂ := fun N _ s z =>
      let w := s + star z
      let P := (2 / (N.totient : ℂ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ (-1) = -1),
          logDeriv N χ s * star (logDeriv N χ z)
      let M := (↑(sigma N) : ℂ) * ((Real.pi : ℂ) / N) ^ w *
        (∏' p : ℕ, euler N w p) * riemannZeta (1 - w) * gammaRatio s * gammaRatio (star z)
      (P - (∑' n : ℕ, diagonal N w n) - M) / ((1 + s) * (1 + star z))
    let realizes : (N : ℕ) → [NeZero N] → (H N →L[ℂ] H N) → Prop :=
      fun N _ T => ∀ s z : ℂ, s ∈ strip N → z ∈ strip N →
        Summable (fun n => ‖diagonal N (s + star z) n‖) ∧
        Multipliable (euler N (s + star z)) ∧
        (∀ χ : DirichletCharacter ℂ N, χ (-1) = -1 →
          χ.LFunction (1 / 2 + s) ≠ 0 ∧ χ.LFunction (1 / 2 + z) ≠ 0) ∧
        (∀ v : H N, MeasureTheory.Integrable (evalIntegrand N v s) ∧
          MeasureTheory.Integrable (evalIntegrand N v z)) ∧
        ∃ k : H N, (∀ v : H N, eval N v z = inner ℂ k v) ∧ eval N (T k) s = kernel N s z
    let spectrum : (N : ℕ) → [NeZero N] → (HilbertBasis ℕ ℂ (H N)) → (ℕ → ℝ) → Prop :=
      fun N _ basis mu => ∃ T : H N →L[ℂ] H N,
        realizes N T ∧ IsCompactOperator T ∧ IsSelfAdjoint T ∧
          Summable (fun j => mu j ^ 2) ∧
          (∀ j, T (basis j) = (↑(mu j) : ℂ) • basis j)
    let D : (ℝ → ℝ) → ℝ → ℝ := fun f u => f u / 2 - u * deriv f u
    let riesz : (N : ℕ) → (ℝ → ℝ) → H N → Prop := fun N f v =>
      Filter.EventuallyEq (MeasureTheory.ae (measure N)) (fun τ : ℝ => v τ)
        (fun τ : ℝ =>
          let u := Real.exp (-τ) / N
          (↑(Real.sqrt u * D f u / (Real.sqrt (2 * Real.pi) * hardyWeight N τ)) : ℂ))
    let spectralSum : (N : ℕ) → HilbertBasis ℕ ℂ (H N) → (ℕ → ℝ) →
        H N → (ℝ → ℝ) → ℝ → Prop :=
      fun N basis mu v g z => HasSum (fun j => g (mu j) * ‖inner ℂ (basis j) v‖ ^ 2) z
    let rho : ℝ → ℝ := fun u =>
      if 0 < u ∧ u < 1 then Real.exp (-1 / (u * (1 - u))) else 0
    let k : ℕ → ℕ := fun N => max 1 ⌊(Real.log N) ^ 2⌋₊
    let mass : ℝ := ∫ u : ℝ, rho u ^ 2
    let energy : ℝ := ∫ u : ℝ, deriv rho u ^ 2
    let U : ℕ → ℝ := fun l =>
      Real.exp 2 / (2 * Real.pi) * (1 + 256 * (l : ℝ) ^ 2 * energy / mass)
    let width : ℕ → ℝ := fun l => 1 / (16 * (l : ℝ))
    let bump : (l : ℕ) → Fin (2 * l) → ℝ → ℝ := fun l i u =>
      let w := width l
      let a : ℝ := 3 / 8 + (i.val : ℝ) * w
      (rho ((u - a) / w) + rho ((1 - u - a) / w)) / Real.sqrt (2 * w * mass)
    let test : (l : ℕ) → (Fin (2 * l) → ℝ) → ℝ → ℝ := fun l a u =>
      ∑ i : Fin (2 * l), a i * bump l i u
    let bumpMass : (N l : ℕ) → Fin (2 * l) → ℝ := fun N l i =>
      (∑ m ∈ Finset.range N,
        if Nat.Coprime m N then
          ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (N - m) *
            bump l i ((m : ℝ) / N) ^ 2
        else 0) / N
    Multipliable twin ∧ 0 < mass ∧ ∃ N₀ : ℕ,
      ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Even N → Real.exp 10 < (N : ℝ) →
        localGRH N →
        let l := k N
        let t : ℝ := sigma N / (4 * U l)
        (∃ i : Fin (2 * l), (7 / 8 : ℝ) * sigma N ≤ bumpMass N l i) →
        ∃ (basis : HilbertBasis ℕ ℂ (H N)) (mu : ℕ → ℝ),
          spectrum N basis mu ∧
          ∃ (a : Fin (2 * l) → ℝ) (v : H N) (z : ℝ),
            (∑ i, a i ^ 2) = 1 ∧ riesz N (test l a) v ∧
            spectralSum N basis mu v (fun x => max (x - t) 0 - max (-x) 0) z ∧
            z ≤ sigma N / 8) := by
  classical
  dsimp only
  refine ⟨GoldbachSpectral.twin_convergence.1, LiLiuBumpRedAux.rhoAux_mass_pos, 0, ?_⟩
  intro N _ _ hEven hLarge hGRH
  rintro ⟨i, hi_mass⟩
  have hN4 : 4 ≤ N := (ConditionalGoldbach.large_parameters hLarge).1
  have ha : ConditionalGoldbach.alpha N < ConditionalGoldbach.beta :=
    (ConditionalGoldbach.large_parameters hLarge).2.2
  have hlog : (10 : ℝ) < Real.log (N : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos 10) hLarge
    rwa [Real.log_exp] at this
  have hα_pos : 0 < ConditionalGoldbach.alpha N := by
    unfold ConditionalGoldbach.alpha; positivity
  obtain ⟨_, _, hCompact, hSymm, _, hData, _⟩ :=
    ConditionalGoldbach.proposition_5_3 N hEven hLarge hGRH ha
  let d := Classical.choice hData
  let T := ConditionalGoldbach.residualOperator ha N
  have hrealizes :
      ∀ s z : ℂ,
        s ∈ ({s : ℂ | 1 / Real.log (N : ℝ) < s.re ∧ s.re < 1 / 8} : Set ℂ) →
        z ∈ ({s : ℂ | 1 / Real.log (N : ℝ) < s.re ∧ s.re < 1 / 8} : Set ℂ) →
        Summable (fun n : ℕ => ‖if 0 < n ∧ Nat.Coprime n N then
          (↑(ArithmeticFunction.vonMangoldt n) : ℂ) ^ 2 / (n : ℂ) ^ (1 + (s + star z)) else 0‖) ∧
        Multipliable (fun p : ℕ => if p.Prime ∧ 2 < p ∧ ¬ p ∣ N then
          1 + (p : ℂ) ^ (-(s + star z)) / ((p : ℂ) - 2) else 1) ∧
        (∀ χ : DirichletCharacter ℂ N, χ (-1) = -1 →
          χ.LFunction (1 / 2 + s) ≠ 0 ∧ χ.LFunction (1 / 2 + z) ≠ 0) ∧
        (∀ v : ConditionalGoldbach.HardySpace (ConditionalGoldbach.alpha N) ConditionalGoldbach.beta,
          MeasureTheory.Integrable (fun τ : ℝ => v τ * Complex.exp (s * τ)) ∧
          MeasureTheory.Integrable (fun τ : ℝ => v τ * Complex.exp (z * τ))) ∧
        ∃ k : ConditionalGoldbach.HardySpace (ConditionalGoldbach.alpha N) ConditionalGoldbach.beta,
          (∀ v : ConditionalGoldbach.HardySpace (ConditionalGoldbach.alpha N) ConditionalGoldbach.beta,
            (↑(Real.sqrt (2 * Real.pi)) : ℂ)⁻¹ * ∫ τ : ℝ, v τ * Complex.exp (z * τ) = inner ℂ k v) ∧
          (↑(Real.sqrt (2 * Real.pi)) : ℂ)⁻¹ * ∫ τ : ℝ, (T k) τ * Complex.exp (s * τ) =
            ((2 / (N.totient : ℂ)) *
              ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ (-1) = -1),
                (deriv χ.LFunction (1 / 2 + s) / χ.LFunction (1 / 2 + s)) *
                  star (deriv χ.LFunction (1 / 2 + z) / χ.LFunction (1 / 2 + z)) -
              (∑' n : ℕ, if 0 < n ∧ Nat.Coprime n N then
                (↑(ArithmeticFunction.vonMangoldt n) : ℂ) ^ 2 / (n : ℂ) ^ (1 + (s + star z)) else 0) -
              (↑(GoldbachSpectral.singular N) : ℂ) * ((Real.pi : ℂ) / N) ^ (s + star z) *
                (∏' p : ℕ, if p.Prime ∧ 2 < p ∧ ¬ p ∣ N then
                  1 + (p : ℂ) ^ (-(s + star z)) / ((p : ℂ) - 2) else 1) *
                riemannZeta (1 - (s + star z)) *
                (Complex.Gamma ((3 / 2 - s) / 2) / Complex.Gamma ((3 / 2 + s) / 2)) *
                (Complex.Gamma ((3 / 2 - star z) / 2) / Complex.Gamma ((3 / 2 + star z) / 2))) /
              ((1 + s) * (1 + star z)) := by
    intro s z hs hz
    have hs' : s ∈ ConditionalGoldbach.strip (ConditionalGoldbach.alpha N) ConditionalGoldbach.beta := hs
    have hz' : z ∈ ConditionalGoldbach.strip (ConditionalGoldbach.alpha N) ConditionalGoldbach.beta := hz
    have hw : 0 < (s + star z).re := by
      have hsr : ConditionalGoldbach.alpha N < s.re := hs'.1
      have hzr : ConditionalGoldbach.alpha N < z.re := hz'.1
      simp only [Complex.add_re, Complex.star_def, Complex.conj_re]
      linarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine (ConditionalGoldbach.diagonalSeries_summable N hw).congr fun n => ?_
      split_ifs <;> simp [ConditionalGoldbach.mangoldt]
    · have hm := multipliable_one_add_of_summable (ConditionalGoldbach.densityEulerTerm_summable_norm N hw)
      refine hm.congr fun p => ?_
      unfold ConditionalGoldbach.densityEulerTerm
      split_ifs <;> simp
    · intro χ hχ
      have hne1 : χ ≠ 1 := by
        intro h1
        have hval := congrArg (fun ψ : DirichletCharacter ℂ N => ψ (-1)) h1
        rw [hχ, MulChar.one_apply (isUnit_one.neg)] at hval
        norm_num at hval
      have hsre : 1 / 2 < (1 / 2 + s).re := by
        simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re]
        linarith [hs'.1]
      have hzre : 1 / 2 < (1 / 2 + z).re := by
        simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re]
        linarith [hz'.1]
      exact ⟨ConditionalGoldbach.LFunction_ne_zero_of_GRH hGRH χ hne1 hsre,
        ConditionalGoldbach.LFunction_ne_zero_of_GRH hGRH χ hne1 hzre⟩
    · intro v
      exact ⟨ConditionalGoldbach.fourierLaplace_integrable v hs',
        ConditionalGoldbach.fourierLaplace_integrable v hz'⟩
    · refine ⟨ConditionalGoldbach.evaluationVector z, ?_, ?_⟩
      · intro v
        exact ConditionalGoldbach.evaluationVector_spec hz' v
      · have hpair :=
          ConditionalGoldbach.proposition_5_4_kernel_pairing N hEven hLarge hGRH ha s z hs' hz'
        rw [← ConditionalGoldbach.evaluationVector_spec hs'] at hpair
        have hzeta : (1 : ℂ) - s - starRingEnd ℂ z = 1 - (s + starRingEnd ℂ z) := sub_sub ..
        rw [ConditionalGoldbach.weightedKernel, ConditionalGoldbach.residual,
          ConditionalGoldbach.characterKernel, ConditionalGoldbach.continuedModel,
          GoldbachSpectral435.original_series, starRingEnd_self_apply, hzeta] at hpair
        exact hpair.symm
  let l : ℕ := max 1 ⌊(Real.log (N : ℝ)) ^ 2⌋₊
  have hl : 1 ≤ l := le_max_left 1 _
  let sf := LiLiuBumpRedAux.bumpAux_weight hl i
  have hm : 0 < 1 * N := by have := NeZero.pos N; omega
  let x := GoldbachSpectral435.testVector N (1 * N) hm (LiLiuBumpRedAux.bumpAux l i) sf
  let a : Fin (2 * l) → ℝ := Pi.single i 1
  have ha_sq : (∑ j : Fin (2 * l), a j ^ 2) = 1 := by
    rw [Finset.sum_eq_single i]
    · simp [a]
    · intro j _ hji; simp [a, Pi.single_eq_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have htest_eq : (fun u : ℝ => ∑ j : Fin (2 * l), a j * LiLiuBumpRedAux.bumpAux l j u) =
      LiLiuBumpRedAux.bumpAux l i := by
    funext u
    rw [Finset.sum_eq_single i]
    · simp [a]
    · intro j _ hji; simp [a, Pi.single_eq_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hriesz := LiLiuBumpRedAux.testVector_riesz_aux N hLarge (LiLiuBumpRedAux.bumpAux l i) sf
  have hσ_lo : ConditionalGoldbach.alpha N < (1 / 9 : ℝ) := by
    unfold ConditionalGoldbach.alpha
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hquad := (GoldbachSpectral435.multiple_quadratic 1 (by decide) N hEven hLarge hGRH ha
    (LiLiuBumpRedAux.bumpAux l i) sf (1 / 9) (by norm_num)
    ⟨hσ_lo, by unfold ConditionalGoldbach.beta; norm_num⟩ (by norm_num)).2
  have hpd := LiLiuBumpRedAux.projected_sub_diag_eq_neg_bump N hEven hN4 hl i
  have hsc := LiLiuBumpRedAux.signedConvolution_bumpAux_tsum N hl i
  have hinner_val : ConditionalGoldbach.paperInner (T x) x =
      ((GoldbachSpectral.singular N -
        (∑ m ∈ Finset.range N,
          if Nat.Coprime m N then
            ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (N - m) *
              LiLiuBumpRedAux.bumpAux l i ((m : ℝ) / N) ^ 2
          else 0) / (N : ℝ) : ℝ) : ℂ) := by
    change ConditionalGoldbach.paperInner (T x) x = _ at hquad
    rw [hquad, hpd, hsc]
    push_cast
    ring
  have hsum_v : HasSum (fun j : ℕ => d.basis.repr x j • d.basis j) x := d.basis.hasSum_repr x
  have hsum_Tx : HasSum (fun j : ℕ => d.basis.repr x j • T (d.basis j)) (T x) :=
    (hsum_v.map T T.continuous).congr_fun fun j => by simp only [Function.comp_apply, map_smul]
  have hsum_inner : HasSum (fun j : ℕ => inner ℂ x (d.basis.repr x j • T (d.basis j))) (inner ℂ x (T x)) :=
    (hsum_Tx.map (innerSL ℂ x) (innerSL ℂ x).continuous).congr_fun fun j => rfl
  have hsum_re : HasSum (fun j : ℕ => d.values j * ‖inner ℂ (d.basis j) x‖ ^ 2) (inner ℂ x (T x)).re := by
    refine (hsum_inner.map Complex.reCLM Complex.reCLM.continuous).congr_fun fun j => ?_
    symm
    change Complex.re (inner ℂ x (d.basis.repr x j • T (d.basis j))) =
      d.values j * ‖inner ℂ (d.basis j) x‖ ^ 2
    rw [d.diagonal j, smul_smul, inner_smul_right, d.basis.repr_apply_apply]
    have hrep : inner ℂ x (d.basis j) = starRingEnd ℂ (inner ℂ (d.basis j) x) :=
      (inner_conj_symm x (d.basis j)).symm
    rw [hrep]
    have hcm : starRingEnd ℂ (inner ℂ (d.basis j) x) * inner ℂ (d.basis j) x =
        ((‖inner ℂ (d.basis j) x‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.conj_mul]; norm_cast
    have hmul : inner ℂ (d.basis j) x * (d.values j : ℂ) * starRingEnd ℂ (inner ℂ (d.basis j) x) =
        ((d.values j * ‖inner ℂ (d.basis j) x‖ ^ 2 : ℝ) : ℂ) := by
      calc inner ℂ (d.basis j) x * (d.values j : ℂ) * starRingEnd ℂ (inner ℂ (d.basis j) x)
          = (d.values j : ℂ) * (starRingEnd ℂ (inner ℂ (d.basis j) x) * inner ℂ (d.basis j) x) := by ring
        _ = (d.values j : ℂ) * ((‖inner ℂ (d.basis j) x‖ ^ 2 : ℝ) : ℂ) := by rw [hcm]
        _ = ((d.values j * ‖inner ℂ (d.basis j) x‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hmul, Complex.ofReal_re]
  have hsum_norm : HasSum (fun j : ℕ => ‖inner ℂ (d.basis j) x‖ ^ 2) (‖x‖ ^ 2) := by
    have h := d.basis.repr.norm_map x
    have hlp := lp.hasSum_norm (p := 2) (by norm_num) (d.basis.repr x)
    have h' : HasSum (fun j : ℕ => ‖d.basis.repr x j‖ ^ 2) (‖x‖ ^ 2) := by
      simpa [h, Real.rpow_two] using hlp
    exact h'.congr_fun fun j => by rw [d.basis.repr_apply_apply]
  let mass : ℝ := ∫ u : ℝ, LiLiuBumpRedAux.rhoAux u ^ 2
  let energy : ℝ := ∫ u : ℝ, deriv LiLiuBumpRedAux.rhoAux u ^ 2
  let Uval : ℝ := Real.exp 2 / (2 * Real.pi) * (1 + 256 * (l : ℝ) ^ 2 * energy / mass)
  let t : ℝ := GoldbachSpectral.singular N / (4 * Uval)
  have hmass_pos : 0 < mass := LiLiuBumpRedAux.rhoAux_mass_pos
  have henergy_nonneg : 0 ≤ energy := integral_nonneg fun _ => sq_nonneg _
  have hU_pos : 0 < Uval := by
    dsimp [Uval]
    have h1 : 0 < 1 + 256 * (l : ℝ) ^ 2 * energy / mass := by positivity
    positivity
  have hsig_pos : 0 < GoldbachSpectral.singular N :=
    lt_of_lt_of_le zero_lt_one (GoldbachSpectral.singular_lower N)
  have ht_nonneg : 0 ≤ t := by dsimp [t]; positivity
  let g : ℝ → ℝ := fun y => max (y - t) 0 - max (-y) 0
  have hg_le : ∀ y : ℝ, g y ≤ y := by
    intro y
    dsimp [g]
    simp only [max_def]
    split_ifs <;> linarith
  have hg_abs : ∀ y : ℝ, |g y| ≤ |y| := by
    intro y
    dsimp [g]
    rcases le_total y 0 with hy0 | hy0
    · have h1 : max (y - t) 0 = 0 := max_eq_right (by linarith)
      have h2 : max (-y) 0 = -y := max_eq_left (by linarith)
      rw [h1, h2, zero_sub, neg_neg]
    · have h2 : max (-y) 0 = 0 := max_eq_right (by linarith)
      rw [h2, sub_zero, abs_of_nonneg (le_max_right _ _), abs_of_nonneg hy0]
      exact max_le (by linarith) hy0
  have hmu_le : ∀ j : ℕ, |d.values j| ≤ ‖T‖ := by
    intro j
    have h1 : ‖T (d.basis j)‖ ≤ ‖T‖ * ‖d.basis j‖ := T.le_opNorm (d.basis j)
    rw [d.diagonal j, norm_smul, Complex.norm_real, Real.norm_eq_abs, d.basis.orthonormal.1 j] at h1
    linarith
  have hsum_g : Summable (fun j : ℕ => g (d.values j) * ‖inner ℂ (d.basis j) x‖ ^ 2) := by
    refine Summable.of_norm_bounded (hsum_norm.summable.mul_left ‖T‖) fun j => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖inner ℂ (d.basis j) x‖)]
    exact mul_le_mul_of_nonneg_right ((hg_abs _).trans (hmu_le j)) (sq_nonneg _)
  let z : ℝ := ∑' j : ℕ, g (d.values j) * ‖inner ℂ (d.basis j) x‖ ^ 2
  have hz_le : z ≤ (inner ℂ x (T x)).re := by
    refine hasSum_le (fun j => ?_) hsum_g.hasSum hsum_re
    exact mul_le_mul_of_nonneg_right (hg_le (d.values j)) (sq_nonneg _)
  have hre_eq : (inner ℂ x (T x)).re =
      GoldbachSpectral.singular N -
        (∑ m ∈ Finset.range N,
          if Nat.Coprime m N then
            ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (N - m) *
              LiLiuBumpRedAux.bumpAux l i ((m : ℝ) / N) ^ 2
          else 0) / (N : ℝ) := by
    have hpi : inner ℂ x (T x) = ConditionalGoldbach.paperInner (T x) x := rfl
    rw [hpi, hinner_val, Complex.ofReal_re]
  refine ⟨d.basis, d.values, ⟨T, hrealizes, hCompact, hSymm, d.squareSummable, d.diagonal⟩,
    a, x, z, ha_sq, ?_, hsum_g.hasSum, ?_⟩
  · change Filter.EventuallyEq
      (MeasureTheory.ae (ConditionalGoldbach.hardyMeasure (ConditionalGoldbach.alpha N) ConditionalGoldbach.beta))
      (fun τ : ℝ => x τ)
      (fun τ : ℝ =>
        let u := Real.exp (-τ) / (N : ℝ)
        (↑(Real.sqrt u *
            ((fun u => ∑ j : Fin (2 * l), a j * LiLiuBumpRedAux.bumpAux l j u) u / 2 -
              u * deriv (fun u => ∑ j : Fin (2 * l), a j * LiLiuBumpRedAux.bumpAux l j u) u) /
          (Real.sqrt (2 * Real.pi) *
            ConditionalGoldbach.hardyWeight (ConditionalGoldbach.alpha N) ConditionalGoldbach.beta τ)) : ℂ))
    rw [htest_eq]
    exact hriesz
  · change (7 / 8 : ℝ) * GoldbachSpectral.singular N ≤
      (∑ m ∈ Finset.range N,
        if Nat.Coprime m N then
          ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (N - m) *
            LiLiuBumpRedAux.bumpAux l i ((m : ℝ) / N) ^ 2
        else 0) / (N : ℝ) at hi_mass
    change z ≤ GoldbachSpectral.singular N / 8
    rw [hre_eq] at hz_le
    linarith [hi_mass]
