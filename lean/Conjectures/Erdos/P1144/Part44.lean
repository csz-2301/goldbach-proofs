import Conjectures.Erdos.P1144.Part43
import Conjectures.Erdos.P1144.Part20
import Conjectures.Erdos.P1144.Part17
import Conjectures.Erdos.P1144.Part14
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Conjectures.Erdos.P1144.Part27
import Conjectures.Erdos.P1144.Part15
import Conjectures.Erdos.P1144.Part22
import Conjectures.Erdos.P1144.Part41
import Conjectures.Erdos.P1144.Part32
import Conjectures.Erdos.P1144.Part12
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Conjectures.Erdos.P1144.Part07
import Conjectures.Erdos.P1144.Part19

-- Adapted from Sigurd William Rachlew Høystad's Erdős #1144 proof.
-- https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6
-- Apache-2.0, see the original project license and third-party notices.

-- Adapted from Erdos/Problem1144/HarperRestrictedBandProbability.lean.
section

open MeasureTheory Set
open scoped ENNReal

namespace Erdos
namespace Problem1144


















theorem measurable_harperRestrictedGraphEnergy
    {y : Nat} {G : Set (Real × Problem520.Omega)}
    (hG : MeasurableSet G) :
    Measurable (harperRestrictedGraphEnergy y G) := by
  let nu : Measure Real := volume.restrict harperLowerVerticalBand
  let F : Real × Problem520.Omega → Real := fun w =>
    G.indicator
      (fun z : Real × Problem520.Omega =>
        Problem520.harperEulerDensity y z.2 z.1) w
  have hF : Measurable F := by
    simpa only [F] using
      (Problem520.measurable_harperEulerDensity_joint y).indicator hG
  have hswap : Measurable
      (fun z : Problem520.Omega × Real => F (z.2, z.1)) :=
    hF.comp (measurable_snd.prodMk measurable_fst)
  have hinner : Measurable (fun omega => ∫ t, F (t, omega) ∂nu) :=
    hswap.stronglyMeasurable.integral_prod_right.measurable
  have hh := hinner.div (measurable_const :
    Measurable (fun _ : Problem520.Omega => Real.log (y : ℝ)))
  exact hh


theorem harperRestrictedGraphEnergy_le_bandEnergy
    {y : Nat} (hy : 1 < y) {G : Set (Real × Problem520.Omega)}
    (hG : MeasurableSet G) (omega : Problem520.Omega) :
    harperRestrictedGraphEnergy y G omega ≤
      Problem520.harperEulerSetEnergy y harperLowerVerticalBand omega := by
  let restricted : Real → Real := fun t =>
    G.indicator
      (fun w : Real × Problem520.Omega =>
        Problem520.harperEulerDensity y w.2 w.1) (t, omega)
  let density : Real → Real := fun t =>
    Problem520.harperEulerDensity y omega t
  have hrestricted : IntegrableOn restricted harperLowerVerticalBand := by
    simpa only [restricted] using
      integrableOn_harperRestrictedGraphDensity y hG omega
  have hdensity : IntegrableOn density harperLowerVerticalBand := by
    have hunit := Problem520.integrableOn_harperEulerDensity_unitInterval
      y true 0 omega
    apply hunit.mono_set
    intro t ht
    change (1 : Real) / 3 ≤ t ∧ t ≤ (1 : Real) / 2 at ht
    have hmem : t ∈ Set.Ico (0 : Real) 1 := by constructor <;> linarith
    simpa [density, Problem520.harperEulerUnitInterval] using hmem
  have hpoint : ∀ t ∈ harperLowerVerticalBand,
      restricted t ≤ density t := by
    intro t _ht
    by_cases hmem : (t, omega) ∈ G
    · simp [restricted, density, hmem]
    · simp [restricted, density, hmem,
        Problem520.harperEulerDensity_nonneg y omega t]
  have hint :
      (∫ t in harperLowerVerticalBand, restricted t) ≤
        ∫ t in harperLowerVerticalBand, density t :=
    setIntegral_mono_on hrestricted hdensity
      measurableSet_harperLowerVerticalBand hpoint
  have hlog : 0 ≤ Real.log (y : Real) :=
    (Real.log_pos (by exact_mod_cast hy)).le
  unfold harperRestrictedGraphEnergy Problem520.harperEulerSetEnergy
  exact div_le_div_of_nonneg_right hint hlog



theorem harperRestrictedGraphFirstSecondStatement_unconditional :
    HarperRestrictedGraphFirstSecondStatement :=
  harperRestrictedGraphFirstSecondStatement_of_ballotSecond
    (harperRestrictedGraphBallotSecondStatement_of_twoHeight
      harperRestrictedTwoHeightBallotStatement_unconditional)





theorem exists_harperLowerVerticalBandEnergy_fixedProbability_unconditional :
    ∃ delta : Real, 0 < delta ∧ ∃ c : Real, 0 < c ∧ ∃ Y : Nat,
      ∀ y : Nat, Y ≤ y → 4 ≤ y →
        delta ≤ Problem520.μ.real
          {omega |
            c * harperInitialCriticalScale y ≤
              Problem520.harperEulerSetEnergy
                y harperLowerVerticalBand omega} := by
  obtain ⟨c, C, hc, hC, Y, hcert⟩ :=
    harperRestrictedGraphFirstSecondStatement_unconditional
  let delta : Real := 1 / (4 * (C / c) ^ 2)
  let c' : Real := c / 2
  have hdelta : 0 < delta := by
    dsimp only [delta]
    positivity
  have hc' : 0 < c' := by dsimp only [c']; positivity
  refine ⟨delta, hdelta, c', hc', Y, ?_⟩
  intro y hyY hy4
  obtain ⟨G, hG, hfirst, hsecond⟩ := hcert y hyY hy4
  let R : Problem520.Omega → Real := harperRestrictedGraphEnergy y G
  let K : Real := harperInitialCriticalScale y
  let m : Real := c * K
  let Z : Problem520.Omega → Real := fun omega => Real.sqrt (R omega)
  let U : Real := Real.sqrt (m / 2)
  let Q : Real := (C / c) ^ 2
  have hK : 0 < K := harperInitialCriticalScale_pos hy4
  have hm : 0 < m := mul_pos hc hK
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  have hRnonneg : ∀ omega, 0 ≤ R omega := by
    intro omega
    exact harperRestrictedGraphEnergy_nonneg (by omega) G omega
  have hZmeas : Measurable Z := by
    exact Real.continuous_sqrt.measurable.comp
      (measurable_harperRestrictedGraphEnergy hG)
  have hZsq : ∀ omega, Z omega ^ 2 = R omega := by
    intro omega
    exact Real.sq_sqrt (hRnonneg omega)
  have hZfourth : ∀ omega, Z omega ^ 4 = R omega ^ 2 := by
    intro omega
    rw [show Z omega ^ 4 = (Z omega ^ 2) ^ 2 by ring, hZsq]
  have hsecondInt : Integrable (fun omega => Z omega ^ 2) Problem520.μ := by
    apply (integrable_harperRestrictedGraphEnergy (y := y) hG).congr
    exact ae_of_all _ fun omega => (hZsq omega).symm
  have hfourthInt : Integrable (fun omega => Z omega ^ 4) Problem520.μ := by
    apply (integrable_sq_harperRestrictedGraphEnergy
      (show 1 < y by omega) hG).congr
    exact ae_of_all _ fun omega => (hZfourth omega).symm
  have hU : U ^ 2 ≤ m / 2 := by
    rw [show U ^ 2 = m / 2 by
      dsimp only [U]
      exact Real.sq_sqrt (by positivity)]
  have hsecond' : m ≤ ∫ omega, Z omega ^ 2 ∂Problem520.μ := by
    rw [show (fun omega => Z omega ^ 2) = R by funext omega; exact hZsq omega]
    simpa only [m, K, R] using hfirst
  have hfourth' :
      (∫ omega, Z omega ^ 4 ∂Problem520.μ) ≤ Q * m ^ 2 := by
    rw [show (fun omega => Z omega ^ 4) = fun omega => R omega ^ 2 by
      funext omega; exact hZfourth omega]
    calc
      (∫ omega, R omega ^ 2 ∂Problem520.μ) ≤ (C * K) ^ 2 := by
        simpa only [R, K] using hsecond
      _ = Q * m ^ 2 := by
        dsimp only [Q, m]
        field_simp [hc.ne']
  have hpz :
      1 / (4 * Q) ≤ Problem520.μ.real (freshLargeEvent Z U) := by
    have h := measureReal_freshLargeEvent_lower_of_second_fourth
      Z U m Q hZmeas hm hQ hU hsecondInt hfourthInt hsecond' hfourth'
    simpa only [mu, coin, Problem520.μ, Problem520.coin] using h
  have hevent :
      freshLargeEvent Z U = {omega | m / 2 ≤ R omega} := by
    ext omega
    simp only [freshLargeEvent, Set.mem_setOf_eq]
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    constructor
    · intro h
      have hsquare := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
      rw [show U ^ 2 = m / 2 by
        dsimp only [U]
        exact Real.sq_sqrt (by positivity), hZsq] at hsquare
      exact hsquare
    · intro h
      simpa only [U, Z] using Real.sqrt_le_sqrt h
  have hsubset : {omega | m / 2 ≤ R omega} ⊆
      {omega |
        c' * harperInitialCriticalScale y ≤
          Problem520.harperEulerSetEnergy
            y harperLowerVerticalBand omega} := by
    intro omega homega
    have hRle := harperRestrictedGraphEnergy_le_bandEnergy
      (show 1 < y by omega) hG omega
    change m / 2 ≤ R omega at homega
    change c' * K ≤ _
    have hthreshold : c' * K = m / 2 := by
      dsimp only [c', m]
      ring
    rw [hthreshold]
    exact homega.trans hRle
  calc
    delta = 1 / (4 * Q) := by rfl
    _ ≤ Problem520.μ.real (freshLargeEvent Z U) := hpz
    _ = Problem520.μ.real {omega | m / 2 ≤ R omega} := by rw [hevent]
    _ ≤ Problem520.μ.real
        {omega |
          c' * harperInitialCriticalScale y ≤
            Problem520.harperEulerSetEnergy
              y harperLowerVerticalBand omega} := measureReal_mono hsubset

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateGaussianVariance.lean.
section

open MeasureTheory Set

namespace Erdos.Problem1144



theorem candidate_white_variance_ge_common_prefix
    {ι : Type*} (a : ℝ → ℝ) (u : ι → ℝ) (i : ι)
    {V B : ℝ} (hV : 0 < V) (hB : 0 ≤ B) (hu : V + B ≤ u i)
    (hprefix : IntegrableOn (fun s => a s ^ 2) (Ioc 0 B))
    (hwhite : IntegrableOn (fun v => (1 / v) * a (u i - v) * a (u i - v))
      (Ici V)) :
    (∫ s in Ioc 0 B, a s ^ 2) / u i ≤ candidateWhiteCovariance a u V i i := by
  have hu0 : 0 < u i := by linarith
  have hB' : u i - B ≤ u i := by linarith
  have hs : Ioc (u i - B) (u i) ⊆ Ici V := by
    intro v hv
    change V ≤ v
    linarith [hv.1]
  have href : IntegrableOn (fun v => a (u i - v) ^ 2)
      (Ioc (u i - B) (u i)) := by
    have h := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hB).mpr hprefix).comp_sub_left
      (u i)
    have h' : IntervalIntegrable (fun v => a (u i - v) ^ 2) volume
        (u i - B) (u i) := by simpa only [sub_zero] using h.symm
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hB').mp h'
  have hchange : (∫ v in Ioc (u i - B) (u i), a (u i - v) ^ 2) =
      ∫ s in Ioc 0 B, a s ^ 2 := by
    rw [← intervalIntegral.integral_of_le hB',
      intervalIntegral.integral_comp_sub_left (fun s => a s ^ 2) (u i)]
    simp only [sub_self, sub_sub_cancel]
    exact intervalIntegral.integral_of_le hB
  calc
    _ = ∫ v in Ioc (u i - B) (u i), (1 / u i) * a (u i - v) ^ 2 := by
      rw [integral_const_mul, hchange]
      ring
    _ ≤ ∫ v in Ioc (u i - B) (u i), (1 / v) * a (u i - v) * a (u i - v) := by
      apply integral_mono_ae (href.const_mul _) (hwhite.mono_set hs)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      have hv0 : 0 < v := hV.trans_le (hs hv)
      have hrec := one_div_le_one_div_of_le hv0 hv.2
      simpa only [pow_two, mul_assoc] using
        mul_le_mul_of_nonneg_right hrec (sq_nonneg (a (u i - v)))
    _ ≤ candidateWhiteCovariance a u V i i := by
      apply setIntegral_mono_set hwhite
      · filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
        have hv0 : 0 ≤ v := hV.le.trans hv
        simpa only [pow_two, mul_assoc, Pi.zero_apply] using
          mul_nonneg (one_div_nonneg.mpr hv0) (sq_nonneg (a (u i - v)))
      · exact Filter.Eventually.of_forall fun v hv => hs hv



theorem candidate_white_variance_ge_common_prefix_uniform
    {ι : Type*} (a : ℝ → ℝ) (u : ι → ℝ)
    {V B U : ℝ} (hV : 0 < V) (hB : 0 ≤ B)
    (hu : ∀ i, V + B ≤ u i) (hU : ∀ i, u i ≤ U)
    (hprefix : IntegrableOn (fun s => a s ^ 2) (Ioc 0 B))
    (hwhite : ∀ i, IntegrableOn
      (fun v => (1 / v) * a (u i - v) * a (u i - v)) (Ici V)) (i : ι) :
    (∫ s in Ioc 0 B, a s ^ 2) / U ≤ candidateWhiteCovariance a u V i i := by
  have hui : 0 < u i := by linarith [hu i]
  exact (div_le_div_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _) hui (hU i)).trans
    (candidate_white_variance_ge_common_prefix a u i hV hB (hu i) hprefix (hwhite i))



theorem candidate_gSquarefree_eq_problem520 (omega : Omega) (n : ℕ) :
    gSquarefree omega n = Problem520.f omega n := by
  classical
  by_cases hn : Squarefree n
  · have hker : sfKernel n = n.primeFactors := by
      apply Finset.filter_eq_self.mpr
      intro p hp
      have hpf := Nat.mem_primeFactors.mp hp
      rw [Nat.factorization_eq_one_of_squarefree hn hpf.1 hpf.2.1]
    simp only [gSquarefree, Problem520.f, if_pos hn, f, hker]
    rfl
  · simp [gSquarefree, Problem520.f, hn]



theorem candidate_GSquarefree_eq_partialSum (omega : Omega) (N : ℕ) :
    GSquarefree omega N = Problem520.partialSum omega N := by
  classical
  have hset : Finset.Icc 1 N = (Finset.range N).image Nat.succ := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hn
      exact ⟨n - 1, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      omega
  simp only [GSquarefree, candidate_gSquarefree_eq_problem520, hset,
    Finset.sum_image Nat.succ_injective.injOn, Problem520.partialSum]

private theorem candidate_squarefree_log_eq_partialSum (omega : Omega) (t : ℝ) :
    harperCandidateSquarefreeLogProcess omega t =
      if 0 ≤ t then Problem520.partialSum omega ⌊Real.exp t⌋₊ / Real.exp (t / 2) else 0 := by
  simp only [harperCandidateSquarefreeLogProcess, candidate_GSquarefree_eq_partialSum]

private theorem candidate_exp_image_log_prefix {y : ℕ} (hy : 1 ≤ y) :
    Real.exp '' Ioc (0 : ℝ) (Real.log (y : ℝ)) = Ioc (1 : ℝ) (y : ℝ) := by
  have hy0 : (0 : ℝ) < y := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hy
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    constructor
    · simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr ht.1
    · simpa only [Real.exp_log hy0] using Real.exp_le_exp.mpr ht.2
  · intro hz
    have hz0 : 0 < z := lt_trans zero_lt_one hz.1
    exact ⟨Real.log z, ⟨Real.log_pos hz.1, Real.log_le_log hz0 hz.2⟩,
      Real.exp_log hz0⟩

private theorem candidate_squarefree_log_sq_change
    (omega : Problem520.Omega) {y : ℕ} {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) (Real.log (y : ℝ))) (hy : 1 ≤ y) :
    |Real.exp t| • (|Problem520.ΨReal omega (Real.exp t) y| ^ 2 / (Real.exp t) ^ 2) =
      harperCandidateSquarefreeLogProcess omega t ^ 2 := by
  have hy0 : (0 : ℝ) < y := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hy
  have he : Real.exp t ≤ (y : ℝ) := by
    simpa only [Real.exp_log hy0] using Real.exp_le_exp.mpr ht.2
  rw [ΨReal_eq_squarefreePartialSum_of_le omega he]
  have hsq : Real.exp (t / 2) ^ 2 = Real.exp t := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  simp only [candidate_squarefree_log_eq_partialSum, if_pos ht.1.le,
    abs_of_pos (Real.exp_pos t),
    smul_eq_mul, sq_abs, div_pow, hsq]
  field_simp



theorem candidate_squarefree_log_prefix_energy_eq
    (omega : Problem520.Omega) {y : ℕ} (hy : 1 ≤ y) :
    (∫ t in Ioc (0 : ℝ) (Real.log (y : ℝ)),
      harperCandidateSquarefreeLogProcess omega t ^ 2) =
      harperSquarefreeCoefficientPrefixEnergy y omega := by
  have h := integral_image_eq_integral_abs_deriv_smul
    (s := Ioc (0 : ℝ) (Real.log (y : ℝ))) measurableSet_Ioc
    (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt) Real.exp_injective.injOn
    (fun z : ℝ => |Problem520.ΨReal omega z y| ^ 2 / z ^ 2)
  rw [candidate_exp_image_log_prefix hy] at h
  rw [harperSquarefreeCoefficientPrefixEnergy, h]
  exact setIntegral_congr_fun measurableSet_Ioc fun t ht =>
    (candidate_squarefree_log_sq_change omega ht hy).symm


theorem candidate_squarefree_log_prefix_integrable
    (omega : Problem520.Omega) {y : ℕ} (hy : 1 ≤ y) :
    IntegrableOn (fun t => harperCandidateSquarefreeLogProcess omega t ^ 2)
      (Ioc (0 : ℝ) (Real.log (y : ℝ))) := by
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul
    (s := Ioc (0 : ℝ) (Real.log (y : ℝ))) measurableSet_Ioc
    (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt) Real.exp_injective.injOn
    (fun z : ℝ => |Problem520.ΨReal omega z y| ^ 2 / z ^ 2)
  rw [candidate_exp_image_log_prefix hy] at h
  exact (h.mp (integrableOn_harperSquarefreeCoefficientPrefixEnergy y omega)).congr_fun
    (fun t ht => candidate_squarefree_log_sq_change omega ht hy) measurableSet_Ioc


theorem candidate_squarefree_log_abs_le_exp_half
    (omega : Omega) {t b : ℝ} (htb : t ≤ b) :
    |harperCandidateSquarefreeLogProcess omega t| ≤ Real.exp (b / 2) := by
  have hG (N : ℕ) : |GSquarefree omega N| ≤ (N : ℝ) := by
    unfold GSquarefree
    calc
      _ ≤ ∑ n ∈ Finset.Icc 1 N, |gSquarefree omega n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro n _
        by_cases hn : Squarefree n <;> simp [gSquarefree, hn]
      _ = N := by simp
  by_cases ht : 0 ≤ t
  · rw [harperCandidateSquarefreeLogProcess, if_pos ht, abs_div,
      abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ (⌊Real.exp t⌋₊ : ℝ) / Real.exp (t / 2) :=
        div_le_div_of_nonneg_right (hG _) (Real.exp_pos _).le
      _ ≤ Real.exp t / Real.exp (t / 2) :=
        div_le_div_of_nonneg_right (Nat.floor_le (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = Real.exp (t / 2) := by rw [← Real.exp_sub]; congr 1; ring
      _ ≤ Real.exp (b / 2) := Real.exp_le_exp.mpr (by linarith)
  · simpa [harperCandidateSquarefreeLogProcess, ht] using (Real.exp_pos (b / 2)).le



theorem candidate_squarefree_white_variance_integrable
    (omega : Omega) {V : ℝ} (hV : 0 < V) (u : ℝ) :
    IntegrableOn (fun v => (1 / v) * harperCandidateSquarefreeLogProcess omega (u - v) *
      harperCandidateSquarefreeLogProcess omega (u - v)) (Ici V) := by
  let q : ℝ → ℝ := fun v => (1 / v) * harperCandidateSquarefreeLogProcess omega (u - v) *
    harperCandidateSquarefreeLogProcess omega (u - v)
  have hmeas : Measurable q := by
    have hm : Measurable fun v : ℝ => harperCandidateSquarefreeLogProcess omega (u - v) :=
      measurable_harperCandidateSquarefreeLogProcess.comp
        (measurable_const.prodMk (measurable_const.sub measurable_id))
    exact ((measurable_const.div measurable_id).mul hm).mul hm
  have hi : IntegrableOn q (Icc V u) := by
    apply Integrable.of_bound hmeas.aestronglyMeasurable
      ((1 / V) * Real.exp (u / 2) ^ 2)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    have hv0 : 0 < v := hV.trans_le hv.1
    have hma := candidate_squarefree_log_abs_le_exp_half omega
      (show u - v ≤ u by linarith)
    have hrec : 1 / v ≤ 1 / V := one_div_le_one_div_of_le hV hv.1
    simp only [q, Real.norm_eq_abs, abs_mul, abs_div, abs_one, abs_of_pos hv0]
    have hs := mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (abs_nonneg _) (Real.exp_pos _).le).mpr hma) (one_div_nonneg.mpr hv0.le)
    calc
      _ = (1 / v) * |harperCandidateSquarefreeLogProcess omega (u - v)| ^ 2 := by ring
      _ ≤ (1 / v) * Real.exp (u / 2) ^ 2 := hs
      _ ≤ (1 / V) * Real.exp (u / 2) ^ 2 := mul_le_mul_of_nonneg_right hrec (sq_nonneg _)
  have hi' : Integrable ((Icc V u).indicator q) :=
    (integrable_indicator_iff measurableSet_Icc).mpr hi
  have hi'' : IntegrableOn ((Icc V u).indicator q) (Ici V) := hi'.integrableOn
  exact hi''.congr_fun (fun v hv => by
    by_cases hvu : v ≤ u
    · exact indicator_of_mem (show v ∈ Icc V u from ⟨hv, hvu⟩) q
    · have hneg : u - v < 0 := by linarith
      simp [q, harperCandidateSquarefreeLogProcess, not_le.mpr hneg, hvu]) measurableSet_Ici




theorem candidate_squarefree_white_variance_ge_coefficient_energy
    {ι : Type*} (omega : Omega) (u : ι → ℝ)
    {V U : ℝ} {y : ℕ} (hV : 0 < V) (hy : 1 ≤ y)
    (hu : ∀ i, V + Real.log (y : ℝ) ≤ u i) (hU : ∀ i, u i ≤ U) (i : ι) :
    harperSquarefreeCoefficientPrefixEnergy y omega / U ≤
      candidateWhiteCovariance (harperCandidateSquarefreeLogProcess omega) u V i i := by
  rw [← candidate_squarefree_log_prefix_energy_eq omega hy]
  apply candidate_white_variance_ge_common_prefix_uniform _ _ hV
    (Real.log_nonneg (by exact_mod_cast hy)) hu hU
    (candidate_squarefree_log_prefix_integrable omega hy)
  exact fun i => candidate_squarefree_white_variance_integrable omega hV (u i)

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperShiftedCoefficientLocalization.lean.
section

open MeasureTheory Set

namespace Erdos
namespace Problem1144











noncomputable def harperSquarefreeShiftedSmoothEnergy
    (y : ℕ) (a : ℝ) (omega : Problem520.Omega) : ℝ :=
  ∫ z in Set.Ioi (1 : ℝ),
    (|Problem520.ΨReal omega z y| ^ 2 / z ^ 2) * z ^ (-a)

theorem rpow_neg_le_one_of_one_le
    {z a : ℝ} (hz : 1 ≤ z) (ha : 0 ≤ a) :
    z ^ (-a) ≤ 1 := by
  exact (Real.rpow_le_one_iff_of_pos (by positivity)).2
    (Or.inl ⟨hz, neg_nonpos.mpr ha⟩)

theorem integrableOn_harperSquarefreeShiftedSmoothEnergy
    (y : ℕ) (omega : Problem520.Omega) {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn
      (fun z : ℝ ↦
        (|Problem520.ΨReal omega z y| ^ 2 / z ^ 2) * z ^ (-a))
      (Set.Ioi (1 : ℝ)) := by
  have hbase : Integrable
      (fun z : ℝ ↦ |Problem520.ΨReal omega z y| ^ 2 / z ^ 2)
      (volume.restrict (Set.Ioi (1 : ℝ))) :=
    (Problem520.integrableOn_smoothEnergy_integrand omega y).mono_set
      (Set.Ioi_subset_Ioi (by norm_num))
  apply hbase.mono'
  · exact ((((Problem520.measurable_ΨReal_cutoff omega y).abs.pow_const 2).div
      (measurable_id.pow_const 2)).mul
        (measurable_id.pow_const (-a))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hz0 : 0 ≤ z := (show (1 : ℝ) < z from hz).le.trans' (by norm_num)
    have hbase0 : 0 ≤ |Problem520.ΨReal omega z y| ^ 2 / z ^ 2 :=
      div_nonneg (sq_nonneg _) (sq_nonneg _)
    have hw0 : 0 ≤ z ^ (-a) := Real.rpow_nonneg hz0 _
    rw [Real.norm_of_nonneg (mul_nonneg hbase0 hw0)]
    exact mul_le_of_le_one_right hbase0 (rpow_neg_le_one_of_one_le hz.le ha)

theorem harperSquarefreeShiftedSmoothEnergy_nonneg
    (y : ℕ) (a : ℝ) (omega : Problem520.Omega) :
    0 ≤ harperSquarefreeShiftedSmoothEnergy y a omega := by
  unfold harperSquarefreeShiftedSmoothEnergy
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  have hzpos : 0 < z := lt_trans zero_lt_one (show (1 : ℝ) < z from hz)
  exact mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))
    (Real.rpow_nonneg hzpos.le _)

set_option maxHeartbeats 800000 in
theorem measurable_harperSquarefreeShiftedSmoothEnergy (y : ℕ) (a : ℝ) :
    Measurable fun omega : Problem520.Omega ↦
      harperSquarefreeShiftedSmoothEnergy y a omega := by
  let ν : Measure ℝ := volume.restrict (Set.Ioi (1 : ℝ))
  let F : Problem520.Omega × ℝ → ℝ := fun w ↦
    (|Problem520.ΨReal w.1 w.2 y| ^ 2 / w.2 ^ 2) * w.2 ^ (-a)
  have hswap : Measurable fun w : Problem520.Omega × ℝ ↦ (w.2, w.1) :=
    measurable_snd.prodMk measurable_fst
  have hΨ : Measurable fun w : Problem520.Omega × ℝ ↦
      Problem520.ΨReal w.1 w.2 y := by
    have hh := (Problem520.measurable_ΨReal_joint y).comp hswap
    simp only [Function.comp_def] at hh
    exact hh
  have hF : Measurable F := by
    exact ((hΨ.abs.pow_const 2).div (measurable_snd.pow_const 2)).mul
      (measurable_snd.pow_const (-a))
  have hinner : Measurable fun omega : Problem520.Omega ↦
      ∫ z, F (omega, z) ∂ν :=
    (hF.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  change Measurable (fun omega : Problem520.Omega => ∫ z : ℝ, F (omega, z) ∂ν)
  exact hinner




theorem harperSquarefreeShiftedSmoothEnergy_le_smoothEnergy
    (y : ℕ) (omega : Problem520.Omega) {a : ℝ} (ha : 0 ≤ a) :
    harperSquarefreeShiftedSmoothEnergy y a omega ≤
      Problem520.smoothEnergy omega y := by
  have hshift := integrableOn_harperSquarefreeShiftedSmoothEnergy y omega ha
  have hbaseFull := Problem520.integrableOn_smoothEnergy_integrand omega y
  have hbaseOne := hbaseFull.mono_set
    (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))
  have hfirst : harperSquarefreeShiftedSmoothEnergy y a omega ≤
      ∫ z in Set.Ioi (1 : ℝ),
        |Problem520.ΨReal omega z y| ^ 2 / z ^ 2 := by
    unfold harperSquarefreeShiftedSmoothEnergy
    apply integral_mono_ae hshift hbaseOne
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hbase0 : 0 ≤ |Problem520.ΨReal omega z y| ^ 2 / z ^ 2 :=
      div_nonneg (sq_nonneg _) (sq_nonneg _)
    exact mul_le_of_le_one_right hbase0
      (rpow_neg_le_one_of_one_le hz.le ha)
  refine hfirst.trans ?_
  unfold Problem520.smoothEnergy
  apply setIntegral_mono_set hbaseFull
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    exact div_nonneg (sq_nonneg _) (sq_nonneg _)
  · exact Filter.Eventually.of_forall fun z hz ↦ lt_trans zero_lt_one (show (1 : ℝ) < z from hz)



noncomputable def harperSquarefreeShiftedNormalizedEnergy
    (y : ℕ) (a : ℝ) (omega : Problem520.Omega) : ℝ :=
  (2 * Real.pi) * harperSquarefreeShiftedSmoothEnergy y a omega /
    Real.log (y : ℝ)

theorem harperSquarefreeShiftedNormalizedEnergy_nonneg
    {y : ℕ} (a : ℝ) (hy : 1 < y) (omega : Problem520.Omega) :
    0 ≤ harperSquarefreeShiftedNormalizedEnergy y a omega := by
  unfold harperSquarefreeShiftedNormalizedEnergy
  exact div_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
      (harperSquarefreeShiftedSmoothEnergy_nonneg y a omega))
    (Real.log_pos (by exact_mod_cast hy)).le

theorem measurable_harperSquarefreeShiftedNormalizedEnergy (y : ℕ) (a : ℝ) :
    Measurable fun omega : Problem520.Omega ↦
      harperSquarefreeShiftedNormalizedEnergy y a omega := by
  unfold harperSquarefreeShiftedNormalizedEnergy
  exact ((measurable_harperSquarefreeShiftedSmoothEnergy y a).const_mul
    (2 * Real.pi)).div measurable_const

theorem harperSquarefreeShiftedNormalizedEnergy_le_initial
    {y : ℕ} (a : ℝ) (hy : 1 < y) (ha : 0 ≤ a)
    (omega : Problem520.Omega) :
    harperSquarefreeShiftedNormalizedEnergy y a omega ≤
      Problem520.harperInitialNormalizedEnergy y omega := by
  have hlog : 0 < Real.log (y : ℝ) :=
    Real.log_pos (by exact_mod_cast hy)
  unfold harperSquarefreeShiftedNormalizedEnergy
    Problem520.harperInitialNormalizedEnergy
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (harperSquarefreeShiftedSmoothEnergy_le_smoothEnergy y omega ha)
      (mul_nonneg (by norm_num) Real.pi_pos.le)) hlog.le

theorem integrable_harperSquarefreeShiftedNormalizedEnergy_half
    {y : ℕ} (a : ℝ) (hy : 1 < y) (ha : 0 ≤ a) :
    Integrable (fun omega ↦
      harperSquarefreeShiftedNormalizedEnergy y a omega ^ ((1 : ℝ) / 2))
        Problem520.μ := by
  apply (integrable_harperInitialNormalizedEnergy_half hy).mono'
  · exact ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).measurable.comp
      (measurable_harperSquarefreeShiftedNormalizedEnergy y a)).aestronglyMeasurable
  · exact ae_of_all _ fun omega ↦ by
      have hZ0 := harperSquarefreeShiftedNormalizedEnergy_nonneg a hy omega
      have hH0 := Problem1144.harperInitialNormalizedEnergy_nonneg hy omega
      have hpow := Real.rpow_le_rpow hZ0
        (harperSquarefreeShiftedNormalizedEnergy_le_initial a hy ha omega)
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have hZpow := Real.rpow_nonneg hZ0 ((1 : ℝ) / 2)
      have hHpow := Real.rpow_nonneg hH0 ((1 : ℝ) / 2)
      simpa only [Real.norm_eq_abs, abs_of_nonneg hZpow,
        abs_of_nonneg hHpow] using hpow

theorem integrable_harperSquarefreeShiftedNormalizedEnergy_twoThird
    {y : ℕ} (a : ℝ) (hy : 1 < y) (ha : 0 ≤ a) :
    Integrable (fun omega : Problem520.Omega ↦
      harperSquarefreeShiftedNormalizedEnergy y a omega ^
        Problem520.harperTwoThird) Problem520.μ := by
  let Z : Problem520.Omega → ℝ := fun omega ↦
    harperSquarefreeShiftedNormalizedEnergy y a omega
  let H : Problem520.Omega → ℝ := fun omega ↦
    Problem520.harperInitialNormalizedEnergy y omega
  apply (Problem520.integrable_harperInitialNormalizedEnergy_twoThird hy).mono'
  · exact ((Real.continuous_rpow_const
      (by norm_num [Problem520.harperTwoThird] :
        (0 : ℝ) ≤ Problem520.harperTwoThird)).measurable.comp
      (measurable_harperSquarefreeShiftedNormalizedEnergy y a)).aestronglyMeasurable
  · exact ae_of_all _ fun omega ↦ by
      have hZ0 : 0 ≤ Z omega :=
        harperSquarefreeShiftedNormalizedEnergy_nonneg a hy omega
      have hZH : Z omega ≤ H omega :=
        harperSquarefreeShiftedNormalizedEnergy_le_initial a hy ha omega
      have hH0 : 0 ≤ H omega := hZ0.trans hZH
      have hpow : Z omega ^ Problem520.harperTwoThird ≤
          H omega ^ Problem520.harperTwoThird :=
        Real.rpow_le_rpow hZ0 hZH
          (by norm_num [Problem520.harperTwoThird])
      have hZpow := Real.rpow_nonneg hZ0 Problem520.harperTwoThird
      have hHpow := Real.rpow_nonneg hH0 Problem520.harperTwoThird
      simpa only [Real.norm_eq_abs, abs_of_nonneg hZpow,
        abs_of_nonneg hHpow, Z, H] using hpow

theorem integral_harperSquarefreeShiftedNormalizedEnergy_twoThird_le_of_harperBound
    {C a : ℝ} {Y y : ℕ}
    (hHarper : Problem520.HarperRademacherInitialMomentBound C Y)
    (hY : Y ≤ y) (hy : 2 ≤ y) (ha : 0 ≤ a) :
    (∫ omega,
      harperSquarefreeShiftedNormalizedEnergy y a omega ^
        Problem520.harperTwoThird ∂Problem520.μ) ≤
      C / (1 + Problem520.logLogNat y) ^ ((1 : ℝ) / 3) := by
  have hy1 : 1 < y := by omega
  calc
    (∫ omega,
      harperSquarefreeShiftedNormalizedEnergy y a omega ^
        Problem520.harperTwoThird ∂Problem520.μ) ≤
        ∫ omega,
          Problem520.harperInitialNormalizedEnergy y omega ^
            Problem520.harperTwoThird ∂Problem520.μ := by
      apply integral_mono
        (integrable_harperSquarefreeShiftedNormalizedEnergy_twoThird a hy1 ha)
        (Problem520.integrable_harperInitialNormalizedEnergy_twoThird hy1)
      intro omega
      exact Real.rpow_le_rpow
        (harperSquarefreeShiftedNormalizedEnergy_nonneg a hy1 omega)
        (harperSquarefreeShiftedNormalizedEnergy_le_initial a hy1 ha omega)
        (by norm_num [Problem520.harperTwoThird])
    _ ≤ C / (1 + Problem520.logLogNat y) ^ ((1 : ℝ) / 3) :=
      hHarper y hY hy



theorem integral_rpow_half_le_integral_rpow_twoThird_threeQuarter
    {Z : Problem520.Omega → ℝ}
    (hZ0 : ∀ omega, 0 ≤ Z omega)
    (htwo : Integrable (fun omega ↦ Z omega ^ ((2 : ℝ) / 3)) Problem520.μ) :
    (∫ omega, Z omega ^ ((1 : ℝ) / 2) ∂Problem520.μ) ≤
      (∫ omega, Z omega ^ ((2 : ℝ) / 3) ∂Problem520.μ) ^
        ((3 : ℝ) / 4) := by
  let W : Problem520.Omega → ℝ := fun omega ↦ Z omega ^ ((2 : ℝ) / 3)
  have hW0 : ∀ omega, 0 ≤ W omega := fun omega ↦
    Real.rpow_nonneg (hZ0 omega) _
  have hJ := Problem520.integralOn_rpow_le_rpow_integralOn_of_le_one
    (ν := Problem520.μ) (Z := W) (G := Set.univ)
    MeasurableSet.univ (q := (3 : ℝ) / 4) (by norm_num) (by norm_num)
    (by simpa only [W] using htwo) hW0
  have hpow : ∀ omega,
      W omega ^ ((3 : ℝ) / 4) = Z omega ^ ((1 : ℝ) / 2) := by
    intro omega
    simp only [W]
    rw [← Real.rpow_mul (hZ0 omega)]
    norm_num
  simpa only [Measure.restrict_univ, hpow, W] using hJ



theorem integral_harperSquarefreeShiftedNormalizedEnergy_half_le_of_harperBound
    {C a : ℝ} {Y y : ℕ} (hC : 0 ≤ C)
    (hHarper : Problem520.HarperRademacherInitialMomentBound C Y)
    (hY : Y ≤ y) (hy : 4 ≤ y) (ha : 0 ≤ a) :
    (∫ omega,
      harperSquarefreeShiftedNormalizedEnergy y a omega ^ ((1 : ℝ) / 2)
        ∂Problem520.μ) ≤
      C ^ ((3 : ℝ) / 4) *
        harperInitialCriticalScale y ^ ((1 : ℝ) / 2) := by
  have hy1 : 1 < y := by omega
  have htwoInt := integrable_harperSquarefreeShiftedNormalizedEnergy_twoThird
    a hy1 ha
  have hJ := integral_rpow_half_le_integral_rpow_twoThird_threeQuarter
    (fun omega ↦ harperSquarefreeShiftedNormalizedEnergy_nonneg a hy1 omega)
    (by simpa only [Problem520.harperTwoThird] using htwoInt)
  have htwo :=
    integral_harperSquarefreeShiftedNormalizedEnergy_twoThird_le_of_harperBound
      hHarper hY (by omega) ha
  have htwo0 : 0 ≤ ∫ omega,
      harperSquarefreeShiftedNormalizedEnergy y a omega ^
        Problem520.harperTwoThird ∂Problem520.μ :=
    integral_nonneg fun omega ↦ Real.rpow_nonneg
      (harperSquarefreeShiftedNormalizedEnergy_nonneg a hy1 omega) _
  have hraised := Real.rpow_le_rpow htwo0 htwo
    (by norm_num : (0 : ℝ) ≤ 3 / 4)
  refine hJ.trans ?_
  calc
    (∫ omega,
      harperSquarefreeShiftedNormalizedEnergy y a omega ^ ((2 : ℝ) / 3)
        ∂Problem520.μ) ^ ((3 : ℝ) / 4) ≤
        (C / (1 + Problem520.logLogNat y) ^ ((1 : ℝ) / 3)) ^
          ((3 : ℝ) / 4) := by
      simpa only [Problem520.harperTwoThird] using hraised
    _ = C ^ ((3 : ℝ) / 4) *
        harperInitialCriticalScale y ^ ((1 : ℝ) / 2) := by
      have hL : 0 < 1 + Problem520.logLogNat y :=
        Problem520.one_add_logLogNat_pos_of_four_le hy
      unfold harperInitialCriticalScale
      have hD : 0 ≤
          (1 + Problem520.logLogNat y) ^ ((1 : ℝ) / 3) :=
        Real.rpow_nonneg hL.le _
      rw [Real.div_rpow hC hD]
      rw [← Real.rpow_mul hL.le]
      rw [← Real.rpow_mul hL.le]
      rw [div_eq_mul_inv, ← Real.rpow_neg hL.le]
      congr 1 <;> norm_num


theorem harperSquarefreeShiftedSmoothEnergy_eq_prefix_add_tail
    (y : ℕ) (omega : Problem520.Omega) {a : ℝ}
    (hy : 1 ≤ y) (ha : 0 ≤ a) :
    harperSquarefreeShiftedSmoothEnergy y a omega =
      (∫ z in Set.Ioc (1 : ℝ) (y : ℝ),
        (|Problem520.ΨReal omega z y| ^ 2 / z ^ 2) * z ^ (-a)) +
      ∫ z in Set.Ioi (y : ℝ),
        (|Problem520.ΨReal omega z y| ^ 2 / z ^ 2) * z ^ (-a) := by
  let f : ℝ → ℝ := fun z ↦
    (|Problem520.ΨReal omega z y| ^ 2 / z ^ 2) * z ^ (-a)
  have hfull := integrableOn_harperSquarefreeShiftedSmoothEnergy y omega ha
  have hprefix : IntegrableOn f (Set.Ioc (1 : ℝ) (y : ℝ)) :=
    hfull.mono_set (by intro z hz; exact hz.1)
  have htail : IntegrableOn f (Set.Ioi (y : ℝ)) :=
    hfull.mono_set (Set.Ioi_subset_Ioi (by exact_mod_cast hy))
  have hdisjoint : Disjoint (Set.Ioc (1 : ℝ) (y : ℝ))
      (Set.Ioi (y : ℝ)) := by
    rw [Set.disjoint_left]
    intro z hzPrefix hzTail
    exact (not_lt_of_ge hzPrefix.2) hzTail
  have hunion : Set.Ioc (1 : ℝ) (y : ℝ) ∪ Set.Ioi (y : ℝ) =
      Set.Ioi (1 : ℝ) := by
    have hyR : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
    rw [Set.Ioc_union_Ioi (show (y : ℝ) ≤ max (1 : ℝ) y by simp [hyR])]
    simp [hyR]
  unfold harperSquarefreeShiftedSmoothEnergy
  rw [← hunion]
  exact setIntegral_union hdisjoint measurableSet_Ioi hprefix htail


theorem harperSquarefreeShiftedPrefix_le_prefixEnergy
    (y : ℕ) (omega : Problem520.Omega) {a : ℝ}
    (ha : 0 ≤ a) :
    (∫ z in Set.Ioc (1 : ℝ) (y : ℝ),
      (|Problem520.ΨReal omega z y| ^ 2 / z ^ 2) * z ^ (-a)) ≤
      harperSquarefreeCoefficientPrefixEnergy y omega := by
  unfold harperSquarefreeCoefficientPrefixEnergy
  apply integral_mono_ae
    ((integrableOn_harperSquarefreeShiftedSmoothEnergy y omega ha).mono_set
      (by intro z hz; exact hz.1))
    (integrableOn_harperSquarefreeCoefficientPrefixEnergy y omega)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
  have hbase0 : 0 ≤ |Problem520.ΨReal omega z y| ^ 2 / z ^ 2 :=
    div_nonneg (sq_nonneg _) (sq_nonneg _)
  exact mul_le_of_le_one_right hbase0
    (rpow_neg_le_one_of_one_le hz.1.le ha)


theorem harperSquarefreeShiftedTail_le_boundary_mul_halfShift
    (y : ℕ) (omega : Problem520.Omega) {a : ℝ}
    (hy : 1 ≤ y) (ha : 0 ≤ a) :
    (∫ z in Set.Ioi (y : ℝ),
      (|Problem520.ΨReal omega z y| ^ 2 / z ^ 2) * z ^ (-a)) ≤
      (y : ℝ) ^ (-(a / 2)) * harperSquarefreeShiftedSmoothEnergy y (a / 2) omega := by
  have hhalf : 0 ≤ a / 2 := by positivity
  have hfullHalf := integrableOn_harperSquarefreeShiftedSmoothEnergy y omega hhalf
  have hyR : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have htailA := (integrableOn_harperSquarefreeShiftedSmoothEnergy y omega ha).mono_set
    (Set.Ioi_subset_Ioi hyR)
  have htailHalf := hfullHalf.mono_set
    (Set.Ioi_subset_Ioi hyR)
  calc
    (∫ z in Set.Ioi (y : ℝ),
      (|Problem520.ΨReal omega z y| ^ 2 / z ^ 2) * z ^ (-a)) ≤
        ∫ z in Set.Ioi (y : ℝ),
          (y : ℝ) ^ (-(a / 2)) *
            ((|Problem520.ΨReal omega z y| ^ 2 / z ^ 2) * z ^ (-(a / 2))) := by
      apply integral_mono_ae htailA
        (htailHalf.const_mul ((y : ℝ) ^ (-(a / 2))))
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      have hyRpos : (0 : ℝ) < y := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hy)
      have hzpos : 0 < z := hyRpos.trans hz
      have hbase0 : 0 ≤ |Problem520.ΨReal omega z y| ^ 2 / z ^ 2 :=
        div_nonneg (sq_nonneg _) (sq_nonneg _)
      have hzhalf0 : 0 ≤ z ^ (-(a / 2)) := Real.rpow_nonneg hzpos.le _
      have hboundary : z ^ (-(a / 2)) ≤ (y : ℝ) ^ (-(a / 2)) :=
        Real.rpow_le_rpow_of_nonpos hyRpos (le_of_lt hz) (neg_nonpos.mpr hhalf)
      rw [show -a = -(a / 2) + -(a / 2) by ring,
        Real.rpow_add hzpos]
      calc
        |Problem520.ΨReal omega z y| ^ 2 / z ^ 2 *
            (z ^ (-(a / 2)) * z ^ (-(a / 2))) =
            z ^ (-(a / 2)) *
              ((|Problem520.ΨReal omega z y| ^ 2 / z ^ 2) *
                z ^ (-(a / 2))) := by ring
        _ ≤ (y : ℝ) ^ (-(a / 2)) *
              ((|Problem520.ΨReal omega z y| ^ 2 / z ^ 2) *
                z ^ (-(a / 2))) :=
          mul_le_mul_of_nonneg_right hboundary (mul_nonneg hbase0 hzhalf0)
    _ = (y : ℝ) ^ (-(a / 2)) *
        (∫ z in Set.Ioi (y : ℝ),
          (|Problem520.ΨReal omega z y| ^ 2 / z ^ 2) * z ^ (-(a / 2))) := by
      rw [← integral_const_mul]
    _ ≤ (y : ℝ) ^ (-(a / 2)) *
        harperSquarefreeShiftedSmoothEnergy y (a / 2) omega := by
      gcongr
      unfold harperSquarefreeShiftedSmoothEnergy
      apply setIntegral_mono_set hfullHalf
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
        have hzpos : 0 < z := lt_trans zero_lt_one (show (1 : ℝ) < z from hz)
        exact mul_nonneg
          (div_nonneg (sq_nonneg _) (sq_nonneg _))
          (Real.rpow_nonneg hzpos.le _)
      · exact Filter.Eventually.of_forall fun z hz ↦
          hyR.trans_lt hz

theorem harperSquarefreePrefixEnergy_ge_shifted_sub_boundary
    (y : ℕ) (omega : Problem520.Omega) {a : ℝ}
    (hy : 2 ≤ y) (ha : 0 ≤ a) :
    harperSquarefreeShiftedSmoothEnergy y a omega -
        (y : ℝ) ^ (-(a / 2)) *
          harperSquarefreeShiftedSmoothEnergy y (a / 2) omega ≤
      harperSquarefreeCoefficientPrefixEnergy y omega := by
  have hsplit := harperSquarefreeShiftedSmoothEnergy_eq_prefix_add_tail
    y omega (by omega) ha
  have hprefix := harperSquarefreeShiftedPrefix_le_prefixEnergy y omega ha
  have htail := harperSquarefreeShiftedTail_le_boundary_mul_halfShift
    y omega (by omega) ha
  linarith



theorem harperRankinBoundaryWeight_eq_exp
    (y : ℕ) (V : ℝ) (hy : 1 < y) :
    (y : ℝ) ^ (-((4 * V / Real.log (y : ℝ)) / 2)) =
      Real.exp (-2 * V) := by
  have hyR : (0 : ℝ) < y := by exact_mod_cast Nat.zero_lt_of_lt hy
  have hlog : Real.log (y : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast hy)).ne'
  rw [Real.rpow_def_of_pos hyR]
  congr 1
  field_simp
  ring


theorem harperSquarefreePrefixEnergy_ge_rankinShift_sub_exp
    (y : ℕ) (omega : Problem520.Omega) {V : ℝ}
    (hy : 2 ≤ y) (hV : 0 ≤ V) :
    harperSquarefreeShiftedSmoothEnergy y
          (4 * V / Real.log (y : ℝ)) omega -
        Real.exp (-2 * V) *
          harperSquarefreeShiftedSmoothEnergy y
            ((4 * V / Real.log (y : ℝ)) / 2) omega ≤
      harperSquarefreeCoefficientPrefixEnergy y omega := by
  have hlog : 0 < Real.log (y : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  have ha : 0 ≤ 4 * V / Real.log (y : ℝ) := by positivity
  have hmain := harperSquarefreePrefixEnergy_ge_shifted_sub_boundary
    y omega hy ha
  rw [harperRankinBoundaryWeight_eq_exp y V (by omega)] at hmain
  exact hmain

private theorem sqrt_le_sqrt_add_sqrt_of_le_add
    {A P Q : ℝ} (hA : 0 ≤ A) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (h : A ≤ P + Q) :
    Real.sqrt A ≤ Real.sqrt P + Real.sqrt Q := by
  rw [Real.sqrt_le_left
    (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hP, Real.sq_sqrt hQ,
    mul_nonneg (Real.sqrt_nonneg P) (Real.sqrt_nonneg Q)]

private theorem sqrt_exp_neg_two_mul (V : ℝ) :
    Real.sqrt (Real.exp (-2 * V)) = Real.exp (-V) := by
  calc
    Real.sqrt (Real.exp (-2 * V)) =
        Real.sqrt ((Real.exp (-V)) ^ 2) := by
      congr 1
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    _ = |Real.exp (-V)| := Real.sqrt_sq_eq_abs _
    _ = Real.exp (-V) := abs_of_pos (Real.exp_pos _)


theorem harperSquarefreeNormalizedPrefix_ge_rankinShift_sub_exp
    (y : ℕ) (omega : Problem520.Omega) {V : ℝ}
    (hy : 2 ≤ y) (hV : 0 ≤ V) :
    harperSquarefreeShiftedNormalizedEnergy y
          (4 * V / Real.log (y : ℝ)) omega -
        Real.exp (-2 * V) *
          harperSquarefreeShiftedNormalizedEnergy y
            ((4 * V / Real.log (y : ℝ)) / 2) omega ≤
      harperSquarefreeCoefficientNormalizedEnergy y omega := by
  have hlog : 0 < Real.log (y : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  let scale : ℝ := 2 * Real.pi / Real.log (y : ℝ)
  have hscale : 0 ≤ scale := by
    exact div_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hlog.le
  have hmain := harperSquarefreePrefixEnergy_ge_rankinShift_sub_exp
    y omega hy hV
  have hscaled := mul_le_mul_of_nonneg_left hmain hscale
  simpa only [harperSquarefreeShiftedNormalizedEnergy,
    harperSquarefreeCoefficientNormalizedEnergy, scale] using (by
      convert hscaled using 1 <;> ring)



theorem rankinShiftedNormalizedEnergy_half_le_prefix_add_tail
    (y : ℕ) (omega : Problem520.Omega) {V : ℝ}
    (hy : 2 ≤ y) (hV : 0 ≤ V) :
    harperSquarefreeShiftedNormalizedEnergy y
          (4 * V / Real.log (y : ℝ)) omega ^ ((1 : ℝ) / 2) ≤
      harperSquarefreeCoefficientNormalizedEnergy y omega ^ ((1 : ℝ) / 2) +
        Real.exp (-V) *
          harperSquarefreeShiftedNormalizedEnergy y
            ((4 * V / Real.log (y : ℝ)) / 2) omega ^ ((1 : ℝ) / 2) := by
  let A := harperSquarefreeShiftedNormalizedEnergy y
    (4 * V / Real.log (y : ℝ)) omega
  let P := harperSquarefreeCoefficientNormalizedEnergy y omega
  let B := harperSquarefreeShiftedNormalizedEnergy y
    ((4 * V / Real.log (y : ℝ)) / 2) omega
  let Q := Real.exp (-2 * V) * B
  have hy1 : 1 < y := by omega
  have hlog : 0 < Real.log (y : ℝ) :=
    Real.log_pos (by exact_mod_cast hy1)
  have ha : 0 ≤ 4 * V / Real.log (y : ℝ) := by positivity
  have hhalf : 0 ≤ (4 * V / Real.log (y : ℝ)) / 2 := by positivity
  have hA : 0 ≤ A :=
    harperSquarefreeShiftedNormalizedEnergy_nonneg _ hy1 omega
  have hP : 0 ≤ P :=
    harperSquarefreeCoefficientNormalizedEnergy_nonneg hy1 omega
  have hB : 0 ≤ B :=
    harperSquarefreeShiftedNormalizedEnergy_nonneg _ hy1 omega
  have hQ : 0 ≤ Q := mul_nonneg (Real.exp_pos _).le hB
  have hloc : A ≤ P + Q := by
    have h := harperSquarefreeNormalizedPrefix_ge_rankinShift_sub_exp
      y omega hy hV
    dsimp only [A, P, B, Q]
    linarith
  have hsqrt := sqrt_le_sqrt_add_sqrt_of_le_add hA hP hQ hloc
  rw [Real.sqrt_mul (Real.exp_pos _).le,
    sqrt_exp_neg_two_mul] at hsqrt
  simpa only [A, P, B, Q, Real.sqrt_eq_rpow] using hsqrt





theorem integral_rankinShiftedNormalizedEnergy_half_le_prefix_add_tail
    (y : ℕ) {V : ℝ} (hy : 2 ≤ y) (hV : 0 ≤ V) :
    (∫ omega,
      harperSquarefreeShiftedNormalizedEnergy y
        (4 * V / Real.log (y : ℝ)) omega ^ ((1 : ℝ) / 2)
        ∂Problem520.μ) ≤
      (∫ omega,
        harperSquarefreeCoefficientNormalizedEnergy y omega ^ ((1 : ℝ) / 2)
          ∂Problem520.μ) +
      Real.exp (-V) *
        ∫ omega,
          harperSquarefreeShiftedNormalizedEnergy y
            ((4 * V / Real.log (y : ℝ)) / 2) omega ^ ((1 : ℝ) / 2)
            ∂Problem520.μ := by
  have hy1 : 1 < y := by omega
  have hlog : 0 < Real.log (y : ℝ) :=
    Real.log_pos (by exact_mod_cast hy1)
  have ha : 0 ≤ 4 * V / Real.log (y : ℝ) := by positivity
  have hhalf : 0 ≤ (4 * V / Real.log (y : ℝ)) / 2 := by positivity
  have hA := integrable_harperSquarefreeShiftedNormalizedEnergy_half
    (4 * V / Real.log (y : ℝ)) hy1 ha
  have hP := integrable_harperSquarefreeCoefficientNormalizedEnergy_half hy1
  have hB := integrable_harperSquarefreeShiftedNormalizedEnergy_half
    ((4 * V / Real.log (y : ℝ)) / 2) hy1 hhalf
  calc
    (∫ omega,
      harperSquarefreeShiftedNormalizedEnergy y
        (4 * V / Real.log (y : ℝ)) omega ^ ((1 : ℝ) / 2)
        ∂Problem520.μ) ≤
        ∫ omega,
          harperSquarefreeCoefficientNormalizedEnergy y omega ^ ((1 : ℝ) / 2) +
            Real.exp (-V) *
              harperSquarefreeShiftedNormalizedEnergy y
                ((4 * V / Real.log (y : ℝ)) / 2) omega ^ ((1 : ℝ) / 2)
          ∂Problem520.μ := by
      apply integral_mono hA (hP.add (hB.const_mul (Real.exp (-V))))
      intro omega
      exact rankinShiftedNormalizedEnergy_half_le_prefix_add_tail
        y omega hy hV
    _ = _ := by
      rw [integral_add hP (hB.const_mul (Real.exp (-V))), integral_const_mul]





def HarperRankinShiftedHalfMomentLowerBound
    (V c : ℝ) (Y : ℕ) : Prop :=
  ∀ y : ℕ, Y ≤ y → 4 ≤ y →
    c * harperInitialCriticalScale y ^ ((1 : ℝ) / 2) ≤
      ∫ omega,
        harperSquarefreeShiftedNormalizedEnergy y
          (4 * V / Real.log (y : ℝ)) omega ^ ((1 : ℝ) / 2)
          ∂Problem520.μ




def HarperRankinShiftedHalfMomentLowerStatement : Prop :=
  ∀ C : ℝ, 0 < C →
    ∃ V c : ℝ, 0 ≤ V ∧ 0 < c ∧
      Real.exp (-V) * C ^ ((3 : ℝ) / 4) ≤ c / 2 ∧
      ∃ Y : ℕ, HarperRankinShiftedHalfMomentLowerBound V c Y




theorem harperSquarefreeCoefficientHalfMomentLowerStatement_of_rankinShifted
    (hshift : HarperRankinShiftedHalfMomentLowerStatement) :
    HarperSquarefreeCoefficientHalfMomentLowerStatement := by
  obtain ⟨C, hC, Ytwo, _hYtwo, htwo⟩ :=
    Problem520.harperRademacherInitialMomentStatement_unconditional
  obtain ⟨V, c, hV, hc, habsorb, Yshift, hshiftLower⟩ := hshift C hC
  let d : ℝ := c / 2
  have hd : 0 < d := div_pos hc (by norm_num)
  refine ⟨d, hd, max Yshift Ytwo, ?_⟩
  intro y hyY hy4
  have hyShift : Yshift ≤ y := (le_max_left _ _).trans hyY
  have hyTwo : Ytwo ≤ y := (le_max_right _ _).trans hyY
  let K : ℝ := harperInitialCriticalScale y ^ ((1 : ℝ) / 2)
  let A : ℝ := ∫ omega,
    harperSquarefreeShiftedNormalizedEnergy y
      (4 * V / Real.log (y : ℝ)) omega ^ ((1 : ℝ) / 2)
      ∂Problem520.μ
  let P : ℝ := ∫ omega,
    harperSquarefreeCoefficientNormalizedEnergy y omega ^ ((1 : ℝ) / 2)
      ∂Problem520.μ
  let B : ℝ := ∫ omega,
    harperSquarefreeShiftedNormalizedEnergy y
      ((4 * V / Real.log (y : ℝ)) / 2) omega ^ ((1 : ℝ) / 2)
      ∂Problem520.μ
  have hK : 0 ≤ K := Real.rpow_nonneg
    (harperInitialCriticalScale_pos hy4).le _
  have hLower : c * K ≤ A := by
    simpa only [A, K] using hshiftLower y hyShift hy4
  have hTransfer : A ≤ P + Real.exp (-V) * B := by
    simpa only [A, P, B] using
      integral_rankinShiftedNormalizedEnergy_half_le_prefix_add_tail
        y (by omega) hV
  have hTail : B ≤ C ^ ((3 : ℝ) / 4) * K := by
    have hlog : 0 < Real.log (y : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < y by omega))
    have ha : 0 ≤ (4 * V / Real.log (y : ℝ)) / 2 := by positivity
    simpa only [B, K] using
      integral_harperSquarefreeShiftedNormalizedEnergy_half_le_of_harperBound
        hC.le htwo hyTwo hy4 ha
  have hExp : 0 ≤ Real.exp (-V) := (Real.exp_pos _).le
  have hTailScaled : Real.exp (-V) * B ≤ (c / 2) * K := by
    calc
      Real.exp (-V) * B ≤
          Real.exp (-V) * (C ^ ((3 : ℝ) / 4) * K) :=
        mul_le_mul_of_nonneg_left hTail hExp
      _ = (Real.exp (-V) * C ^ ((3 : ℝ) / 4)) * K := by ring
      _ ≤ (c / 2) * K := mul_le_mul_of_nonneg_right habsorb hK
  change d * K ≤ P
  dsimp only [d]
  linarith




theorem exists_harperSquarefreeCoefficientCriticalEnergy_fixedProbability_of_rankinShifted
    (hshift : HarperRankinShiftedHalfMomentLowerStatement) :
    ∃ delta : ℝ, 0 < delta ∧ ∃ c : ℝ, 0 < c ∧ ∃ Y : ℕ, ∀ y : ℕ,
      Y ≤ y →
      delta ≤ Problem520.μ.real
        (halfMomentLargeEvent
          (harperSquarefreeCoefficientNormalizedEnergy y)
          (c * harperInitialCriticalScale y ^ ((1 : ℝ) / 2))) :=
  exists_harperSquarefreeCoefficientCriticalEnergy_fixedProbability
    (harperSquarefreeCoefficientHalfMomentLowerStatement_of_rankinShifted hshift)

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCompleteEulerBridge.lean.
section

open Finset MeasureTheory Set
open scoped BigOperators ComplexConjugate

namespace Erdos
namespace Problem1144





















@[simp] theorem eps_eq_problem520_epsilon (omega : Omega) (p : ℕ) :
    eps omega p = Problem520.ε omega p := rfl



noncomputable def harperCompleteEulerFactor
    (omega : Omega) (p : ℕ) (t : ℝ) : ℝ :=
  Complex.normSq
    (1 - Problem520.harperComplexPrimeTerm omega p t)⁻¹




noncomputable def harperSquareCorrectionFactor
    (omega : Omega) (p : ℕ) (t : ℝ) : ℝ :=
  Complex.normSq
    (1 - Problem520.harperComplexPrimeTerm omega p t ^ 2)⁻¹



theorem harperCompleteEulerFactor_eq_square_mul_squarefree
    (omega : Omega) {p : ℕ} (hp : p.Prime) (t : ℝ) :
    harperCompleteEulerFactor omega p t =
      harperSquareCorrectionFactor omega p t *
        Problem520.harperEulerFactor omega p t := by
  let z : ℂ := Problem520.harperComplexPrimeTerm omega p t
  have hnorm : ‖z‖ < 1 := by
    rw [Problem520.norm_harperComplexPrimeTerm omega hp.pos t]
    have hpR : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hsqrt : (1 : ℝ) < Real.sqrt (p : ℝ) := by
      rw [Real.lt_sqrt (by norm_num)]
      simpa using hpR
    exact (inv_lt_one₀ (Real.sqrt_pos.2 (by positivity))).2 hsqrt
  have hplus : 1 + z ≠ 0 := by
    intro hzero
    have hz : z = -1 := eq_neg_of_add_eq_zero_right hzero
    rw [hz] at hnorm
    norm_num at hnorm
  have hfactor : (1 - z)⁻¹ = (1 + z) * (1 - z ^ 2)⁻¹ := by
    have hsq : 1 - z ^ 2 = (1 - z) * (1 + z) := by ring
    rw [hsq, mul_inv_rev, ← mul_assoc]
    rw [mul_inv_cancel₀ hplus, one_mul]
  unfold harperCompleteEulerFactor harperSquareCorrectionFactor
  change Complex.normSq (1 - z)⁻¹ =
    Complex.normSq (1 - z ^ 2)⁻¹ *
      Problem520.harperEulerFactor omega p t
  rw [hfactor, Complex.normSq_mul]
  rw [Problem520.harperEulerFactor_eq_normSq_complex]
  rw [Complex.sq_norm]
  ring


noncomputable def harperCompleteEulerDensity
    (y : ℕ) (omega : Omega) (t : ℝ) : ℝ :=
  ∏ p ∈ (y + 1).primesBelow, harperCompleteEulerFactor omega p t


noncomputable def harperSquareCorrectionDensity
    (y : ℕ) (omega : Omega) (t : ℝ) : ℝ :=
  ∏ p ∈ (y + 1).primesBelow, harperSquareCorrectionFactor omega p t


theorem harperCompleteEulerDensity_eq_square_mul_squarefree
    (y : ℕ) (omega : Omega) (t : ℝ) :
    harperCompleteEulerDensity y omega t =
      harperSquareCorrectionDensity y omega t *
        Problem520.harperEulerDensity y omega t := by
  classical
  unfold harperCompleteEulerDensity harperSquareCorrectionDensity
    Problem520.harperEulerDensity
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  exact harperCompleteEulerFactor_eq_square_mul_squarefree omega
    (Nat.prime_of_mem_primesBelow hp) t


noncomputable def harperSquareCorrectionDenominator
    (p : ℕ) (t : ℝ) : ℝ :=
  1 + (p : ℝ)⁻¹ ^ 2 -
    2 * Real.cos (2 * (t * Real.log (p : ℝ))) / p

private theorem harperComplexPrimeTerm_sq_re
    (omega : Omega) {p : ℕ} (hp : 0 < p) (t : ℝ) :
    (Problem520.harperComplexPrimeTerm omega p t ^ 2).re =
      Real.cos (2 * (t * Real.log (p : ℝ))) / p := by
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hsqrt : Real.sqrt (p : ℝ) ≠ 0 := (Real.sqrt_pos.2 hpR).ne'
  have hsqrtSq : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) :=
    Real.sq_sqrt hpR.le
  have heps : Problem520.ε omega p ^ 2 = 1 := Problem520.ε_sq omega p
  rw [pow_two, Complex.mul_re]
  simp only [Problem520.harperComplexPrimeTerm_re,
    Problem520.harperComplexPrimeTerm_im]
  rw [Real.cos_two_mul]
  field_simp [hsqrt]
  rw [heps, hsqrtSq]
  nlinarith [Real.sin_sq_add_cos_sq (t * Real.log (p : ℝ))]

private theorem normSq_harperComplexPrimeTerm
    (omega : Omega) {p : ℕ} (hp : 0 < p) (t : ℝ) :
    Complex.normSq (Problem520.harperComplexPrimeTerm omega p t) =
      (p : ℝ)⁻¹ := by
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  rw [Complex.normSq_eq_norm_sq,
    Problem520.norm_harperComplexPrimeTerm omega hp t]
  rw [inv_pow, Real.sq_sqrt hpR.le]



theorem harperSquareCorrectionFactor_eq
    (omega : Omega) {p : ℕ} (hp : 0 < p) (t : ℝ) :
    harperSquareCorrectionFactor omega p t =
      (harperSquareCorrectionDenominator p t)⁻¹ := by
  let z : ℂ := Problem520.harperComplexPrimeTerm omega p t
  have hnorm : Complex.normSq z = (p : ℝ)⁻¹ :=
    normSq_harperComplexPrimeTerm omega hp t
  have hre : (z ^ 2).re =
      Real.cos (2 * (t * Real.log (p : ℝ))) / p :=
    harperComplexPrimeTerm_sq_re omega hp t
  have hnormsq : Complex.normSq (z ^ 2) = (p : ℝ)⁻¹ ^ 2 := by
    rw [pow_two, Complex.normSq_mul, hnorm]
    simp [pow_two]
  have hconjre : (((starRingEnd ℂ) z) ^ 2).re = (z ^ 2).re := by
    simp [pow_two, Complex.mul_re]
  unfold harperSquareCorrectionFactor harperSquareCorrectionDenominator
  change Complex.normSq (1 - z ^ 2)⁻¹ = _
  rw [Complex.normSq_inv, Complex.normSq_sub, Complex.normSq_one,
    hnormsq]
  simp only [one_mul, map_pow, hconjre, hre]
  ring_nf

theorem harperSquareCorrectionDenominator_pos
    {p : ℕ} (hp : p.Prime) (t : ℝ) :
    0 < harperSquareCorrectionDenominator p t := by
  let a : ℝ := (p : ℝ)⁻¹
  let c : ℝ := Real.cos (2 * (t * Real.log (p : ℝ)))
  have hpR : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have ha0 : 0 < a := by dsimp [a]; positivity
  have ha1 : a < 1 := by
    dsimp [a]
    exact (inv_lt_one₀ (by positivity)).2 hpR
  have hc : c ≤ 1 := by
    dsimp [c]
    exact Real.cos_le_one _
  have hre : harperSquareCorrectionDenominator p t =
      1 + a ^ 2 - 2 * a * c := by
    dsimp [harperSquareCorrectionDenominator, a, c]
    field_simp
  rw [hre]
  nlinarith [sq_pos_of_pos (sub_pos.mpr ha1)]


theorem harperSquareCorrectionDenominator_le_exp
    (p : ℕ) (t : ℝ) :
    harperSquareCorrectionDenominator p t ≤
      Real.exp ((p : ℝ)⁻¹ ^ 2 -
        2 * Real.cos (2 * (t * Real.log (p : ℝ))) / p) := by
  unfold harperSquareCorrectionDenominator
  have h := Real.add_one_le_exp
    ((p : ℝ)⁻¹ ^ 2 -
      2 * Real.cos (2 * (t * Real.log (p : ℝ))) / p)
  linarith

private theorem map_harperScheduledPrimeRangeFrom_eq_tailPrimes
    (start n : ℕ) :
    let y := Problem520.harperBlockEndpoint (start + n)
    (Problem520.harperScheduledPrimeRangeFrom y start n).map
        (Function.Embedding.subtype _) =
      ((y + 1).primesBelow.filter fun p ↦
        Problem520.harperBlockEndpoint start < p) := by
  classical
  dsimp only
  ext p
  simp only [Finset.mem_map, Finset.mem_filter, Nat.mem_primesBelow]
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hinterval :=
      (Problem520.mem_harperScheduledPrimeRangeFrom q).mp hq
    exact ⟨Nat.mem_primesBelow.mp q.property, hinterval.1⟩
  · rintro ⟨⟨hpy, hpprime⟩, hpstart⟩
    let q : Problem520.HarperPrimeIndex
        (Problem520.harperBlockEndpoint (start + n)) :=
      ⟨p, Nat.mem_primesBelow.mpr ⟨hpy, hpprime⟩⟩
    refine ⟨q, ?_, rfl⟩
    exact (Problem520.mem_harperScheduledPrimeRangeFrom q).mpr
      ⟨hpstart, by
        change p ≤ Problem520.harperBlockEndpoint (start + n)
        omega⟩

private theorem sum_primesBelow_eq_prefix_add_scheduled
    (start n : ℕ) (g : ℕ → ℝ) :
    let y := Problem520.harperBlockEndpoint (start + n)
    (∑ p ∈ (y + 1).primesBelow, g p) =
      (∑ p ∈ (Problem520.harperBlockEndpoint start + 1).primesBelow,
        g p) +
      ∑ p ∈ Problem520.harperScheduledPrimeRangeFrom y start n,
        g p.1 := by
  classical
  dsimp only
  let y := Problem520.harperBlockEndpoint (start + n)
  let A := Problem520.harperBlockEndpoint start
  have hAy : A ≤ y :=
    Problem520.monotone_harperBlockEndpoint (by omega)
  have hprefix :
      ((y + 1).primesBelow.filter fun p ↦ p ≤ A) =
        (A + 1).primesBelow := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesBelow]
    constructor
    · rintro ⟨⟨hpy, hpprime⟩, hpA⟩
      exact ⟨by omega, hpprime⟩
    · rintro ⟨hpA, hpprime⟩
      exact ⟨⟨by omega, hpprime⟩, by omega⟩
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := (y + 1).primesBelow) (p := fun p ↦ p ≤ A) (f := g)
  rw [hprefix] at hsplit
  have htail :
      (∑ p ∈ (y + 1).primesBelow.filter (fun p ↦ ¬p ≤ A), g p) =
        ∑ p ∈ Problem520.harperScheduledPrimeRangeFrom y start n,
          g p.1 := by
    let e : Problem520.HarperPrimeIndex y ↪ ℕ :=
      Function.Embedding.subtype _
    calc
      (∑ p ∈ (y + 1).primesBelow.filter (fun p ↦ ¬p ≤ A), g p) =
          ∑ p ∈ (y + 1).primesBelow.filter (fun p ↦ A < p), g p := by
            congr 1
            ext p
            simp only [Finset.mem_filter]
            constructor <;> rintro ⟨hp, hbound⟩
            · exact ⟨hp, by omega⟩
            · exact ⟨hp, by omega⟩
      _ = ∑ p ∈
          (Problem520.harperScheduledPrimeRangeFrom y start n).map e,
            g p := by
          rw [map_harperScheduledPrimeRangeFrom_eq_tailPrimes start n]
      _ = ∑ p ∈ Problem520.harperScheduledPrimeRangeFrom y start n,
            g p.1 := by
          rw [Finset.sum_map]
          rfl
  rw [htail] at hsplit
  exact hsplit.symm



theorem exists_harperSquareCorrectionDensity_scheduled_lower :
    ∃ kappa : ℝ, 0 < kappa ∧ ∃ start : ℕ,
      ∀ n : ℕ, ∀ omega : Omega, ∀ t ∈ harperLowerVerticalBand,
        kappa ≤ harperSquareCorrectionDensity
          (Problem520.harperBlockEndpoint (start + n)) omega t := by
  classical
  obtain ⟨c₀, hc₀, C₀, hC₀, c, hc, C, hC, J, hcum⟩ :=
    Problem520.exists_harperScheduledDyadicCumulativeErrorBounds
  let start : ℕ := J + 1
  let A : ℕ := Problem520.harperBlockEndpoint start
  let prefixBudget : ℝ :=
    ∑ p ∈ (A + 1).primesBelow,
      ((p : ℝ)⁻¹ ^ 2 + 2 * (p : ℝ)⁻¹)
  let oscillationBudget : ℝ :=
    Problem520.harperScheduledErrorTail
      (Problem520.harperScheduledDyadicOscillationEnvelope 1 c C) start
  let squareBudget : ℝ :=
    Problem520.harperScheduledErrorTail
      Problem520.harperScheduledSquareEnvelope start
  let K : ℝ := prefixBudget + 2 * oscillationBudget + squareBudget
  let kappa : ℝ := Real.exp (-K)
  have hkappa : 0 < kappa := by dsimp [kappa]; positivity
  refine ⟨kappa, hkappa, start, ?_⟩
  intro n omega t ht
  let y : ℕ := Problem520.harperBlockEndpoint (start + n)
  let u : Fin n → ℝ := fun _ ↦ t
  have htBand : (1 : ℝ) / 3 ≤ t ∧ t ≤ (1 : ℝ) / 2 := ht
  have htPos : 0 < t := by linarith
  have htLower : ∀ i : Fin n, (1 / 2 : ℝ) ^ (1 + 1) < |u i| := by
    intro i
    dsimp [u]
    rw [abs_of_pos htPos]
    norm_num
    linarith
  have htUpper : ∀ i : Fin n, |u i| ≤ 1 := by
    intro i
    dsimp [u]
    rw [abs_of_pos htPos]
    linarith
  have hmesh : ∀ i : Fin n,
      |u i - u i| *
        Real.log (Problem520.harperBlockEndpoint
          (start + (i : ℕ) + 1) : ℝ) ≤ 1 := by
    intro i
    simp
  have herr := hcum 1 start n y (by dsimp [start]; omega)
    (by simp [y]) u u htLower htUpper hmesh
  let S := Problem520.harperScheduledPrimeRangeFrom y start n
  let osc : ℝ :=
    ∑ p ∈ S,
      Real.cos (2 * t * Real.log (p.1 : ℝ)) / p.1
  have hoscEq :
      (∑ i : Fin n,
          Problem520.harperScheduledOscillationMass y
            (start + (i : ℕ)) (2 * t)) = osc := by
    simpa only [osc, S, mul_assoc] using
      sum_harperScheduledOscillationMass_eq_rangeFrom y start n (2 * t)
  have hoscAbs : |osc| ≤ oscillationBudget := by
    calc
      |osc| = |∑ i : Fin n,
          Problem520.harperScheduledOscillationMass y
            (start + (i : ℕ)) (2 * t)| := by rw [hoscEq]
      _ ≤ ∑ i : Fin n,
          |Problem520.harperScheduledOscillationMass y
            (start + (i : ℕ)) (2 * t)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ oscillationBudget := by simpa [oscillationBudget] using herr.2.1
  have hsquare :
      (∑ p ∈ S, (p.1 : ℝ)⁻¹ ^ 2) ≤ squareBudget := by
    rw [← sum_harperScheduledSquareMass_eq_rangeFrom y start n]
    simpa [squareBudget] using herr.2.2
  let exponent : ℕ → ℝ := fun p ↦
    (p : ℝ)⁻¹ ^ 2 -
      2 * Real.cos (2 * (t * Real.log (p : ℝ))) / p
  have htailExponent :
      (∑ p ∈ S, exponent p.1) ≤
        2 * oscillationBudget + squareBudget := by
    have hexact :
        (∑ p ∈ S, exponent p.1) =
          (∑ p ∈ S, (p.1 : ℝ)⁻¹ ^ 2) - 2 * osc := by
      dsimp [exponent, osc]
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro p hp
      ring_nf
    rw [hexact]
    have hoscLower : -oscillationBudget ≤ osc := by
      exact (neg_le_of_abs_le hoscAbs)
    linarith
  have hprefixExponent :
      (∑ p ∈ (A + 1).primesBelow, exponent p) ≤ prefixBudget := by
    dsimp [prefixBudget]
    apply Finset.sum_le_sum
    intro p hp
    have hpPrime : p.Prime := Nat.prime_of_mem_primesBelow hp
    have hpPosR : (0 : ℝ) < p := by exact_mod_cast hpPrime.pos
    have hcos := Real.neg_one_le_cos
      (2 * (t * Real.log (p : ℝ)))
    dsimp [exponent]
    have hinv : 0 ≤ (p : ℝ)⁻¹ := (inv_pos.mpr hpPosR).le
    have hdiv :
        -(2 * Real.cos (2 * (t * Real.log (p : ℝ))) / p) ≤
          2 * (p : ℝ)⁻¹ := by
      rw [div_eq_mul_inv]
      nlinarith
    linarith
  have htotalExponent :
      (∑ p ∈ (y + 1).primesBelow, exponent p) ≤ K := by
    rw [show (∑ p ∈ (y + 1).primesBelow, exponent p) =
        (∑ p ∈ (A + 1).primesBelow, exponent p) +
          ∑ p ∈ S, exponent p.1 by
      simpa only [y, A, S] using
        sum_primesBelow_eq_prefix_add_scheduled start n exponent]
    dsimp [K]
    linarith
  let denominatorProduct : ℝ :=
    ∏ p ∈ (y + 1).primesBelow,
      harperSquareCorrectionDenominator p t
  have hdenomPos : 0 < denominatorProduct := by
    dsimp [denominatorProduct]
    apply Finset.prod_pos
    intro p hp
    exact harperSquareCorrectionDenominator_pos
      (Nat.prime_of_mem_primesBelow hp) t
  have hdenomExp : denominatorProduct ≤ Real.exp K := by
    calc
      denominatorProduct ≤
          ∏ p ∈ (y + 1).primesBelow, Real.exp (exponent p) := by
        dsimp [denominatorProduct]
        apply Finset.prod_le_prod₀
        · intro p hp
          exact (harperSquareCorrectionDenominator_pos
            (Nat.prime_of_mem_primesBelow hp) t).le
        · intro p hp
          simpa only [exponent] using
            harperSquareCorrectionDenominator_le_exp p t
      _ = Real.exp (∑ p ∈ (y + 1).primesBelow, exponent p) := by
        rw [Real.exp_sum]
      _ ≤ Real.exp K := Real.exp_le_exp.mpr htotalExponent
  have hdensity :
      harperSquareCorrectionDensity y omega t = denominatorProduct⁻¹ := by
    unfold harperSquareCorrectionDensity
    calc
      (∏ p ∈ (y + 1).primesBelow,
          harperSquareCorrectionFactor omega p t) =
          ∏ p ∈ (y + 1).primesBelow,
            (harperSquareCorrectionDenominator p t)⁻¹ := by
        apply Finset.prod_congr rfl
        intro p hp
        exact harperSquareCorrectionFactor_eq omega
          (Nat.Prime.pos (Nat.prime_of_mem_primesBelow hp)) t
      _ = denominatorProduct⁻¹ := by
        rw [Finset.prod_inv_distrib]
  rw [show harperSquareCorrectionDensity
      (Problem520.harperBlockEndpoint (start + n)) omega t =
        harperSquareCorrectionDensity y omega t by rfl, hdensity]
  have hkappaEq : kappa = (Real.exp K)⁻¹ := by
    dsimp [kappa]
    rw [Real.exp_neg]
  rw [hkappaEq]
  exact inv_anti₀ hdenomPos hdenomExp




noncomputable def harperCompleteEulerSetEnergy
    (y : ℕ) (I : Set ℝ) (omega : Omega) : ℝ :=
  (∫ t in I, harperCompleteEulerDensity y omega t) /
    Real.log (y : ℝ)

theorem harperCompleteEulerDensity_nonneg
    (y : ℕ) (omega : Omega) (t : ℝ) :
    0 ≤ harperCompleteEulerDensity y omega t := by
  unfold harperCompleteEulerDensity harperCompleteEulerFactor
  exact Finset.prod_nonneg fun p hp ↦ Complex.normSq_nonneg _

theorem continuous_harperSquareCorrectionFactor_vertical
    (omega : Omega) {p : ℕ} (hp : p.Prime) :
    Continuous (fun t : ℝ ↦ harperSquareCorrectionFactor omega p t) := by
  rw [show (fun t : ℝ ↦ harperSquareCorrectionFactor omega p t) =
      fun t ↦ (harperSquareCorrectionDenominator p t)⁻¹ by
    funext t
    exact harperSquareCorrectionFactor_eq omega hp.pos t]
  have hd : Continuous (fun t : ℝ => harperSquareCorrectionDenominator p t) := by
    unfold harperSquareCorrectionDenominator
    fun_prop
  exact hd.inv₀ (fun t => (harperSquareCorrectionDenominator_pos hp t).ne')

theorem continuous_harperSquareCorrectionDensity_vertical
    (y : ℕ) (omega : Omega) :
    Continuous (fun t : ℝ ↦ harperSquareCorrectionDensity y omega t) := by
  unfold harperSquareCorrectionDensity
  exact continuous_finsetProd (y + 1).primesBelow fun p hp ↦
    continuous_harperSquareCorrectionFactor_vertical omega
      (Nat.prime_of_mem_primesBelow hp)

theorem continuous_harperCompleteEulerDensity_vertical
    (y : ℕ) (omega : Omega) :
    Continuous (fun t : ℝ ↦ harperCompleteEulerDensity y omega t) := by
  rw [show (fun t : ℝ ↦ harperCompleteEulerDensity y omega t) =
      fun t ↦ harperSquareCorrectionDensity y omega t *
        Problem520.harperEulerDensity y omega t by
    funext t
    exact harperCompleteEulerDensity_eq_square_mul_squarefree y omega t]
  exact (continuous_harperSquareCorrectionDensity_vertical y omega).mul
    (Problem520.continuous_harperEulerDensity_vertical y omega)

theorem integrableOn_harperCompleteEulerDensity_lowerBand
    (y : ℕ) (omega : Omega) :
    IntegrableOn (harperCompleteEulerDensity y omega)
      harperLowerVerticalBand := by
  rw [show harperLowerVerticalBand =
      Set.Icc ((1 : ℝ) / 3) ((1 : ℝ) / 2) by rfl]
  exact (continuous_harperCompleteEulerDensity_vertical y omega).continuousOn
    |>.integrableOn_compact isCompact_Icc



theorem mul_harperEulerSetEnergy_le_complete_of_squareCorrection_lower
    {y : ℕ} (hy : 1 < y) {kappa : ℝ}
    (omega : Omega)
    (hlower : ∀ t ∈ harperLowerVerticalBand,
      kappa ≤ harperSquareCorrectionDensity y omega t) :
    kappa * Problem520.harperEulerSetEnergy
        y harperLowerVerticalBand omega ≤
      harperCompleteEulerSetEnergy y harperLowerVerticalBand omega := by
  let squarefree : ℝ → ℝ := fun t ↦
    Problem520.harperEulerDensity y omega t
  let complete : ℝ → ℝ := fun t ↦
    harperCompleteEulerDensity y omega t
  have hsquarefree : IntegrableOn squarefree harperLowerVerticalBand := by
    rw [show harperLowerVerticalBand =
        Set.Icc ((1 : ℝ) / 3) ((1 : ℝ) / 2) by rfl]
    exact (Problem520.continuous_harperEulerDensity_vertical y omega).continuousOn
      |>.integrableOn_compact isCompact_Icc
  have hcomplete : IntegrableOn complete harperLowerVerticalBand := by
    simpa only [complete] using
      integrableOn_harperCompleteEulerDensity_lowerBand y omega
  have hpoint : ∀ t ∈ harperLowerVerticalBand,
      kappa * squarefree t ≤ complete t := by
    intro t ht
    rw [show complete t =
        harperSquareCorrectionDensity y omega t * squarefree t by
      simpa only [complete, squarefree] using
        harperCompleteEulerDensity_eq_square_mul_squarefree y omega t]
    exact mul_le_mul_of_nonneg_right (hlower t ht)
      (Problem520.harperEulerDensity_nonneg y omega t)
  have hint :
      (∫ t in harperLowerVerticalBand, kappa * squarefree t) ≤
        ∫ t in harperLowerVerticalBand, complete t :=
    setIntegral_mono_on (hsquarefree.const_mul kappa) hcomplete
      measurableSet_harperLowerVerticalBand hpoint
  rw [integral_const_mul] at hint
  have hlog : 0 ≤ Real.log (y : ℝ) :=
    (Real.log_pos (by exact_mod_cast hy)).le
  unfold Problem520.harperEulerSetEnergy harperCompleteEulerSetEnergy
  change kappa * ((∫ t in harperLowerVerticalBand, squarefree t) /
      Real.log (y : ℝ)) ≤
    (∫ t in harperLowerVerticalBand, complete t) / Real.log (y : ℝ)
  calc
    kappa * ((∫ t in harperLowerVerticalBand, squarefree t) /
        Real.log (y : ℝ)) =
      (kappa * ∫ t in harperLowerVerticalBand, squarefree t) /
        Real.log (y : ℝ) := by ring
    _ ≤ (∫ t in harperLowerVerticalBand, complete t) /
        Real.log (y : ℝ) := div_le_div_of_nonneg_right hint hlog

private theorem self_le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [pow_succ]
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
      omega

private theorem self_le_harperBlockEndpoint (j : ℕ) :
    j ≤ Problem520.harperBlockEndpoint j := by
  unfold Problem520.harperBlockEndpoint
  have hmiddle : j ≤ 16 * 2 ^ j := by
    have hpow := self_le_two_pow j
    have hpos : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
    omega
  exact hmiddle.trans (self_le_two_pow (16 * 2 ^ j))





theorem
    exists_harperCompleteLowerVerticalBandEnergy_fixedProbability_unconditional :
    ∃ delta : ℝ, 0 < delta ∧ ∃ c : ℝ, 0 < c ∧ ∃ start : ℕ,
      ∀ n : ℕ,
        delta ≤ Problem520.μ.real
          {omega |
            c * harperInitialCriticalScale
                (Problem520.harperBlockEndpoint (start + n)) ≤
              harperCompleteEulerSetEnergy
                (Problem520.harperBlockEndpoint (start + n))
                harperLowerVerticalBand omega} := by
  obtain ⟨delta, hdelta, c, hc, Y, hlowerEnergy⟩ :=
    exists_harperLowerVerticalBandEnergy_fixedProbability_unconditional
  obtain ⟨kappa, hkappa, start₀, hlowerCorrection⟩ :=
    exists_harperSquareCorrectionDensity_scheduled_lower
  let start : ℕ := start₀ + Y
  refine ⟨delta, hdelta, kappa * c, mul_pos hkappa hc, start, ?_⟩
  intro n
  let y : ℕ := Problem520.harperBlockEndpoint (start + n)
  have hYindex : Y ≤ start + n := by dsimp [start]; omega
  have hYy : Y ≤ y :=
    hYindex.trans (self_le_harperBlockEndpoint (start + n))
  have hy4 : 4 ≤ y := by
    exact (by omega : 4 ≤ 16).trans
      (Problem520.harperBlockEndpoint_ge_sixteen (start + n))
  have hprob := hlowerEnergy y hYy hy4
  have hcorrection : ∀ omega : Omega, ∀ t ∈ harperLowerVerticalBand,
      kappa ≤ harperSquareCorrectionDensity y omega t := by
    intro omega t ht
    have hindex : start + n = start₀ + (Y + n) := by
      dsimp [start]
      omega
    simpa only [y, hindex] using
      hlowerCorrection (Y + n) omega t ht
  have hsubset :
      {omega |
        c * harperInitialCriticalScale y ≤
          Problem520.harperEulerSetEnergy
            y harperLowerVerticalBand omega} ⊆
      {omega |
        (kappa * c) * harperInitialCriticalScale y ≤
          harperCompleteEulerSetEnergy
            y harperLowerVerticalBand omega} := by
    intro omega homega
    have htransfer :=
      mul_harperEulerSetEnergy_le_complete_of_squareCorrection_lower
        (show 1 < y by omega) omega (hcorrection omega)
    have hmul :
        kappa * (c * harperInitialCriticalScale y) ≤
          kappa * Problem520.harperEulerSetEnergy
            y harperLowerVerticalBand omega :=
      mul_le_mul_of_nonneg_left homega hkappa.le
    change (kappa * c) * harperInitialCriticalScale y ≤ _
    rw [mul_assoc]
    exact hmul.trans htransfer
  change delta ≤ Problem520.μ.real
    {omega |
      (kappa * c) * harperInitialCriticalScale y ≤
        harperCompleteEulerSetEnergy y harperLowerVerticalBand omega}
  exact hprob.trans (measureReal_mono hsubset)

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateSpectralIntegrability.lean.
section

open MeasureTheory Set
open scoped BigOperators

namespace Erdos.Problem1144


theorem candidate_integral_GSquarefree_sq_le (N : ℕ) :
    (∫ ω, GSquarefree ω N ^ 2 ∂mu) ≤ (N : ℝ) := by
  simp only [GSquarefree, candidate_gSquarefree_eq_problem520]
  have hh := Problem520.integral_sq_sum_f_finset_le_card (Finset.Icc 1 N)
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at hh
  exact hh


theorem candidate_integrable_squarefreeLog_pow (t : ℝ) (k : ℕ) :
    Integrable (fun ω => harperCandidateSquarefreeLogProcess ω t ^ k) mu := by
  apply Integrable.of_bound
    ((measurable_harperCandidateSquarefreeLogProcess.comp
      measurable_prodMk_right).pow_const k).aestronglyMeasurable
    (Real.exp (t / 2) ^ k)
  filter_upwards [] with ω
  rw [norm_pow, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _)
    (candidate_squarefree_log_abs_le_exp_half ω le_rfl) _



theorem candidate_integral_squarefreeLog_sq_le_one (t : ℝ) :
    (∫ ω, harperCandidateSquarefreeLogProcess ω t ^ 2 ∂mu) ≤ 1 := by
  simp_rw [harperCandidateSquarefreeLogProcess_eq_quotient, div_pow]
  rw [integral_div]
  have hexp : Real.exp (t / 2) ^ 2 = Real.exp t := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [hexp, div_le_one (Real.exp_pos t)]
  exact (candidate_integral_GSquarefree_sq_le _).trans
    (Nat.floor_le (Real.exp_pos t).le)


theorem candidate_integral_abs_squarefreeLog_le_two (t : ℝ) :
    (∫ ω, |harperCandidateSquarefreeLogProcess ω t| ∂mu) ≤ 2 := by
  have hfirst : Integrable (fun ω => harperCandidateSquarefreeLogProcess ω t) mu := by
    simpa only [pow_one] using candidate_integrable_squarefreeLog_pow t 1
  have hsecond := candidate_integrable_squarefreeLog_pow t 2
  have h := integral_mono hfirst.abs (hsecond.add (integrable_const (1 : ℝ)))
    (fun ω => show |harperCandidateSquarefreeLogProcess ω t| ≤
        harperCandidateSquarefreeLogProcess ω t ^ 2 + 1 by
      nlinarith [sq_nonneg (|harperCandidateSquarefreeLogProcess ω t| - 1),
        sq_abs (harperCandidateSquarefreeLogProcess ω t)])
  simp only [Pi.add_apply] at h
  rw [integral_add hsecond (integrable_const (1 : ℝ))] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  linarith [candidate_integral_squarefreeLog_sq_le_one t]



theorem candidate_integrable_squarefree_damped_product {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun z : ℝ × Omega => Real.exp (-σ * z.1) *
      harperCandidateSquarefreeLogProcess z.2 z.1) ((volume.restrict (Ioi 0)).prod mu) := by
  let F : ℝ × Omega → ℝ := fun z => Real.exp (-σ * z.1) *
    harperCandidateSquarefreeLogProcess z.2 z.1
  have hF : Measurable F :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_fst)).mul
      (measurable_harperCandidateSquarefreeLogProcess.comp measurable_swap)
  have hexp : IntegrableOn (fun t : ℝ => Real.exp (-σ * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hσ) 0
  apply (integrable_prod_iff hF.aestronglyMeasurable).mpr
  constructor
  · apply ae_of_all
    intro t
    have hi : Integrable (fun ω => harperCandidateSquarefreeLogProcess ω t) mu := by
      simpa only [pow_one] using candidate_integrable_squarefreeLog_pow t 1
    exact hi.const_mul (Real.exp (-σ * t))
  · apply (hexp.mul_const 2).mono'
      hF.norm.aestronglyMeasurable.integral_prod_right'
    filter_upwards [] with t
    change ‖∫ ω, ‖Real.exp (-σ * t) * harperCandidateSquarefreeLogProcess ω t‖ ∂mu‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp_rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (candidate_integral_abs_squarefreeLog_le_two t)
      (Real.exp_pos _).le



theorem candidate_squarefree_damped_integrable_of_integrableOn
    (ω : Omega) (σ : ℝ)
    (h : IntegrableOn (fun t => Real.exp (-σ * t) *
      harperCandidateSquarefreeLogProcess ω t) (Ioi 0)) :
    Integrable (fun t => Real.exp (-σ * t) * harperCandidateSquarefreeLogProcess ω t) := by
  have hneg : IntegrableOn (fun t => Real.exp (-σ * t) *
      harperCandidateSquarefreeLogProcess ω t) (Iio 0) := by
    apply (integrableOn_zero (μ := volume) (s := Iio (0 : ℝ))).congr_fun
      _ measurableSet_Iio
    intro t ht
    change t < 0 at ht
    simp [harperCandidateSquarefreeLogProcess, not_le.mpr ht]
  have hpos : IntegrableOn (fun t => Real.exp (-σ * t) *
      harperCandidateSquarefreeLogProcess ω t) (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi'
      (by simp : volume ({(0 : ℝ)} : Set ℝ) ≠ ⊤)).mpr h
  simpa only [Iio_union_Ici, integrableOn_univ] using hneg.union hpos



theorem candidate_ae_integrable_squarefree_damped {σ : ℝ} (hσ : 0 < σ) :
    ∀ᵐ ω ∂mu, Integrable (fun t => Real.exp (-σ * t) *
      harperCandidateSquarefreeLogProcess ω t) := by
  filter_upwards [(candidate_integrable_squarefree_damped_product hσ).prod_left_ae] with ω hω
  exact candidate_squarefree_damped_integrable_of_integrableOn ω σ hω



theorem candidateCylinderLaw_ae_integrable_squarefree_damped
    (s : Finset ℕ) (η : s → Bool) {σ : ℝ} (hσ : 0 < σ) :
    ∀ᵐ ω ∂candidateCylinderLaw s η, Integrable (fun t => Real.exp (-σ * t) *
      harperCandidateSquarefreeLogProcess ω t) :=
  ProbabilityTheory.cond_absolutelyContinuous.ae_le
    (candidate_ae_integrable_squarefree_damped hσ)



theorem candidate_ae_fourier_angular_eq_zeta_mul {σ : ℝ} (hσ : 0 < σ) :
    ∀ᵐ ω ∂mu, ∀ τ : ℝ,
      Fourier.fourierIntegral Real.fourierChar volume
        (fun t => ((Real.exp (-σ * t) * harperCandidateLogProcess ω t : ℝ) : ℂ))
        (τ / (2 * Real.pi)) =
      riemannZeta (((1 + 2 * σ : ℝ) : ℂ) + ((2 * τ : ℝ) : ℂ) * Complex.I) *
      Fourier.fourierIntegral Real.fourierChar volume
        (fun t => ((Real.exp (-σ * t) *
          harperCandidateSquarefreeLogProcess ω t : ℝ) : ℂ)) (τ / (2 * Real.pi)) := by
  filter_upwards [candidate_ae_integrable_squarefree_damped hσ] with ω hω
  exact harperCandidateLogProcess_fourier_angular_eq_zeta_mul ω hσ hω.ofReal



theorem candidateCylinderLaw_ae_fourier_angular_eq_zeta_mul
    (s : Finset ℕ) (η : s → Bool) {σ : ℝ} (hσ : 0 < σ) :
    ∀ᵐ ω ∂candidateCylinderLaw s η, ∀ τ : ℝ,
      Fourier.fourierIntegral Real.fourierChar volume
        (fun t => ((Real.exp (-σ * t) * harperCandidateLogProcess ω t : ℝ) : ℂ))
        (τ / (2 * Real.pi)) =
      riemannZeta (((1 + 2 * σ : ℝ) : ℂ) + ((2 * τ : ℝ) : ℂ) * Complex.I) *
      Fourier.fourierIntegral Real.fourierChar volume
        (fun t => ((Real.exp (-σ * t) *
          harperCandidateSquarefreeLogProcess ω t : ℝ) : ℂ)) (τ / (2 * Real.pi)) :=
  ProbabilityTheory.cond_absolutelyContinuous.ae_le
    (candidate_ae_fourier_angular_eq_zeta_mul hσ)

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateEnergyFlipArithmetic.lean.
section

open MeasureTheory Set
open scoped BigOperators

namespace Erdos.Problem1144



theorem candidate_gSquarefree_flip_singleton
    (ω : Omega) {p : ℕ} (hp : p.Prime) (n : ℕ) :
    gSquarefree (freshSignFlip {p} ω) n =
      if p ∣ n then -gSquarefree ω n else gSquarefree ω n := by
  classical
  by_cases hn : Squarefree n
  · have hmem : p ∈ sfKernel n ↔ p ∣ n := by
      rw [mem_sfKernel_iff_odd_factorization]
      by_cases hd : p ∣ n
      · rw [Nat.factorization_eq_one_of_squarefree hn hp hd]
        simp [hd]
      · rw [Nat.factorization_eq_zero_of_not_dvd hd]
        simp [hd]
    simp only [gSquarefree_of_squarefree _ hn, f_freshSignFlip_singleton, hmem]
  · simp [gSquarefree, hn]



theorem candidate_gSquarefree_flip_recurrence
    (ω : Omega) {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : 0 < n) :
    gSquarefree (freshSignFlip {p} ω) n + eps ω p *
      (if p ∣ n then gSquarefree (freshSignFlip {p} ω) (n / p) else 0) =
    gSquarefree ω n - eps ω p *
      (if p ∣ n then gSquarefree ω (n / p) else 0) := by
  classical
  by_cases hd : p ∣ n
  · simp only [if_pos hd]
    by_cases hsq : Squarefree n
    · have hq : Squarefree (n / p) := hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hd)
      simpa only [gSquarefree_of_squarefree _ hsq,
        gSquarefree_of_squarefree _ hq, if_pos hd] using
          oneCoordinateFlip_coefficient_recurrence p hp ω hn
    · rw [gSquarefree_of_not_squarefree _ hsq,
        gSquarefree_of_not_squarefree _ hsq, zero_add, zero_sub]
      by_cases hq : Squarefree (n / p)
      · have hpq : p ∣ n / p := by
          by_contra h
          have hcop := hp.coprime_iff_not_dvd.mpr h
          have h := (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, hq⟩
          rw [Nat.mul_div_cancel' hd] at h
          exact hsq h
        rw [candidate_gSquarefree_flip_singleton ω hp, if_pos hpq]
        ring
      · simp only [gSquarefree_of_not_squarefree _ hq]
        ring
  · rw [candidate_gSquarefree_flip_singleton ω hp, if_neg hd]
    simp only [if_neg hd, mul_zero, add_zero, sub_zero]


theorem candidate_GSquarefree_flip_recurrence
    (ω : Omega) {p : ℕ} (hp : p.Prime) (N : ℕ) :
    GSquarefree (freshSignFlip {p} ω) N +
      eps ω p * GSquarefree (freshSignFlip {p} ω) (N / p) =
    GSquarefree ω N - eps ω p * GSquarefree ω (N / p) := by
  classical
  unfold GSquarefree
  rw [← sum_dvd_div_eq_sum_Icc_div
      (gSquarefree (freshSignFlip {p} ω)) N p hp.pos,
    ← sum_dvd_div_eq_sum_Icc_div (gSquarefree ω) N p hp.pos,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun n hn =>
    candidate_gSquarefree_flip_recurrence ω hp (Finset.mem_Icc.mp hn).1



theorem candidate_squarefree_log_prime_translate
    (ω : Omega) {p : ℕ} (hp : 0 < p) (t : ℝ) :
    Real.exp (-Real.log p / 2) *
      harperCandidateSquarefreeLogProcess ω (t - Real.log p) =
    GSquarefree ω (⌊Real.exp t⌋₊ / p) / Real.exp (t / 2) := by
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hcut : ⌊Real.exp (t - Real.log p)⌋₊ = ⌊Real.exp t⌋₊ / p := by
    rw [Real.exp_sub, Real.exp_log hpR, Nat.floor_div_natCast]
  rw [harperCandidateSquarefreeLogProcess_eq_quotient, hcut,
    show (t - Real.log p) / 2 = t / 2 + (-Real.log p / 2) by ring, Real.exp_add]
  field_simp


theorem candidate_squarefree_log_flip_recurrence
    (ω : Omega) {p : ℕ} (hp : p.Prime) (t : ℝ) :
    harperCandidateSquarefreeLogProcess (freshSignFlip {p} ω) t +
      (eps ω p * Real.exp (-Real.log p / 2)) *
        harperCandidateSquarefreeLogProcess (freshSignFlip {p} ω) (t - Real.log p) =
    harperCandidateSquarefreeLogProcess ω t -
      (eps ω p * Real.exp (-Real.log p / 2)) *
        harperCandidateSquarefreeLogProcess ω (t - Real.log p) := by
  simp only [mul_assoc]
  rw [candidate_squarefree_log_prime_translate _ hp.pos,
    candidate_squarefree_log_prime_translate _ hp.pos]
  simp only [harperCandidateSquarefreeLogProcess_eq_quotient,
    ← mul_div_assoc, ← add_div, ← sub_div]
  rw [candidate_GSquarefree_flip_recurrence ω hp]



theorem candidate_prime_log_translation_coefficient_le
    {p : ℕ} (hp : p.Prime) : Real.exp (-Real.log p / 2) ≤ 3 / 4 := by
  have hpos := Real.exp_pos (-Real.log (p : ℝ) / 2)
  have hsq : Real.exp (-Real.log (p : ℝ) / 2) ^ 2 = (p : ℝ)⁻¹ := by
    rw [pow_two, ← Real.exp_add,
      show -Real.log (p : ℝ) / 2 + -Real.log p / 2 = -Real.log p by ring,
      Real.exp_neg, Real.exp_log (Nat.cast_pos.mpr hp.pos)]
  have hi : (p : ℝ)⁻¹ ≤ 1 / 2 := by
    simpa only [one_div] using
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
        (by exact_mod_cast hp.two_le : (2 : ℝ) ≤ p)
  nlinarith

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateGaussianThinning.lean.
section

open Finset

namespace Erdos.Problem1144

open Classical in



theorem candidate_exists_large_pairwise_subset {ι : Type*}
    (s : Finset ι) (R : ι → ι → Prop) (hR : Symmetric R) (d : ℕ)
    (hdegree : ∀ i ∈ s, (s.filter fun j => j ≠ i ∧ R i j).card ≤ d) :
    ∃ J : Finset ι, J ⊆ s ∧ (J : Set ι).Pairwise (fun i j => ¬ R i j) ∧
      s.card ≤ (d + 1) * J.card := by
  classical
  revert hdegree
  refine Finset.strongInductionOn s ?_
  intro s ih hdegree
  by_cases hs : s = ∅
  · subst s
    exact ⟨∅, Subset.rfl, by simp, by simp⟩
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hs
  let B := insert a (s.filter fun j => j ≠ a ∧ R a j)
  let rest := s \ B
  have hrest : rest ⊆ s := Finset.sdiff_subset
  have haRest : a ∉ rest := by simp [rest, B]
  have hproper : rest ⊂ s := Finset.ssubset_iff_subset_ne.mpr
    ⟨hrest, fun h => haRest (h.symm ▸ ha)⟩
  have hrestDegree (i : ι) (hi : i ∈ rest) :
      (rest.filter fun j => j ≠ i ∧ R i j).card ≤ d :=
    (Finset.card_le_card (Finset.filter_subset_filter _ hrest)).trans (hdegree i (hrest hi))
  obtain ⟨J, hJ, hpair, hcard⟩ := ih rest hproper hrestDegree
  have hnot (b : ι) (hb : b ∈ J) : b ≠ a ∧ ¬ R a b := by
    have hbRest := Finset.mem_sdiff.mp (hJ hb)
    have hba : b ≠ a := by
      intro h
      subst b
      exact hbRest.2 (Finset.mem_insert_self _ _)
    refine ⟨hba, ?_⟩
    intro hbad
    exact hbRest.2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨hbRest.1, hba, hbad⟩))
  have haJ : a ∉ J := fun h => haRest (hJ h)
  refine ⟨insert a J, ?_, ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ha
    · exact hrest (hJ hi)
  · intro i hi j hj hij
    by_cases hia : i = a
    · subst i
      have hjJ : j ∈ J := (Finset.mem_insert.mp hj).resolve_left (Ne.symm hij)
      exact (hnot j hjJ).2
    · have hiJ : i ∈ J := (Finset.mem_insert.mp hi).resolve_left hia
      by_cases hja : j = a
      · subst j
        exact fun h => (hnot i hiJ).2 (hR h)
      · have hjJ : j ∈ J := (Finset.mem_insert.mp hj).resolve_left hja
        exact hpair hiJ hjJ hij
  · have hB : B.card ≤ d + 1 :=
      (Finset.card_insert_le a _).trans (Nat.add_le_add_right (hdegree a ha) 1)
    have hsCard : s.card ≤ rest.card + B.card := Finset.card_le_card_sdiff_add_card
    rw [Finset.card_insert_of_notMem haJ]
    nlinarith

open Classical in



theorem candidate_exists_large_weakly_correlated_subset {ι : Type*}
    (s : Finset ι) (C : ι → ι → ℝ) (hC : ∀ i j, C i j = C j i)
    (r : ℝ) (d : ℕ)
    (hdegree : ∀ i ∈ s, (s.filter fun j => j ≠ i ∧ r < |C i j|).card ≤ d) :
    ∃ J : Finset ι, J ⊆ s ∧ (J : Set ι).Pairwise (fun i j => |C i j| ≤ r) ∧
      s.card ≤ (d + 1) * J.card := by
  obtain ⟨J, hJ, hpair, hcard⟩ := candidate_exists_large_pairwise_subset
    s (fun i j => r < |C i j|) (by intro i j h; simpa only [hC j i] using h) d hdegree
  exact ⟨J, hJ, fun _ hi _ hj hij => le_of_not_gt (hpair hi hj hij), hcard⟩

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperRankinParseval.lean.
section

open Finset MeasureTheory Set
open scoped BigOperators ComplexConjugate

namespace Erdos
namespace Problem1144

noncomputable section










private theorem integrableOn_rankinTail
    {m : ℝ} (hm : 1 ≤ m) {a : ℝ} (ha : 0 ≤ a) (c : ℝ) :
    IntegrableOn (fun z : ℝ ↦
      if m ≤ z then (c / z ^ 2) * z ^ (-a) else 0) (Ioi (1 : ℝ)) := by
  have hexp : -2 - a < (-1 : ℝ) := by linarith
  have hm0 : 0 < m := zero_lt_one.trans_le hm
  have hpow : IntegrableOn (fun z : ℝ ↦ c * z ^ (-2 - a)) (Ioi m) :=
    (integrableOn_Ioi_rpow_of_lt hexp hm0).const_mul c
  have hpowIci : IntegrableOn (fun z : ℝ ↦ c * z ^ (-2 - a)) (Ici m) :=
    hpow.congr_set_ae Ioi_ae_eq_Ici.symm
  have htermIci : IntegrableOn
      (fun z : ℝ ↦ (c / z ^ 2) * z ^ (-a)) (Ici m) := by
    apply hpowIci.congr_fun
    · intro z hz
      have hzpos : 0 < z := hm0.trans_le hz
      change c * z ^ (-2 - a) = (c / z ^ (2 : ℕ)) * z ^ (-a)
      rw [show z ^ (2 : ℕ) = z ^ (2 : ℝ) by norm_num,
        div_eq_mul_inv, ← Real.rpow_neg hzpos.le]
      calc
        c * z ^ (-2 - a) = c * z ^ ((-2 : ℝ) + (-a)) := by ring
        _ = c * (z ^ (-2 : ℝ) * z ^ (-a)) := by
          rw [Real.rpow_add hzpos]
        _ = c * z ^ (-2 : ℝ) * z ^ (-a) := by ring
    · exact measurableSet_Ici
  rw [← integrable_indicator_iff measurableSet_Ioi]
  have hi := htermIci.integrable_indicator measurableSet_Ici
  apply hi.congr
  filter_upwards [volume.ae_ne (1 : ℝ)] with z hzOne
  by_cases hz : m ≤ z
  · have hz1 : 1 ≤ z := hm.trans hz
    have hzgt : 1 < z := lt_of_le_of_ne hz1 (Ne.symm hzOne)
    simp [Set.indicator, hz, hzgt]
  · simp [Set.indicator, hz]




private theorem integral_rankinTail
    {m : ℝ} (hm : 1 ≤ m) {a : ℝ} (ha : 0 ≤ a) (c : ℝ) :
    (∫ z in Ioi (1 : ℝ),
        if m ≤ z then (c / z ^ 2) * z ^ (-a) else 0) =
      c / (1 + a) * m ^ (-(1 + a)) := by
  have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hexp : -2 - a < (-1 : ℝ) := by linarith
  calc
    (∫ z in Ioi (1 : ℝ),
        if m ≤ z then (c / z ^ 2) * z ^ (-a) else 0) =
        ∫ z in Ici m, (c / z ^ 2) * z ^ (-a) := by
      rw [← integral_indicator measurableSet_Ioi,
        ← integral_indicator measurableSet_Ici]
      apply integral_congr_ae
      filter_upwards [volume.ae_ne (1 : ℝ)] with z hzOne
      by_cases hz : m ≤ z
      · have hz1 : 1 ≤ z := hm.trans hz
        have hzgt : 1 < z := lt_of_le_of_ne hz1 (Ne.symm hzOne)
        simp [Set.indicator, hz, hzgt]
      · simp [Set.indicator, hz]
    _ = ∫ z in Ioi m, (c / z ^ 2) * z ^ (-a) :=
      integral_Ici_eq_integral_Ioi
    _ = ∫ z in Ioi m, c * z ^ (-2 - a) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro z hz
      have hzpos : 0 < z := hm0.trans hz
      change (c / z ^ (2 : ℕ)) * z ^ (-a) = c * z ^ (-2 - a)
      rw [show z ^ (2 : ℕ) = z ^ (2 : ℝ) by norm_num,
        div_eq_mul_inv, ← Real.rpow_neg hzpos.le]
      calc
        c * z ^ (-2 : ℝ) * z ^ (-a) =
            c * (z ^ (-2 : ℝ) * z ^ (-a)) := by ring
        _ = c * z ^ ((-2 : ℝ) + (-a)) := by
          rw [Real.rpow_add hzpos]
        _ = c * z ^ (-2 - a) := by ring
    _ = c * ∫ z in Ioi m, z ^ (-2 - a) := by
      rw [integral_const_mul]
    _ = c / (1 + a) * m ^ (-(1 + a)) := by
      rw [integral_Ioi_rpow_of_lt hexp hm0]
      have hden : 1 + a ≠ 0 := ne_of_gt (by linarith)
      rw [show -2 - a + 1 = -(1 + a) by ring]
      field_simp [hden]


theorem harperSquarefreeShiftedSmoothEnergy_eq_sum_powerset_max
    (omega : Problem520.Omega) (y : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    harperSquarefreeShiftedSmoothEnergy y a omega =
      ∑ S ∈ (y + 1).primesBelow.powerset,
        ∑ T ∈ (y + 1).primesBelow.powerset,
          (Problem520.freshCharacter omega S *
              Problem520.freshCharacter omega T) /
              (1 + a) *
            (max (Problem520.freshProduct S : ℝ)
              (Problem520.freshProduct T : ℝ)) ^ (-(1 + a)) := by
  classical
  let P : Finset (Finset ℕ) := (y + 1).primesBelow.powerset
  have hprodOne (S : Finset ℕ) (hS : S ∈ P) :
      (1 : ℝ) ≤ Problem520.freshProduct S := by
    have hsub : S ⊆ (y + 1).primesBelow := by
      simpa only [P, Finset.mem_powerset] using hS
    have hnat : 0 < Problem520.freshProduct S :=
      Problem520.freshProduct_pos_of_primes fun p hp ↦
        Nat.prime_of_mem_primesBelow (hsub hp)
    exact_mod_cast hnat
  have hmaxOne (S : Finset ℕ) (hS : S ∈ P)
      (T : Finset ℕ) (hT : T ∈ P) :
      (1 : ℝ) ≤ max (Problem520.freshProduct S : ℝ)
        (Problem520.freshProduct T : ℝ) :=
    (hprodOne S hS).trans (le_max_left _ _)
  unfold harperSquarefreeShiftedSmoothEnergy
  calc
    (∫ z in Ioi (1 : ℝ),
        (|Problem520.ΨReal omega z y| ^ 2 / z ^ 2) * z ^ (-a)) =
        ∫ z in Ioi (1 : ℝ),
          ∑ S ∈ P, ∑ T ∈ P,
            if max (Problem520.freshProduct S : ℝ)
                (Problem520.freshProduct T : ℝ) ≤ z then
              ((Problem520.freshCharacter omega S *
                  Problem520.freshCharacter omega T) / z ^ 2) * z ^ (-a)
            else 0 := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro z hz
      change
        (|Problem520.ΨReal omega z y| ^ 2 / z ^ 2) * z ^ (-a) = _
      rw [Problem520.abs_ΨReal_sq_eq_sum_powerset_maxIndicator omega y
        ((by norm_num : (0 : ℝ) ≤ 1).trans hz.le)]
      change
        ((∑ S ∈ P, ∑ T ∈ P,
          if max (Problem520.freshProduct S : ℝ)
              (Problem520.freshProduct T : ℝ) ≤ z then
            Problem520.freshCharacter omega S *
              Problem520.freshCharacter omega T else 0) / z ^ 2) * z ^ (-a) = _
      simp_rw [Finset.sum_div, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro S hS
      apply Finset.sum_congr rfl
      intro T hT
      by_cases hmax : max (Problem520.freshProduct S : ℝ)
          (Problem520.freshProduct T : ℝ) ≤ z <;> simp [hmax]
    _ = ∑ S ∈ P, ∑ T ∈ P,
        ∫ z in Ioi (1 : ℝ),
          if max (Problem520.freshProduct S : ℝ)
              (Problem520.freshProduct T : ℝ) ≤ z then
            ((Problem520.freshCharacter omega S *
                Problem520.freshCharacter omega T) / z ^ 2) * z ^ (-a)
          else 0 := by
      rw [integral_finsetSum P]
      · apply Finset.sum_congr rfl
        intro S hS
        rw [integral_finsetSum P]
        intro T hT
        exact integrableOn_rankinTail
          (hmaxOne S hS T hT) ha _
      · intro S hS
        exact integrable_finsetSum P fun T hT ↦
          integrableOn_rankinTail
            (hmaxOne S hS T hT) ha _
    _ = ∑ S ∈ P, ∑ T ∈ P,
        (Problem520.freshCharacter omega S *
            Problem520.freshCharacter omega T) /
            (1 + a) *
          (max (Problem520.freshProduct S : ℝ)
            (Problem520.freshProduct T : ℝ)) ^ (-(1 + a)) := by
      apply Finset.sum_congr rfl
      intro S hS
      apply Finset.sum_congr rfl
      intro T hT
      exact integral_rankinTail (hmaxOne S hS T hT) ha _



private theorem log_freshProduct_rankin
    {S : Finset ℕ} (hprime : ∀ p ∈ S, p.Prime) :
    Real.log (Problem520.freshProduct S : ℝ) =
      ∑ p ∈ S, Real.log (p : ℝ) := by
  unfold Problem520.freshProduct
  rw [Nat.cast_prod, Real.log_prod]
  intro p hp
  exact_mod_cast (hprime p hp).ne_zero

private theorem prod_rankinRadius
    {S : Finset ℕ} (hprime : ∀ p ∈ S, p.Prime) (a : ℝ) :
    (∏ p ∈ S, harperRankinEulerRadius p a) =
      (Problem520.freshProduct S : ℝ) ^ (-(1 + a) / 2) := by
  unfold harperRankinEulerRadius Problem520.freshProduct
  rw [Real.finsetProd_rpow]
  · rw [Nat.cast_prod]
  · intro p hp
    positivity

private theorem rankinRadiusProduct_eq_inv_sqrt
    {S : Finset ℕ} (hprime : ∀ p ∈ S, p.Prime)
    {a : ℝ} (ha : 0 ≤ a) :
    (∏ p ∈ S, harperRankinEulerRadius p a) =
      (Real.sqrt ((Problem520.freshProduct S : ℝ) ^ (1 + a)))⁻¹ := by
  have hm : 0 ≤ (Problem520.freshProduct S : ℝ) := by positivity
  have hmPos : 0 < (Problem520.freshProduct S : ℝ) := by
    exact_mod_cast Problem520.freshProduct_pos_of_primes hprime
  rw [prod_rankinRadius hprime a, Real.sqrt_eq_rpow,
    ← Real.rpow_neg (Real.rpow_nonneg hm (1 + a)),
    ← Real.rpow_mul hm]
  congr 2
  ring

private theorem prod_rankinPrimeMonomial
    (omega : Problem520.Omega) (t : ℝ) {S : Finset ℕ}
    (hprime : ∀ p ∈ S, p.Prime) {a : ℝ} (ha : 0 ≤ a) :
    (∏ p ∈ S,
        (((Problem520.ε omega p * harperRankinEulerRadius p a : ℝ) : ℂ) *
          Complex.exp ((t * Real.log (p : ℝ) : ℝ) * Complex.I))) =
      ((Problem520.freshCharacter omega S /
          Real.sqrt ((Problem520.freshProduct S : ℝ) ^ (1 + a)) : ℝ) : ℂ) *
        Complex.exp ((t * Real.log (Problem520.freshProduct S : ℝ) : ℝ) *
          Complex.I) := by
  rw [Finset.prod_mul_distrib]
  have hcoeffR :
      (∏ p ∈ S,
          Problem520.ε omega p * harperRankinEulerRadius p a) =
        Problem520.freshCharacter omega S /
          Real.sqrt ((Problem520.freshProduct S : ℝ) ^ (1 + a)) := by
    rw [Finset.prod_mul_distrib, rankinRadiusProduct_eq_inv_sqrt hprime ha]
    unfold Problem520.freshCharacter
    ring
  have hcoeffC :
      (∏ p ∈ S,
          ((Problem520.ε omega p * harperRankinEulerRadius p a : ℝ) : ℂ)) =
        ((Problem520.freshCharacter omega S /
          Real.sqrt ((Problem520.freshProduct S : ℝ) ^ (1 + a)) : ℝ) : ℂ) := by
    norm_cast
  rw [hcoeffC, ← Complex.exp_sum]
  congr 2
  have hlog :
      (∑ p ∈ S, t * Real.log (p : ℝ)) =
        t * Real.log (Problem520.freshProduct S : ℝ) := by
    rw [← Finset.mul_sum, ← log_freshProduct_rankin hprime]
  calc
    ∑ p ∈ S,
        (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I) =
        (((∑ p ∈ S, t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I) := by
      push_cast
      rw [Finset.sum_mul]
    _ = (((t * Real.log (Problem520.freshProduct S : ℝ) : ℝ) : ℂ) *
          Complex.I) := by rw [hlog]



noncomputable def harperRankinDirichletPolynomial
    (y : ℕ) (a : ℝ) (omega : Problem520.Omega) (t : ℝ) : ℂ :=
  ∑ S ∈ (y + 1).primesBelow.powerset,
    ((Problem520.freshCharacter omega S /
        Real.sqrt ((Problem520.freshProduct S : ℝ) ^ (1 + a)) : ℝ) : ℂ) *
      Complex.exp ((t * Real.log (Problem520.freshProduct S : ℝ) : ℝ) *
        Complex.I)

private noncomputable def harperRankinComplexEulerFactor
    (omega : Problem520.Omega) (p : ℕ) (a t : ℝ) : ℂ :=
  1 + (((Problem520.ε omega p * harperRankinEulerRadius p a : ℝ) : ℂ) *
    Complex.exp ((t * Real.log (p : ℝ) : ℝ) * Complex.I))

private theorem prod_harperRankinComplexEulerFactor_eq_dirichletPolynomial
    (y : ℕ) (omega : Problem520.Omega) (t : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (∏ p ∈ (y + 1).primesBelow,
        harperRankinComplexEulerFactor omega p a t) =
      harperRankinDirichletPolynomial y a omega t := by
  classical
  unfold harperRankinComplexEulerFactor harperRankinDirichletPolynomial
  rw [Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro S hS
  apply prod_rankinPrimeMonomial omega t
    (fun p hp ↦ Nat.prime_of_mem_primesBelow ((Finset.mem_powerset.mp hS) hp)) ha

private theorem normSq_harperRankinComplexEulerFactor
    (omega : Problem520.Omega) (p : ℕ) (a t : ℝ) :
    Complex.normSq (harperRankinComplexEulerFactor omega p a t) =
      harperRankinEulerFactor omega p a t := by
  unfold harperRankinComplexEulerFactor harperRankinEulerFactor
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    zero_mul, sub_zero, zero_add, mul_zero, add_zero]
  ring



theorem harperRankinEulerDensity_eq_normSq_dirichletPolynomial
    (y : ℕ) (a : ℝ) (omega : Problem520.Omega) (t : ℝ) (ha : 0 ≤ a) :
    harperRankinEulerDensity y a omega t =
      Complex.normSq (harperRankinDirichletPolynomial y a omega t) := by
  rw [← prod_harperRankinComplexEulerFactor_eq_dirichletPolynomial y omega t ha]
  unfold harperRankinEulerDensity
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro p hp
  symm
  exact normSq_harperRankinComplexEulerFactor omega p a t

private theorem normSq_sum_rankin_real_mul_exp
    {ι : Type*} (s : Finset ι) (c b : ι → ℝ) :
    Complex.normSq
        (∑ i ∈ s, ((c i : ℝ) : ℂ) *
          Complex.exp ((b i : ℝ) * Complex.I)) =
      ∑ i ∈ s, ∑ j ∈ s,
        c i * c j * Real.cos (b i - b j) := by
  classical
  have hre :
      (∑ i ∈ s, ((c i : ℝ) : ℂ) *
          Complex.exp ((b i : ℝ) * Complex.I)).re =
        ∑ i ∈ s, c i * Real.cos (b i) := by
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero]
  have him :
      (∑ i ∈ s, ((c i : ℝ) : ℂ) *
          Complex.exp ((b i : ℝ) * Complex.I)).im =
        ∑ i ∈ s, c i * Real.sin (b i) := by
    simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
  rw [Complex.normSq_apply, hre, him]
  calc
    (∑ i ∈ s, c i * Real.cos (b i)) *
          (∑ j ∈ s, c j * Real.cos (b j)) +
        (∑ i ∈ s, c i * Real.sin (b i)) *
          (∑ j ∈ s, c j * Real.sin (b j)) =
        (∑ i ∈ s, ∑ j ∈ s,
          (c i * Real.cos (b i)) * (c j * Real.cos (b j))) +
        (∑ i ∈ s, ∑ j ∈ s,
          (c i * Real.sin (b i)) * (c j * Real.sin (b j))) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    _ = ∑ i ∈ s, ∑ j ∈ s,
          ((c i * Real.cos (b i)) * (c j * Real.cos (b j)) +
            (c i * Real.sin (b i)) * (c j * Real.sin (b j))) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.sum_add_distrib]
    _ = ∑ i ∈ s, ∑ j ∈ s,
          c i * c j * Real.cos (b i - b j) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [Real.cos_sub]
      ring


theorem harperRankinEulerDensity_eq_sum_powerset_cosine
    (y : ℕ) (omega : Problem520.Omega) (t : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    harperRankinEulerDensity y a omega t =
      ∑ S ∈ (y + 1).primesBelow.powerset,
        ∑ T ∈ (y + 1).primesBelow.powerset,
          (Problem520.freshCharacter omega S *
              Problem520.freshCharacter omega T /
              (Real.sqrt ((Problem520.freshProduct S : ℝ) ^ (1 + a)) *
                Real.sqrt ((Problem520.freshProduct T : ℝ) ^ (1 + a)))) *
            Real.cos
              (t * (Real.log (Problem520.freshProduct S : ℝ) -
                Real.log (Problem520.freshProduct T : ℝ))) := by
  rw [harperRankinEulerDensity_eq_normSq_dirichletPolynomial y a omega t ha]
  unfold harperRankinDirichletPolynomial
  rw [normSq_sum_rankin_real_mul_exp]
  apply Finset.sum_congr rfl
  intro S hS
  apply Finset.sum_congr rfl
  intro T hT
  refine congrArg₂ (fun x y : ℝ => x * y) ?_ ?_
  · ring
  · apply congrArg Real.cos
    ring

private theorem max_rpow_of_nonneg
    {x y b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b) :
    max (x ^ b) (y ^ b) = (max x y) ^ b := by
  by_cases hxy : x ≤ y
  · rw [max_eq_right hxy, max_eq_right]
    exact Real.rpow_le_rpow hx hxy hb
  · have hyx : y ≤ x := le_of_not_ge hxy
    rw [max_eq_left hyx, max_eq_left]
    exact Real.rpow_le_rpow hy hyx hb





theorem integral_harperRankinEulerDensity_mul_div_cauchyKernel
    (y : ℕ) (omega : Problem520.Omega) {a : ℝ} (ha : 0 ≤ a) :
    (∫ u : ℝ, harperRankinEulerDensity y a omega ((1 + a) * u) /
        ((1 / 4 : ℝ) + u ^ 2)) =
      2 * Real.pi * (1 + a) *
        harperSquarefreeShiftedSmoothEnergy y a omega := by
  classical
  let P : Finset (Finset ℕ) := (y + 1).primesBelow.powerset
  let b : ℝ := 1 + a
  let d : Finset ℕ → ℝ := fun S ↦
    (Problem520.freshProduct S : ℝ) ^ b
  have hb : 0 < b := by dsimp [b]; linarith
  have hprodPos (S : Finset ℕ) (hS : S ∈ P) :
      0 < (Problem520.freshProduct S : ℝ) := by
    have hsub : S ⊆ (y + 1).primesBelow := by
      simpa only [P, Finset.mem_powerset] using hS
    have hnat : 0 < Problem520.freshProduct S :=
      Problem520.freshProduct_pos_of_primes fun p hp ↦
        Nat.prime_of_mem_primesBelow (hsub hp)
    exact_mod_cast hnat
  have hd (S : Finset ℕ) (hS : S ∈ P) : 0 < d S := by
    exact Real.rpow_pos_of_pos (hprodPos S hS) b
  have hpoint (u : ℝ) :
      harperRankinEulerDensity y a omega (b * u) =
        ∑ S ∈ P, ∑ T ∈ P,
          (Problem520.freshCharacter omega S *
              Problem520.freshCharacter omega T /
              (Real.sqrt (d S) * Real.sqrt (d T))) *
            Real.cos (u * (Real.log (d S) - Real.log (d T))) := by
    rw [harperRankinEulerDensity_eq_sum_powerset_cosine y omega (b * u) ha]
    apply Finset.sum_congr rfl
    intro S hS
    apply Finset.sum_congr rfl
    intro T hT
    dsimp only [d, b]
    refine congrArg₂ (fun x y : ℝ => x * y) rfl ?_
    apply congrArg Real.cos
    rw [Real.log_rpow (hprodPos S hS), Real.log_rpow (hprodPos T hT)]
    ring
  have hFourier := Problem520.integral_finiteDirichletCosineDensity P
    (fun S ↦ Problem520.freshCharacter omega S) d hd
  have hleft :
      (∫ u : ℝ, harperRankinEulerDensity y a omega (b * u) /
          ((1 / 4 : ℝ) + u ^ 2)) =
        2 * Real.pi *
          ∑ S ∈ P, ∑ T ∈ P,
            Problem520.freshCharacter omega S *
              Problem520.freshCharacter omega T / max (d S) (d T) := by
    simpa only [hpoint] using hFourier
  have hsum :
      (∑ S ∈ P, ∑ T ∈ P,
          Problem520.freshCharacter omega S *
            Problem520.freshCharacter omega T / max (d S) (d T)) =
        b * harperSquarefreeShiftedSmoothEnergy y a omega := by
    rw [harperSquarefreeShiftedSmoothEnergy_eq_sum_powerset_max omega y ha]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S hS
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro T hT
    have hm0 : 0 ≤ max (Problem520.freshProduct S : ℝ)
        (Problem520.freshProduct T : ℝ) := by positivity
    have hmax : max (d S) (d T) =
        (max (Problem520.freshProduct S : ℝ)
          (Problem520.freshProduct T : ℝ)) ^ b := by
      exact max_rpow_of_nonneg (by positivity) (by positivity) hb.le
    rw [hmax, div_eq_mul_inv,
      ← Real.rpow_neg hm0]
    dsimp only [b]
    field_simp [hb.ne']
  rw [show 1 + a = b by rfl]
  calc
    (∫ u : ℝ, harperRankinEulerDensity y a omega (b * u) /
        ((1 / 4 : ℝ) + u ^ 2)) =
        2 * Real.pi *
          ∑ S ∈ P, ∑ T ∈ P,
            Problem520.freshCharacter omega S *
              Problem520.freshCharacter omega T / max (d S) (d T) := hleft
    _ = 2 * Real.pi * b *
        harperSquarefreeShiftedSmoothEnergy y a omega := by rw [hsum]; ring




theorem integral_harperRankinEulerDensity_div_shiftedCauchyKernel
    (y : ℕ) (omega : Problem520.Omega) {a : ℝ} (ha : 0 ≤ a) :
    (∫ t : ℝ, harperRankinEulerDensity y a omega t /
        (((1 + a) ^ 2) / 4 + t ^ 2)) =
      2 * Real.pi * harperSquarefreeShiftedSmoothEnergy y a omega := by
  let b : ℝ := 1 + a
  let g : ℝ → ℝ := fun t ↦
    harperRankinEulerDensity y a omega t / (b ^ 2 / 4 + t ^ 2)
  let I : ℝ := ∫ u : ℝ,
    harperRankinEulerDensity y a omega (b * u) /
      ((1 / 4 : ℝ) + u ^ 2)
  have hb : 0 < b := by dsimp only [b]; linarith
  have hcomp : (fun u : ℝ ↦ g (b * u)) = fun u ↦
      b⁻¹ ^ (2 : ℕ) *
        (harperRankinEulerDensity y a omega (b * u) /
          ((1 / 4 : ℝ) + u ^ 2)) := by
    funext u
    dsimp only [g]
    have hden : (1 / 4 : ℝ) + u ^ 2 ≠ 0 := by positivity
    field_simp [hb.ne', hden]
  have hscaled : I =
      2 * Real.pi * b *
        harperSquarefreeShiftedSmoothEnergy y a omega := by
    simpa only [I, b] using
      integral_harperRankinEulerDensity_mul_div_cauchyKernel y omega ha
  have hleft : (∫ u : ℝ, g (b * u)) = b⁻¹ ^ (2 : ℕ) * I := by
    rw [hcomp, integral_const_mul]
  have hchange : (∫ u : ℝ, g (b * u)) = b⁻¹ * ∫ t : ℝ, g t := by
    have h := Measure.integral_comp_mul_left g b
    rw [abs_of_pos (inv_pos.mpr hb)] at h
    simpa only [smul_eq_mul] using h
  have hraw : b⁻¹ ^ (2 : ℕ) * I = b⁻¹ * ∫ t : ℝ, g t := by
    rw [← hleft, hchange]
  rw [hscaled] at hraw
  change (∫ t : ℝ, g t) =
    2 * Real.pi * harperSquarefreeShiftedSmoothEnergy y a omega
  field_simp [hb.ne'] at hraw ⊢
  nlinarith

private theorem integrable_cos_mul_div_rankinCauchyKernel
    (u : ℝ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun t : ℝ ↦
      Real.cos (t * u) / (b ^ 2 / 4 + t ^ 2)) := by
  let scale : ℝ := 2 / b
  have hscale : scale ≠ 0 := by dsimp only [scale]; positivity
  have hbase : Integrable (fun t : ℝ ↦
      (1 + (scale * t) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_mul_left' hscale
  have hdom : Integrable (fun t : ℝ ↦
      (4 / b ^ 2) * (1 + (scale * t) ^ 2)⁻¹) :=
    hbase.const_mul (4 / b ^ 2)
  apply hdom.mono'
  · have hnum : Continuous (fun t : ℝ ↦ Real.cos (t * u)) := by
      fun_prop
    have hdenC : Continuous (fun t : ℝ ↦ b ^ 2 / 4 + t ^ 2) := by
      fun_prop
    exact (hnum.div hdenC (fun t ↦ by positivity)).aestronglyMeasurable
  · exact ae_of_all volume fun t ↦ by
      have hden : 0 < b ^ 2 / 4 + t ^ 2 := by positivity
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hden]
      dsimp only [scale]
      have hidentity :
          (4 / b ^ 2) * (1 + (2 / b * t) ^ 2)⁻¹ =
            (b ^ 2 / 4 + t ^ 2)⁻¹ := by
        field_simp [hb.ne']
        ring
      rw [hidentity, inv_eq_one_div]
      exact (div_le_div_iff_of_pos_right hden).2
        (Real.abs_cos_le_one (t * u))



theorem integrable_harperRankinEulerDensity_div_shiftedCauchyKernel
    (y : ℕ) (omega : Problem520.Omega) {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun t : ℝ ↦ harperRankinEulerDensity y a omega t /
      (((1 + a) ^ 2) / 4 + t ^ 2)) := by
  classical
  let P : Finset (Finset ℕ) := (y + 1).primesBelow.powerset
  let term : Finset ℕ → Finset ℕ → ℝ → ℝ := fun S T t ↦
    (Problem520.freshCharacter omega S *
        Problem520.freshCharacter omega T /
        (Real.sqrt ((Problem520.freshProduct S : ℝ) ^ (1 + a)) *
          Real.sqrt ((Problem520.freshProduct T : ℝ) ^ (1 + a)))) *
      (Real.cos (t * (Real.log (Problem520.freshProduct S : ℝ) -
        Real.log (Problem520.freshProduct T : ℝ))) /
          (((1 + a) ^ 2) / 4 + t ^ 2))
  have hb : 0 < 1 + a := by linarith
  have hterm (S T : Finset ℕ) : Integrable (term S T) :=
    (integrable_cos_mul_div_rankinCauchyKernel
      (Real.log (Problem520.freshProduct S : ℝ) -
        Real.log (Problem520.freshProduct T : ℝ)) hb).const_mul _
  have hsum : Integrable (fun t : ℝ ↦
      ∑ S ∈ P, ∑ T ∈ P, term S T t) :=
    integrable_finsetSum P fun S hS ↦
      integrable_finsetSum P fun T hT ↦ hterm S T
  apply hsum.congr
  exact ae_of_all volume fun t ↦ by
    change (∑ S ∈ P, ∑ T ∈ P, term S T t) =
      harperRankinEulerDensity y a omega t /
        (((1 + a) ^ 2) / 4 + t ^ 2)
    rw [harperRankinEulerDensity_eq_sum_powerset_cosine y omega t ha]
    change
      (∑ S ∈ P, ∑ T ∈ P,
        (Problem520.freshCharacter omega S *
            Problem520.freshCharacter omega T /
            (Real.sqrt ((Problem520.freshProduct S : ℝ) ^ (1 + a)) *
              Real.sqrt ((Problem520.freshProduct T : ℝ) ^ (1 + a)))) *
          (Real.cos (t * (Real.log (Problem520.freshProduct S : ℝ) -
            Real.log (Problem520.freshProduct T : ℝ))) /
              (((1 + a) ^ 2) / 4 + t ^ 2))) = _
    simp_rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro S hS
    apply Finset.sum_congr rfl
    intro T hT
    ring



theorem integral_harperLowerVerticalBand_harperRankinEulerDensity_le
    (y : ℕ) (omega : Problem520.Omega) {a : ℝ}
    (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    (∫ t in harperLowerVerticalBand,
        harperRankinEulerDensity y a omega t) ≤
      (5 / 4 : ℝ) * (2 * Real.pi) *
        harperSquarefreeShiftedSmoothEnergy y a omega := by
  let weighted : ℝ → ℝ := fun t ↦
    harperRankinEulerDensity y a omega t /
      (((1 + a) ^ 2) / 4 + t ^ 2)
  have hweighted : Integrable weighted := by
    simpa only [weighted] using
      integrable_harperRankinEulerDensity_div_shiftedCauchyKernel
        y omega ha
  have hbase : IntegrableOn
      (fun t ↦ harperRankinEulerDensity y a omega t)
      harperLowerVerticalBand := by
    have hcont : Continuous (fun t ↦ harperRankinEulerDensity y a omega t) := by
      unfold harperRankinEulerDensity harperRankinEulerFactor
      fun_prop
    exact hcont.integrableOn_Icc
  have hpoint (t : ℝ) (ht : t ∈ harperLowerVerticalBand) :
      harperRankinEulerDensity y a omega t ≤ (5 / 4 : ℝ) * weighted t := by
    have htBounds : (1 : ℝ) / 3 ≤ t ∧ t ≤ (1 : ℝ) / 2 := ht
    have ht0 : 0 ≤ t := by linarith
    have hden : 0 < ((1 + a) ^ 2) / 4 + t ^ 2 := by positivity
    have hdenLe : ((1 + a) ^ 2) / 4 + t ^ 2 ≤ (5 / 4 : ℝ) := by
      nlinarith [sq_nonneg (1 - a), sq_nonneg t]
    have hrho := harperRankinEulerDensity_nonneg y a omega t
    dsimp only [weighted]
    calc
      harperRankinEulerDensity y a omega t ≤
          harperRankinEulerDensity y a omega t * (5 / 4 : ℝ) /
            (((1 + a) ^ 2) / 4 + t ^ 2) := by
        rw [le_div_iff₀ hden]
        exact mul_le_mul_of_nonneg_left hdenLe hrho
      _ = (5 / 4 : ℝ) *
          (harperRankinEulerDensity y a omega t /
            (((1 + a) ^ 2) / 4 + t ^ 2)) := by ring
  have hband :
      (∫ t in harperLowerVerticalBand,
          harperRankinEulerDensity y a omega t) ≤
        ∫ t in harperLowerVerticalBand, (5 / 4 : ℝ) * weighted t :=
    setIntegral_mono_on hbase (hweighted.const_mul (5 / 4)).integrableOn
      measurableSet_harperLowerVerticalBand hpoint
  have hfull :
      (∫ t in harperLowerVerticalBand, weighted t) ≤ ∫ t, weighted t :=
    setIntegral_le_integral hweighted (ae_of_all _ fun t ↦
      div_nonneg (harperRankinEulerDensity_nonneg y a omega t)
        (by positivity))
  calc
    (∫ t in harperLowerVerticalBand,
        harperRankinEulerDensity y a omega t) ≤
        ∫ t in harperLowerVerticalBand, (5 / 4 : ℝ) * weighted t := hband
    _ = (5 / 4 : ℝ) * ∫ t in harperLowerVerticalBand, weighted t := by
      rw [integral_const_mul]
    _ ≤ (5 / 4 : ℝ) * ∫ t, weighted t := by gcongr
    _ = (5 / 4 : ℝ) * (2 * Real.pi) *
        harperSquarefreeShiftedSmoothEnergy y a omega := by
      rw [integral_harperRankinEulerDensity_div_shiftedCauchyKernel
        y omega ha]
      ring


end

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCompleteCauchyEnergy.lean.
section

open Finset MeasureTheory Set
open scoped BigOperators

namespace Erdos
namespace Problem1144












noncomputable def harperSquareCorrectionUniformFactor (p : ℕ) : ℝ :=
  ((1 - (p : ℝ)⁻¹) ^ 2)⁻¹


noncomputable def harperSquareCorrectionUniformBound (y : ℕ) : ℝ :=
  ∏ p ∈ (y + 1).primesBelow, harperSquareCorrectionUniformFactor p

theorem sq_one_sub_inv_le_harperSquareCorrectionDenominator
    {p : ℕ} (hp : p.Prime) (t : ℝ) :
    (1 - (p : ℝ)⁻¹) ^ 2 ≤
      harperSquareCorrectionDenominator p t := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hcos := Real.cos_le_one (2 * (t * Real.log (p : ℝ)))
  unfold harperSquareCorrectionDenominator
  rw [div_eq_mul_inv]
  nlinarith [inv_nonneg.mpr hpR.le]

theorem harperSquareCorrectionUniformFactor_pos
    {p : ℕ} (hp : p.Prime) :
    0 < harperSquareCorrectionUniformFactor p := by
  unfold harperSquareCorrectionUniformFactor
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hinv : (p : ℝ)⁻¹ < 1 :=
    (inv_lt_one₀ (by positivity)).2 hpR
  exact inv_pos.mpr (sq_pos_of_pos (sub_pos.mpr hinv))

theorem harperSquareCorrectionFactor_le_uniformFactor
    (omega : Omega) {p : ℕ} (hp : p.Prime) (t : ℝ) :
    harperSquareCorrectionFactor omega p t ≤
      harperSquareCorrectionUniformFactor p := by
  rw [harperSquareCorrectionFactor_eq omega hp.pos t]
  exact inv_anti₀
    (sq_pos_of_pos (by
      have hpR : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
      exact sub_pos.mpr ((inv_lt_one₀ (by positivity)).2 hpR)))
    (sq_one_sub_inv_le_harperSquareCorrectionDenominator hp t)

theorem harperSquareCorrectionDensity_le_uniformBound
    (y : ℕ) (omega : Omega) (t : ℝ) :
    harperSquareCorrectionDensity y omega t ≤
      harperSquareCorrectionUniformBound y := by
  classical
  unfold harperSquareCorrectionDensity harperSquareCorrectionUniformBound
  apply Finset.prod_le_prod₀
  · intro p hp
    exact Complex.normSq_nonneg _
  · intro p hp
    exact harperSquareCorrectionFactor_le_uniformFactor omega
      (Nat.prime_of_mem_primesBelow hp) t

theorem harperSquareCorrectionUniformBound_nonneg (y : ℕ) :
    0 ≤ harperSquareCorrectionUniformBound y := by
  classical
  unfold harperSquareCorrectionUniformBound
  apply Finset.prod_nonneg
  intro p hp
  exact (harperSquareCorrectionUniformFactor_pos
    (Nat.prime_of_mem_primesBelow hp)).le



noncomputable def harperCompleteEulerDensityUniformBound (y : ℕ) : ℝ :=
  harperSquareCorrectionUniformBound y *
    Problem520.harperEulerDensityUniformBound y

theorem harperCompleteEulerDensity_le_uniformBound
    (y : ℕ) (omega : Omega) (t : ℝ) :
    harperCompleteEulerDensity y omega t ≤
      harperCompleteEulerDensityUniformBound y := by
  rw [harperCompleteEulerDensity_eq_square_mul_squarefree]
  unfold harperCompleteEulerDensityUniformBound
  exact mul_le_mul
    (harperSquareCorrectionDensity_le_uniformBound y omega t)
    (Problem520.harperEulerDensity_le_uniformBound y omega t)
    (Problem520.harperEulerDensity_nonneg y omega t)
    (harperSquareCorrectionUniformBound_nonneg y)





theorem integrable_harperCompleteEulerDensity_div_cauchyKernel
    (y : ℕ) (omega : Omega) :
    Integrable (fun t : ℝ ↦
      harperCompleteEulerDensity y omega t /
        ((1 / 4 : ℝ) + t ^ 2)) := by
  let B : ℝ := harperCompleteEulerDensityUniformBound y
  let kernel : ℝ → ℝ := fun t ↦ 1 / ((1 / 4 : ℝ) + t ^ 2)
  have hkernel : Integrable kernel := by
    simpa only [kernel, show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num] using
      Problem520.integrable_one_div_harperCauchyKernel
  have hmajor : Integrable (fun t ↦ B * kernel t) := hkernel.const_mul B
  apply hmajor.mono'
  · exact (continuous_harperCompleteEulerDensity_vertical y omega).measurable
      |>.div (by fun_prop) |>.aestronglyMeasurable
  · exact ae_of_all _ fun t ↦ by
      have hden : 0 < (1 / 4 : ℝ) + t ^ 2 := by positivity
      have htarget : 0 ≤ harperCompleteEulerDensity y omega t /
          ((1 / 4 : ℝ) + t ^ 2) :=
        div_nonneg (harperCompleteEulerDensity_nonneg y omega t) hden.le
      have hupper : harperCompleteEulerDensity y omega t /
            ((1 / 4 : ℝ) + t ^ 2) ≤
          B / ((1 / 4 : ℝ) + t ^ 2) :=
        (div_le_div_iff_of_pos_right hden).2
          (harperCompleteEulerDensity_le_uniformBound y omega t)
      rw [Real.norm_eq_abs, abs_of_nonneg htarget]
      simpa only [B, kernel, div_eq_mul_inv, one_mul] using hupper



noncomputable def harperCompleteCauchyEnergy
    (y : ℕ) (omega : Omega) : ℝ :=
  (∫ t : ℝ, harperCompleteEulerDensity y omega t /
      ((1 / 4 : ℝ) + t ^ 2)) / Real.log (y : ℝ)



theorem two_mul_harperCompleteLowerBandEnergy_le_cauchyEnergy
    {y : ℕ} (hy : 1 < y) (omega : Omega) :
    2 * harperCompleteEulerSetEnergy
        y harperLowerVerticalBand omega ≤
      harperCompleteCauchyEnergy y omega := by
  let density : ℝ → ℝ := fun t ↦ harperCompleteEulerDensity y omega t
  let weighted : ℝ → ℝ := fun t ↦
    density t / ((1 / 4 : ℝ) + t ^ 2)
  have hdensity : IntegrableOn density harperLowerVerticalBand := by
    simpa only [density] using
      integrableOn_harperCompleteEulerDensity_lowerBand y omega
  have hweighted : Integrable weighted := by
    simpa only [weighted, density] using
      integrable_harperCompleteEulerDensity_div_cauchyKernel y omega
  have hpoint : ∀ t ∈ harperLowerVerticalBand,
      2 * density t ≤ weighted t := by
    intro t ht
    have htBounds : (1 : ℝ) / 3 ≤ t ∧ t ≤ (1 : ℝ) / 2 := ht
    have hden : 0 < (1 / 4 : ℝ) + t ^ 2 := by positivity
    have hdenHalf : (1 / 4 : ℝ) + t ^ 2 ≤ 1 / 2 := by
      nlinarith [sq_nonneg t]
    have hnonneg := harperCompleteEulerDensity_nonneg y omega t
    dsimp only [weighted]
    exact (le_div_iff₀ hden).2 (by nlinarith)
  have hband :
      (∫ t in harperLowerVerticalBand, 2 * density t) ≤
        ∫ t in harperLowerVerticalBand, weighted t :=
    setIntegral_mono_on (hdensity.const_mul 2) hweighted.integrableOn
      measurableSet_harperLowerVerticalBand hpoint
  have hfull :
      (∫ t in harperLowerVerticalBand, weighted t) ≤ ∫ t, weighted t :=
    setIntegral_le_integral hweighted
      (ae_of_all _ fun t ↦ div_nonneg
        (harperCompleteEulerDensity_nonneg y omega t) (by positivity))
  rw [integral_const_mul] at hband
  have hlog : 0 ≤ Real.log (y : ℝ) :=
    (Real.log_pos (by exact_mod_cast hy)).le
  unfold harperCompleteEulerSetEnergy harperCompleteCauchyEnergy
  change 2 * ((∫ t in harperLowerVerticalBand, density t) /
      Real.log (y : ℝ)) ≤ (∫ t, weighted t) / Real.log (y : ℝ)
  calc
    2 * ((∫ t in harperLowerVerticalBand, density t) /
        Real.log (y : ℝ)) =
      (2 * ∫ t in harperLowerVerticalBand, density t) /
        Real.log (y : ℝ) := by ring
    _ ≤ (∫ t, weighted t) / Real.log (y : ℝ) :=
      div_le_div_of_nonneg_right (hband.trans hfull) hlog



theorem exists_harperCompleteCauchyEnergy_fixedProbability_unconditional :
    ∃ delta : ℝ, 0 < delta ∧ ∃ c : ℝ, 0 < c ∧ ∃ start : ℕ,
      ∀ n : ℕ,
        delta ≤ Problem520.μ.real
          {omega |
            c * harperInitialCriticalScale
                (Problem520.harperBlockEndpoint (start + n)) ≤
              harperCompleteCauchyEnergy
                (Problem520.harperBlockEndpoint (start + n)) omega} := by
  obtain ⟨delta, hdelta, c, hc, start, hband⟩ :=
    exists_harperCompleteLowerVerticalBandEnergy_fixedProbability_unconditional
  refine ⟨delta, hdelta, 2 * c, mul_pos (by norm_num) hc, start, ?_⟩
  intro n
  let y : ℕ := Problem520.harperBlockEndpoint (start + n)
  have hy : 1 < y := by
    have := Problem520.harperBlockEndpoint_ge_sixteen (start + n)
    omega
  have hsubset :
      {omega |
        c * harperInitialCriticalScale y ≤
          harperCompleteEulerSetEnergy
            y harperLowerVerticalBand omega} ⊆
      {omega |
        (2 * c) * harperInitialCriticalScale y ≤
          harperCompleteCauchyEnergy y omega} := by
    intro omega homega
    have htransfer :=
      two_mul_harperCompleteLowerBandEnergy_le_cauchyEnergy hy omega
    calc
      (2 * c) * harperInitialCriticalScale y =
          2 * (c * harperInitialCriticalScale y) := by ring
      _ ≤ 2 * harperCompleteEulerSetEnergy
          y harperLowerVerticalBand omega :=
        mul_le_mul_of_nonneg_left homega (by norm_num)
      _ ≤ harperCompleteCauchyEnergy y omega := htransfer
  change delta ≤ Problem520.μ.real
    {omega |
      (2 * c) * harperInitialCriticalScale y ≤
        harperCompleteCauchyEnergy y omega}
  exact (hband n).trans (measureReal_mono hsubset)

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateSpectralFinite.lean.
section

open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace Erdos.Problem1144



noncomputable def candidateSquarefreeLogApprox (ω : Omega) (N : ℕ) (t : ℝ) : ℝ :=
  GSquarefree ω (min N ⌊Real.exp t⌋₊) / Real.exp (t / 2)

theorem measurable_candidateSquarefreeLogApprox (N : ℕ) :
    Measurable fun z : Omega × ℝ => candidateSquarefreeLogApprox z.1 N z.2 := by
  have hG : Measurable fun z : Omega × ℕ => GSquarefree z.1 z.2 :=
    measurable_from_prod_countable_left measurable_GSquarefree
  exact (hG.comp (measurable_fst.prodMk
    (measurable_const.min (Real.measurable_exp.comp measurable_snd).nat_floor))).div
      (Real.measurable_exp.comp (measurable_snd.div_const 2))

theorem candidate_integrable_squarefreeLogApprox_sq (N : ℕ) (t : ℝ) :
    Integrable (fun ω => candidateSquarefreeLogApprox ω N t ^ 2) mu := by
  have hG := integrable_squarefreeWeightedSum_sq
    (Finset.Icc 1 (min N ⌊Real.exp t⌋₊)) (fun _ => 1)
  simpa only [candidateSquarefreeLogApprox, div_pow, squarefreeWeightedSum, one_mul,
    GSquarefree] using hG.div_const (Real.exp (t / 2) ^ 2)

theorem candidate_integrable_squarefreeLogApprox (N : ℕ) (t : ℝ) :
    Integrable (fun ω => candidateSquarefreeLogApprox ω N t) mu := by
  apply ((candidate_integrable_squarefreeLogApprox_sq N t).add
    (integrable_const (1 : ℝ))).mono'
    ((measurable_candidateSquarefreeLogApprox N).comp
      measurable_prodMk_right).aestronglyMeasurable
  filter_upwards [] with ω
  rw [Real.norm_eq_abs]
  change |candidateSquarefreeLogApprox ω N t| ≤ candidateSquarefreeLogApprox ω N t ^ 2 + 1
  nlinarith [sq_nonneg (|candidateSquarefreeLogApprox ω N t| - 1),
    sq_abs (candidateSquarefreeLogApprox ω N t)]

theorem candidate_integral_squarefreeLogApprox_sq_le_one (N : ℕ) (t : ℝ) :
    (∫ ω, candidateSquarefreeLogApprox ω N t ^ 2 ∂mu) ≤ 1 := by
  simp_rw [candidateSquarefreeLogApprox, div_pow]
  rw [integral_div]
  have hexp : Real.exp (t / 2) ^ 2 = Real.exp t := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [hexp, div_le_one (Real.exp_pos t)]
  exact (candidate_integral_GSquarefree_sq_le _).trans
    ((Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (Real.exp_pos t).le))

theorem candidate_integral_abs_squarefreeLogApprox_le_two (N : ℕ) (t : ℝ) :
    (∫ ω, |candidateSquarefreeLogApprox ω N t| ∂mu) ≤ 2 := by
  have hi := candidate_integrable_squarefreeLogApprox N t
  have hs := candidate_integrable_squarefreeLogApprox_sq N t
  have h := integral_mono hi.abs (hs.add (integrable_const (1 : ℝ)))
    (fun ω => show |candidateSquarefreeLogApprox ω N t| ≤
        candidateSquarefreeLogApprox ω N t ^ 2 + 1 by
      nlinarith [sq_nonneg (|candidateSquarefreeLogApprox ω N t| - 1),
        sq_abs (candidateSquarefreeLogApprox ω N t)])
  simp only [Pi.add_apply] at h
  rw [integral_add hs (integrable_const (1 : ℝ))] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  linarith [candidate_integral_squarefreeLogApprox_sq_le_one N t]

theorem candidate_eventually_squarefreeLogApprox_eq (t : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ ω,
      candidateSquarefreeLogApprox ω N t = harperCandidateSquarefreeLogProcess ω t := by
  filter_upwards [eventually_ge_atTop ⌊Real.exp t⌋₊] with N hN ω
  simp only [candidateSquarefreeLogApprox, min_eq_right hN,
    harperCandidateSquarefreeLogProcess_eq_quotient]



theorem candidate_integral_squarefreeWeightedSum_sq_le
    (s : Finset ℕ) (w : ℕ → ℝ) (hs : ∀ n ∈ s, 0 < n) :
    (∫ ω, squarefreeWeightedSum s w ω ^ 2 ∂mu) ≤ ∑ n ∈ s, w n ^ 2 := by
  classical
  let s' := s.filter Squarefree
  have heq (ω : Omega) : squarefreeWeightedSum s w ω = squarefreeWeightedSum s' w ω := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro n hn hns
    have hsq : ¬Squarefree n := by
      intro h
      exact hns (Finset.mem_filter.mpr ⟨hn, h⟩)
    simp [gSquarefree_of_not_squarefree _ hsq]
  simp_rw [heq]
  rw [integral_squarefreeWeightedSum_sq_eq_diag s' w
    (fun n hn => hs n (Finset.mem_filter.mp hn).1)
    (fun _ hn => (Finset.mem_filter.mp hn).2)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => sq_nonneg _)



theorem candidate_integrable_complex_squarefree_sum_norm_sq
    (s : Finset ℕ) (c : ℕ → ℂ) :
    Integrable (fun ω => ‖∑ n ∈ s, c n * (gSquarefree ω n : ℂ)‖ ^ 2) mu := by
  have h := (integrable_squarefreeWeightedSum_sq s (fun n => (c n).re)).add
    (integrable_squarefreeWeightedSum_sq s (fun n => (c n).im))
  apply h.congr
  filter_upwards [] with ω
  simp only [Pi.add_apply]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add,
    squarefreeWeightedSum, pow_two]


theorem candidate_integral_complex_squarefree_sum_norm_sq_le
    (s : Finset ℕ) (c : ℕ → ℂ) (hs : ∀ n ∈ s, 0 < n) :
    (∫ ω, ‖∑ n ∈ s, c n * (gSquarefree ω n : ℂ)‖ ^ 2 ∂mu) ≤
      ∑ n ∈ s, ‖c n‖ ^ 2 := by
  have heq (ω : Omega) : ‖∑ n ∈ s, c n * (gSquarefree ω n : ℂ)‖ ^ 2 =
      squarefreeWeightedSum s (fun n => (c n).re) ω ^ 2 +
        squarefreeWeightedSum s (fun n => (c n).im) ω ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.re_sum, Complex.im_sum,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, zero_add, squarefreeWeightedSum, pow_two]
  simp_rw [heq]
  rw [integral_add (integrable_squarefreeWeightedSum_sq _ _)
    (integrable_squarefreeWeightedSum_sq _ _)]
  calc
    _ ≤ (∑ n ∈ s, (c n).re ^ 2) + ∑ n ∈ s, (c n).im ^ 2 :=
      (add_le_add) (candidate_integral_squarefreeWeightedSum_sq_le s _ hs)
        (candidate_integral_squarefreeWeightedSum_sq_le s _ hs)
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro n _
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring


noncomputable def candidateComplexLaplaceAtom (s : ℂ) (n : ℕ) : ℝ → ℂ :=
  (Ici (Real.log (n : ℝ))).indicator (fun t => Complex.exp (-s * t))

theorem candidate_integrable_complexLaplaceAtom {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    Integrable (candidateComplexLaplaceAtom s n) := by
  apply (integrable_indicator_iff measurableSet_Ici).mpr
  exact (integrableOn_Ici_iff_integrableOn_Ioi (μ := volume)).mpr
    (integrableOn_exp_mul_complex_Ioi (by simpa using neg_lt_zero.mpr hs) _)

theorem candidate_integral_complexLaplaceAtom {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    (∫ t, candidateComplexLaplaceAtom s n t) = Complex.exp (-s * Real.log n) / s := by
  rw [candidateComplexLaplaceAtom, integral_indicator measurableSet_Ici,
    integral_Ici_eq_integral_Ioi,
    integral_exp_mul_complex_Ioi (by simpa using neg_lt_zero.mpr hs)]
  simp


theorem candidate_GSquarefree_min_eq_log_indicators (ω : Omega) (N : ℕ) (t : ℝ) :
    GSquarefree ω (min N ⌊Real.exp t⌋₊) =
      ∑ n ∈ Finset.Icc 1 N, if Real.log (n : ℝ) ≤ t then gSquarefree ω n else 0 := by
  classical
  have hset : (Finset.Icc 1 N).filter (fun n : ℕ => Real.log (n : ℝ) ≤ t) =
      Finset.Icc 1 (min N ⌊Real.exp t⌋₊) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff]
    constructor
    · rintro ⟨⟨hn, hN⟩, hlog⟩
      exact ⟨hn, hN, (Nat.le_floor_iff (Real.exp_pos t).le).mpr
        ((Real.log_le_iff_le_exp (Nat.cast_pos.mpr hn)).mp hlog)⟩
    · rintro ⟨hn, hN, hfloor⟩
      exact ⟨⟨hn, hN⟩, (Real.log_le_iff_le_exp (Nat.cast_pos.mpr hn)).mpr
        ((Nat.le_floor_iff (Real.exp_pos t).le).mp hfloor)⟩
  rw [← Finset.sum_filter, hset]
  rfl



theorem candidate_angular_phase_exp (σ τ t : ℝ) :
    (Real.fourierChar (-(t * (τ / (2 * Real.pi)))) : ℂ) *
        ((Real.exp (-σ * t) / Real.exp (t / 2) : ℝ) : ℂ) =
      Complex.exp (-(((σ + 1 / 2 : ℝ) : ℂ) + (τ : ℂ) * Complex.I) * t) := by
  have hfreq : 2 * Real.pi * (-(t * (τ / (2 * Real.pi)))) = -(t * τ) := by
    field_simp
  rw [Real.fourierChar_apply, hfreq, Complex.ofReal_div, Complex.ofReal_exp,
    Complex.ofReal_exp, div_eq_mul_inv, ← Complex.exp_neg, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring



theorem candidate_squarefreeLogApprox_fourier_eq
    (ω : Omega) (N : ℕ) {σ : ℝ} (hσ : 0 < σ) (τ : ℝ) :
    Fourier.fourierIntegral Real.fourierChar volume
      (fun t => ((Real.exp (-σ * t) * candidateSquarefreeLogApprox ω N t : ℝ) : ℂ))
      (τ / (2 * Real.pi)) =
      ∑ n ∈ Finset.Icc 1 N,
        (Complex.exp (-(((σ + 1 / 2 : ℝ) : ℂ) + (τ : ℂ) * Complex.I) * Real.log n) /
          (((σ + 1 / 2 : ℝ) : ℂ) + (τ : ℂ) * Complex.I)) *
            (gSquarefree ω n : ℂ) := by
  let s : ℂ := ((σ + 1 / 2 : ℝ) : ℂ) + (τ : ℂ) * Complex.I
  have hs : 0 < s.re := by
    simp only [s, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im]
    linarith
  rw [Fourier.fourierIntegral_def]
  have heq (t : ℝ) :
      Real.fourierChar (-(t * (τ / (2 * Real.pi)))) •
        ((Real.exp (-σ * t) * candidateSquarefreeLogApprox ω N t : ℝ) : ℂ) =
      ∑ n ∈ Finset.Icc 1 N, candidateComplexLaplaceAtom s n t * (gSquarefree ω n : ℂ) := by
    simp only [candidateSquarefreeLogApprox, Complex.ofReal_mul, Complex.ofReal_div,
      Circle.smul_def, smul_eq_mul]
    rw [show (Real.fourierChar (-(t * (τ / (2 * Real.pi)))) : ℂ) *
        ((Real.exp (-σ * t) : ℂ) * ((GSquarefree ω (min N ⌊Real.exp t⌋₊) : ℂ) /
          (Real.exp (t / 2) : ℂ))) =
        ((Real.fourierChar (-(t * (τ / (2 * Real.pi)))) : ℂ) *
          ((Real.exp (-σ * t) / Real.exp (t / 2) : ℝ) : ℂ)) *
            (GSquarefree ω (min N ⌊Real.exp t⌋₊) : ℂ) by push_cast; ring]
    rw [candidate_angular_phase_exp, candidate_GSquarefree_min_eq_log_indicators,
      Complex.ofReal_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases ht : Real.log (n : ℝ) ≤ t
    · simp [candidateComplexLaplaceAtom, ht, s]
    · simp [candidateComplexLaplaceAtom, ht]
  simp_rw [heq]
  rw [integral_finsetSum (Finset.Icc 1 N)
    (fun n _ => (candidate_integrable_complexLaplaceAtom hs n).mul_const _)]
  apply Finset.sum_congr rfl
  intro n hn
  exact (MeasureTheory.integral_mul_const (μ := volume) (gSquarefree ω n : ℂ)
    (candidateComplexLaplaceAtom s n)).trans
      (congrArg (fun z : ℂ => z * (gSquarefree ω n : ℂ))
        (candidate_integral_complexLaplaceAtom hs n))



theorem candidate_squarefree_dirichletCoefficient_norm_sq
    (σ τ : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖Complex.exp (-(((σ + 1 / 2 : ℝ) : ℂ) + (τ : ℂ) * Complex.I) * Real.log n) /
      (((σ + 1 / 2 : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ^ 2 =
      (n : ℝ) ^ (-(1 + 2 * σ)) / ((σ + 1 / 2) ^ 2 + τ ^ 2) := by
  rw [norm_div, div_pow]
  have hnum : ‖Complex.exp (-(((σ + 1 / 2 : ℝ) : ℂ) + (τ : ℂ) * Complex.I) *
      Real.log n)‖ ^ 2 = (n : ℝ) ^ (-(1 + 2 * σ)) := by
    rw [Complex.norm_exp]
    simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
      sub_zero, add_zero]
    rw [pow_two, ← Real.exp_add, Real.rpow_def_of_pos (Nat.cast_pos.mpr hn)]
    congr 1
    ring
  rw [hnum, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero, zero_add]
  congr 1
  ring



theorem candidate_integral_squarefreeLogApprox_fourier_norm_sq_le
    (N : ℕ) {σ : ℝ} (hσ : 0 < σ) (τ : ℝ) :
    (∫ ω, ‖Fourier.fourierIntegral Real.fourierChar volume
      (fun t => ((Real.exp (-σ * t) * candidateSquarefreeLogApprox ω N t : ℝ) : ℂ))
      (τ / (2 * Real.pi))‖ ^ 2 ∂mu) ≤
        (∑' n : ℕ, (n : ℝ) ^ (-(1 + 2 * σ))) / ((σ + 1 / 2) ^ 2 + τ ^ 2) := by
  simp_rw [candidate_squarefreeLogApprox_fourier_eq _ N hσ τ]
  apply (candidate_integral_complex_squarefree_sum_norm_sq_le
    (Finset.Icc 1 N) _ (fun n hn => (Finset.mem_Icc.mp hn).1)).trans
  calc
    _ = (∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-(1 + 2 * σ))) /
        ((σ + 1 / 2) ^ 2 + τ ^ 2) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro n hn
      exact candidate_squarefree_dirichletCoefficient_norm_sq σ τ (Finset.mem_Icc.mp hn).1
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (Real.summable_nat_rpow.mpr (by linarith : -(1 + 2 * σ) < -1)).sum_le_tsum
        (Finset.Icc 1 N) (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)


theorem candidate_integrable_squarefreeLogApprox_fourier_norm_sq
    (N : ℕ) {σ : ℝ} (hσ : 0 < σ) (τ : ℝ) :
    Integrable (fun ω => ‖Fourier.fourierIntegral Real.fourierChar volume
      (fun t => ((Real.exp (-σ * t) * candidateSquarefreeLogApprox ω N t : ℝ) : ℂ))
      (τ / (2 * Real.pi))‖ ^ 2) mu := by
  simp_rw [candidate_squarefreeLogApprox_fourier_eq _ N hσ τ]
  exact candidate_integrable_complex_squarefree_sum_norm_sq _ _

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateSpectralWindow.lean.
section

open MeasureTheory Set Filter
open scoped Topology

namespace Erdos.Problem1144



noncomputable def candidateLogSpectralDensity
    (a : ℝ → ℝ) (σ L τ : ℝ) : ℝ :=
  ‖Fourier.fourierIntegral Real.fourierChar volume
    (fun t => ((Real.exp (-σ * t) * a t : ℝ) : ℂ)) (τ / (2 * Real.pi))‖ ^ 2 /
      (2 * Real.pi * L)



theorem candidate_complete_spectralDensity_ge_squarefree
    (ω : Omega) {σ T V B τ : ℝ} (hσ : 0 < σ) (hT : 0 < T) (hV : 0 < V)
    (hm : Integrable fun t => Real.exp (-σ * t) *
      harperCandidateSquarefreeLogProcess ω t)
    (hB : 1 / ‖riemannZeta (((1 + 2 * σ : ℝ) : ℂ) +
      ((2 * τ : ℝ) : ℂ) * Complex.I)‖ ≤ B) :
    V / (T * B ^ 2) *
        candidateLogSpectralDensity (harperCandidateSquarefreeLogProcess ω) σ V τ ≤
      candidateLogSpectralDensity (harperCandidateLogProcess ω) σ T τ := by
  let z : ℂ := riemannZeta (((1 + 2 * σ : ℝ) : ℂ) +
    ((2 * τ : ℝ) : ℂ) * Complex.I)
  have hz : z ≠ 0 := by
    apply riemannZeta_ne_zero_of_one_le_re
    dsimp
    simp only [Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
      sub_self, add_zero]
    linarith
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hBpos : 0 < B := (one_div_pos.mpr hzn).trans_le hB
  have hnorm := congrArg norm
    (harperCandidateLogProcess_fourier_angular_eq_zeta_mul ω hσ hm.ofReal τ)
  rw [norm_mul] at hnorm
  have hrec : 1 ≤ B * ‖z‖ := (div_le_iff₀ hzn).mp hB
  have hsq : 1 ≤ B ^ 2 * ‖z‖ ^ 2 := by nlinarith [sq_nonneg (B * ‖z‖ - 1)]
  unfold candidateLogSpectralDensity
  rw [hnorm, mul_pow]
  change V / (T * B ^ 2) * (_ / (2 * Real.pi * V)) ≤
    ‖z‖ ^ 2 * _ / (2 * Real.pi * T)
  have hpi : 0 < Real.pi := Real.pi_pos
  apply (le_div_iff₀ (by positivity : 0 < 2 * Real.pi * T)).mpr
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hsq
    (sq_nonneg ‖Fourier.fourierIntegral Real.fourierChar volume
      (fun t => ((Real.exp (-σ * t) *
        harperCandidateSquarefreeLogProcess ω t : ℝ) : ℂ)) (τ / (2 * Real.pi))‖)]




theorem exists_candidate_complete_spectralDensity_window_domination :
    ∃ C : ℝ, 0 < C ∧ ∀ (κ : ℝ), 0 < κ →
      ∀ᶠ T : ℝ in atTop, ∀ (s : Finset ℕ) (η : s → Bool),
        ∀ᵐ ω ∂candidateCylinderLaw s η, ∀ τ : ℝ, |τ| ≤ Real.log T ^ 2 →
          1 / ((κ * Real.log (Real.log T)) *
              (C * Real.log (2 * Real.log T ^ 2 + 4) ^ 7) ^ 2) *
            candidateLogSpectralDensity (harperCandidateSquarefreeLogProcess ω)
              (κ * Real.log (Real.log T) / T)
              (T / (κ * Real.log (Real.log T))) τ ≤
          candidateLogSpectralDensity (harperCandidateLogProcess ω)
            (κ * Real.log (Real.log T) / T) T τ := by
  obtain ⟨C, hC, hwindow⟩ := exists_harperZetaInv_candidateWindow
  refine ⟨C, hC, fun κ hκ => ?_⟩
  filter_upwards [hwindow κ hκ.le, eventually_gt_atTop (0 : ℝ),
    Real.tendsto_log_atTop.eventually_gt_atTop 1] with T hwin hT hlog
  have hW : 0 < κ * Real.log (Real.log T) :=
    mul_pos hκ (Real.log_pos hlog)
  have hσ : 0 < κ * Real.log (Real.log T) / T := div_pos hW hT
  intro s η
  filter_upwards [candidateCylinderLaw_ae_integrable_squarefree_damped s η hσ] with ω hω
  intro τ hτ
  have hscale : 1 / ((κ * Real.log (Real.log T)) *
        (C * Real.log (2 * Real.log T ^ 2 + 4) ^ 7) ^ 2) =
      (T / (κ * Real.log (Real.log T))) /
        (T * (C * Real.log (2 * Real.log T ^ 2 + 4) ^ 7) ^ 2) := by
    field_simp
  rw [hscale]
  apply candidate_complete_spectralDensity_ge_squarefree ω hσ hT (div_pos hT hW) hω
  apply hwin
  · constructor
    · linarith [hσ]
    · ring_nf
      exact le_rfl
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateTranslationSquarefree.lean.
section

open MeasureTheory Set
open scoped BigOperators

namespace Erdos.Problem1144









theorem candidate_integral_finset_gSquarefree_sq_le_f_sq (s : Finset ℕ)
    (hs : ∀ n ∈ s, 0 < n) :
    (∫ ω, (∑ n ∈ s, gSquarefree ω n) ^ 2 ∂mu) ≤
      ∫ ω, (∑ n ∈ s, f ω n) ^ 2 ∂mu := by
  have hg := integral_squarefreeWeightedSum_sq_eq s (fun _ ↦ 1) hs
  simp only [squarefreeWeightedSum, one_mul] at hg
  rw [hg, candidate_integral_finset_f_sq s hs]
  apply Finset.sum_le_sum
  intro m _
  apply Finset.sum_le_sum
  intro n _
  split_ifs
  · exact le_rfl
  · exact squareIndicator_nonneg _

theorem candidate_GSquarefree_sub_eq_sum_Ioc (ω : Omega) {M N : ℕ} (hMN : M ≤ N) :
    GSquarefree ω N - GSquarefree ω M = ∑ n ∈ Finset.Ioc M N, gSquarefree ω n := by
  have hd : Finset.Icc 1 N \ Finset.Icc 1 M = Finset.Ioc M N := by
    ext n
    simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hs := Finset.sum_sdiff (s₁ := Finset.Icc 1 M) (f := gSquarefree ω)
    (Finset.Icc_subset_Icc_right hMN)
  rw [hd] at hs
  unfold GSquarefree
  linarith



theorem candidate_integral_GSquarefree_sub_sq_le_S_sub_sq {M N : ℕ} (hMN : M ≤ N) :
    (∫ ω, (GSquarefree ω N - GSquarefree ω M) ^ 2 ∂mu) ≤
      ∫ ω, (S ω N - S ω M) ^ 2 ∂mu := by
  simp_rw [candidate_GSquarefree_sub_eq_sum_Ioc _ hMN, candidate_S_sub_eq_sum_Ioc _ hMN]
  exact candidate_integral_finset_gSquarefree_sq_le_f_sq _
    (fun n hn ↦ by have := (Finset.mem_Ioc.mp hn).1; omega)

theorem candidate_integrable_GSquarefree_sub_sq {M N : ℕ} (hMN : M ≤ N) :
    Integrable (fun ω ↦ (GSquarefree ω N - GSquarefree ω M) ^ 2) mu := by
  simp_rw [candidate_GSquarefree_sub_eq_sum_Ioc _ hMN]
  simpa only [squarefreeWeightedSum, one_mul] using
    integrable_squarefreeWeightedSum_sq (Finset.Ioc M N) (fun _ ↦ 1)

theorem candidate_integrable_squarefreeLog (t : ℝ) :
    Integrable (fun ω ↦ harperCandidateSquarefreeLogProcess ω t) mu := by
  simpa only [pow_one] using candidate_integrable_squarefreeLog_pow t 1

theorem candidate_integrable_squarefreeLog_difference_sq (u v : ℝ) :
    Integrable (fun ω ↦ (harperCandidateSquarefreeLogProcess ω v -
      harperCandidateSquarefreeLogProcess ω u) ^ 2) mu := by
  have hu := (memLp_two_iff_integrable_sq
    (candidate_integrable_squarefreeLog u).aestronglyMeasurable).mpr
      (candidate_integrable_squarefreeLog_pow u 2)
  have hv := (memLp_two_iff_integrable_sq
    (candidate_integrable_squarefreeLog v).aestronglyMeasurable).mpr
      (candidate_integrable_squarefreeLog_pow v 2)
  exact (hv.sub hu).integrable_sq



theorem candidate_squarefreeLog_difference_sq_le_window {a u v b : ℝ}
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) :
    (∫ ω, (harperCandidateSquarefreeLogProcess ω v -
      harperCandidateSquarefreeLogProcess ω u) ^ 2 ∂mu) ≤
      2 * candidateLogWindowSecondMoment a b + (b - a) ^ 2 / 2 := by
  let r := Real.exp (-(v - u) / 2)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hrd : 1 - r ≤ (v - u) / 2 := by
    have he := Real.add_one_le_exp (-(v - u) / 2)
    dsimp only [r]
    linarith
  have hsq : (r - 1) ^ 2 ≤ (b - a) ^ 2 / 4 := by
    have hlen : 0 ≤ b - a := by linarith
    have hsub : 0 ≤ 1 - r := by linarith
    have hmax : 1 - r ≤ (b - a) / 2 := by linarith
    nlinarith [sq_nonneg ((b - a) / 2 - (1 - r))]
  let J : Omega → ℝ := fun ω ↦
    (GSquarefree ω ⌊Real.exp v⌋₊ - GSquarefree ω ⌊Real.exp u⌋₊) / Real.exp (u / 2)
  have hMN : ⌊Real.exp u⌋₊ ≤ ⌊Real.exp v⌋₊ := Nat.floor_mono (Real.exp_le_exp.mpr huv)
  have hid (ω : Omega) :
      harperCandidateSquarefreeLogProcess ω v - harperCandidateSquarefreeLogProcess ω u =
        r * J ω + (r - 1) * harperCandidateSquarefreeLogProcess ω u := by
    simp only [harperCandidateSquarefreeLogProcess_eq_quotient, J, r]
    have he : Real.exp (-(v - u) / 2) * Real.exp (v / 2) = Real.exp (u / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    simp only [neg_div] at he
    field_simp
    rw [← he]
    ring
  have hp (ω : Omega) :
      (harperCandidateSquarefreeLogProcess ω v - harperCandidateSquarefreeLogProcess ω u) ^ 2 ≤
        2 * J ω ^ 2 + (b - a) ^ 2 / 2 * harperCandidateSquarefreeLogProcess ω u ^ 2 := by
    rw [hid]
    have hr2 : r ^ 2 ≤ 1 := by nlinarith
    have hJ := mul_le_mul_of_nonneg_right hr2 (sq_nonneg (J ω))
    have hA := mul_le_mul_of_nonneg_right hsq
      (sq_nonneg (harperCandidateSquarefreeLogProcess ω u))
    nlinarith [sq_nonneg (r * J ω - (r - 1) * harperCandidateSquarefreeLogProcess ω u)]
  have hJi : Integrable (fun ω ↦ J ω ^ 2) mu := by
    simp only [J, div_pow]
    exact (candidate_integrable_GSquarefree_sub_sq hMN).div_const _
  have hAi := candidate_integrable_squarefreeLog_pow u 2
  have hi := integral_mono (candidate_integrable_squarefreeLog_difference_sq u v)
    ((hJi.const_mul 2).add (hAi.const_mul ((b - a) ^ 2 / 2))) hp
  change _ ≤ ∫ ω, 2 * J ω ^ 2 +
    (b - a) ^ 2 / 2 * harperCandidateSquarefreeLogProcess ω u ^ 2 ∂mu at hi
  rw [integral_add (hJi.const_mul 2) (hAi.const_mul ((b - a) ^ 2 / 2)),
    integral_const_mul, integral_const_mul] at hi
  have hJ : (∫ ω, J ω ^ 2 ∂mu) ≤ candidateLogWindowSecondMoment a b := by
    calc
      _ ≤ candidateLogWindowSecondMoment u v := by
        simp only [J, candidateLogWindowSecondMoment, div_pow, integral_div]
        exact div_le_div_of_nonneg_right (candidate_integral_GSquarefree_sub_sq_le_S_sub_sq hMN)
          (sq_nonneg _)
      _ ≤ _ := candidateLogWindowSecondMoment_mono hau huv hvb
  have hV := mul_le_mul_of_nonneg_left (candidate_integral_squarefreeLog_sq_le_one u)
    (div_nonneg (sq_nonneg (b - a)) (by norm_num : (0 : ℝ) ≤ 2))
  linarith

theorem candidate_integrable_squarefreeLogCoefficient_difference_sq (x y u v : ℝ) :
    Integrable (fun ω ↦ (harperCandidateSquarefreeLogProcess ω u / Real.sqrt x -
      harperCandidateSquarefreeLogProcess ω v / Real.sqrt y) ^ 2) mu := by
  have hu := (memLp_two_iff_integrable_sq
    (candidate_integrable_squarefreeLog u).aestronglyMeasurable).mpr
    (candidate_integrable_squarefreeLog_pow u 2)
  have hv := (memLp_two_iff_integrable_sq
    (candidate_integrable_squarefreeLog v).aestronglyMeasurable).mpr
    (candidate_integrable_squarefreeLog_pow v 2)
  have hh := ((hu.mul_const (Real.sqrt x)⁻¹).sub
    (hv.mul_const (Real.sqrt y)⁻¹)).integrable_sq
  simp only [Pi.sub_apply] at hh
  simp only [div_eq_mul_inv]
  exact hh



theorem candidate_integral_squarefreeLogCoefficient_difference_sq_le
    {T x y : ℝ} (hT : 0 < T) (hTx : T ≤ x) (hxy : x ≤ y) (u v : ℝ) :
    (∫ ω, (harperCandidateSquarefreeLogProcess ω u / Real.sqrt x -
      harperCandidateSquarefreeLogProcess ω v / Real.sqrt y) ^ 2 ∂mu) ≤
      (2 / T) * (∫ ω, (harperCandidateSquarefreeLogProcess ω u -
        harperCandidateSquarefreeLogProcess ω v) ^ 2 ∂mu) +
          (2 * (y - x) ^ 2 / T ^ 3) * (∫ ω, harperCandidateSquarefreeLogProcess ω v ^ 2 ∂mu) := by
  have hx : 0 < x := hT.trans_le hTx
  have hy : 0 < y := hx.trans_le hxy
  have hb := candidate_inv_sqrt_sub_sq_le hT hTx hxy
  have hi : 1 / x ≤ 1 / T := one_div_le_one_div_of_le hT hTx
  have hp (ω : Omega) :
      (harperCandidateSquarefreeLogProcess ω u / Real.sqrt x -
        harperCandidateSquarefreeLogProcess ω v / Real.sqrt y) ^ 2 ≤
      (2 / T) * (harperCandidateSquarefreeLogProcess ω u -
        harperCandidateSquarefreeLogProcess ω v) ^ 2 +
        (2 * (y - x) ^ 2 / T ^ 3) * harperCandidateSquarefreeLogProcess ω v ^ 2 := by
    let A := harperCandidateSquarefreeLogProcess ω u - harperCandidateSquarefreeLogProcess ω v
    let B := harperCandidateSquarefreeLogProcess ω v
    have hid : harperCandidateSquarefreeLogProcess ω u / Real.sqrt x -
        harperCandidateSquarefreeLogProcess ω v / Real.sqrt y =
          A / Real.sqrt x + B * (1 / Real.sqrt x - 1 / Real.sqrt y) := by
      dsimp only [A, B]
      ring
    rw [hid]
    have hAB := sq_nonneg (A / Real.sqrt x - B * (1 / Real.sqrt x - 1 / Real.sqrt y))
    have hA := mul_le_mul_of_nonneg_right hi (sq_nonneg A)
    have hB := mul_le_mul_of_nonneg_right hb (sq_nonneg B)
    have hAsq : (A / Real.sqrt x) ^ 2 = (1 / x) * A ^ 2 := by
      rw [div_pow, Real.sq_sqrt hx.le]
      ring
    have hpre : (A / Real.sqrt x + B * (1 / Real.sqrt x - 1 / Real.sqrt y)) ^ 2 ≤
        2 * (A / Real.sqrt x) ^ 2 + 2 * (1 / Real.sqrt x - 1 / Real.sqrt y) ^ 2 * B ^ 2 := by
      nlinarith
    rw [hAsq] at hpre
    change _ ≤ (2 / T) * A ^ 2 + (2 * (y - x) ^ 2 / T ^ 3) * B ^ 2
    simp only [div_eq_mul_inv] at hA hB hpre ⊢
    nlinarith
  have hD : Integrable (fun ω ↦
      (harperCandidateSquarefreeLogProcess ω u -
        harperCandidateSquarefreeLogProcess ω v) ^ 2) mu := by
    exact candidate_integrable_squarefreeLog_difference_sq v u
  have hV := candidate_integrable_squarefreeLog_pow v 2
  have hcoeff := candidate_integrable_squarefreeLogCoefficient_difference_sq x y u v
  have hint := integral_mono hcoeff
    ((hD.const_mul (2 / T)).add (hV.const_mul (2 * (y - x) ^ 2 / T ^ 3))) hp
  change _ ≤ ∫ ω, (2 / T) * (harperCandidateSquarefreeLogProcess ω u -
    harperCandidateSquarefreeLogProcess ω v) ^ 2 +
    (2 * (y - x) ^ 2 / T ^ 3) * harperCandidateSquarefreeLogProcess ω v ^ 2 ∂mu at hint
  rw [integral_add (hD.const_mul (2 / T)) (hV.const_mul (2 * (y - x) ^ 2 / T ^ 3)),
    integral_const_mul, integral_const_mul] at hint
  exact hint




theorem candidate_squarefreeLogCoefficient_difference_sq_le_window
    {T x y d a u v b L : ℝ} (hT : 0 < T) (hTx : T ≤ x) (hxy : x ≤ y)
    (hd : y - x ≤ d) (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b)
    (_hbL : b ≤ L) (hL : 0 ≤ L) :
    (∫ ω, (harperCandidateSquarefreeLogProcess ω v / Real.sqrt x -
      harperCandidateSquarefreeLogProcess ω u / Real.sqrt y) ^ 2 ∂mu) ≤
      (4 / T) * candidateLogWindowSecondMoment a b +
        ((b - a) ^ 2 / T + 2 * d ^ 2 / T ^ 3) * (1 + L) := by
  have hcoeff := candidate_integral_squarefreeLogCoefficient_difference_sq_le hT hTx hxy v u
  have hdiff := candidate_squarefreeLog_difference_sq_le_window hau huv hvb
  have hV := candidate_integral_squarefreeLog_sq_le_one u
  have hV0 : 0 ≤ ∫ ω, harperCandidateSquarefreeLogProcess ω u ^ 2 ∂mu :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hlen2 : (y - x) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (sub_nonneg.mpr hxy) hd 2
  have hdm := mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ 2 / T)
  have hVm := mul_le_mul_of_nonneg_left hV (by positivity : 0 ≤ 2 * d ^ 2 / T ^ 3)
  have hlenm := mul_le_mul_of_nonneg_right hlen2
    (by positivity : 0 ≤ 2 / T ^ 3 * (∫ ω, harperCandidateSquarefreeLogProcess ω u ^ 2 ∂mu))
  have hmore : (b - a) ^ 2 / T + 2 * d ^ 2 / T ^ 3 ≤
      ((b - a) ^ 2 / T + 2 * d ^ 2 / T ^ 3) * (1 + L) := by
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  simp only [div_eq_mul_inv] at hcoeff hdm hVm hlenm hmore ⊢
  nlinarith

theorem candidate_sum_weighted_squarefreeLogCoefficient_difference_sq_le
    {ι : Type*} (s : ℕ → Finset ι) (weight x y u v : ℕ → ι → ℝ)
    {a L h C T d : ℝ} {n k : ℕ} (hh : 0 ≤ h) (hL : 0 ≤ L)
    (hT : 0 < T) (hC : 0 ≤ C)
    (hcover : a + ((n + k : ℕ) : ℝ) * h ≤ L)
    (hw : ∀ j ∈ Finset.range n, ∀ i ∈ s j, 0 ≤ weight j i)
    (hmass : ∀ j ∈ Finset.range n, (∑ i ∈ s j, weight j i) ≤ C * h)
    (hTx : ∀ j ∈ Finset.range n, ∀ i ∈ s j, T ≤ x j i)
    (hxy : ∀ j ∈ Finset.range n, ∀ i ∈ s j, x j i ≤ y j i)
    (hd : ∀ j ∈ Finset.range n, ∀ i ∈ s j, y j i - x j i ≤ d)
    (hleft : ∀ j ∈ Finset.range n, ∀ i ∈ s j, a + (j : ℝ) * h ≤ u j i)
    (hordered : ∀ j ∈ Finset.range n, ∀ i ∈ s j, u j i ≤ v j i)
    (hright : ∀ j ∈ Finset.range n, ∀ i ∈ s j,
      v j i ≤ a + ((j + k : ℕ) : ℝ) * h) :
    (∑ j ∈ Finset.range n, ∑ i ∈ s j, weight j i *
      (∫ ω, (harperCandidateSquarefreeLogProcess ω (v j i) / Real.sqrt (x j i) -
        harperCandidateSquarefreeLogProcess ω (u j i) / Real.sqrt (y j i)) ^ 2 ∂mu)) ≤
      C * ((4 / T) * (k : ℝ) * h *
        (1 + (n : ℝ) * h * Real.exp ((k : ℝ) * h)) * (1 + L) +
          (((k : ℝ) * h) ^ 2 / T + 2 * d ^ 2 / T ^ 3) * ((n : ℝ) * h) * (1 + L)) := by
  let I : ℕ → ℝ := fun j ↦ candidateLogWindowSecondMoment
    (a + (j : ℝ) * h) (a + ((j + k : ℕ) : ℝ) * h)
  let R := (((k : ℝ) * h) ^ 2 / T + 2 * d ^ 2 / T ^ 3) * (1 + L)
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hpoint (j : ℕ) (hj : j ∈ Finset.range n) (i : ι) (hi : i ∈ s j) :
      (∫ ω, (harperCandidateSquarefreeLogProcess ω (v j i) / Real.sqrt (x j i) -
        harperCandidateSquarefreeLogProcess ω (u j i) / Real.sqrt (y j i)) ^ 2 ∂mu) ≤
          (4 / T) * I j + R := by
    have hbL : a + ((j + k : ℕ) : ℝ) * h ≤ L := by
      have hjn : j + k ≤ n + k := by have := Finset.mem_range.mp hj; omega
      have hjnR : ((j + k : ℕ) : ℝ) ≤ (n + k : ℕ) := by exact_mod_cast hjn
      have hm := mul_le_mul_of_nonneg_right hjnR hh
      linarith
    have hp := candidate_squarefreeLogCoefficient_difference_sq_le_window hT
      (hTx j hj i hi) (hxy j hj i hi) (hd j hj i hi)
      (hleft j hj i hi) (hordered j hj i hi) (hright j hj i hi) hbL hL
    have hlen : (a + ((j + k : ℕ) : ℝ) * h) - (a + (j : ℝ) * h) =
        (k : ℝ) * h := by push_cast; ring
    simpa only [hlen] using hp
  have hbin (j : ℕ) (hj : j ∈ Finset.range n) :
      (∑ i ∈ s j, weight j i * (∫ ω,
        (harperCandidateSquarefreeLogProcess ω (v j i) / Real.sqrt (x j i) -
          harperCandidateSquarefreeLogProcess ω (u j i) / Real.sqrt (y j i)) ^ 2 ∂mu)) ≤
            C * h * ((4 / T) * I j + R) := by
    calc
      _ ≤ ∑ i ∈ s j, weight j i * ((4 / T) * I j + R) := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left (hpoint j hj i hi) (hw j hj i hi)
      _ = (∑ i ∈ s j, weight j i) * ((4 / T) * I j + R) := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (hmass j hj)
        (add_nonneg (mul_nonneg (by positivity) (candidateLogWindowSecondMoment_nonneg _ _)) hR)
  have hsum := Finset.sum_le_sum (s := Finset.range n) hbin
  have heq : (∑ j ∈ Finset.range n, C * h * ((4 / T) * I j + R)) =
      C * ((4 / T) * (h * ∑ j ∈ Finset.range n, I j) + R * ((n : ℝ) * h)) := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [heq] at hsum
  have hdisc := candidate_sum_logWindowSecondMoment_le_mesh hh hL hcover
  change h * (∑ j ∈ Finset.range n, I j) ≤ _ at hdisc
  have hm := mul_le_mul_of_nonneg_left hdisc (by positivity : 0 ≤ C * (4 / T))
  dsimp only [R] at hsum
  nlinarith

end Erdos.Problem1144

end
