import Mathlib
import Conjectures.Goldbach.LiLiuHypothesisSRefutation

theorem Conjectures.Goldbach.LiLiuMissErhSplitPairSpectralRealization : (by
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
    ∀ (N : ℕ) [NeZero N], Even N → Real.exp 10 < (N : ℝ) → localGRH N →
      ∃ (basis : HilbertBasis ℕ ℂ (H N)) (mu : ℕ → ℝ) (T : H N →L[ℂ] H N),
        (∀ s z : ℂ, s ∈ strip N → z ∈ strip N →
          ∀ k₀ : H N, (∀ v : H N, eval N v z = inner ℂ k₀ v) →
            eval N (T k₀) s = kernel N s z) ∧
        IsCompactOperator T ∧ IsSelfAdjoint T ∧ Summable (fun j : ℕ => mu j ^ 2) ∧
        (∀ j : ℕ, T (basis j) = (↑(mu j) : ℂ) • basis j)) := by
  classical
  dsimp only
  intro N _ hEven hLarge hGRH
  have ha : ConditionalGoldbach.alpha N < ConditionalGoldbach.beta :=
    (ConditionalGoldbach.large_parameters hLarge).2.2
  obtain ⟨_, _, hCompact, hSymm, _, hData, _⟩ :=
    ConditionalGoldbach.proposition_5_3 N hEven hLarge hGRH ha
  let d := Classical.choice hData
  refine ⟨d.basis, d.values, ConditionalGoldbach.residualOperator ha N, ?_, hCompact, hSymm,
    d.squareSummable, d.diagonal⟩
  intro s z hs hz k₀ hk₀
  have hs' : s ∈ ConditionalGoldbach.strip (ConditionalGoldbach.alpha N) ConditionalGoldbach.beta := hs
  have hz' : z ∈ ConditionalGoldbach.strip (ConditionalGoldbach.alpha N) ConditionalGoldbach.beta := hz
  have hkeq : k₀ = ConditionalGoldbach.evaluationVector z := by
    apply ext_inner_right ℂ
    intro v
    rw [← hk₀ v]
    exact ConditionalGoldbach.evaluationVector_spec hz' v
  rw [hkeq]
  have hpair :=
    ConditionalGoldbach.proposition_5_4_kernel_pairing N hEven hLarge hGRH ha s z hs' hz'
  rw [← ConditionalGoldbach.evaluationVector_spec hs'] at hpair
  have hzeta : (1 : ℂ) - s - starRingEnd ℂ z = 1 - (s + starRingEnd ℂ z) := sub_sub ..
  rw [ConditionalGoldbach.weightedKernel, ConditionalGoldbach.residual,
    ConditionalGoldbach.characterKernel, ConditionalGoldbach.continuedModel,
    GoldbachSpectral435.original_series, starRingEnd_self_apply, hzeta] at hpair
  exact hpair.symm
