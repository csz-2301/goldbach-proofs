import Mathlib

open scoped FourierTransform ComplexInnerProductSpace ContDiff

namespace LiLiuOpUniqAux

private lemma ae_eq_zero_of_fourier_eq_zero {f : ℝ → ℂ} (hf : MeasureTheory.Integrable f)
    (hF : ∀ w : ℝ, 𝓕 f w = 0) : ∀ᵐ x ∂MeasureTheory.volume, f x = 0 := by
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrable ?_
  intro g hg_diff hg_supp
  let gc : ℝ → ℂ := fun x => (g x : ℂ)
  have hgc_diff : ContDiff ℝ ∞ gc := Complex.ofRealCLM.contDiff.comp hg_diff
  have hgc_supp : HasCompactSupport gc := hg_supp.comp_left Complex.ofReal_zero
  let φ : SchwartzMap ℝ ℂ := hgc_supp.toSchwartzMap hgc_diff
  let ψ : SchwartzMap ℝ ℂ := 𝓕⁻ φ
  have hψ_int : MeasureTheory.Integrable (ψ : ℝ → ℂ) := ψ.integrable
  have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (e := Real.fourierChar) (μ := MeasureTheory.volume) (ν := MeasureTheory.volume)
    (L := LinearMap.mul ℝ ℝ) (f := (ψ : ℝ → ℂ)) (g := f)
    Real.continuous_fourierChar continuous_mul hψ_int hf
  have h1 : ∀ ξ : ℝ, VectorFourier.fourierIntegral Real.fourierChar MeasureTheory.volume
      (LinearMap.mul ℝ ℝ) (ψ : ℝ → ℂ) ξ = φ ξ := by
    intro ξ
    have hinv : 𝓕 (ψ : ℝ → ℂ) ξ = (φ : ℝ → ℂ) ξ := by
      have : 𝓕 ψ = φ := FourierTransform.fourier_fourierInv_eq φ
      simpa [SchwartzMap.fourier_coe] using congrArg (fun (h : SchwartzMap ℝ ℂ) => h ξ) this
    rw [← hinv, Real.fourier_real_eq]
    rfl
  have h2 : ∀ x : ℝ, VectorFourier.fourierIntegral Real.fourierChar MeasureTheory.volume
      (LinearMap.mul ℝ ℝ).flip f x = 0 := by
    intro x
    have hfx := hF x
    rw [Real.fourier_real_eq] at hfx
    rw [← hfx]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    simp [mul_comm]
  have hzero : ∫ ξ : ℝ, (φ ξ) • f ξ = 0 := by
    calc ∫ ξ : ℝ, (φ ξ) • f ξ
        = ∫ ξ : ℝ, VectorFourier.fourierIntegral Real.fourierChar MeasureTheory.volume
            (LinearMap.mul ℝ ℝ) (ψ : ℝ → ℂ) ξ • f ξ := by
              congr 1; ext ξ; rw [h1 ξ]
      _ = ∫ x : ℝ, (ψ x) • VectorFourier.fourierIntegral Real.fourierChar MeasureTheory.volume
            (LinearMap.mul ℝ ℝ).flip f x := hflip
      _ = ∫ x : ℝ, (ψ x) • (0 : ℂ) := by
              congr 1; ext x; rw [h2 x]
      _ = 0 := by simp
  simpa [φ, gc, Complex.real_smul] using hzero

private lemma lp_eq_zero_of_eval_eq_zero {N : ℕ} (hN : Real.exp 10 < (N : ℝ))
    (v : MeasureTheory.Lp ℂ 2 (MeasureTheory.Measure.withDensity MeasureTheory.volume
      (fun τ => ENNReal.ofReal (Real.exp (2 * (1 / Real.log N) * τ) + Real.exp (2 * (1 / 8 : ℝ) * τ)))))
    (hint : MeasureTheory.Integrable (fun τ : ℝ => v τ * Complex.exp (((1 / 9 : ℝ) : ℂ) * (τ : ℂ))))
    (heval : ∀ s : ℂ, 1 / Real.log N < s.re → s.re < 1 / 8 →
      ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ * ∫ τ : ℝ, v τ * Complex.exp (s * (τ : ℂ)) = 0) :
    v = 0 := by
  have hlog : (10 : ℝ) < Real.log (N : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos 10) hN
    rwa [Real.log_exp] at this
  have hα : 1 / Real.log (N : ℝ) < (1 / 9 : ℝ) := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hβ : (1 / 9 : ℝ) < (1 / 8 : ℝ) := by norm_num
  have hsqrt : ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ ≠ 0 := by
    apply inv_ne_zero
    exact_mod_cast (Real.sqrt_pos.mpr (by positivity)).ne'
  let f : ℝ → ℂ := fun τ => v τ * Complex.exp (((1 / 9 : ℝ) : ℂ) * (τ : ℂ))
  have hF : ∀ w : ℝ, 𝓕 f w = 0 := by
    intro w
    rw [Real.fourier_real_eq_integral_exp_smul]
    let s : ℂ := ((1 / 9 : ℝ) : ℂ) + (((-2 * Real.pi * w : ℝ) : ℂ) * Complex.I)
    have hsre : s.re = 1 / 9 := by simp [s]
    have hs0 := heval s (by rw [hsre]; exact hα) (by rw [hsre]; exact hβ)
    have hint0 : ∫ τ : ℝ, v τ * Complex.exp (s * (τ : ℂ)) = 0 :=
      (mul_eq_zero.mp hs0).resolve_left hsqrt
    rw [← hint0]
    congr 1
    ext τ
    simp only [smul_eq_mul, f, s]
    have hexp : Complex.exp (↑(-2 * Real.pi * τ * w) * Complex.I) *
        Complex.exp ((((1 / 9 : ℝ) : ℂ) * (τ : ℂ))) =
        Complex.exp ((((1 / 9 : ℝ) : ℂ) + ↑(-2 * Real.pi * w) * Complex.I) * (τ : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc Complex.exp (↑(-2 * Real.pi * τ * w) * Complex.I) *
          (v τ * Complex.exp (((1 / 9 : ℝ) : ℂ) * (τ : ℂ)))
        = v τ * (Complex.exp (↑(-2 * Real.pi * τ * w) * Complex.I) *
          Complex.exp (((1 / 9 : ℝ) : ℂ) * (τ : ℂ))) := by ring
      _ = v τ * Complex.exp ((((1 / 9 : ℝ) : ℂ) + ↑(-2 * Real.pi * w) * Complex.I) * (τ : ℂ)) := by
          rw [hexp]
  have hf0 : ∀ᵐ τ ∂MeasureTheory.volume, f τ = 0 := ae_eq_zero_of_fourier_eq_zero hint hF
  have hv0_vol : ∀ᵐ τ ∂MeasureTheory.volume, v τ = 0 := by
    filter_upwards [hf0] with τ hτ
    exact (mul_eq_zero.mp hτ).resolve_right (Complex.exp_ne_zero _)
  have hv0_μ : ∀ᵐ τ ∂(MeasureTheory.Measure.withDensity MeasureTheory.volume
      (fun τ => ENNReal.ofReal (Real.exp (2 * (1 / Real.log N) * τ) + Real.exp (2 * (1 / 8 : ℝ) * τ)))),
      v τ = 0 :=
    MeasureTheory.withDensity_absolutelyContinuous _ _ hv0_vol
  apply MeasureTheory.Lp.ext
  filter_upwards [hv0_μ, MeasureTheory.Lp.coeFn_zero ℂ 2 _] with τ hτ h0
  rw [hτ, h0]
  rfl

private lemma rank_le_of_eq_op {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (T : E →L[ℂ] E)
    (b₁ b₂ : HilbertBasis ℕ ℂ E) (mu₁ mu₂ : ℕ → ℝ)
    (h1 : ∀ j, T (b₁ j) = (mu₁ j : ℂ) • b₁ j)
    (h2 : ∀ j, T (b₂ j) = (mu₂ j : ℂ) • b₂ j)
    (hsum2 : Summable (fun j => mu₂ j ^ 2))
    {l : ℕ} {t : ℝ} (ht : 0 < t)
    (hr1 : ∃ ix : Fin l → ℕ, Function.Injective ix ∧ ∀ i, t < mu₁ (ix i)) :
    ∃ ix : Fin l → ℕ, Function.Injective ix ∧ ∀ i, t < mu₂ (ix i) := by
  classical
  have htend : Filter.Tendsto (fun j => mu₂ j ^ 2) Filter.atTop (nhds 0) :=
    hsum2.tendsto_atTop_zero
  have hfin : Set.Finite {j : ℕ | t < mu₂ j} := by
    have hlt : ∀ᶠ j in Filter.atTop, mu₂ j ^ 2 < t ^ 2 :=
      htend.eventually (gt_mem_nhds (sq_pos_of_pos ht))
    rw [Filter.eventually_atTop] at hlt
    obtain ⟨M, hM⟩ := hlt
    refine (Set.finite_lt_nat M).subset ?_
    intro j hj
    have hj' : t < mu₂ j := hj
    by_contra hge
    have h1j := hM j (Nat.le_of_not_lt hge)
    have h2j : t ^ 2 < mu₂ j ^ 2 := by nlinarith
    linarith
  let S₂ : Finset ℕ := hfin.toFinset
  by_cases hle : l ≤ S₂.card
  · obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin l) (β := S₂) (by simpa using hle)
    refine ⟨fun i => (f i).1, fun i j hij => f.injective (Subtype.ext hij), fun i => ?_⟩
    exact hfin.mem_toFinset.mp (f i).2
  · exfalso
    have hml : S₂.card < l := Nat.lt_of_not_le hle
    obtain ⟨ix, hix_inj, hix_gt⟩ := hr1
    let Φ : (Fin l → ℂ) →ₗ[ℂ] (S₂ → ℂ) :=
      { toFun := fun c j => ⟪b₂ j.1, ∑ i : Fin l, c i • b₁ (ix i)⟫
        map_add' := fun c d => by
          ext j
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, inner_add_right]
        map_smul' := fun r c => by
          ext j
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul,
            ← Finset.smul_sum, inner_smul_right] }
    have hrank : Module.finrank ℂ (S₂ → ℂ) < Module.finrank ℂ (Fin l → ℂ) := by
      simpa [Module.finrank_pi, Fintype.card_coe, Fintype.card_fin] using hml
    have hnotinj : ¬ Function.Injective Φ := fun hinj =>
      not_lt.mpr (LinearMap.finrank_le_finrank_of_injective hinj) hrank
    have hker : ∃ c : Fin l → ℂ, c ≠ 0 ∧ Φ c = 0 := by
      by_contra h
      push Not at h
      apply hnotinj
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro c hc
      by_contra hc0
      exact h c hc0 (LinearMap.mem_ker.mp hc)
    obtain ⟨c, hc0, hΦc⟩ := hker
    let v : E := ∑ i : Fin l, c i • b₁ (ix i)
    have hTv : T v = ∑ i : Fin l, (c i * (mu₁ (ix i) : ℂ)) • b₁ (ix i) := by
      simp only [v, map_sum, map_smul, h1, smul_smul]
    have horth1 := b₁.orthonormal
    have horth_self : ∀ i : Fin l, ⟪b₁ (ix i), b₁ (ix i)⟫ = 1 := fun i => by
      rw [inner_self_eq_norm_sq_to_K, horth1.1 (ix i)]
      simp
    have hnorm_v : ‖v‖ ^ 2 = ∑ i : Fin l, ‖c i‖ ^ 2 := by
      have hsq : (‖v‖ ^ 2 : ℝ) = (⟪v, v⟫).re := by
        rw [inner_self_eq_norm_sq_to_K]
        norm_cast
      rw [hsq]
      have hvv : ⟪v, v⟫ = ∑ i : Fin l, ((‖c i‖ ^ 2 : ℝ) : ℂ) := by
        simp only [v, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i]
        · rw [horth_self i, mul_one, mul_comm, RCLike.conj_mul]
          norm_cast
        · intro j _ hji
          rw [horth1.2 (fun h => hji (hix_inj h)), mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hvv, ← Complex.ofReal_sum, Complex.ofReal_re]
    have hinner_vTv : (⟪v, T v⟫).re = ∑ i : Fin l, mu₁ (ix i) * ‖c i‖ ^ 2 := by
      have hvv : ⟪v, T v⟫ = ∑ i : Fin l, ((mu₁ (ix i) * ‖c i‖ ^ 2 : ℝ) : ℂ) := by
        simp only [v, hTv, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i]
        · rw [horth_self i, mul_one]
          have hcm : starRingEnd ℂ (c i) * c i = ((‖c i‖ ^ 2 : ℝ) : ℂ) := by
            rw [RCLike.conj_mul]; norm_cast
          calc (c i * (mu₁ (ix i) : ℂ)) * starRingEnd ℂ (c i)
              = (mu₁ (ix i) : ℂ) * (starRingEnd ℂ (c i) * c i) := by ring
            _ = (mu₁ (ix i) : ℂ) * ((‖c i‖ ^ 2 : ℝ) : ℂ) := by rw [hcm]
            _ = ((mu₁ (ix i) * ‖c i‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
        · intro j _ hji
          rw [horth1.2 (fun h => hji (hix_inj h)), mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hvv, ← Complex.ofReal_sum, Complex.ofReal_re]
    have hstrict : t * ‖v‖ ^ 2 < (⟪v, T v⟫).re := by
      rw [hnorm_v, hinner_vTv, Finset.mul_sum]
      obtain ⟨i0, hi0⟩ : ∃ i0 : Fin l, c i0 ≠ 0 := by
        by_contra h
        push Not at h
        exact hc0 (funext h)
      refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i0, Finset.mem_univ i0, ?_⟩
      · exact mul_le_mul_of_nonneg_right (hix_gt i).le (sq_nonneg _)
      · exact mul_lt_mul_of_pos_right (hix_gt i0) (sq_pos_of_pos (norm_pos_iff.mpr hi0))
    have hsum_v : HasSum (fun j : ℕ => b₂.repr v j • b₂ j) v := b₂.hasSum_repr v
    have hsum_Tv : HasSum (fun j : ℕ => b₂.repr v j • T (b₂ j)) (T v) :=
      (hsum_v.map T T.continuous).congr_fun fun j => by
        simp only [Function.comp_apply, map_smul]
    have hsum_inner : HasSum (fun j : ℕ => ⟪v, b₂.repr v j • T (b₂ j)⟫) ⟪v, T v⟫ :=
      (hsum_Tv.map (innerSL ℂ v) (innerSL ℂ v).continuous).congr_fun fun j => rfl
    have hsum_re : HasSum (fun j : ℕ => mu₂ j * ‖b₂.repr v j‖ ^ 2) (⟪v, T v⟫).re := by
      refine (hsum_inner.map Complex.reCLM Complex.reCLM.continuous).congr_fun fun j => ?_
      symm
      change Complex.re ⟪v, b₂.repr v j • T (b₂ j)⟫ = mu₂ j * ‖b₂.repr v j‖ ^ 2
      rw [h2, smul_smul, inner_smul_right]
      have hrep : ⟪v, b₂ j⟫ = starRingEnd ℂ (b₂.repr v j) := by
        rw [b₂.repr_apply_apply, inner_conj_symm]
      rw [hrep]
      have hmul : b₂.repr v j * (mu₂ j : ℂ) * starRingEnd ℂ (b₂.repr v j) =
          ((mu₂ j * ‖b₂.repr v j‖ ^ 2 : ℝ) : ℂ) := by
        have hcm : starRingEnd ℂ (b₂.repr v j) * b₂.repr v j = ((‖b₂.repr v j‖ ^ 2 : ℝ) : ℂ) := by
          rw [RCLike.conj_mul]; norm_cast
        calc b₂.repr v j * (mu₂ j : ℂ) * starRingEnd ℂ (b₂.repr v j)
            = (mu₂ j : ℂ) * (starRingEnd ℂ (b₂.repr v j) * b₂.repr v j) := by ring
          _ = (mu₂ j : ℂ) * ((‖b₂.repr v j‖ ^ 2 : ℝ) : ℂ) := by rw [hcm]
          _ = ((mu₂ j * ‖b₂.repr v j‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hmul, Complex.ofReal_re]
    have hsum_norm : HasSum (fun j : ℕ => ‖b₂.repr v j‖ ^ 2) (‖v‖ ^ 2) := by
      have h := b₂.repr.norm_map v
      have hlp := lp.hasSum_norm (p := 2) (by norm_num) (b₂.repr v)
      simpa [h, Real.rpow_two] using hlp
    have hsum_tnorm : HasSum (fun j : ℕ => t * ‖b₂.repr v j‖ ^ 2) (t * ‖v‖ ^ 2) :=
      hsum_norm.mul_left t
    have hle_inner : (⟪v, T v⟫).re ≤ t * ‖v‖ ^ 2 := by
      refine hasSum_le (fun j => ?_) hsum_re hsum_tnorm
      by_cases hj : j ∈ S₂
      · have h0 : b₂.repr v j = 0 := by
          rw [b₂.repr_apply_apply]
          exact congrFun hΦc ⟨j, hj⟩
        simp [h0]
      · have hmu : mu₂ j ≤ t := not_lt.mp (fun hlt => hj (hfin.mem_toFinset.mpr hlt))
        exact mul_le_mul_of_nonneg_right hmu (sq_nonneg _)
    linarith

end LiLiuOpUniqAux

theorem Conjectures.Goldbach.LiLiuMissOperatorUniquenessRankInvariance : (by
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
    let rankAtLeast : (ℕ → ℝ) → ℕ → ℝ → Prop := fun mu l t =>
      ∃ ix : Fin l → ℕ, Function.Injective ix ∧ ∀ i, t < mu (ix i)
    ∀ (N : ℕ) [NeZero N], Even N → Real.exp 10 < (N : ℝ) →
      ∀ (T₁ T₂ : H N →L[ℂ] H N)
        (basis₁ basis₂ : HilbertBasis ℕ ℂ (H N)) (mu₁ mu₂ : ℕ → ℝ),
        realizes N T₁ → IsCompactOperator T₁ → IsSelfAdjoint T₁ →
        Summable (fun j => mu₁ j ^ 2) → (∀ j, T₁ (basis₁ j) = (↑(mu₁ j) : ℂ) • basis₁ j) →
        realizes N T₂ → IsCompactOperator T₂ → IsSelfAdjoint T₂ →
        Summable (fun j => mu₂ j ^ 2) → (∀ j, T₂ (basis₂ j) = (↑(mu₂ j) : ℂ) • basis₂ j) →
        T₁ = T₂ ∧ ∀ (l : ℕ) (t : ℝ), 0 < t → (rankAtLeast mu₁ l t ↔ rankAtLeast mu₂ l t)) := by
  classical
  dsimp only
  intro N _ _ hN T₁ T₂ basis₁ basis₂ mu₁ mu₂ hreal1 _ hsym1 hsum1 heig1 hreal2 _ hsym2 hsum2 heig2
  have hlog : (10 : ℝ) < Real.log (N : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos 10) hN
    rwa [Real.log_exp] at this
  have hσ_mem : (((1 / 9 : ℝ) : ℂ)) ∈ {s : ℂ | 1 / Real.log N < s.re ∧ s.re < 1 / 8} := by
    refine ⟨?_, by norm_num⟩
    simp only [Complex.ofReal_re]
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have heval_zero : ∀ v : MeasureTheory.Lp ℂ 2 (MeasureTheory.Measure.withDensity MeasureTheory.volume
      (fun τ => ENNReal.ofReal (Real.exp (2 * (1 / Real.log N) * τ) + Real.exp (2 * (1 / 8 : ℝ) * τ)))),
      (∀ s : ℂ, 1 / Real.log N < s.re → s.re < 1 / 8 →
        ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ * ∫ τ : ℝ, v τ * Complex.exp (s * (τ : ℂ)) = 0) →
      v = 0 := by
    intro v hv
    have hint := ((hreal1 ((1 / 9 : ℝ) : ℂ) ((1 / 9 : ℝ) : ℂ) hσ_mem hσ_mem).2.2.2.1 v).1
    exact LiLiuOpUniqAux.lp_eq_zero_of_eval_eq_zero hN v hint hv
  have hriesz_uniq : ∀ (z : ℂ) (k₁ k₂ : MeasureTheory.Lp ℂ 2 (MeasureTheory.Measure.withDensity MeasureTheory.volume
      (fun τ => ENNReal.ofReal (Real.exp (2 * (1 / Real.log N) * τ) + Real.exp (2 * (1 / 8 : ℝ) * τ))))),
      (∀ v, ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ * ∫ τ : ℝ, v τ * Complex.exp (z * (τ : ℂ)) = ⟪k₁, v⟫) →
      (∀ v, ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ * ∫ τ : ℝ, v τ * Complex.exp (z * (τ : ℂ)) = ⟪k₂, v⟫) →
      k₁ = k₂ := by
    intro z k₁ k₂ hk₁ hk₂
    have h0 : ⟪k₁ - k₂, k₁ - k₂⟫ = 0 := by
      rw [inner_sub_left, ← hk₁ (k₁ - k₂), ← hk₂ (k₁ - k₂), sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
  have hT_eq_on_k : ∀ z : ℂ, 1 / Real.log N < z.re → z.re < 1 / 8 →
      ∀ k : MeasureTheory.Lp ℂ 2 (MeasureTheory.Measure.withDensity MeasureTheory.volume
        (fun τ => ENNReal.ofReal (Real.exp (2 * (1 / Real.log N) * τ) + Real.exp (2 * (1 / 8 : ℝ) * τ)))),
      (∀ v, ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ * ∫ τ : ℝ, v τ * Complex.exp (z * (τ : ℂ)) = ⟪k, v⟫) →
      T₁ k = T₂ k := by
    intro z hz1 hz2 k hk
    have hz_mem : z ∈ {s : ℂ | 1 / Real.log N < s.re ∧ s.re < 1 / 8} := ⟨hz1, hz2⟩
    apply sub_eq_zero.mp
    apply heval_zero (T₁ k - T₂ k)
    intro s hs1 hs2
    have hs_mem : s ∈ {s : ℂ | 1 / Real.log N < s.re ∧ s.re < 1 / 8} := ⟨hs1, hs2⟩
    obtain ⟨k₁, hk₁, heq₁⟩ := (hreal1 s z hs_mem hz_mem).2.2.2.2
    obtain ⟨k₂, hk₂, heq₂⟩ := (hreal2 s z hs_mem hz_mem).2.2.2.2
    have hkk1 : k = k₁ := hriesz_uniq z k k₁ hk hk₁
    have hkk2 : k = k₂ := hriesz_uniq z k k₂ hk hk₂
    have hsub_eval : ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
        ∫ τ : ℝ, (T₁ k - T₂ k) τ * Complex.exp (s * (τ : ℂ)) =
        (((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ * ∫ τ : ℝ, (T₁ k) τ * Complex.exp (s * (τ : ℂ))) -
        (((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ * ∫ τ : ℝ, (T₂ k) τ * Complex.exp (s * (τ : ℂ))) := by
      obtain ⟨ks, hks, _⟩ := (hreal1 s s hs_mem hs_mem).2.2.2.2
      rw [hks (T₁ k - T₂ k), hks (T₁ k), hks (T₂ k), inner_sub_right]
    rw [hsub_eval, hkk1, heq₁, ← hkk1, hkk2, heq₂, sub_self]
  have hT_eq : T₁ = T₂ := by
    apply ContinuousLinearMap.ext
    intro v
    have hsym1' : T₁.toLinearMap.IsSymmetric :=
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).mp hsym1
    have hsym2' : T₂.toLinearMap.IsSymmetric :=
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).mp hsym2
    apply sub_eq_zero.mp
    apply heval_zero (T₁ v - T₂ v)
    intro z hz1 hz2
    have hz_mem : z ∈ {s : ℂ | 1 / Real.log N < s.re ∧ s.re < 1 / 8} := ⟨hz1, hz2⟩
    obtain ⟨kz, hkz, _⟩ := (hreal1 z z hz_mem hz_mem).2.2.2.2
    rw [hkz (T₁ v - T₂ v), inner_sub_right]
    have h1 : ⟪kz, T₁ v⟫ = ⟪T₁ kz, v⟫ := (hsym1' kz v).symm
    have h2 : ⟪kz, T₂ v⟫ = ⟪T₂ kz, v⟫ := (hsym2' kz v).symm
    rw [h1, h2, hT_eq_on_k z hz1 hz2 kz hkz, sub_self]
  refine ⟨hT_eq, fun l t ht => ⟨fun hr1 => ?_, fun hr2 => ?_⟩⟩
  · subst hT_eq
    exact LiLiuOpUniqAux.rank_le_of_eq_op T₁ basis₁ basis₂ mu₁ mu₂ heig1 heig2 hsum2 ht hr1
  · subst hT_eq
    exact LiLiuOpUniqAux.rank_le_of_eq_op T₁ basis₂ basis₁ mu₂ mu₁ heig2 heig1 hsum1 ht hr2
