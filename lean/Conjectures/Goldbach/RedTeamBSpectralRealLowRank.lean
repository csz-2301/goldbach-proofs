import Mathlib
import Main
import Conjectures.Goldbach.LiLiuHypothesisSRefutation

namespace RTSpecM

/-- Expansion of the quadratic form of an operator that is diagonal in a Hilbert basis with real
diagonal entries. -/
theorem m_expand {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (A : E →L[ℂ] E)
    (b : HilbertBasis ℕ ℂ E) (a : ℕ → ℝ) (hA : ∀ j, A (b j) = (↑(a j) : ℂ) • b j) (v : E) :
    HasSum (fun j => a j * ‖inner ℂ (b j) v‖ ^ 2) (inner ℂ v (A v)).re := by
  have h0 : HasSum (fun j => inner ℂ (b j) v • b j) v := by
    simpa [b.repr_apply_apply] using b.hasSum_repr v
  have h1 := ((innerSL ℂ v).comp A).hasSum h0
  have h2 := Complex.reCLM.hasSum h1
  convert h2 using 1
  swap
  · rfl
  ext j
  have e : inner ℂ v (b j) = (starRingEnd ℂ) (inner ℂ (b j) v) := (inner_conj_symm v (b j)).symm
  have e2 : inner ℂ (b j) v * ((↑(a j) : ℂ) * (starRingEnd ℂ) (inner ℂ (b j) v)) =
      ((a j * ‖inner ℂ (b j) v‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rw [← Complex.mul_conj']
    ring
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, map_smul, hA, smul_eq_mul,
    Complex.reCLM_apply, e, e2, Complex.ofReal_re]

/-- The real part of the inner product of a vector with itself. -/
theorem m_re_inner_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (y : E) :
    (inner ℂ y y).re = ‖y‖ ^ 2 := by
  have h := inner_self_eq_norm_sq (𝕜 := ℂ) y
  simpa using h

/-- The quadratic form of an operator on a combination of vectors on which the form is diagonal. -/
theorem m_diag {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (A : E →L[ℂ] E)
    (k : ℕ) (x : Fin k → E) (hA : ∀ i j, i ≠ j → inner ℂ (x i) (A (x j)) = 0) (c : Fin k → ℂ) :
    (inner ℂ (∑ i, c i • x i) (A (∑ i, c i • x i))).re =
      ∑ i, ‖c i‖ ^ 2 * (inner ℂ (x i) (A (x i))).re := by
  rw [map_sum, sum_inner, Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  · intro j _ hji
    rw [map_smul, inner_smul_left, inner_smul_right, hA i j (Ne.symm hji)]
    simp
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Counting eigenvalues above a threshold from an orthogonal family on which the quadratic form of
the operator is diagonal and large. -/
theorem minmax {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (T : E →L[ℂ] E)
    (b : HilbertBasis ℕ ℂ E) (mu : ℕ → ℝ) (hdiag : ∀ j, T (b j) = (↑(mu j) : ℂ) • b j)
    (hsum : Summable (fun j => mu j ^ 2)) (θ : ℝ) (hθ : 0 < θ) (k : ℕ) (x : Fin k → E)
    (horth : ∀ i j, i ≠ j → inner ℂ (x i) (x j) = 0)
    (hT : ∀ i j, i ≠ j → inner ℂ (x i) (T (x j)) = 0)
    (hQ : ∀ i, θ * ‖x i‖ ^ 2 < (inner ℂ (x i) (T (x i))).re) :
    ∃ ix : Fin k → ℕ, Function.Injective ix ∧ ∀ i, θ < mu (ix i) := by
  classical
  have hfin : {j : ℕ | θ < mu j}.Finite := by
    have h1 := hsum.tendsto_cofinite_zero.eventually (gt_mem_nhds (pow_pos hθ 2))
    rw [Filter.eventually_cofinite] at h1
    refine h1.subset (fun j hj => ?_)
    simp only [Set.mem_ofPred_eq, not_lt] at hj ⊢
    exact pow_le_pow_left₀ hθ.le hj.le 2
  have hS : ∀ j, j ∈ hfin.toFinset ↔ θ < mu j := by
    intro j
    simp
  have hcard : k ≤ hfin.toFinset.card := by
    by_contra hlt
    rw [not_le] at hlt
    let L : (Fin k → ℂ) →ₗ[ℂ] (hfin.toFinset → ℂ) :=
      { toFun := fun c j => inner ℂ (b j) (∑ i, c i • x i)
        map_add' := by
          intro c d
          ext j
          simp [add_smul, Finset.sum_add_distrib]
        map_smul' := by
          intro r c
          ext j
          simp [mul_smul, ← Finset.smul_sum] }
    have hker : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hlt)
    obtain ⟨c, hcker, hc0⟩ := (Submodule.ne_bot_iff _).mp hker
    have hcv : ∀ j ∈ hfin.toFinset, inner ℂ (b j) (∑ i, c i • x i) = 0 := by
      intro j hj
      have h := congrFun (LinearMap.mem_ker.mp hcker) ⟨j, hj⟩
      simpa [L] using h
    have hlow : θ * ‖∑ i, c i • x i‖ ^ 2 < (inner ℂ (∑ i, c i • x i) (T (∑ i, c i • x i))).re := by
      have e1 := m_diag T k x hT c
      have e2 := m_diag (ContinuousLinearMap.id ℂ E) k x (by simpa using horth) c
      simp only [ContinuousLinearMap.id_apply, m_re_inner_self] at e2
      have e3 : ‖∑ i, c i • x i‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 * ‖x i‖ ^ 2 := e2
      rw [e1, e3, Finset.mul_sum]
      obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hc0
      have hci0 : 0 < ‖c i0‖ ^ 2 := by
        have : c i0 ≠ 0 := by simpa using hi0
        positivity
      refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i0, Finset.mem_univ i0, ?_⟩
      · nlinarith [hQ i, sq_nonneg ‖c i‖]
      · nlinarith [hQ i0]
    have hup : (inner ℂ (∑ i, c i • x i) (T (∑ i, c i • x i))).re ≤ θ * ‖∑ i, c i • x i‖ ^ 2 := by
      have s1 := m_expand T b mu hdiag (∑ i, c i • x i)
      have s2 := m_expand (ContinuousLinearMap.id ℂ E) b (fun _ => 1) (by simp) (∑ i, c i • x i)
      have s3 := s2.mul_left θ
      have h3 : (inner ℂ (∑ i, c i • x i) ((ContinuousLinearMap.id ℂ E) (∑ i, c i • x i))).re =
          ‖∑ i, c i • x i‖ ^ 2 := by
        rw [ContinuousLinearMap.id_apply, m_re_inner_self]
      rw [h3] at s3
      refine hasSum_le (fun j => ?_) s1 s3
      by_cases hj : j ∈ hfin.toFinset
      · simp [hcv j hj]
      · have hmu : mu j ≤ θ := not_lt.mp (fun h => hj ((hS j).mpr h))
        have hn : 0 ≤ ‖inner ℂ (b j) (∑ i, c i • x i)‖ ^ 2 := sq_nonneg _
        nlinarith
    exact absurd hlow (not_lt.mpr hup)
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq hcard
  refine ⟨fun i => t.orderEmbOfFin htc i, fun i j h => (t.orderEmbOfFin htc).injective h,
    fun i => ?_⟩
  exact (hS _).mp (hts (Finset.orderEmbOfFin_mem t htc i))

/-- Pointwise comparison of the von Mangoldt product with the product of the prime weights. -/
theorem m_pp_pointwise (N m : ℕ) (hm1 : 1 ≤ m) (hmN : m < N) :
    ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (N - m) ≤
      (if m.Prime then Real.log m else 0) *
          (if (N - m).Prime then Real.log ((N - m : ℕ) : ℝ) else 0) +
        Real.log N * ((if m.Prime then 0 else ArithmeticFunction.vonMangoldt m) +
          (if (N - m).Prime then 0 else ArithmeticFunction.vonMangoldt (N - m))) := by
  have hL1 : ArithmeticFunction.vonMangoldt m ≤ Real.log N :=
    ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast hm1) (by exact_mod_cast hmN.le))
  have hL2 : ArithmeticFunction.vonMangoldt (N - m) ≤ Real.log N :=
    ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast (Nat.sub_pos_of_lt hmN))
        (by exact_mod_cast Nat.sub_le N m))
  have h1 : 0 ≤ ArithmeticFunction.vonMangoldt m := ArithmeticFunction.vonMangoldt_nonneg
  have h2 : 0 ≤ ArithmeticFunction.vonMangoldt (N - m) := ArithmeticFunction.vonMangoldt_nonneg
  have hlog : 0 ≤ Real.log N := h1.trans hL1
  by_cases hp : m.Prime <;> by_cases hq : (N - m).Prime
  · simp only [hp, hq, ite_true]
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp,
      ArithmeticFunction.vonMangoldt_apply_prime hq]
    simp
  · simp only [hp, hq, ite_true, ite_false]
    nlinarith [mul_le_mul_of_nonneg_right hL1 h2]
  · simp only [hp, hq, ite_true, ite_false]
    nlinarith [mul_le_mul_of_nonneg_left hL2 h1]
  · simp only [hp, hq, ite_false]
    nlinarith [mul_le_mul_of_nonneg_right hL1 h2, mul_nonneg hlog h1]

/-- Prime powers cost at most 4 sqrt N (log N)^2 in the central Goldbach sum. -/
theorem pp_removal (N : ℕ) (hN : 2 ≤ N) :
    (∑ m ∈ (Finset.Ico 1 N).filter (fun m : ℕ => (m : ℝ) / N ∈ Set.Icc (3 / 8 : ℝ) (5 / 8)),
        ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (N - m)) ≤
      (∑ m ∈ (Finset.Ico 1 N).filter (fun m : ℕ => (m : ℝ) / N ∈ Set.Icc (3 / 8 : ℝ) (5 / 8)),
        (if m.Prime then Real.log m else 0) * (if (N - m).Prime then Real.log ((N - m : ℕ) : ℝ) else 0)) +
        4 * Real.sqrt N * (Real.log N) ^ 2 := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hpp : ∀ m : ℕ, 0 ≤ (if m.Prime then (0 : ℝ) else ArithmeticFunction.vonMangoldt m) := by
    intro m
    split_ifs
    · exact le_rfl
    · exact ArithmeticFunction.vonMangoldt_nonneg
  have hstep1 := Finset.sum_le_sum (s := (Finset.Ico 1 N).filter
      (fun m : ℕ => (m : ℝ) / N ∈ Set.Icc (3 / 8 : ℝ) (5 / 8))) (fun m hm =>
    m_pp_pointwise N m (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).1
      (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hstep1
  have hstep2 : (∑ m ∈ (Finset.Ico 1 N).filter
        (fun m : ℕ => (m : ℝ) / N ∈ Set.Icc (3 / 8 : ℝ) (5 / 8)),
        ((if m.Prime then (0 : ℝ) else ArithmeticFunction.vonMangoldt m) +
          (if (N - m).Prime then 0 else ArithmeticFunction.vonMangoldt (N - m)))) ≤
      ∑ m ∈ Finset.Ico 1 N, ((if m.Prime then (0 : ℝ) else ArithmeticFunction.vonMangoldt m) +
          (if (N - m).Prime then 0 else ArithmeticFunction.vonMangoldt (N - m))) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun m _ _ => by have := hpp m; have := hpp (N - m); linarith)
  have hrefl : (∑ m ∈ Finset.Ico 1 N,
        (if (N - m).Prime then (0 : ℝ) else ArithmeticFunction.vonMangoldt (N - m))) =
      ∑ m ∈ Finset.Ico 1 N, (if m.Prime then (0 : ℝ) else ArithmeticFunction.vonMangoldt m) := by
    have h := Finset.sum_Ico_reflect
      (fun j : ℕ => (if j.Prime then (0 : ℝ) else ArithmeticFunction.vonMangoldt j)) 1
      (m := N) (n := N) (by omega)
    simpa using h
  have hpsi : (∑ m ∈ Finset.Ico 1 N,
        (if m.Prime then (0 : ℝ) else ArithmeticFunction.vonMangoldt m)) ≤
      2 * Real.sqrt N * Real.log N := by
    have h1 := Chebyshev.psi_sub_theta_le (x := (N : ℝ)) hN1
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, Finset.sum_filter] at h1
    simp only [ite_not] at h1
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ => hpp m)) h1
    intro m hm
    rw [Finset.mem_Ico] at hm
    rw [Finset.mem_Ioc]
    omega
  have hsplit : (∑ m ∈ Finset.Ico 1 N,
        ((if m.Prime then (0 : ℝ) else ArithmeticFunction.vonMangoldt m) +
          (if (N - m).Prime then 0 else ArithmeticFunction.vonMangoldt (N - m)))) =
      (∑ m ∈ Finset.Ico 1 N, (if m.Prime then (0 : ℝ) else ArithmeticFunction.vonMangoldt m)) +
        ∑ m ∈ Finset.Ico 1 N,
          (if (N - m).Prime then (0 : ℝ) else ArithmeticFunction.vonMangoldt (N - m)) :=
    Finset.sum_add_distrib
  rw [hsplit, hrefl] at hstep2
  have hfinal : Real.log N * (∑ m ∈ (Finset.Ico 1 N).filter
        (fun m : ℕ => (m : ℝ) / N ∈ Set.Icc (3 / 8 : ℝ) (5 / 8)),
        ((if m.Prime then (0 : ℝ) else ArithmeticFunction.vonMangoldt m) +
          (if (N - m).Prime then 0 else ArithmeticFunction.vonMangoldt (N - m)))) ≤
      4 * Real.sqrt N * (Real.log N) ^ 2 := by
    have h4 : (∑ m ∈ (Finset.Ico 1 N).filter
        (fun m : ℕ => (m : ℝ) / N ∈ Set.Icc (3 / 8 : ℝ) (5 / 8)),
        ((if m.Prime then (0 : ℝ) else ArithmeticFunction.vonMangoldt m) +
          (if (N - m).Prime then 0 else ArithmeticFunction.vonMangoldt (N - m)))) ≤
        2 * (2 * Real.sqrt N * Real.log N) := by linarith
    calc Real.log N * _ ≤ Real.log N * (2 * (2 * Real.sqrt N * Real.log N)) :=
          mul_le_mul_of_nonneg_left h4 hlogN
      _ = 4 * Real.sqrt N * (Real.log N) ^ 2 := by ring
  linarith

end RTSpecM

open ConditionalGoldbach GoldbachSpectral435 MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace RTSpec

def rho : ℝ → ℝ := by
  classical
  exact fun u => if 0 < u ∧ u < 1 then Real.exp (-1 / (u * (1 - u))) else 0

def theta : ℕ → ℝ := by
  classical
  exact fun p => if p.Prime then Real.log p else 0

def mass : ℝ := ∫ u : ℝ, rho u ^ 2

def energy : ℝ := ∫ u : ℝ, deriv rho u ^ 2

def U (l : ℕ) : ℝ :=
  Real.exp 2 / (2 * Real.pi) * (1 + 256 * (l : ℝ) ^ 2 * energy / mass)

def centralMass : ℕ → ℝ := by
  classical
  exact fun N =>
      (∑ m ∈ (Finset.Ico 1 N).filter (fun m : ℕ =>
        (m : ℝ) / N ∈ Set.Icc (3 / 8 : ℝ) (5 / 8)),
        theta m * theta (N - m)) / N

/-! ### The profile rho -/

theorem rho_eq (u : ℝ) : rho u = expNegInvGlue u * expNegInvGlue (1 - u) := by
  unfold rho
  by_cases h : 0 < u ∧ u < 1
  · rw [ite_eq_left h]
    obtain ⟨h0, h1⟩ := h
    have h1' : 0 < 1 - u := by linarith
    rw [expNegInvGlue, expNegInvGlue, ite_eq_right (not_le.mpr h0), ite_eq_right (not_le.mpr h1'),
      ← Real.exp_add]
    congr 1
    field_simp
    ring
  · rw [ite_eq_right h]
    by_cases h0 : 0 < u
    · have h1 : 1 - u ≤ 0 := by
        by_contra hc
        exact h ⟨h0, by linarith⟩
      rw [expNegInvGlue.zero_of_nonpos h1, mul_zero]
    · rw [expNegInvGlue.zero_of_nonpos (not_lt.mp h0), zero_mul]

theorem rho_contDiff : ContDiff ℝ ∞ rho := by
  have h : rho = fun u => expNegInvGlue u * expNegInvGlue (1 - u) := funext rho_eq
  rw [h]
  exact expNegInvGlue.contDiff.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

theorem rho_nonneg (u : ℝ) : 0 ≤ rho u := by
  rw [rho_eq]
  exact mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

theorem rho_le_one (u : ℝ) : rho u ≤ 1 := by
  unfold rho
  split_ifs with h
  · have hp : 0 < u * (1 - u) := mul_pos h.1 (sub_pos.mpr h.2)
    have hx : -1 / (u * (1 - u)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hp.le
    calc Real.exp (-1 / (u * (1 - u))) ≤ Real.exp 0 := Real.exp_le_exp.mpr hx
      _ = 1 := Real.exp_zero
  · exact zero_le_one

theorem rho_symm (u : ℝ) : rho (1 - u) = rho u := by
  rw [rho_eq, rho_eq, sub_sub_cancel, mul_comm]

theorem rho_supp {u : ℝ} (h : rho u ≠ 0) : 0 < u ∧ u < 1 := by
  by_contra hc
  apply h
  unfold rho
  exact ite_eq_right hc

theorem rho_pos {u : ℝ} (h0 : 0 < u) (h1 : u < 1) : 0 < rho u := by
  rw [rho_eq]
  exact mul_pos (expNegInvGlue.pos_of_pos h0) (expNegInvGlue.pos_of_pos (by linarith))

theorem rho_mul_eq_zero {a b : ℝ} (h : 1 ≤ |a - b|) : rho a * rho b = 0 := by
  by_contra hc
  obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hc
  have ha' := rho_supp ha
  have hb' := rho_supp hb
  have hlt : |a - b| < 1 := abs_lt.mpr ⟨by linarith [ha'.1, hb'.2], by linarith [ha'.2, hb'.1]⟩
  linarith

theorem rho_continuous : Continuous rho := rho_contDiff.continuous

theorem rho_hasCompactSupport : HasCompactSupport rho :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0:ℝ)) (b := 1))
    (fun _ hu => ⟨(rho_supp hu).1.le, (rho_supp hu).2.le⟩)

theorem rho_differentiable : Differentiable ℝ rho := rho_contDiff.differentiable (by simp)

theorem deriv_rho_continuous : Continuous (deriv rho) := rho_contDiff.continuous_deriv (by simp)

theorem rho_sq_integrable : Integrable (fun u => rho u ^ 2) :=
  (rho_continuous.pow 2).integrable_of_hasCompactSupport
    (by simp only [pow_two]; exact rho_hasCompactSupport.mul_right)

theorem deriv_rho_sq_integrable : Integrable (fun u => deriv rho u ^ 2) :=
  (deriv_rho_continuous.pow 2).integrable_of_hasCompactSupport
    (by simp only [pow_two]; exact rho_hasCompactSupport.deriv.mul_right)

theorem mass_pos : 0 < mass := by
  unfold mass
  apply Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := (1/2 : ℝ))
    (rho_continuous.pow 2) (by simp only [pow_two]; exact rho_hasCompactSupport.mul_right)
    (fun u => sq_nonneg (rho u))
  exact pow_ne_zero 2 (rho_pos (by norm_num) (by norm_num)).ne'

theorem energy_nonneg : 0 ≤ energy := integral_nonneg (fun _ => sq_nonneg _)

/-! ### Affine change of variables and cells -/

theorem integral_affine (F : ℝ → ℝ) (c t : ℝ) (hc : 0 < c) :
    ∫ u, F (c * u - t) = c⁻¹ * ∫ u, F u := by
  have h1 := Measure.integral_comp_mul_left (fun x => F (x - t)) c
  rw [integral_sub_right_eq_self F t] at h1
  rw [h1, abs_of_pos (inv_pos.mpr hc), smul_eq_mul]

def cell (c t : ℝ) (u : ℝ) : ℝ := rho (c * u - t)

theorem cell_contDiff (c t : ℝ) : ContDiff ℝ ∞ (cell c t) :=
  rho_contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem cell_nonneg (c t u : ℝ) : 0 ≤ cell c t u := rho_nonneg _

theorem cell_le_one (c t u : ℝ) : cell c t u ≤ 1 := rho_le_one _

theorem cell_deriv (c t u : ℝ) : deriv (cell c t) u = deriv rho (c * u - t) * c := by
  have h := (rho_differentiable (c * u - t)).hasDerivAt.comp u
    (((hasDerivAt_id u).const_mul c).sub_const t)
  change deriv (fun x => rho (c * x - t)) u = _
  simpa only [Function.comp_def, mul_one, id_eq] using h.deriv

theorem cell_sq_integrable (c t : ℝ) (hc : 0 < c) : Integrable (fun u => cell c t u ^ 2) :=
  (rho_sq_integrable.comp_sub_right t).comp_mul_left' hc.ne'

theorem cell_deriv_sq_integrable (c t : ℝ) (hc : 0 < c) :
    Integrable (fun u => deriv (cell c t) u ^ 2) := by
  simp_rw [cell_deriv, mul_pow]
  exact ((deriv_rho_sq_integrable.comp_sub_right t).comp_mul_left' hc.ne').mul_const _

theorem cell_sq_integral (c t : ℝ) (hc : 0 < c) : ∫ u, cell c t u ^ 2 = c⁻¹ * mass :=
  integral_affine (fun x => rho x ^ 2) c t hc

theorem cell_deriv_sq_integral (c t : ℝ) (hc : 0 < c) :
    ∫ u, deriv (cell c t) u ^ 2 = c * energy := by
  simp_rw [cell_deriv, mul_pow]
  rw [integral_mul_const, integral_affine (fun x => deriv rho x ^ 2) c t hc]
  unfold energy
  field_simp

/-! ### Separation -/

theorem sep {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hf0 : ∀ u, 0 ≤ f u)
    (hfg : ∀ u, f u * g u = 0) (u : ℝ) :
    (f u = 0 ∧ deriv f u = 0) ∨ (g u = 0 ∧ deriv g u = 0) := by
  by_cases h : f u = 0
  · left
    refine ⟨h, ?_⟩
    apply IsLocalMin.deriv_eq_zero
    exact Filter.Eventually.of_forall (fun v => by rw [h]; exact hf0 v)
  · right
    have hev : ∀ᶠ v in nhds u, g v = 0 := by
      have hne := (hf u).continuousAt.eventually_ne h
      filter_upwards [hne] with v hv
      exact (mul_eq_zero.mp (hfg v)).resolve_left hv
    refine ⟨hev.self_of_nhds, ?_⟩
    have he : g =ᶠ[nhds u] (fun _ => (0:ℝ)) := hev
    rw [he.deriv_eq, deriv_const]

/-! ### The symmetric two-cell test functions -/

def cellF (l i : ℕ) (u : ℝ) : ℝ :=
  cell (16 * (l:ℝ)) (6 * (l:ℝ) + i) u + cell (16 * (l:ℝ)) (10 * (l:ℝ) - 1 - i) u

theorem cellF_contDiff (l i : ℕ) : ContDiff ℝ ∞ (cellF l i) :=
  (cell_contDiff _ _).add (cell_contDiff _ _)

theorem cellF_nonneg (l i : ℕ) (u : ℝ) : 0 ≤ cellF l i u := by
  unfold cellF
  exact add_nonneg (cell_nonneg _ _ _) (cell_nonneg _ _ _)

theorem cellF_symm (l i : ℕ) (u : ℝ) : cellF l i (1 - u) = cellF l i u := by
  unfold cellF cell
  have e1 : 16 * (l:ℝ) * (1 - u) - (6 * (l:ℝ) + i) = 1 - (16 * (l:ℝ) * u - (10 * (l:ℝ) - 1 - i)) := by
    ring
  have e2 : 16 * (l:ℝ) * (1 - u) - (10 * (l:ℝ) - 1 - i) = 1 - (16 * (l:ℝ) * u - (6 * (l:ℝ) + i)) := by
    ring
  rw [e1, e2, rho_symm, rho_symm, add_comm]

theorem cellF_inner {l i : ℕ} (hi : i < 2 * l) (u : ℝ) :
    cell (16 * (l:ℝ)) (6 * (l:ℝ) + i) u * cell (16 * (l:ℝ)) (10 * (l:ℝ) - 1 - i) u = 0 := by
  apply rho_mul_eq_zero
  have h : (i:ℝ) + 1 ≤ 2 * (l:ℝ) := by exact_mod_cast hi
  have e : 16 * (l:ℝ) * u - (6 * (l:ℝ) + i) - (16 * (l:ℝ) * u - (10 * (l:ℝ) - 1 - i)) =
      4 * (l:ℝ) - 1 - 2 * i := by ring
  rw [e]
  exact le_trans (by linarith) (le_abs_self _)

theorem cellF_le_one {l i : ℕ} (hi : i < 2 * l) (u : ℝ) : cellF l i u ≤ 1 := by
  unfold cellF
  rcases mul_eq_zero.mp (cellF_inner hi u) with h | h
  · rw [h, zero_add]; exact cell_le_one _ _ _
  · rw [h, add_zero]; exact cell_le_one _ _ _

theorem cellF_supp {l i : ℕ} (hl : 1 ≤ l) (hi : i < 2 * l) {u : ℝ} (h : cellF l i u ≠ 0) :
    u ∈ Icc (3/8 : ℝ) (5/8) := by
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hi' : (i:ℝ) + 1 ≤ 2 * (l:ℝ) := by exact_mod_cast hi
  have hi0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have hcase : cell (16 * (l:ℝ)) (6 * (l:ℝ) + i) u ≠ 0 ∨
      cell (16 * (l:ℝ)) (10 * (l:ℝ) - 1 - i) u ≠ 0 := by
    by_contra! hc
    apply h
    unfold cellF
    rw [hc.1, hc.2, add_zero]
  rcases hcase with h1 | h1
  · obtain ⟨a, b⟩ := rho_supp h1
    constructor
    · by_contra! hc
      nlinarith
    · by_contra! hc
      nlinarith
  · obtain ⟨a, b⟩ := rho_supp h1
    constructor
    · by_contra! hc
      nlinarith
    · by_contra! hc
      nlinarith

theorem cellF_disj {l i j : ℕ} (hi : i < 2 * l) (hj : j < 2 * l) (hij : i ≠ j) (u : ℝ) :
    cellF l i u * cellF l j u = 0 := by
  have hi' : (i:ℝ) + 1 ≤ 2 * (l:ℝ) := by exact_mod_cast hi
  have hj' : (j:ℝ) + 1 ≤ 2 * (l:ℝ) := by exact_mod_cast hj
  have hd : (1:ℝ) ≤ |(i:ℝ) - j| := by
    rcases lt_or_gt_of_ne hij with h | h
    · have h' : (i:ℝ) + 1 ≤ j := by exact_mod_cast h
      exact le_trans (by linarith) (neg_le_abs _)
    · have h' : (j:ℝ) + 1 ≤ i := by exact_mod_cast h
      exact le_trans (by linarith) (le_abs_self _)
  have hd' : (1:ℝ) ≤ |(j:ℝ) - i| := by rw [abs_sub_comm]; exact hd
  have p11 : cell (16 * (l:ℝ)) (6 * (l:ℝ) + i) u * cell (16 * (l:ℝ)) (6 * (l:ℝ) + j) u = 0 := by
    apply rho_mul_eq_zero
    have e : 16 * (l:ℝ) * u - (6 * (l:ℝ) + i) - (16 * (l:ℝ) * u - (6 * (l:ℝ) + j)) = (j:ℝ) - i := by
      ring
    rw [e]; exact hd'
  have p12 : cell (16 * (l:ℝ)) (6 * (l:ℝ) + i) u * cell (16 * (l:ℝ)) (10 * (l:ℝ) - 1 - j) u = 0 := by
    apply rho_mul_eq_zero
    have e : 16 * (l:ℝ) * u - (6 * (l:ℝ) + i) - (16 * (l:ℝ) * u - (10 * (l:ℝ) - 1 - j)) =
        4 * (l:ℝ) - 1 - i - j := by ring
    rw [e]; exact le_trans (by linarith) (le_abs_self _)
  have p21 : cell (16 * (l:ℝ)) (10 * (l:ℝ) - 1 - i) u * cell (16 * (l:ℝ)) (6 * (l:ℝ) + j) u = 0 := by
    apply rho_mul_eq_zero
    have e : 16 * (l:ℝ) * u - (10 * (l:ℝ) - 1 - i) - (16 * (l:ℝ) * u - (6 * (l:ℝ) + j)) =
        -(4 * (l:ℝ) - 1 - i - j) := by ring
    rw [e, abs_neg]; exact le_trans (by linarith) (le_abs_self _)
  have p22 : cell (16 * (l:ℝ)) (10 * (l:ℝ) - 1 - i) u * cell (16 * (l:ℝ)) (10 * (l:ℝ) - 1 - j) u = 0 := by
    apply rho_mul_eq_zero
    have e : 16 * (l:ℝ) * u - (10 * (l:ℝ) - 1 - i) - (16 * (l:ℝ) * u - (10 * (l:ℝ) - 1 - j)) =
        (i:ℝ) - j := by ring
    rw [e]; exact hd
  unfold cellF
  linear_combination p11 + p12 + p21 + p22

theorem cellF_sq_integral {l i : ℕ} (hl : 1 ≤ l) (hi : i < 2 * l) :
    ∫ u, cellF l i u ^ 2 = 2 * (16 * (l:ℝ))⁻¹ * mass := by
  have hc : (0:ℝ) < 16 * (l:ℝ) := by
    have : (1:ℝ) ≤ l := by exact_mod_cast hl
    linarith
  have point (u : ℝ) : cellF l i u ^ 2 =
      cell (16 * (l:ℝ)) (6 * (l:ℝ) + i) u ^ 2 + cell (16 * (l:ℝ)) (10 * (l:ℝ) - 1 - i) u ^ 2 := by
    unfold cellF
    linear_combination 2 * cellF_inner hi u
  simp_rw [point]
  rw [integral_add (cell_sq_integrable _ _ hc) (cell_sq_integrable _ _ hc),
    cell_sq_integral _ _ hc, cell_sq_integral _ _ hc]
  ring

theorem cellF_deriv_sq_integral {l i : ℕ} (hl : 1 ≤ l) (hi : i < 2 * l) :
    ∫ u, deriv (cellF l i) u ^ 2 = 2 * (16 * (l:ℝ)) * energy := by
  have hc : (0:ℝ) < 16 * (l:ℝ) := by
    have : (1:ℝ) ≤ l := by exact_mod_cast hl
    linarith
  have d1 : Differentiable ℝ (cell (16 * (l:ℝ)) (6 * (l:ℝ) + i)) :=
    (cell_contDiff _ _).differentiable (by simp)
  have d2 : Differentiable ℝ (cell (16 * (l:ℝ)) (10 * (l:ℝ) - 1 - i)) :=
    (cell_contDiff _ _).differentiable (by simp)
  have point (u : ℝ) : deriv (cellF l i) u ^ 2 =
      deriv (cell (16 * (l:ℝ)) (6 * (l:ℝ) + i)) u ^ 2 +
        deriv (cell (16 * (l:ℝ)) (10 * (l:ℝ) - 1 - i)) u ^ 2 := by
    have hd : deriv (cellF l i) u = deriv (cell (16 * (l:ℝ)) (6 * (l:ℝ) + i)) u +
        deriv (cell (16 * (l:ℝ)) (10 * (l:ℝ) - 1 - i)) u := by
      have h := ((d1 u).hasDerivAt.add (d2 u).hasDerivAt).deriv
      exact h
    rw [hd]
    have hz : deriv (cell (16 * (l:ℝ)) (6 * (l:ℝ) + i)) u *
        deriv (cell (16 * (l:ℝ)) (10 * (l:ℝ) - 1 - i)) u = 0 := by
      rcases sep d1 (cell_nonneg _ _) (cellF_inner hi) u with h | h
      · rw [h.2, zero_mul]
      · rw [h.2, mul_zero]
    linear_combination 2 * hz
  simp_rw [point]
  rw [integral_add (cell_deriv_sq_integrable _ _ hc) (cell_deriv_sq_integrable _ _ hc),
    cell_deriv_sq_integral _ _ hc, cell_deriv_sq_integral _ _ hc]
  ring

/-! ### Weights -/

def mkW (f : ℝ → ℝ) (h6 : ContDiff ℝ 6 f) (hs : ∀ u, f u ≠ 0 → u ∈ Icc (3/8:ℝ) (5/8)) :
    FiniteModelWeight f :=
  ⟨h6, 3/8, 5/8, by norm_num, by norm_num, by norm_num, fun u hu => hs u hu⟩

theorem fmw_sq_integrable {f : ℝ → ℝ} (s : FiniteModelWeight f) :
    Integrable (fun u => f u ^ 2) :=
  (s.continuous.pow 2).integrable_of_hasCompactSupport
    (by simp only [pow_two]; exact s.hasCompactSupport.mul_right)

theorem fmw_deriv_sq_integrable {f : ℝ → ℝ} (s : FiniteModelWeight f) :
    Integrable (fun u => deriv f u ^ 2) :=
  ((s.smooth.continuous_deriv (by norm_num)).pow 2).integrable_of_hasCompactSupport
    (by simp only [pow_two]; exact s.hasCompactSupport.deriv.mul_right)

theorem physicalEnergy_le (f : ℝ → ℝ) (s : FiniteModelWeight f) :
    physicalEnergy f ≤ (1/2) * (∫ u, f u ^ 2) + 2 * ∫ u, deriv f u ^ 2 := by
  have i1 := fmw_sq_integrable s
  have i2 := fmw_deriv_sq_integrable s
  have hint : Integrable (fun u => (1/2) * f u ^ 2 + 2 * deriv f u ^ 2) :=
    (i1.const_mul _).add (i2.const_mul _)
  have non : ∀ u ∈ Ioi (0:ℝ), 0 ≤ (physicalDensity f u) ^ 2 := fun u _ => sq_nonneg _
  have point : ∀ u ∈ Ioi (0:ℝ), (physicalDensity f u) ^ 2 ≤ (1/2) * f u ^ 2 + 2 * deriv f u ^ 2 := by
    intro u hu
    have up : 0 < u := hu
    unfold physicalDensity
    by_cases cut : u ≤ 1
    · have h1 : (u * deriv f u) ^ 2 ≤ deriv f u ^ 2 := by
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
      nlinarith [sq_nonneg (f u / 2 + u * deriv f u)]
    · have out : u ∉ tsupport f := fun h =>
        cut ((closure_minimal s.support_subset isClosed_Icc h).2.trans s.upper_lt_one.le)
      have zf := (notMem_tsupport_iff_eventuallyEq.mp out).eq_of_nhds
      have zd := deriv_of_notMem_tsupport out
      rw [zf, zd]
      simp
  have upper := integral_mono_of_nonneg
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall non))
    (hint.integrableOn (s := Ioi 0))
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall point))
  have total : ∫ u in Ioi (0:ℝ), ((1/2) * f u ^ 2 + 2 * deriv f u ^ 2) ≤
      ∫ u, ((1/2) * f u ^ 2 + 2 * deriv f u ^ 2) :=
    setIntegral_le_integral hint (Filter.Eventually.of_forall (fun u => by positivity))
  have split : ∫ u, ((1/2) * f u ^ 2 + 2 * deriv f u ^ 2) =
      (1/2) * (∫ u, f u ^ 2) + 2 * ∫ u, deriv f u ^ 2 := by
    rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul]
  unfold physicalEnergy
  exact (upper.trans total).trans_eq split

theorem density_companion' {f : ℝ → ℝ} (hf : Differentiable ℝ f) {u : ℝ} (hu : 0 < u) :
    derivativeWeight f u = Real.sqrt u * physicalDensity f u := by
  have de := (Real.hasDerivAt_sqrt hu.ne').mul (hf u).hasDerivAt
  have sq := Real.sq_sqrt hu.le
  have nz := (Real.sqrt_pos.mpr hu).ne'
  unfold derivativeWeight physicalDensity companion
  have d : deriv (fun v => Real.sqrt v * f v) u =
      1 / (2 * Real.sqrt u) * f u + Real.sqrt u * deriv f u := de.deriv
  rw [d]
  field_simp
  nlinarith only [sq,
    show (Real.sqrt u) ^ 2 * f u = u * f u by rw [sq],
    show (Real.sqrt u) ^ 2 * u * deriv f u = u * u * deriv f u by rw [sq]]

theorem norm_le (N : ℕ) (lar : Real.exp 10 < (N:ℝ)) (f : ℝ → ℝ) (s : FiniteModelWeight f) :
    normFunctional (1 * N) f (alpha N) ≤ ((2 * Real.pi)⁻¹ * Real.exp 2) * physicalEnergy f := by
  obtain ⟨n4, lg, _⟩ := large_parameters lar
  have np : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have mp : 0 < ((1 * N : ℕ) : ℝ) := by rw [one_mul]; exact np
  have ad : 0 ≤ 2 * alpha N := by unfold alpha; positivity
  have nf : Differentiable ℝ f := s.smooth.differentiable (by norm_num)
  have cf : Continuous (physicalDensity f) :=
    (s.continuous.div_const _).sub (continuous_id.mul (s.smooth.continuous_deriv (by norm_num)))
  have hh : HasCompactSupport (fun u => f u / 2) := by
    simp only [div_eq_mul_inv]
    exact s.hasCompactSupport.mul_right
  have hs : HasCompactSupport (physicalDensity f) := hh.sub (s.hasCompactSupport.deriv.mul_left)
  have hp : HasCompactSupport (fun u => (physicalDensity f u) ^ 2) := by
    simp only [pow_two]
    exact hs.mul_right
  have integr : Integrable (fun u => (physicalDensity f u) ^ 2) :=
    (cf.pow 2).integrable_of_hasCompactSupport hp
  let v := fun u : ℝ => Real.rpow (((1 * N : ℕ) : ℝ) * u) (2 * alpha N) * derivativeWeight f u ^ 2 /
    (1 + Real.rpow (((1 * N : ℕ) : ℝ) * u) (-2 * (beta - alpha N))) / u
  have non : ∀ u ∈ Ioi (0:ℝ), 0 ≤ v u := by
    intro u hu
    have hu' : 0 < u := hu
    dsimp [v]
    positivity
  have point (u : ℝ) (hu : u ∈ Ioi (0:ℝ)) : v u ≤ Real.exp 2 * (physicalDensity f u) ^ 2 := by
    have up : 0 < u := hu
    have pos := mul_pos mp up
    have num : 0 ≤ Real.rpow (((1 * N : ℕ) : ℝ) * u) (2 * alpha N) * derivativeWeight f u ^ 2 :=
      mul_nonneg (Real.rpow_nonneg pos.le _) (sq_nonneg _)
    have den : 1 ≤ 1 + Real.rpow (((1 * N : ℕ) : ℝ) * u) (-2 * (beta - alpha N)) :=
      le_add_of_nonneg_right (Real.rpow_nonneg pos.le _)
    apply (div_le_div_of_nonneg_right (div_le_self num den) up.le).trans
    rw [density_companion' nf up, mul_pow, Real.sq_sqrt up.le]
    rw [show Real.rpow (((1 * N : ℕ) : ℝ) * u) (2 * alpha N) * (u * (physicalDensity f u) ^ 2) / u =
        Real.rpow (((1 * N : ℕ) : ℝ) * u) (2 * alpha N) * (physicalDensity f u) ^ 2 by field_simp]
    by_cases cut : u ≤ 1
    · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have ub : ((1 * N : ℕ) : ℝ) * u ≤ (N:ℝ) := by
        have l := mul_le_mul_of_nonneg_left cut mp.le
        push_cast at l ⊢
        linarith
      apply (Real.rpow_le_rpow pos.le ub ad).trans_eq
      rw [Real.rpow_def_of_pos np]
      unfold alpha
      congr 1
      have lne := lg.ne'
      field_simp
    · have out : u ∉ tsupport f := fun h =>
        cut ((closure_minimal s.support_subset isClosed_Icc h).2.trans s.upper_lt_one.le)
      have zf := (notMem_tsupport_iff_eventuallyEq.mp out).eq_of_nhds
      simp [physicalDensity, zf, deriv_of_notMem_tsupport out]
  have upper := integral_mono_of_nonneg
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall non))
    ((integr.const_mul (Real.exp 2)).integrableOn (s := Ioi 0))
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall point))
  unfold normFunctional physicalEnergy
  rw [integral_const_mul] at upper
  exact (mul_le_mul_of_nonneg_left upper (by positivity : 0 ≤ (2 * Real.pi)⁻¹)).trans_eq (by ring)

/-! ### Test vectors at M = N and the quadratic form -/

def tv (N : ℕ) [NeZero N] (f : ℝ → ℝ) (sf : FiniteModelWeight f) : HardySpace (alpha N) beta :=
  testVector N (1 * N) (Nat.mul_pos Nat.one_pos (NeZero.pos N)) f sf

theorem line_mem (N : ℕ) (lar : Real.exp 10 < (N:ℝ)) : sigmaStar ∈ Ioo (alpha N) beta := by
  have log10 : 10 < Real.log (N:ℝ) := by simpa using Real.log_lt_log (Real.exp_pos _) lar
  unfold sigmaStar alpha beta
  constructor
  · exact (one_div_lt_one_div_of_lt (by norm_num) (by linarith))
  · norm_num

theorem selectOdd_eval (N : ℕ) [NeZero N] (he : Even N) (hn : 4 ≤ N) {m n : ℕ}
    (hm0 : 0 < m) (hm : m < N) (hn' : n < N) :
    selectOdd N n m = if m.Coprime N then
      ((if n = m then (1:ℂ) else 0) - (if n = N - m then 1 else 0)) else 0 := by
  unfold selectOdd
  rw [lemma_3_1_odd_orthogonality N he hn n m]
  have e1 : ((n : ZMod N) = (m : ZMod N)) ↔ n = m := by
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hn', Nat.mod_eq_of_lt hm]
  have e2 : ((n : ZMod N) = -(m : ZMod N)) ↔ n = N - m := by
    rw [← add_eq_zero_iff_eq_neg, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
    constructor
    · rintro ⟨j, hj⟩
      have lower : 0 < j := by
        by_contra! hh
        interval_cases j
        simp at hj
        omega
      have upper : j < 2 := by
        by_contra! h
        have inc := Nat.mul_le_mul_left N h
        omega
      have j1 : j = 1 := by omega
      simp [j1] at hj
      omega
    · intro h
      rw [h, Nat.sub_add_cancel hm.le]
  simp only [e1, e2, Nat.coprime_mul_iff_left]
  by_cases hc : m.Coprime N
  · rw [ite_eq_left hc]
    by_cases hp : n = m
    · subst hp
      simp [hc]
    · by_cases hq : n = N - m
      · subst hq
        have hdiff : (N - m).Coprime N := (Nat.coprime_self_sub_left hm.le).mpr hc
        simp [hdiff, hc]
      · simp [hp, hq]
  · simp [hc]

theorem projected_eval (N : ℕ) [NeZero N] (he : Even N) (hn : 4 ≤ N) (W : ℕ → ℂ) (h0 : W 0 = 0) :
    projected N N W W =
      ∑ m ∈ Finset.range N, if m.Coprime N then W m ^ 2 - W m * W (N - m) else 0 := by
  unfold projected
  apply Finset.sum_congr rfl
  intro m hm
  have hmN : m < N := Finset.mem_range.mp hm
  rcases Nat.eq_zero_or_pos m with hz | hpos
  · subst hz
    simp [h0]
  · have step : ∀ n ∈ Finset.range N, W m * W n * selectOdd N n m =
        if m.Coprime N then ((if n = m then W m * W n else 0) -
          (if n = N - m then W m * W n else 0)) else 0 := by
      intro n hn'
      rw [selectOdd_eval N he hn hpos hmN (Finset.mem_range.mp hn')]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl step]
    by_cases hc : m.Coprime N
    · simp only [ite_eq_left hc]
      have hmem : N - m ∈ Finset.range N := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', ite_eq_left hm,
        ite_eq_left hmem]
      ring
    · simp [hc]

theorem diag_eval (N : ℕ) (hN : 0 < N) (f : ℝ → ℝ) (s : FiniteModelWeight f) :
    (∑' i : ℕ, diagCoeff N i * (companion f ((i+1:ℕ)/(N:ℝ)) : ℂ) ^ 2) =
      ∑ m ∈ Finset.range N, if m.Coprime N then (sampleValue N m f : ℂ) ^ 2 else 0 := by
  let g : ℕ → ℂ := fun m => if m.Coprime N then (sampleValue N m f : ℂ) ^ 2 else 0
  have np : 0 < (N:ℝ) := by exact_mod_cast hN
  have term (i : ℕ) : diagCoeff N i * (companion f ((i+1:ℕ)/(N:ℝ)) : ℂ) ^ 2 = g (i+1) := by
    dsimp only [g]
    unfold diagCoeff
    by_cases hc : (i+1).Coprime N
    · rw [ite_eq_left hc, ite_eq_left hc]
      have up : (0:ℝ) ≤ ((i+1:ℕ):ℝ)/(N:ℝ) := by positivity
      have ne : ((i+1:ℕ):ℝ) ≠ 0 := by positivity
      have hr : (mangoldt (i+1)) ^ 2 / ((i+1:ℕ):ℝ) * (companion f (((i+1:ℕ):ℝ)/(N:ℝ))) ^ 2 =
          (sampleValue N (i+1) f) ^ 2 := by
        unfold companion sampleValue
        rw [mul_pow, Real.sq_sqrt up, div_pow, Real.sq_sqrt np.le]
        field_simp
      exact_mod_cast hr
    · rw [ite_eq_right hc, ite_eq_right hc, zero_mul]
  have zero : g 0 = 0 := by simp [g, sampleValue, mangoldt]
  have cut (n : ℕ) (h : n ∉ Finset.range N) : g n = 0 := by
    have le : N ≤ n := by simpa using h
    have z : f (n/(N:ℝ)) = 0 := by
      by_contra nn
      exact (not_lt_of_ge ((one_le_div np).mpr (by exact_mod_cast le))) (s.mem_support_unit nn).2
    simp [g, sampleValue, z]
  have sm : Summable g := summable_of_ne_finset_zero cut
  rw [tsum_congr term]
  change (∑' i : ℕ, g (i+1)) = ∑ m ∈ Finset.range N, g m
  rw [← zero_add (∑' i : ℕ, g (i+1)), ← zero, ← sm.tsum_eq_zero_add, tsum_eq_sum cut]

theorem beta_eval (N : ℕ) (f : ℝ → ℝ) (s : FiniteModelWeight f) (symm : ∀ u, f (1 - u) = f u) :
    (∑' j : ℕ, (singularSeries ((j+1)*N) : ℂ) *
        (signedConvolution f (((j+1:ℕ):ℝ)/((1:ℕ):ℝ)) : ℂ)) =
      -((singularSeries N * ∫ u, f u ^ 2 : ℝ) : ℂ) := by
  rw [tsum_eq_single 0]
  · have h1 : signedConvolution f (((0+1:ℕ):ℝ)/((1:ℕ):ℝ)) = -∫ u, f u ^ 2 := by
      have e : (((0+1:ℕ):ℝ)/((1:ℕ):ℝ)) = 1 := by norm_num
      rw [e]
      unfold signedConvolution differenceConvolution sumConvolution
      have d0 : ∫ u in Ioi (0:ℝ), f u * f (u + 1) = 0 := by
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro u hu
        have hu' : (0:ℝ) < u := hu
        have z : f (u + 1) = 0 := by
          by_contra nn
          have h2 := (s.mem_support_unit nn).2
          linarith
        rw [z, mul_zero]
      have d1 : ∫ u in Ioi (0:ℝ), f u * f (1 - u) = ∫ u, f u ^ 2 := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
        · apply integral_congr_ae
          filter_upwards [] with u
          rw [symm, pow_two]
        · intro u hu
          have z : f u = 0 := s.eq_zero_of_nonpos (by simpa using hu)
          rw [z, zero_mul]
      rw [d0, d1]
      ring
    rw [h1]
    simp
  · intro j hj
    have z : signedConvolution f (((j+1:ℕ):ℝ)/((1:ℕ):ℝ)) = 0 := by
      by_contra nf
      have hi := (FiniteModel.signedConvolution_support f s nf).2
      have hj1 : (1:ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
      push_cast at hi
      linarith [s.upper_lt_one]
    rw [z, Complex.ofReal_zero, mul_zero]

def gold (N : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ m ∈ Finset.range N, if m.Coprime N then mangoldt m * mangoldt (N - m) * f (m / N) ^ 2 else 0

theorem quad_form (N : ℕ) [NeZero N] (he : Even N) (lar : Real.exp 10 < (N:ℝ)) (grh : GRH N)
    (ha : alpha N < beta) (f : ℝ → ℝ) (sf : FiniteModelWeight f) (symm : ∀ u, f (1 - u) = f u) :
    paperInner (residualOperator ha N (tv N f sf)) (tv N f sf) =
      ((singularSeries N * (∫ u, f u ^ 2) - gold N f / N : ℝ) : ℂ) := by
  have np := NeZero.pos N
  have nr : 0 < (N:ℝ) := by exact_mod_cast np
  have hn4 := (large_parameters lar).1
  have hq := (multiple_quadratic 1 Nat.one_pos N he lar grh ha f sf sigmaStar
    (by norm_num [sigmaStar]) (line_mem N lar) (by norm_num [sigmaStar])).2
  change paperInner (residualOperator ha N (tv N f sf)) (tv N f sf) = _ at hq
  rw [gram_projected N (1*N) he hn4 (Nat.mul_pos Nat.one_pos np) f f sf sf] at hq
  simp only [one_mul] at hq
  rw [projected_eval N he hn4 _ (by simp [sampleValue, mangoldt]), diag_eval N np f sf,
    beta_eval N f sf symm] at hq
  rw [hq]
  have key : ∀ m ∈ Finset.range N,
      (if m.Coprime N then (sampleValue N m f : ℂ) * (sampleValue N (N - m) f : ℂ) else 0) =
      (((if m.Coprime N then mangoldt m * mangoldt (N - m) * f (m / N) ^ 2 else 0) / N : ℝ) : ℂ) := by
    intro m hm
    have hmN : m ≤ N := (Finset.mem_range.mp hm).le
    have hf : f (((N - m : ℕ) : ℝ) / N) = f (m / N) := by
      rw [Nat.cast_sub hmN, sub_div, div_self nr.ne', symm]
    split_ifs with hc
    · unfold sampleValue
      rw [hf, ← Complex.ofReal_mul]
      congr 1
      rw [div_mul_div_comm, Real.mul_self_sqrt nr.le]
      ring
    · simp
  have comb : (∑ m ∈ Finset.range N, if m.Coprime N then
        (sampleValue N m f : ℂ) ^ 2 - (sampleValue N m f : ℂ) * (sampleValue N (N - m) f : ℂ) else 0) -
      (∑ m ∈ Finset.range N, if m.Coprime N then (sampleValue N m f : ℂ) ^ 2 else 0) =
      -∑ m ∈ Finset.range N, (if m.Coprime N then
        (sampleValue N m f : ℂ) * (sampleValue N (N - m) f : ℂ) else 0) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro m _
    split_ifs <;> ring
  rw [comb, Finset.sum_congr rfl key, ← Complex.ofReal_sum, ← Finset.sum_div]
  unfold gold
  push_cast
  ring

/-! ### The real structure -/

theorem tv_unique (N : ℕ) [NeZero N] (lar : Real.exp 10 < (N:ℝ)) (f : ℝ → ℝ)
    (sf : FiniteModelWeight f) (v : HardySpace (alpha N) beta)
    (r : ∀ ψ, finiteFunctionalValue (1*N) (companion f) sigmaStar ψ = paperInner ψ v) :
    v = tv N f sf := by
  apply ext_inner_right ℂ
  intro ψ
  change paperInner ψ v = paperInner ψ (tv N f sf)
  exact (r ψ).symm.trans (testVector_rep N (1*N) _ f sf sigmaStar (by norm_num [sigmaStar])
    (line_mem N lar) ψ)

theorem inner_real (N : ℕ) [NeZero N] (he : Even N) (lar : Real.exp 10 < (N:ℝ)) (grh : GRH N)
    (ha : alpha N < beta) (f g : ℝ → ℝ) (sf : FiniteModelWeight f) (sg : FiniteModelWeight g) :
    (starRingEnd ℂ) (paperInner (residualOperator ha N (tv N g sg)) (tv N f sf)) =
      paperInner (residualOperator ha N (tv N g sg)) (tv N f sf) := by
  have np := NeZero.pos N
  have hm : 0 < 1 * N := Nat.mul_pos Nat.one_pos np
  obtain ⟨x, y, repr⟩ := mixed_kernel N (1*N) hm he lar grh ha (companion f) (companion g)
    ((FiniteModel.companion_contDiff sf).of_le (by norm_num))
    ((FiniteModel.companion_contDiff sg).of_le (by norm_num))
    sf.lower_pos sg.lower_pos (FiniteModel.companion_support_subset sf)
    (FiniteModel.companion_support_subset sg)
  obtain ⟨rx, ry, ent⟩ := repr sigmaStar (by norm_num [sigmaStar]) (line_mem N lar)
  rw [tv_unique N lar f sf x rx, tv_unique N lar g sg y ry] at ent
  have hM : (0:ℝ) < ((1*N : ℕ) : ℝ) := by exact_mod_cast hm
  have hpow (s z : ℂ) : (starRingEnd ℂ) (((1*N:ℕ):ℂ) ^ ((starRingEnd ℂ) s + (starRingEnd ℂ) z)) =
      ((1*N:ℕ):ℂ) ^ (s+z) := by
    have h := ofReal_cpow_conj ((1*N:ℕ):ℝ) hM ((starRingEnd ℂ) s + (starRingEnd ℂ) z)
    rw [map_add, Complex.conj_conj, Complex.conj_conj] at h
    rw [← Complex.ofReal_natCast]
    exact h.symm
  rw [ent]
  simp only [verticalMellin_conj]
  simp only [map_mul, hpow, residual_conj, Complex.conj_conj, real_mellin_conj]

/-! ### Orthogonality of separated test vectors -/

theorem tv_weighted (N : ℕ) [NeZero N] (lar : Real.exp 10 < (N:ℝ)) (f : ℝ → ℝ)
    (sf : FiniteModelWeight f) :
    ∃ (g : ℝ → ℝ) (cg : Continuous g) (gs : HasCompactSupport g),
      (∀ τ, g τ = (Real.sqrt (2*Real.pi))⁻¹ *
        mellinD (companion f) (Real.exp (-τ) / ((1*N:ℕ):ℝ))) ∧
      tv N f sf = weightedTestVector (alpha N) beta g cg gs := by
  have np := NeZero.pos N
  have hm : 0 < 1 * N := Nat.mul_pos Nat.one_pos np
  let c : ℝ := (Real.sqrt (2*Real.pi))⁻¹
  let g : ℝ → ℝ := fun t => c * mellinD (companion f) (Real.exp (-t) / ((1*N:ℕ):ℝ))
  have cf : ContDiff ℝ 3 (companion f) := (FiniteModel.companion_contDiff sf).of_le (by norm_num)
  have support := FiniteModel.companion_support_subset sf
  have cg : Continuous g := by
    apply Continuous.const_mul
    apply (mellinD_contDiff_finite 2 cf).continuous.comp
    fun_prop
  have gs : HasCompactSupport g :=
    (finite_derivativeDensity_hasCompactSupport (1*N) hm _ _ _ sf.lower_pos support).mul_left
  refine ⟨g, cg, gs, fun τ => rfl, ?_⟩
  apply ext_inner_right ℂ
  intro ψ
  have rep := testVector_rep N (1*N) hm f sf sigmaStar (by norm_num [sigmaStar]) (line_mem N lar) ψ
  change paperInner ψ (testVector N (1*N) hm f sf) =
    paperInner ψ (weightedTestVector (alpha N) beta g cg gs)
  rw [← rep, finiteFunctionalValue_density (1*N) hm _ cf _ _ support sigmaStar
    (by norm_num [sigmaStar]) (line_mem N lar), weightedTestVector_pairing]
  dsimp [g, c]
  push_cast
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with t
  ring

theorem tv_orth (N : ℕ) [NeZero N] (lar : Real.exp 10 < (N:ℝ)) (f g : ℝ → ℝ)
    (sf : FiniteModelWeight f) (sg : FiniteModelWeight g)
    (h : ∀ u, 0 < u → mellinD (companion f) u * mellinD (companion g) u = 0) :
    inner ℂ (tv N f sf) (tv N g sg) = 0 := by
  have hm : 0 < 1 * N := Nat.mul_pos Nat.one_pos (NeZero.pos N)
  have hMpos : (0:ℝ) < ((1*N:ℕ):ℝ) := by exact_mod_cast hm
  obtain ⟨gf, cgf, gsf, hgf, ef⟩ := tv_weighted N lar f sf
  obtain ⟨gg, cgg, gsg, hgg, eg⟩ := tv_weighted N lar g sg
  have e1 : inner ℂ (tv N f sf) (tv N g sg) = ∫ τ, (tv N g sg) τ * (gf τ : ℂ) := by
    have hpair := weightedTestVector_pairing (alpha N) beta gf cgf gsf (tv N g sg)
    rw [← ef] at hpair
    exact hpair
  rw [e1, eg]
  have hcoe := ((weighted_test_memLp (alpha N) beta gg cgg gsg).coeFn_toLp).filter_mono
    (volume_absolutelyContinuous_hardyMeasure (alpha N) beta).ae_le
  have hz : (fun τ => (weightedTestVector (alpha N) beta gg cgg gsg) τ * (gf τ : ℂ)) =ᵐ[volume]
      fun _ => (0:ℂ) := by
    filter_upwards [hcoe] with τ hτ
    simp only [weightedTestVector, hτ]
    rw [hgf, hgg, ← Complex.ofReal_mul]
    have hzero := h (Real.exp (-τ) / ((1*N:ℕ):ℝ)) (div_pos (Real.exp_pos _) hMpos)
    have e : (Real.sqrt (2*Real.pi))⁻¹ * mellinD (companion g) (Real.exp (-τ) / ((1*N:ℕ):ℝ)) /
        hardyWeight (alpha N) beta τ * ((Real.sqrt (2*Real.pi))⁻¹ *
          mellinD (companion f) (Real.exp (-τ) / ((1*N:ℕ):ℝ))) =
        (Real.sqrt (2*Real.pi))⁻¹ ^ 2 / hardyWeight (alpha N) beta τ *
          (mellinD (companion f) (Real.exp (-τ) / ((1*N:ℕ):ℝ)) *
            mellinD (companion g) (Real.exp (-τ) / ((1*N:ℕ):ℝ))) := by ring
    rw [e, hzero, mul_zero, Complex.ofReal_zero]
  rw [integral_congr_ae hz, integral_zero]

theorem mellinD_zero {f : ℝ → ℝ} (hf : Differentiable ℝ f) {u : ℝ} (hu : 0 < u)
    (h0 : f u = 0) (h1 : deriv f u = 0) : mellinD (companion f) u = 0 := by
  have de := ((Real.hasDerivAt_sqrt hu.ne').mul (hf u).hasDerivAt).deriv
  have d : deriv (companion f) u = 1 / (2 * Real.sqrt u) * f u + Real.sqrt u * deriv f u := de
  unfold mellinD
  rw [d, h0, h1]
  unfold companion
  rw [h0]
  ring

theorem sep_mellinD {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hf0 : ∀ u, 0 ≤ f u) (hfg : ∀ u, f u * g u = 0) :
    ∀ u, 0 < u → mellinD (companion f) u * mellinD (companion g) u = 0 := by
  intro u hu
  rcases sep hf hf0 hfg u with h | h
  · rw [mellinD_zero hf hu h.1 h.2, zero_mul]
  · rw [mellinD_zero hg hu h.1 h.2, mul_zero]

/-! ### Off-diagonal entries of the form -/

theorem tv_add (N : ℕ) [NeZero N] (lar : Real.exp 10 < (N:ℝ)) (f g : ℝ → ℝ)
    (sf : FiniteModelWeight f) (sg : FiniteModelWeight g) (sfg : FiniteModelWeight (f+g)) :
    tv N (f+g) sfg = tv N f sf + tv N g sg :=
  testVector_add N (1*N) _ f g sf sg sfg sigmaStar (by norm_num [sigmaStar]) (line_mem N lar)

theorem gold_add (N : ℕ) (f g : ℝ → ℝ) (hfg : ∀ u, f u * g u = 0) :
    gold N (f+g) = gold N f + gold N g := by
  unfold gold
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  have e : (f + g) ((m:ℝ) / N) ^ 2 = f ((m:ℝ) / N) ^ 2 + g ((m:ℝ) / N) ^ 2 := by
    simp only [Pi.add_apply]
    linear_combination 2 * hfg ((m:ℝ) / N)
  split_ifs
  · rw [e]
    ring
  · simp

theorem cross_zero (N : ℕ) [NeZero N] (he : Even N) (lar : Real.exp 10 < (N:ℝ)) (grh : GRH N)
    (ha : alpha N < beta) (d : SpectralData (residualOperator ha N)) (f g : ℝ → ℝ)
    (sf : FiniteModelWeight f) (sg : FiniteModelWeight g) (sfg : FiniteModelWeight (f+g))
    (symf : ∀ u, f (1 - u) = f u) (symg : ∀ u, g (1 - u) = g u) (hfg : ∀ u, f u * g u = 0) :
    inner ℂ (tv N f sf) (residualOperator ha N (tv N g sg)) = 0 := by
  have qf := quad_form N he lar grh ha f sf symf
  have qg := quad_form N he lar grh ha g sg symg
  have qfg := quad_form N he lar grh ha (f+g) sfg
    (fun u => by simp only [Pi.add_apply, symf, symg])
  rw [tv_add N lar f g sf sg sfg] at qfg
  have iadd : ∫ u, (f+g) u ^ 2 = (∫ u, f u ^ 2) + ∫ u, g u ^ 2 := by
    rw [← integral_add (fmw_sq_integrable sf) (fmw_sq_integrable sg)]
    apply integral_congr_ae
    filter_upwards [] with u
    simp only [Pi.add_apply]
    linear_combination 2 * hfg u
  rw [iadd, gold_add N f g hfg] at qfg
  simp only [paperInner, map_add, inner_add_right, inner_add_left] at qfg qf qg
  have c : ((singularSeries N * ((∫ u, f u ^ 2) + ∫ u, g u ^ 2) -
      (gold N f + gold N g) / N : ℝ) : ℂ) =
      ((singularSeries N * (∫ u, f u ^ 2) - gold N f / N : ℝ) : ℂ) +
      ((singularSeries N * (∫ u, g u ^ 2) - gold N g / N : ℝ) : ℂ) := by
    push_cast
    ring
  have sum0 : inner ℂ (tv N f sf) (residualOperator ha N (tv N g sg)) +
      inner ℂ (tv N g sg) (residualOperator ha N (tv N f sf)) = 0 := by
    linear_combination qfg - qf - qg + c
  have re := inner_real N he lar grh ha f g sf sg
  have hs : inner ℂ (residualOperator ha N (tv N g sg)) (tv N f sf) =
      inner ℂ (tv N g sg) (residualOperator ha N (tv N f sf)) := d.isSymmetric (tv N g sg) (tv N f sf)
  have h1 : inner ℂ (tv N g sg) (residualOperator ha N (tv N f sf)) =
      inner ℂ (tv N f sf) (residualOperator ha N (tv N g sg)) := by
    rw [← hs, ← inner_conj_symm (residualOperator ha N (tv N g sg)) (tv N f sf)]
    exact re
  rw [h1] at sum0
  have h2 : (2:ℂ) * inner ℂ (tv N f sf) (residualOperator ha N (tv N g sg)) = 0 := by
    linear_combination sum0
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-! ### Norms, the Goldbach sum, and the numerical margin -/

theorem tv_norm_sq_le (N : ℕ) [NeZero N] (he : Even N) (lar : Real.exp 10 < (N:ℝ)) (grh : GRH N)
    (ha : alpha N < beta) (f : ℝ → ℝ) (sf : FiniteModelWeight f) :
    ‖tv N f sf‖ ^ 2 ≤ ((2 * Real.pi)⁻¹ * Real.exp 2) *
      ((1/2) * (∫ u, f u ^ 2) + 2 * ∫ u, deriv f u ^ 2) := by
  have h := (multiple_quadratic 1 Nat.one_pos N he lar grh ha f sf sigmaStar
    (by norm_num [sigmaStar]) (line_mem N lar) (by norm_num [sigmaStar])).1
  change ‖tv N f sf‖ ^ 2 = normFunctional (1 * N) f (alpha N) at h
  rw [h]
  exact (norm_le N lar f sf).trans
    (mul_le_mul_of_nonneg_left (physicalEnergy_le f sf) (by positivity))

theorem gold_le (N : ℕ) (f : ℝ → ℝ) (h0 : ∀ u, 0 ≤ f u) (h1 : ∀ u, f u ≤ 1)
    (hs : ∀ u, f u ≠ 0 → u ∈ Icc (3/8:ℝ) (5/8)) :
    gold N f ≤
      ∑ m ∈ (Finset.Ico 1 N).filter (fun m : ℕ => (m : ℝ) / N ∈ Set.Icc (3 / 8 : ℝ) (5 / 8)),
        ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (N - m) := by
  unfold gold
  have hsub : (Finset.Ico 1 N).filter (fun m : ℕ => (m : ℝ) / N ∈ Set.Icc (3 / 8 : ℝ) (5 / 8)) ⊆
      Finset.range N := by
    intro m hm
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_le_sum
    intro m _
    have a1 : 0 ≤ mangoldt m := ArithmeticFunction.vonMangoldt_nonneg
    have a2 : 0 ≤ mangoldt (N - m) := ArithmeticFunction.vonMangoldt_nonneg
    have fsq : f ((m:ℝ) / N) ^ 2 ≤ 1 := by
      have b0 := h0 ((m:ℝ) / N)
      have b1 := h1 ((m:ℝ) / N)
      nlinarith
    split_ifs
    · calc mangoldt m * mangoldt (N - m) * f ((m:ℝ) / N) ^ 2
          ≤ mangoldt m * mangoldt (N - m) * 1 :=
            mul_le_mul_of_nonneg_left fsq (mul_nonneg a1 a2)
        _ = mangoldt m * mangoldt (N - m) := mul_one _
    · exact mul_nonneg a1 a2
  · intro m hm hnot
    have z : f ((m:ℝ) / N) = 0 := by
      by_contra hne
      have hmem := hs _ hne
      apply hnot
      rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨?_, Finset.mem_range.mp hm⟩, hmem⟩
      by_contra! hm0
      have hz : m = 0 := by omega
      subst hz
      rw [Nat.cast_zero, zero_div] at hmem
      linarith [hmem.1]
    rw [z]
    simp

theorem central_sum (N : ℕ) (hN : 0 < N) :
    (∑ m ∈ (Finset.Ico 1 N).filter (fun m : ℕ => (m : ℝ) / N ∈ Set.Icc (3 / 8 : ℝ) (5 / 8)),
        (if m.Prime then Real.log m else 0) *
          (if (N - m).Prime then Real.log ((N - m : ℕ) : ℝ) else 0)) =
      centralMass N * N := by
  have nr : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold centralMass theta
  rw [div_mul_cancel₀ _ nr]

theorem numeric : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ l : ℕ, 1 ≤ l → l ^ 3 ≤ N →
    4 * (Real.log N) ^ 2 / Real.sqrt N < mass / (32 * (l:ℝ)) := by
  have mpos := mass_pos
  have εpos : 0 < mass ^ 6 / (2 * 128 ^ 6) := by positivity
  have ev := (Real.isLittleO_pow_log_id_atTop (n := 12)).def εpos
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp ev
  refine ⟨max (Nat.ceil a) 2, ?_⟩
  intro N hN l hl hcube
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hNa : a ≤ (N:ℝ) :=
    (Nat.le_ceil a).trans (by exact_mod_cast le_trans (le_max_left _ _) hN)
  have x0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h12 := ha N hNa
  simp only [id, Real.norm_eq_abs] at h12
  rw [abs_of_pos x0, abs_of_nonneg (show (0:ℝ) ≤ Real.log N ^ 12 by positivity)] at h12
  have sq0 : 0 < Real.sqrt N := Real.sqrt_pos.mpr x0
  have lpos : (0:ℝ) < l := by exact_mod_cast hl
  rw [div_lt_div_iff₀ sq0 (by positivity)]
  have hl6 : (l:ℝ) ^ 6 ≤ (N:ℝ) ^ 2 := by
    have h3 : (l:ℝ) ^ 3 ≤ N := by exact_mod_cast hcube
    calc (l:ℝ) ^ 6 = ((l:ℝ) ^ 3) ^ 2 := by ring
      _ ≤ (N:ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
  have hB : (mass * Real.sqrt N) ^ 6 = mass ^ 6 * (N:ℝ) ^ 3 := by
    rw [mul_pow]
    congr 1
    calc Real.sqrt N ^ 6 = (Real.sqrt N ^ 2) ^ 3 := by ring
      _ = (N:ℝ) ^ 3 := by rw [Real.sq_sqrt x0.le]
  have hA : (4 * (Real.log N) ^ 2 * (32 * (l:ℝ))) ^ 6 =
      128 ^ 6 * (Real.log N) ^ 12 * (l:ℝ) ^ 6 := by ring
  apply lt_of_pow_lt_pow_left₀ 6 (by positivity)
  rw [hA, hB]
  calc 128 ^ 6 * (Real.log N) ^ 12 * (l:ℝ) ^ 6
      ≤ 128 ^ 6 * (mass ^ 6 / (2 * 128 ^ 6) * N) * (N:ℝ) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h12 (by positivity)) hl6 (by positivity)
          (by positivity)
    _ = mass ^ 6 / 2 * (N:ℝ) ^ 3 := by
        field_simp
    _ < mass ^ 6 * (N:ℝ) ^ 3 := by
        have hpos : 0 < mass ^ 6 * (N:ℝ) ^ 3 := by positivity
        linarith

/-! ### The Rayleigh quotient of one symmetric two-cell vector -/

theorem rayleigh (N : ℕ) [NeZero N] (he : Even N) (lar : Real.exp 10 < (N:ℝ)) (grh : GRH N)
    (ha : alpha N < beta) (l i : ℕ) (hl : 1 ≤ l) (hi : i < 2 * l)
    (sf : FiniteModelWeight (cellF l i)) (hS : 1 ≤ GoldbachSpectral.singular N)
    (hcent : centralMass N ≤ mass * GoldbachSpectral.singular N / (32 * (l : ℝ)))
    (hnum : 4 * (Real.log N) ^ 2 / Real.sqrt N < mass / (32 * (l:ℝ))) :
    GoldbachSpectral.singular N / (4 * U l) * ‖tv N (cellF l i) sf‖ ^ 2 <
      (inner ℂ (tv N (cellF l i) sf) (residualOperator ha N (tv N (cellF l i) sf))).re := by
  have np := NeZero.pos N
  have nr : 0 < (N:ℝ) := by exact_mod_cast np
  have hn4 := (large_parameters lar).1
  have sq0 : 0 < Real.sqrt N := Real.sqrt_pos.mpr nr
  have Lpos : (0:ℝ) < l := by exact_mod_cast hl
  have Lne : (l:ℝ) ≠ 0 := Lpos.ne'
  have mpos := mass_pos
  have mne : mass ≠ 0 := mpos.ne'
  have Enn := energy_nonneg
  have Spos : 0 < GoldbachSpectral.singular N := lt_of_lt_of_le one_pos hS
  have qf : inner ℂ (tv N (cellF l i) sf) (residualOperator ha N (tv N (cellF l i) sf)) =
      ((singularSeries N * (∫ u, cellF l i u ^ 2) - gold N (cellF l i) / N : ℝ) : ℂ) :=
    quad_form N he lar grh ha (cellF l i) sf (cellF_symm l i)
  rw [qf, Complex.ofReal_re, GoldbachSpectral435.original_series, cellF_sq_integral hl hi]
  have hnorm := tv_norm_sq_le N he lar grh ha (cellF l i) sf
  rw [cellF_sq_integral hl hi, cellF_deriv_sq_integral hl hi] at hnorm
  have g1 := gold_le N (cellF l i) (cellF_nonneg l i) (cellF_le_one hi)
    (fun u h => cellF_supp hl hi h)
  have g2 := RTSpecM.pp_removal N (by omega)
  rw [central_sum N np] at g2
  have hgold : gold N (cellF l i) / N ≤
      centralMass N + 4 * (Real.log N) ^ 2 / Real.sqrt N := by
    have hs : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt nr.le
    have e4 : 4 * Real.sqrt N * (Real.log N) ^ 2 / N = 4 * (Real.log N) ^ 2 / Real.sqrt N := by
      rw [div_eq_div_iff nr.ne' sq0.ne']
      calc 4 * Real.sqrt N * (Real.log N) ^ 2 * Real.sqrt N
          = 4 * (Real.log N) ^ 2 * (Real.sqrt N * Real.sqrt N) := by ring
        _ = 4 * (Real.log N) ^ 2 * N := by rw [hs]
    calc gold N (cellF l i) / N
        ≤ (centralMass N * N + 4 * Real.sqrt N * (Real.log N) ^ 2) / N :=
          div_le_div_of_nonneg_right (g1.trans g2) nr.le
      _ = centralMass N + 4 * Real.sqrt N * (Real.log N) ^ 2 / N := by
          field_simp
      _ = centralMass N + 4 * (Real.log N) ^ 2 / Real.sqrt N := by rw [e4]
  have c0pos : 0 < (2 * Real.pi)⁻¹ * Real.exp 2 := by positivity
  have Upos : 0 < U l := by
    unfold U
    positivity
  have key1 : ‖tv N (cellF l i) sf‖ ^ 2 ≤ U l * (mass / (4 * (l:ℝ))) := by
    refine hnorm.trans ?_
    have e1 : U l * (mass / (4 * (l:ℝ))) =
        (2 * Real.pi)⁻¹ * Real.exp 2 * (mass / (4 * (l:ℝ)) + 64 * (l:ℝ) * energy) := by
      unfold U
      field_simp
      ring
    have e2 : (1/2) * (2 * (16 * (l:ℝ))⁻¹ * mass) + 2 * (2 * (16 * (l:ℝ)) * energy) =
        mass / (16 * (l:ℝ)) + 64 * (l:ℝ) * energy := by
      field_simp
      ring
    rw [e1, e2]
    apply mul_le_mul_of_nonneg_left _ c0pos.le
    have h416 : mass / (16 * (l:ℝ)) ≤ mass / (4 * (l:ℝ)) :=
      div_le_div_of_nonneg_left mpos.le (by positivity) (by linarith)
    linarith
  have key2 : GoldbachSpectral.singular N / (4 * U l) * ‖tv N (cellF l i) sf‖ ^ 2 ≤
      2 * (GoldbachSpectral.singular N * mass / (32 * (l:ℝ))) := by
    calc GoldbachSpectral.singular N / (4 * U l) * ‖tv N (cellF l i) sf‖ ^ 2
        ≤ GoldbachSpectral.singular N / (4 * U l) * (U l * (mass / (4 * (l:ℝ)))) :=
          mul_le_mul_of_nonneg_left key1 (by positivity)
      _ = 2 * (GoldbachSpectral.singular N * mass / (32 * (l:ℝ))) := by
          have Une := Upos.ne'
          field_simp
          ring
  have e3 : GoldbachSpectral.singular N * (2 * (16 * (l:ℝ))⁻¹ * mass) =
      4 * (GoldbachSpectral.singular N * mass / (32 * (l:ℝ))) := by
    field_simp
    ring
  have c1 : centralMass N ≤ GoldbachSpectral.singular N * mass / (32 * (l:ℝ)) := by
    calc centralMass N ≤ mass * GoldbachSpectral.singular N / (32 * (l:ℝ)) := hcent
      _ = GoldbachSpectral.singular N * mass / (32 * (l:ℝ)) := by ring
  have c2 : 4 * (Real.log N) ^ 2 / Real.sqrt N <
      GoldbachSpectral.singular N * mass / (32 * (l:ℝ)) := by
    refine hnum.trans_le ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  rw [e3]
  linarith

/-! ### The count of large eigenvalues -/

theorem core : ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Even N → Real.exp 10 < (N : ℝ) →
    GRH N → 1 ≤ GoldbachSpectral.singular N → ∀ (ha : alpha N < beta)
    (d : SpectralData (residualOperator ha N)) (l : ℕ), 1 ≤ l → l ^ 3 ≤ N →
    centralMass N ≤ mass * GoldbachSpectral.singular N / (32 * (l : ℝ)) →
    ∃ ix : Fin (2 * l) → ℕ, Function.Injective ix ∧
      ∀ i, GoldbachSpectral.singular N / (4 * U l) < d.values (ix i) := by
  obtain ⟨N₀, hnum⟩ := numeric
  refine ⟨N₀, ?_⟩
  intro N inst hN he lar grh hS ha d l hl hcube hcent
  have mpos := mass_pos
  have Enn := energy_nonneg
  have Upos : 0 < U l := by
    unfold U
    positivity
  have Spos : 0 < GoldbachSpectral.singular N := lt_of_lt_of_le one_pos hS
  have W : ∀ i : Fin (2 * l), FiniteModelWeight (cellF l i) := fun i =>
    mkW _ ((cellF_contDiff l i).of_le (by norm_num)) (fun u h => cellF_supp hl i.2 h)
  have diff : ∀ i : ℕ, Differentiable ℝ (cellF l i) :=
    fun i => (cellF_contDiff l i).differentiable (by simp)
  apply RTSpecM.minmax (residualOperator ha N) d.basis d.values d.diagonal d.squareSummable
    (GoldbachSpectral.singular N / (4 * U l)) (by positivity) (2 * l)
    (fun i => tv N (cellF l i) (W i))
  · intro i j hij
    have hne : (i:ℕ) ≠ j := fun h => hij (Fin.ext h)
    exact tv_orth N lar _ _ (W i) (W j)
      (sep_mellinD (diff i) (diff j) (cellF_nonneg l i) (cellF_disj i.2 j.2 hne))
  · intro i j hij
    have hne : (i:ℕ) ≠ j := fun h => hij (Fin.ext h)
    have Wij : FiniteModelWeight (cellF l i + cellF l j) :=
      mkW _ (((cellF_contDiff l i).add (cellF_contDiff l j)).of_le (by norm_num)) (by
        intro u hu
        by_cases h : cellF l i u = 0
        · apply cellF_supp hl j.2 (u := u)
          intro hz
          apply hu
          simp [h, hz]
        · exact cellF_supp hl i.2 h)
    exact cross_zero N he lar grh ha d _ _ (W i) (W j) Wij (cellF_symm l i) (cellF_symm l j)
      (cellF_disj i.2 j.2 hne)
  · intro i
    exact rayleigh N he lar grh ha l i hl i.2 (W i) hS hcent (hnum N hN l hl hcube)

end RTSpec

end

theorem Conjectures.Goldbach.RedTeamBSpectralRealLowRank : (by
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
    let rho : ℝ → ℝ := fun u =>
      if 0 < u ∧ u < 1 then Real.exp (-1 / (u * (1 - u))) else 0
    let theta : ℕ → ℝ := fun p => if p.Prime then Real.log p else 0
    let mass : ℝ := ∫ u : ℝ, rho u ^ 2
    let energy : ℝ := ∫ u : ℝ, deriv rho u ^ 2
    let U : ℕ → ℝ := fun l =>
      Real.exp 2 / (2 * Real.pi) * (1 + 256 * (l : ℝ) ^ 2 * energy / mass)
    let centralMass : ℕ → ℝ := fun N =>
      (∑ m ∈ (Finset.Ico 1 N).filter (fun m : ℕ =>
        (m : ℝ) / N ∈ Set.Icc (3 / 8 : ℝ) (5 / 8)),
        theta m * theta (N - m)) / N
    Multipliable twin ∧ 0 < mass ∧ ∃ N₀ : ℕ,
      ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Even N → Real.exp 10 < (N : ℝ) →
        localGRH N → 1 ≤ sigma N →
        ∃ (basis : HilbertBasis ℕ ℂ (H N)) (mu : ℕ → ℝ), spectrum N basis mu ∧
          ∀ l : ℕ, 1 ≤ l → l^3 ≤ N → centralMass N ≤ mass*sigma N/(32*(l:ℝ)) →
          ∃ ix : Fin (2*l) → ℕ, Function.Injective ix ∧
            ∀ i, sigma N/(4*U l) < mu (ix i)) := by
  classical
  refine ⟨GoldbachSpectral.twin_convergence.1, RTSpec.mass_pos, ?_⟩
  obtain ⟨N₀, hcore⟩ := RTSpec.core
  refine ⟨N₀, ?_⟩
  intro N inst hN even big localGRH hsig
  have ha : alpha N < beta := (large_parameters big).2.2
  let T := residualOperator ha N
  obtain ⟨_, _, compact, symmetric, _, data, _⟩ :=
    proposition_5_3 N even big localGRH ha
  let d := Classical.choice data
  refine ⟨d.basis, d.values, ⟨T, ?_, compact, symmetric, d.squareSummable, d.diagonal⟩, ?_⟩
  · intro s z hs hz
    change s ∈ strip (alpha N) beta at hs
    change z ∈ strip (alpha N) beta at hz
    have haPos := large_alpha_pos big
    have hw : 0 < (s + star z).re := by
      change alpha N < s.re ∧ s.re < beta at hs
      change alpha N < z.re ∧ z.re < beta at hz
      have hzRe : (star z).re = z.re := rfl
      rw [Complex.add_re, hzRe]
      linarith [hs.1, hz.1]
    have hwmem : s + star z ∈ ({w : ℂ | 0 < w.re} : Set ℂ) := hw
    have hsubset : ({s + star z} : Set ℂ) ⊆ {w : ℂ | 0 < w.re} :=
      Set.singleton_subset_iff.mpr hwmem
    have heuler := (densityEulerProduct_hasProdUniformlyOn N {s + star z}
      isCompact_singleton hsubset).hasProd (Set.mem_singleton _)
    refine ⟨?_, ?_, ?_, ?_,
      evaluationVector z, evaluationVector_spec hz, ?_⟩
    · simpa only [ConditionalGoldbach.mangoldt, apply_ite norm, norm_zero] using
        diagonalSeries_summable N hw
    · convert heuler.multipliable using 1
      funext p
      by_cases hp : p.Prime ∧ 2 < p ∧ ¬ p ∣ N
      · simp only [densityEulerTerm, ite_eq_left hp]
      · simp only [densityEulerTerm, ite_eq_right hp, add_zero]
    · intro χ hχ
      have nonprincipal := odd_character_ne_one χ hχ
      change alpha N < s.re ∧ s.re < beta at hs
      change alpha N < z.re ∧ z.re < beta at hz
      constructor
      · apply LFunction_ne_zero_of_GRH localGRH χ nonprincipal
        have hHalf : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
        rw [Complex.add_re, hHalf]
        linarith [hs.1]
      · apply LFunction_ne_zero_of_GRH localGRH χ nonprincipal
        have hHalf : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
        rw [Complex.add_re, hHalf]
        linarith [hz.1]
    · intro v
      exact ⟨fourierLaplace_integrable v hs, fourierLaplace_integrable v hz⟩
    · have hpair := proposition_5_4_kernel_pairing N even big localGRH ha s z hs hz
      rw [← evaluationVector_spec hs] at hpair
      have hzeta : (1 : ℂ) - s - starRingEnd ℂ z = 1 - (s + starRingEnd ℂ z) := sub_sub ..
      rw [weightedKernel, ConditionalGoldbach.residual, characterKernel, continuedModel,
        GoldbachSpectral435.original_series, starRingEnd_self_apply, hzeta] at hpair
      exact hpair.symm
  · intro l hl hcube hcent
    exact hcore N hN even big localGRH hsig ha d l hl hcube hcent
