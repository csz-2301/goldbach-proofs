import Mathlib
import Conjectures.Goldbach.LiLiuSquareRootExceptionalSet
import Conjectures.Goldbach.GrhProgressionError

/-!
Localized square-root bound for the binary Goldbach exceptional set in windows
`(N - H, N]` with `H ≥ N^(3/4)`.

Route (asymmetric short-by-long convolution):
* `H ≥ N/4`: the global Li–Liu bound.
* `N^(3/4) ≤ H < N/4`: put `J = (N - 2H, N]`, `S` = exceptions in `(N - H, N]`,
  `F_H` = the exponentially damped von Mangoldt series at scale `H`, and `V'` = the
  series with coefficients `e^(-k/H) Λ_Q(k)`, `Λ_Q(k) = Σ_{q ≤ Q} μ(q) c_q(k) / φ(q)`,
  `Q ≈ H^(1/4)`.  Then
  - `Σ_{n∈S} Σ_{m∈J} Λ(m) F̂_H(n-m) ≤ s · K √N log N` (exceptional upper bound),
  - `Re Σ_{m∈J} Λ(m) V̂'(n-m) ≥ H/8` for every even `n` in the window (main term),
  - `sup |F_H - V'| ≤ C H^(3/4) log H` (GRH arcs + Farey spacing),
  - duality: `|Σ_{n∈S} Σ_{m∈J} Λ(m) Ê(n-m)| ≤ sup|E| · ‖Λ 1_J‖₂ · √s`,
  which gives `s ≪ √H (log N)^4`.
-/

open ArithmeticFunction Complex Finset MeasureTheory AddCircle
open GoldbachDensity GoldbachDensityCircle GoldbachDensityTransfer GoldbachSquareRootLog

namespace ExceptionLocalizedSquareRootProof

noncomputable section

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-! ## Definitions -/

/-- The Ramanujan sum `c_q(k) = Σ_{a < q, (a,q)=1} e(-a k / q)`. -/
def ramanujanC (q k : ℕ) : ℂ :=
  ∑ a ∈ (range q).filter (fun a => a.Coprime q), rationalPhase k q a

/-- The truncated Ramanujan expansion `Λ_Q(k) = Σ_{q ≤ Q} μ(q) c_q(k) / φ(q)`. -/
def ramModel (Q k : ℕ) : ℂ :=
  ∑ q ∈ Icc 1 Q, ((moebius q : ℤ) : ℂ) / (q.totient : ℂ) * ramanujanC q k

/-- Coefficients of the arithmetic model `V'`: `e^(-k/X) Λ_Q(k)` for `k ≥ 1`. -/
def modelWeight (X : ℝ) (Q k : ℕ) : ℂ :=
  if k = 0 then 0 else ((Real.exp (-(k : ℝ) / X) : ℝ) : ℂ) * ramModel Q k

/-- Coefficients of the damped geometric kernel `E_X(x) = Σ_{k ≥ 1} e^(-k/X) e(kx)`. -/
def kernelWeight (X : ℝ) (k : ℕ) : ℂ :=
  if k = 0 then 0 else ((Real.exp (-(k : ℝ) / X) : ℝ) : ℂ)

/-- The damped geometric kernel `E_X`. -/
def expKernel (X : ℝ) (x : AddCircle (1 : ℝ)) : ℂ :=
  positiveFrequencySeries (kernelWeight X) x

/-- Coefficients of the error series `F_X - V'`. -/
def errorWeight (X : ℝ) (Q k : ℕ) : ℂ :=
  mangoldtWeight X k - modelWeight X Q k

/-! ## Group A: bridge to the frozen statement (proved here) -/

theorem none_iff_card_zero' (n : ℕ) :
    ((range (n + 1)).filter (fun p => p.Prime ∧ (n - p).Prime)).card = 0 ↔
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · rintro h ⟨p, q, hp, hq, heq⟩
    have hsub : n - p = q := by omega
    exact h p (mem_filter.mpr ⟨mem_range.mpr (by omega), hp, by simpa [hsub] using hq⟩)
  · intro h p hp
    obtain ⟨hpn, hp, hq⟩ := mem_filter.mp hp
    have hle := mem_range.mp hpn
    exact h ⟨p, n - p, hp, hq, by omega⟩

theorem exceptional_of_target {n : ℕ} (h4 : 4 ≤ n) (he : Even n)
    (hno : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n) : exceptional n :=
  ⟨h4, Nat.even_iff.mp he, (none_iff_card_zero' n).mpr hno⟩

/-! ## Group 1: circle duality, coefficient formula, exceptional upper bound -/

/-- Fourier coefficients of a one-sided series at a difference of naturals. -/
theorem series_coeff_sub {w : ℕ → ℂ} (hw : Summable (fun k => ‖w k‖)) (n m : ℕ) :
    fourierCoeff (positiveFrequencySeries w) ((n : ℤ) - m) =
      if m ≤ n then w (n - m) else 0 := by
  split_ifs with h
  · have hc : ((n : ℤ) - m) = ((n - m : ℕ) : ℤ) := by
      omega
    rw [hc, series_coefficient_nat hw]
  · exact series_coefficient_negative hw (by omega)

/-- Duality: a sup-norm bound for `E` controls bilinear sums of its coefficients. -/
theorem circle_duality (E : AddCircle (1 : ℝ) → ℂ) (hE : Continuous E) {B : ℝ}
    (hB : ∀ t, ‖E t‖ ≤ B) (S J : Finset ℕ) (c : ℕ → ℝ) :
    ‖∑ n ∈ S, ∑ m ∈ J, (c m : ℂ) * fourierCoeff E ((n : ℤ) - m)‖ ≤
      B * Real.sqrt (∑ m ∈ J, (c m) ^ 2) * Real.sqrt (S.card : ℝ) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  let w : ℕ → ℂ := fun m => if m ∈ J then (c m : ℂ) else 0
  have hwfin : ∀ m ∉ J, w m = 0 := fun m hm => by simp [w, hm]
  have hw : Summable (fun k => ‖w k‖) :=
    summable_of_ne_finset_zero (s := J) (fun m hm => by simp [hwfin m hm])
  let P := positiveFrequencySeries w
  have hP : ∀ t, P t = ∑ m ∈ J, (c m : ℂ) * fourier (m : ℤ) t := by
    intro t
    simp only [P, positiveFrequencySeries]
    rw [tsum_eq_sum (s := J) (fun m hm => by simp [hwfin m hm])]
    apply Finset.sum_congr rfl
    intro m hm
    simp [w, hm]
  have hPc : Continuous P := series_continuous hw
  let g : AddCircle (1 : ℝ) → ℂ := fun t => E t * P t
  have hgc : Continuous g := hE.mul hPc
  have hgL : MemLp g 2 haarAddCircle :=
    hgc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcoef : ∀ n : ℕ, fourierCoeff g (n : ℤ) =
      ∑ m ∈ J, (c m : ℂ) * fourierCoeff E ((n : ℤ) - m) := by
    intro n
    have hfun : (fun t => fourier (-(n : ℤ)) t • g t) =
        fun t => ∑ m ∈ J, (c m : ℂ) * (fourier (-((n : ℤ) - m)) t • E t) := by
      funext t
      simp only [g, hP t, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      have hf : fourier (-((n : ℤ) - m)) t = fourier (-(n : ℤ)) t * fourier (m : ℤ) t := by
        rw [← fourier_add, show -((n : ℤ) - m) = -(n : ℤ) + m by ring]
      rw [hf]; ring
    rw [fourierCoeff, hfun, integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro m _
      rw [integral_const_mul, fourierCoeff]
    · intro m _
      exact (continuous_const.mul (((fourier _).continuous).smul hE)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hsum_eq : ∑ n ∈ S, ∑ m ∈ J, (c m : ℂ) * fourierCoeff E ((n : ℤ) - m) =
      ∑ n ∈ S, fourierCoeff g (n : ℤ) :=
    Finset.sum_congr rfl (fun n _ => (hcoef n).symm)
  rw [hsum_eq]
  have hbessel := nat_fourier_bessel S g hgL
  have henergy : ∫ t, ‖P t‖ ^ 2 ∂haarAddCircle = ∑ m ∈ J, (c m) ^ 2 := by
    rw [series_energy hw, tsum_eq_sum (s := J) (fun m hm => by simp [hwfin m hm])]
    apply Finset.sum_congr rfl
    intro m hm
    simp [w, hm, Complex.norm_real, sq_abs]
  have hint_le : ∫ t, ‖g t‖ ^ 2 ∂haarAddCircle ≤ B ^ 2 * ∑ m ∈ J, (c m) ^ 2 := by
    rw [← henergy, ← integral_const_mul]
    apply integral_mono
    · exact (hgc.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · exact (continuous_const.mul (hPc.norm.pow 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · intro t
      simp only [g, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hB t) 2) (by positivity)
  have hCS : (∑ n ∈ S, ‖fourierCoeff g (n : ℤ)‖) ^ 2 ≤
      (S.card : ℝ) * ∑ n ∈ S, ‖fourierCoeff g (n : ℤ)‖ ^ 2 := sq_sum_le_card_mul_sum_sq
  set T := ∑ n ∈ S, ‖fourierCoeff g (n : ℤ)‖ with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hc0 : 0 ≤ ∑ m ∈ J, (c m) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hS0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have hT2 : T ^ 2 ≤ (B * Real.sqrt (∑ m ∈ J, (c m) ^ 2) * Real.sqrt (S.card : ℝ)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hc0, Real.sq_sqrt hS0]
    calc T ^ 2 ≤ (S.card : ℝ) * ∑ n ∈ S, ‖fourierCoeff g (n : ℤ)‖ ^ 2 := hCS
      _ ≤ (S.card : ℝ) * (B ^ 2 * ∑ m ∈ J, (c m) ^ 2) :=
        mul_le_mul_of_nonneg_left (hbessel.trans hint_le) hS0
      _ = _ := by ring
  have hR0 : 0 ≤ B * Real.sqrt (∑ m ∈ J, (c m) ^ 2) * Real.sqrt (S.card : ℝ) := by positivity
  exact (norm_sum_le _ _).trans ((pow_le_pow_iff_left₀ hT0 hR0 two_ne_zero).mp hT2)

/-- Trivial `ℓ²` bound for the von Mangoldt function on a window. -/
theorem vonMangoldt_sq_sum_le (A N : ℕ) :
    ∑ m ∈ Ioc A N, (vonMangoldt m) ^ 2 ≤ ((N - A : ℕ) : ℝ) * (Real.log N) ^ 2 := by
  have h : ∀ m ∈ Ioc A N, (vonMangoldt m) ^ 2 ≤ (Real.log N) ^ 2 := by
    intro m hm
    obtain ⟨h1, h2⟩ := mem_Ioc.mp hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    apply pow_le_pow_left₀ vonMangoldt_nonneg
    exact vonMangoldt_le_log.trans (Real.log_le_log hm0 (by exact_mod_cast h2))
  calc _ ≤ ∑ m ∈ Ioc A N, (Real.log N) ^ 2 := sum_le_sum h
    _ = _ := by rw [sum_const, Nat.card_Ioc, nsmul_eq_mul]

/-- On an exceptional `n` the windowed damped convolution only sees prime powers. -/
theorem exceptional_window_upper :
    ∃ K : ℝ, 0 < K ∧ ∀ (X : ℝ) (A N n : ℕ), 1 ≤ X → exceptional n → n ≤ N →
      ‖∑ m ∈ Ioc A N, (vonMangoldt m : ℂ) *
          fourierCoeff (positiveFrequencySeries (mangoldtWeight X)) ((n : ℤ) - m)‖ ≤
        K * Real.sqrt N * Real.log N := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨2 * max C 1, by positivity, ?_⟩
  intro X A N n hX hn hnN
  have hn4 : 4 ≤ n := hn.1
  let r : ℕ → ℝ := fun m =>
    if m ≤ n then vonMangoldt m * (vonMangoldt (n - m) * Real.exp (-((n - m : ℕ) : ℝ) / X)) else 0
  have hr0 : ∀ m, 0 ≤ r m := by
    intro m
    simp only [r]
    split_ifs
    · exact mul_nonneg vonMangoldt_nonneg (mul_nonneg vonMangoldt_nonneg (Real.exp_nonneg _))
    · exact le_rfl
  have hterm : ∀ m, (vonMangoldt m : ℂ) *
      fourierCoeff (positiveFrequencySeries (mangoldtWeight X)) ((n : ℤ) - m) = ((r m : ℝ) : ℂ) := by
    intro m
    rw [series_coeff_sub (mangoldtWeight_summable hX)]
    simp only [r]
    split_ifs
    · simp [mangoldtWeight]
    · simp
  have hsum : ∑ m ∈ Ioc A N, (vonMangoldt m : ℂ) *
      fourierCoeff (positiveFrequencySeries (mangoldtWeight X)) ((n : ℤ) - m) =
      ((∑ m ∈ Ioc A N, r m : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl (fun m _ => hterm m)
  rw [hsum, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg (fun m _ => hr0 m))]
  have hr_le : ∀ m, r m ≤ vonMangoldt m * vonMangoldt (n - m) := by
    intro m
    simp only [r]
    split_ifs
    · apply mul_le_mul_of_nonneg_left _ vonMangoldt_nonneg
      apply mul_le_of_le_one_right vonMangoldt_nonneg
      apply Real.exp_le_one_iff.mpr
      have hX0 : 0 < X := by linarith
      apply div_nonpos_of_nonpos_of_nonneg _ hX0.le
      simp
    · exact mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
  have h1 : ∑ m ∈ Ioc A N, r m ≤ mangoldtConvolution n := by
    rw [← Finset.sum_filter_of_ne (p := fun m => m ≤ n)]
    · calc ∑ m ∈ (Ioc A N).filter (fun m => m ≤ n), r m ≤ ∑ m ∈ range (n + 1), r m := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro m hm
              simp only [mem_filter] at hm
              exact mem_range.mpr (by omega)
            · intro m _ _; exact hr0 m
        _ ≤ mangoldtConvolution n := Finset.sum_le_sum (fun m _ => hr_le m)
    · intro m _ hm
      by_contra hmn
      exact hm (by simp only [r]; rw [ite_eq_right_iff.mpr (fun h => absurd h hmn)])
  have h2 := exceptional_mangoldt_bound hn
  have hnr : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hNr : (n : ℝ) ≤ N := by exact_mod_cast hnN
  have hpsi : Chebyshev.psi n - Chebyshev.theta n ≤ max C 1 * Real.sqrt N :=
    (hC n).trans (mul_le_mul (le_max_left _ _) (Real.sqrt_le_sqrt hNr) (Real.sqrt_nonneg _)
      (by positivity))
  have hpsi0 : 0 ≤ Chebyshev.psi n - Chebyshev.theta n := sub_nonneg.mpr (Chebyshev.theta_le_psi _)
  have hlogn : Real.log n ≤ Real.log N := Real.log_le_log (by linarith) hNr
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  calc ∑ m ∈ Ioc A N, r m ≤ 2 * (Chebyshev.psi n - Chebyshev.theta n) * Real.log n := h1.trans h2
    _ ≤ 2 * (max C 1 * Real.sqrt N) * Real.log N :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpsi (by norm_num)) hlogn hlog0 (by positivity)
    _ = 2 * max C 1 * Real.sqrt N * Real.log N := by ring

/-! ## Group 2: the model series and its closed form -/

theorem G2_rationalPhase_norm (k q a : ℕ) : ‖rationalPhase k q a‖ = 1 := by
  have h : (-2 * Real.pi * I * k * (a : ℂ) / q : ℂ) =
      ((-2 * Real.pi * k * a / q : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [rationalPhase, h, Complex.norm_exp_ofReal_mul_I]

theorem ramanujanC_norm_le (q k : ℕ) : ‖ramanujanC q k‖ ≤ q.totient := by
  unfold ramanujanC
  refine (norm_sum_le _ _).trans ?_
  simp only [G2_rationalPhase_norm, sum_const, nsmul_eq_mul, mul_one]
  have hcard : ((range q).filter (fun a => a.Coprime q)).card = q.totient := by
    simpa only [Nat.coprime_comm] using (Nat.totient_eq_card_coprime q).symm
  exact_mod_cast hcard.le

theorem G2_summable_exp_scaled {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ => Real.exp (-(n : ℝ) / t)) := by
  simpa only [mul_neg, div_eq_mul_inv, neg_mul] using
    (Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr (inv_pos.mpr ht)))

theorem G2_kernelWeight_norm_le (X : ℝ) (k : ℕ) :
    ‖kernelWeight X k‖ ≤ Real.exp (-(k : ℝ) / X) := by
  unfold kernelWeight
  split_ifs
  · rw [norm_zero]
    exact (Real.exp_pos _).le
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

theorem kernelWeight_summable {X : ℝ} (hX : 0 < X) :
    Summable (fun k => ‖kernelWeight X k‖) :=
  (G2_summable_exp_scaled hX).of_nonneg_of_le (fun _ => norm_nonneg _)
    (G2_kernelWeight_norm_le X)

theorem G2_ramModel_norm_le (Q k : ℕ) : ‖ramModel Q k‖ ≤ Q := by
  unfold ramModel
  refine (norm_sum_le _ _).trans ?_
  calc ∑ q ∈ Icc 1 Q, ‖((moebius q : ℤ) : ℂ) / (q.totient : ℂ) * ramanujanC q k‖
      ≤ ∑ q ∈ Icc 1 Q, (1 : ℝ) := by
        apply sum_le_sum
        intro q hq
        have hq0 : 0 < q := (mem_Icc.mp hq).1
        have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq0)
        rw [norm_mul, norm_div, Complex.norm_natCast]
        calc ‖((moebius q : ℤ) : ℂ)‖ / (q.totient : ℝ) * ‖ramanujanC q k‖
            ≤ 1 / (q.totient : ℝ) * (q.totient : ℝ) :=
              mul_le_mul (div_le_div_of_nonneg_right (norm_moebius_le q) hφ.le)
                (ramanujanC_norm_le q k) (norm_nonneg _) (by positivity)
          _ = 1 := by field_simp
    _ = Q := by simp

theorem G2_modelWeight_norm_le (X : ℝ) (Q k : ℕ) :
    ‖modelWeight X Q k‖ ≤ Q * Real.exp (-(k : ℝ) / X) := by
  unfold modelWeight
  split_ifs
  · rw [norm_zero]
    positivity
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h1 := G2_ramModel_norm_le Q k
    have h2 := Real.exp_pos (-(k : ℝ) / X)
    nlinarith

theorem modelWeight_summable {X : ℝ} (hX : 0 < X) (Q : ℕ) :
    Summable (fun k => ‖modelWeight X Q k‖) :=
  ((G2_summable_exp_scaled hX).mul_left (Q : ℝ)).of_nonneg_of_le (fun _ => norm_nonneg _)
    (G2_modelWeight_norm_le X Q)

theorem errorWeight_summable {X : ℝ} (hX : 1 ≤ X) (Q : ℕ) :
    Summable (fun k => ‖errorWeight X Q k‖) :=
  ((mangoldtWeight_summable hX).add (modelWeight_summable (by linarith) Q)).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun _ => norm_sub_le _ _)

theorem G2_summable_series {w : ℕ → ℂ} (hw : Summable (fun k => ‖w k‖))
    (x : AddCircle (1 : ℝ)) :
    Summable (fun n : ℕ => w n * fourier (n : ℤ) x) := by
  apply Summable.of_norm
  simpa using hw

theorem error_series_eq {X : ℝ} (hX : 1 ≤ X) (Q : ℕ) (x : AddCircle (1 : ℝ)) :
    positiveFrequencySeries (errorWeight X Q) x =
      positiveFrequencySeries (mangoldtWeight X) x -
        positiveFrequencySeries (modelWeight X Q) x := by
  unfold positiveFrequencySeries errorWeight
  simp_rw [sub_mul]
  exact (G2_summable_series (mangoldtWeight_summable hX) x).tsum_sub
    (G2_summable_series (modelWeight_summable (by linarith) Q) x)

theorem G2_fourier_add_pt (n : ℤ) (x y : AddCircle (1 : ℝ)) :
    fourier n (x + y) = fourier n x * fourier n y := by
  simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]

theorem G2_fourier_sub_rat (k q a : ℕ) (x : AddCircle (1 : ℝ)) :
    fourier (k : ℤ) (x - (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ))) =
      fourier (k : ℤ) x * rationalPhase k q a := by
  rw [sub_eq_add_neg, G2_fourier_add_pt, ← AddCircle.coe_neg, fourier_coe_apply, rationalPhase]
  congr 2
  push_cast
  ring

theorem G2_term (X : ℝ) (Q k : ℕ) (x : AddCircle (1 : ℝ)) :
    modelWeight X Q k * fourier (k : ℤ) x =
      ∑ q ∈ Icc 1 Q, ((moebius q : ℤ) : ℂ) / (q.totient : ℂ) *
        ∑ a ∈ (range q).filter (fun a => a.Coprime q),
          kernelWeight X k * fourier (k : ℤ) (x - (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ))) := by
  by_cases hk : k = 0
  · simp [modelWeight, kernelWeight, hk]
  · simp only [modelWeight, kernelWeight, hk, ↓reduceIte, G2_fourier_sub_rat, ramModel, ramanujanC,
      Finset.mul_sum, Finset.sum_mul]
    refine sum_congr rfl (fun q _ => sum_congr rfl (fun a _ => by ring))

/-- `V'(x) = Σ_{q ≤ Q} μ(q)/φ(q) Σ_{(a,q)=1} E_X(x - a/q)`. -/
theorem model_series_closed_form {X : ℝ} (hX : 0 < X) (Q : ℕ) (x : AddCircle (1 : ℝ)) :
    positiveFrequencySeries (modelWeight X Q) x =
      ∑ q ∈ Icc 1 Q, ((moebius q : ℤ) : ℂ) / (q.totient : ℂ) *
        ∑ a ∈ (range q).filter (fun a => a.Coprime q),
          expKernel X (x - (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ))) := by
  have hs : ∀ y : AddCircle (1 : ℝ),
      Summable (fun k : ℕ => kernelWeight X k * fourier (k : ℤ) y) :=
    fun y => G2_summable_series (kernelWeight_summable hX) y
  have hinner : ∀ q : ℕ, ((moebius q : ℤ) : ℂ) / (q.totient : ℂ) *
        ∑ a ∈ (range q).filter (fun a => a.Coprime q),
          expKernel X (x - (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ))) =
      ∑' k : ℕ, ((moebius q : ℤ) : ℂ) / (q.totient : ℂ) *
        ∑ a ∈ (range q).filter (fun a => a.Coprime q),
          kernelWeight X k * fourier (k : ℤ) (x - (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ))) := by
    intro q
    rw [tsum_mul_left]
    congr 1
    unfold expKernel positiveFrequencySeries
    rw [Summable.tsum_finsetSum (fun a _ => hs _)]
  have hsq : ∀ q : ℕ, Summable (fun k : ℕ => ((moebius q : ℤ) : ℂ) / (q.totient : ℂ) *
        ∑ a ∈ (range q).filter (fun a => a.Coprime q),
          kernelWeight X k * fourier (k : ℤ) (x - (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ)))) := by
    intro q
    exact (summable_sum (fun a _ => hs _)).mul_left _
  rw [sum_congr rfl (fun q _ => hinner q), ← Summable.tsum_finsetSum (fun q _ => hsq q)]
  unfold positiveFrequencySeries
  exact tsum_congr (fun k => G2_term X Q k x)

/-! ## Group 3: pointwise bounds for the damped geometric kernel; rational separation -/

theorem G3_kernel_term {X : ℝ} (β : ℝ) (k : ℕ) (hk : k ≠ 0) :
    kernelWeight X k * fourier (k : ℤ) (β : AddCircle (1 : ℝ)) =
      cexp (-(((X⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (β : ℂ) * I)) ^ k := by
  simp only [kernelWeight, hk, ↓reduceIte]
  rw [fourier_coe_apply, ← Complex.exp_nat_mul, Complex.ofReal_exp,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem G3_ratio_norm (X β : ℝ) :
    ‖cexp (-(((X⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (β : ℂ) * I))‖ = Real.exp (-X⁻¹) := by
  rw [Complex.norm_exp]
  congr 1
  simp

theorem G3_expKernel_eq {X : ℝ} (hX : 0 < X) (β : ℝ) :
    expKernel X (β : AddCircle (1 : ℝ)) =
      cexp (-(((X⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (β : ℂ) * I)) /
        (1 - cexp (-(((X⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (β : ℂ) * I))) := by
  set r := cexp (-(((X⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (β : ℂ) * I)) with hr
  have hrn : ‖r‖ < 1 := by
    rw [hr, G3_ratio_norm]
    have : -X⁻¹ < 0 := by have := inv_pos.mpr hX; linarith
    calc Real.exp (-X⁻¹) < Real.exp 0 := Real.exp_lt_exp.mpr this
      _ = 1 := Real.exp_zero
  have hg := (hasSum_geometric_of_norm_lt_one hrn).mul_left r
  have h1 : HasSum (fun n : ℕ => kernelWeight X (n + 1) *
      fourier (((n + 1 : ℕ)) : ℤ) (β : AddCircle (1 : ℝ))) (r / (1 - r)) := by
    convert hg using 1
    · funext n
      rw [G3_kernel_term β (n + 1) (Nat.succ_ne_zero n), pow_succ']
    · rw [div_eq_mul_inv]
  have h2 := (hasSum_nat_add_iff (f := fun n : ℕ => kernelWeight X n *
      fourier (n : ℤ) (β : AddCircle (1 : ℝ))) 1).mp h1
  have h0 : kernelWeight X 0 * fourier ((0 : ℕ) : ℤ) (β : AddCircle (1 : ℝ)) = 0 := by
    simp [kernelWeight]
  rw [Finset.sum_range_one, h0, add_zero] at h2
  rw [expKernel, positiveFrequencySeries]
  exact h2.tsum_eq

theorem G3_four_abs_le_sin {β : ℝ} (hβ : |β| ≤ 1 / 4) :
    4 * |β| ≤ |Real.sin (2 * Real.pi * β)| := by
  have hpi := Real.pi_pos
  rcases le_total 0 β with h | h
  · rw [abs_of_nonneg h] at hβ ⊢
    have h1 := Real.mul_le_sin (x := 2 * Real.pi * β) (by positivity) (by nlinarith)
    have h2 : 2 / Real.pi * (2 * Real.pi * β) = 4 * β := by field_simp; ring
    rw [h2] at h1
    exact h1.trans (le_abs_self _)
  · rw [abs_of_nonpos h] at hβ ⊢
    have h1 := Real.mul_le_sin (x := 2 * Real.pi * (-β)) (by nlinarith) (by nlinarith)
    have h2 : 2 / Real.pi * (2 * Real.pi * (-β)) = 4 * (-β) := by field_simp; ring
    rw [h2, show 2 * Real.pi * (-β) = -(2 * Real.pi * β) by ring, Real.sin_neg] at h1
    exact h1.trans (neg_le_abs _)

theorem G3_one_sub_norm_ge {X : ℝ} (hX : 0 < X) {β : ℝ} (hβ : |β| ≤ 1 / 2) :
    2 * Real.exp (-X⁻¹) * |β| ≤
      ‖1 - cexp (-(((X⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (β : ℂ) * I))‖ := by
  set ρ := Real.exp (-X⁻¹) with hρ
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hρ1 : ρ ≤ 1 := by
    rw [hρ]
    have : -X⁻¹ ≤ 0 := by have := inv_pos.mpr hX; linarith
    calc Real.exp (-X⁻¹) ≤ Real.exp 0 := Real.exp_le_exp.mpr this
      _ = 1 := Real.exp_zero
  have hre : (1 - cexp (-(((X⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (β : ℂ) * I))).re =
      1 - ρ * Real.cos (2 * Real.pi * β) := by
    simp [Complex.exp_re, hρ]
  have him : (1 - cexp (-(((X⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (β : ℂ) * I))).im =
      -(ρ * Real.sin (2 * Real.pi * β)) := by
    simp [Complex.exp_im, hρ]
  have habs := abs_nonneg β
  by_cases hq : |β| ≤ 1 / 4
  · have hs := G3_four_abs_le_sin hq
    have h1 := Complex.abs_im_le_norm
      (1 - cexp (-(((X⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (β : ℂ) * I)))
    rw [him, abs_neg, abs_mul, abs_of_pos hρ0] at h1
    nlinarith
  · push Not at hq
    have hpi := Real.pi_pos
    have hc : Real.cos (2 * Real.pi * β) ≤ 0 := by
      rw [← Real.cos_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      apply Real.cos_nonpos_of_pi_div_two_le_of_le <;> nlinarith
    have h1 := Complex.abs_re_le_norm
      (1 - cexp (-(((X⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (β : ℂ) * I)))
    rw [hre] at h1
    have h2 := le_abs_self (1 - ρ * Real.cos (2 * Real.pi * β))
    nlinarith

theorem G3_exists_rep (x : AddCircle (1 : ℝ)) :
    ∃ β : ℝ, |β| ≤ 1 / 2 ∧ (β : AddCircle (1 : ℝ)) = x := by
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨b - round b, abs_sub_round b, ?_⟩
  rw [AddCircle.coe_sub]
  have : (((round b : ℤ) : ℝ) : AddCircle (1 : ℝ)) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨round b, by simp⟩
  rw [this, sub_zero]

theorem G3_norm_coe {β : ℝ} (hβ : |β| ≤ 1 / 2) : ‖(β : AddCircle (1 : ℝ))‖ = |β| :=
  (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by simpa using hβ)

theorem G3_norm_coe_le (β : ℝ) : ‖(β : AddCircle (1 : ℝ))‖ ≤ |β| := by
  rw [AddCircle.norm_eq]
  simpa using round_le β 0

theorem expKernel_norm_le {X : ℝ} (hX : 0 < X) {x : AddCircle (1 : ℝ)} (hx : x ≠ 0) :
    ‖expKernel X x‖ ≤ 1 / (2 * ‖x‖) := by
  obtain ⟨β, hβ, rfl⟩ := G3_exists_rep x
  have hn := G3_norm_coe hβ
  have hpos : 0 < |β| := by rw [← hn]; exact norm_pos_iff.mpr hx
  rw [G3_expKernel_eq hX, norm_div, hn, G3_ratio_norm]
  have hden := G3_one_sub_norm_ge hX hβ
  have hρ0 : 0 < Real.exp (-X⁻¹) := Real.exp_pos _
  have hd0 : 0 < ‖1 - cexp (-(((X⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (β : ℂ) * I))‖ := by
    have : 0 < 2 * Real.exp (-X⁻¹) * |β| := by positivity
    linarith
  rw [div_le_div_iff₀ hd0 (by positivity)]
  nlinarith

theorem expKernel_sub_inv_le {X : ℝ} (hX : 4 ≤ X) {β : ℝ} (hβ : |β| ≤ 1 / 2) :
    ‖expKernel X (β : AddCircle (1 : ℝ)) -
      1 / (((X⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (β : ℂ) * I)‖ ≤ 10 := by
  have hX0 : 0 < X := by linarith
  set z : ℂ := ((X⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (β : ℂ) * I with hz
  have hzre : z.re = X⁻¹ := by simp [hz]
  have hzim : z.im = -(2 * Real.pi * β) := by simp [hz]
  have hXi : 0 < X⁻¹ := inv_pos.mpr hX0
  have hXi4 : X⁻¹ ≤ 1 / 4 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hX
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hzre
    linarith
  have hznorm : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hnz : ‖z‖ ^ 2 = X⁻¹ ^ 2 + (2 * Real.pi * β) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hzre, hzim]
    ring
  have hexp : 1 < ‖cexp z‖ := by
    rw [Complex.norm_exp, hzre]
    calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ < Real.exp X⁻¹ := Real.exp_lt_exp.mpr hXi
  have hne1 : cexp z - 1 ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [h, norm_one] at hexp
    exact lt_irrefl _ hexp
  have hezero : cexp z ≠ 0 := Complex.exp_ne_zero z
  have hE : expKernel X (β : AddCircle (1 : ℝ)) = 1 / (cexp z - 1) := by
    rw [G3_expKernel_eq hX0, ← hz, Complex.exp_neg]
    have h1 : 1 - (cexp z)⁻¹ ≠ 0 := by
      rw [sub_ne_zero]
      intro h
      apply hne1
      rw [← inv_inv (cexp z), ← h, inv_one, sub_self]
    field_simp
  rw [hE]
  by_cases hsmall : ‖z‖ ≤ 1 / 2
  · have h1 := Complex.norm_exp_sub_one_sub_id_le (hsmall.trans (by norm_num))
    have hw : ‖z‖ / 2 ≤ ‖cexp z - 1‖ := by
      have h2 : ‖z‖ ≤ ‖cexp z - 1‖ + ‖cexp z - 1 - z‖ := by
        have := norm_sub_le (cexp z - 1) (cexp z - 1 - z)
        simpa using this
      nlinarith
    have hw0 : 0 < ‖cexp z - 1‖ := norm_pos_iff.mpr hne1
    have heq : 1 / (cexp z - 1) - 1 / z = -(cexp z - 1 - z) / ((cexp z - 1) * z) := by
      field_simp
      ring
    rw [heq, norm_div, norm_neg, norm_mul, div_le_iff₀ (by positivity)]
    nlinarith
  · push Not at hsmall
    have hpi := Real.pi_pos
    have hpi2 := Real.pi_lt_d2
    have hbig : 1 / 16 < |β| := by
      by_contra hb
      push Not at hb
      have hb2 : β ^ 2 ≤ (1 / 16) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg β) hb 2
      have : ‖z‖ ^ 2 < (1 / 2) ^ 2 := by
        rw [hnz]
        have : (2 * Real.pi * β) ^ 2 = 4 * Real.pi ^ 2 * β ^ 2 := by ring
        rw [this]
        have hp2 : Real.pi ^ 2 < 3.15 ^ 2 := pow_lt_pow_left₀ hpi2 hpi.le (by norm_num)
        nlinarith
      nlinarith
    have hn := G3_norm_coe hβ
    have hx0 : (β : AddCircle (1 : ℝ)) ≠ 0 := by
      intro h
      rw [h, norm_zero] at hn
      linarith
    have hk := expKernel_norm_le hX0 hx0
    rw [hn] at hk
    have hk8 : ‖expKernel X (β : AddCircle (1 : ℝ))‖ ≤ 8 := by
      refine hk.trans ?_
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hz2 : ‖1 / z‖ ≤ 2 := by
      rw [norm_div, norm_one, div_le_iff₀ hznorm]
      linarith
    rw [← hE]
    calc ‖expKernel X (β : AddCircle (1 : ℝ)) - 1 / z‖
        ≤ ‖expKernel X (β : AddCircle (1 : ℝ))‖ + ‖1 / z‖ := norm_sub_le _ _
      _ ≤ 10 := by linarith

theorem G3_frac_sep {q a q₀ a₀ : ℕ} (hq : 0 < q) (ha : a < q) (hcop : a.Coprime q)
    (hq₀ : 0 < q₀) (ha₀ : a₀ < q₀) (hcop₀ : a₀.Coprime q₀) (hne : (q, a) ≠ (q₀, a₀)) :
    1 / ((q : ℝ) * q₀) ≤ ‖(((a₀ : ℝ) / q₀ - (a : ℝ) / q : ℝ) : AddCircle (1 : ℝ))‖ := by
  rw [AddCircle.norm_eq]
  set m : ℤ := round ((1 : ℝ)⁻¹ * ((a₀ : ℝ) / q₀ - (a : ℝ) / q)) with hm
  set N : ℤ := (a₀ : ℤ) * q - (a : ℤ) * q₀ - m * q * q₀ with hN
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hq₀r : (0 : ℝ) < q₀ := by exact_mod_cast hq₀
  have hval : (a₀ : ℝ) / q₀ - (a : ℝ) / q - (m : ℝ) * 1 = (N : ℝ) / ((q : ℝ) * q₀) := by
    rw [hN]
    push_cast
    field_simp
  rw [hval, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (q : ℝ) * q₀)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hN0 : N ≠ 0 := by
    intro h0
    have hdq : (q : ℤ) ∣ (a : ℤ) * q₀ := ⟨(a₀ : ℤ) - m * q₀, by linear_combination -h0⟩
    have hdq₀ : (q₀ : ℤ) ∣ (a₀ : ℤ) * q := ⟨(a : ℤ) + m * q, by linear_combination h0⟩
    have h1 : q ∣ q₀ := Nat.Coprime.dvd_of_dvd_mul_left hcop.symm (by exact_mod_cast hdq)
    have h2 : q₀ ∣ q := Nat.Coprime.dvd_of_dvd_mul_left hcop₀.symm (by exact_mod_cast hdq₀)
    have h3 : q = q₀ := Nat.dvd_antisymm h1 h2
    subst h3
    have h4 : (q : ℤ) ∣ (a₀ : ℤ) - a := by
      refine ⟨m, ?_⟩
      have hq' : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
      apply mul_left_cancel₀ hq'
      linear_combination h0
    have h5 : |(a₀ : ℤ) - a| < q := by
      rw [abs_sub_lt_iff]
      constructor <;> omega
    have h6 := Int.eq_zero_of_abs_lt_dvd h4 h5
    apply hne
    have : a = a₀ := by omega
    rw [this]
  have := Int.one_le_abs hN0
  exact_mod_cast this

/-- Distinct reduced fractions with denominators `q, q₀` are `1/(q q₀)` apart on the circle. -/
theorem rational_separation {q a q₀ a₀ : ℕ} (hq : 0 < q) (ha : a < q) (hcop : a.Coprime q)
    (hq₀ : 0 < q₀) (ha₀ : a₀ < q₀) (hcop₀ : a₀.Coprime q₀) (hne : (q, a) ≠ (q₀, a₀))
    {β : ℝ} (hβ : |β| ≤ 1 / (2 * q * q₀)) :
    1 / (2 * (q : ℝ) * q₀) ≤
      ‖((β + (a₀ : ℝ) / q₀ : ℝ) : AddCircle (1 : ℝ)) - (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ))‖ := by
  have key := G3_frac_sep hq ha hcop hq₀ ha₀ hcop₀ hne
  have hb := G3_norm_coe_le β
  have heq : ((β + (a₀ : ℝ) / q₀ : ℝ) : AddCircle (1 : ℝ)) - (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ)) =
      (((a₀ : ℝ) / q₀ - (a : ℝ) / q : ℝ) : AddCircle (1 : ℝ)) + (β : AddCircle (1 : ℝ)) := by
    rw [← AddCircle.coe_sub, ← AddCircle.coe_add]
    congr 1
    ring
  rw [heq]
  have h2 : ‖(((a₀ : ℝ) / q₀ - (a : ℝ) / q : ℝ) : AddCircle (1 : ℝ))‖ ≤
      ‖(((a₀ : ℝ) / q₀ - (a : ℝ) / q : ℝ) : AddCircle (1 : ℝ)) + (β : AddCircle (1 : ℝ))‖ +
        ‖(β : AddCircle (1 : ℝ))‖ := by
    have := norm_sub_le ((((a₀ : ℝ) / q₀ - (a : ℝ) / q : ℝ) : AddCircle (1 : ℝ)) +
      (β : AddCircle (1 : ℝ))) (β : AddCircle (1 : ℝ))
    simpa using this
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hq₀r : (0 : ℝ) < q₀ := by exact_mod_cast hq₀
  have hsplit : 1 / ((q : ℝ) * q₀) = 1 / (2 * (q : ℝ) * q₀) + 1 / (2 * q * q₀) := by
    field_simp
    ring
  linarith

/-! ## Group 4: Farey spacing and the off-centre part of the model -/

/-! ### G4 helpers -/

theorem G4_norm_ge {z m : ℝ} (h : ∀ n : ℤ, m ≤ |z - n|) :
    m ≤ ‖(z : AddCircle (1 : ℝ))‖ := by
  rw [AddCircle.norm_eq]; simpa using h (round z)

theorem G4_shift_lower {q j θ : ℝ} (k : ℤ) (hj : 1 ≤ j) (hjq : j + 1 ≤ q)
    (hθ : |θ| ≤ 1 / 2) : min j (q - j) / 2 ≤ |j + θ - q * k| := by
  have hm1 : min j (q - j) ≤ j := min_le_left _ _
  have hm2 : min j (q - j) ≤ q - j := min_le_right _ _
  have hθ' := abs_le.mp hθ
  have hq0 : 0 ≤ q := by linarith
  rcases le_or_gt k 0 with hk | hk
  · have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast hk
    have : q * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq0 hk'
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have : q ≤ q * k := by nlinarith
    rw [abs_of_nonpos (by linarith)]
    linarith

theorem G4_dist_lower (y : ℝ) {q a j : ℕ} (hq : 0 < q)
    (hj : (j : ℤ) = (round ((q : ℝ) * y) - a) % (q : ℤ)) (hj1 : 1 ≤ j) (hjq : j < q) :
    min (j : ℝ) ((q : ℝ) - j) / (2 * q) ≤
      ‖(((y - (a : ℝ) / q : ℝ)) : AddCircle (1 : ℝ))‖ := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  set c : ℤ := round ((q : ℝ) * y) with hc
  set t : ℤ := (c - a) / (q : ℤ) with ht
  have hcR : (c : ℝ) - (a : ℝ) = (j : ℝ) + (q : ℝ) * (t : ℝ) := by
    have h1 := Int.emod_add_mul_ediv (c - a) (q : ℤ)
    rw [← hj, ← ht] at h1
    have h2 : (((j : ℤ) + (q : ℤ) * t : ℤ) : ℝ) = ((c - a : ℤ) : ℝ) := by rw [h1]
    push_cast at h2
    linarith
  have hθ : |(q : ℝ) * y - c| ≤ 1 / 2 := abs_sub_round _
  apply G4_norm_ge
  intro n
  have hkey : y - (a : ℝ) / q - n =
      ((j : ℝ) + ((q : ℝ) * y - c) - q * ((n - t : ℤ) : ℝ)) / q := by
    rw [eq_div_iff hq0.ne']
    push_cast
    field_simp
    linarith
  have hlow := G4_shift_lower (q := (q : ℝ)) (j := (j : ℝ)) (θ := (q : ℝ) * y - c) (n - t)
    (by exact_mod_cast hj1) (by exact_mod_cast hjq) hθ
  rw [hkey, abs_div, abs_of_pos hq0]
  calc min (j : ℝ) ((q : ℝ) - j) / (2 * q) = (min (j : ℝ) ((q : ℝ) - j) / 2) / q := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hlow hq0.le

theorem G4_term_le (y : ℝ) {q a j : ℕ} (hq : 0 < q) {δ : ℝ} (hδ : 0 < δ)
    (hj : (j : ℤ) = (round ((q : ℝ) * y) - a) % (q : ℤ)) (hjq : j < q) :
    (if δ ≤ ‖(y : AddCircle (1 : ℝ)) - (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ))‖ then
        1 / ‖(y : AddCircle (1 : ℝ)) - (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ))‖ else 0) ≤
      (if j = 0 then 1 / δ else 0) + 2 * q * ((j : ℝ)⁻¹ + ((q - j : ℕ) : ℝ)⁻¹) := by
  rw [← AddCircle.coe_sub]
  set d := ‖(((y - (a : ℝ) / q : ℝ)) : AddCircle (1 : ℝ))‖ with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hrest : 0 ≤ 2 * (q : ℝ) * ((j : ℝ)⁻¹ + ((q - j : ℕ) : ℝ)⁻¹) := by positivity
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · subst h0
    simp only [↓reduceIte]
    have : (if δ ≤ d then 1 / d else 0) ≤ 1 / δ := by
      split_ifs with h
      · exact one_div_le_one_div_of_le hδ h
      · positivity
    linarith
  · have hne : j ≠ 0 := by omega
    simp only [hne, ↓reduceIte, zero_add]
    have hlow := G4_dist_lower y hq hj hpos hjq
    rw [← hd] at hlow
    have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hpos
    have hqjR : ((q - j : ℕ) : ℝ) = (q : ℝ) - j := Nat.cast_sub hjq.le
    have hjq' : (j : ℝ) + 1 ≤ q := by exact_mod_cast hjq
    have hmpos : 0 < min (j : ℝ) ((q : ℝ) - j) := lt_min (by linarith) (by linarith)
    have hlowpos : 0 < min (j : ℝ) ((q : ℝ) - j) / (2 * q) := by positivity
    have hinv : 1 / d ≤ 2 * q / min (j : ℝ) ((q : ℝ) - j) := by
      calc 1 / d ≤ 1 / (min (j : ℝ) ((q : ℝ) - j) / (2 * q)) :=
            one_div_le_one_div_of_le hlowpos hlow
        _ = 2 * q / min (j : ℝ) ((q : ℝ) - j) := by field_simp
    have hmin : 2 * (q : ℝ) / min (j : ℝ) ((q : ℝ) - j) ≤
        2 * q * ((j : ℝ)⁻¹ + ((q - j : ℕ) : ℝ)⁻¹) := by
      rw [hqjR]
      have hi1 : 0 ≤ (j : ℝ)⁻¹ := by positivity
      have hi2 : 0 ≤ ((q : ℝ) - j)⁻¹ := inv_nonneg.mpr (by linarith)
      rcases min_choice (j : ℝ) ((q : ℝ) - j) with hm | hm
      · rw [hm, div_eq_mul_inv]
        nlinarith
      · rw [hm, div_eq_mul_inv]
        nlinarith
    split_ifs with h
    · linarith
    · linarith

theorem G4_F_sum {q : ℕ} (hq : 0 < q) (δ : ℝ) :
    ∑ j ∈ range q, ((if j = 0 then 1 / δ else 0) + 2 * q * ((j : ℝ)⁻¹ + ((q - j : ℕ) : ℝ)⁻¹)) ≤
      1 / δ + 4 * q * (1 + Real.log q) := by
  have hH := harmonic_le_one_add_log q
  push_cast [harmonic] at hH
  have hB : ∑ j ∈ range q, ((q - j : ℕ) : ℝ)⁻¹ = ∑ j ∈ range q, ((j : ℝ) + 1)⁻¹ := by
    rw [← Finset.sum_range_reflect (fun j => ((j : ℝ) + 1)⁻¹) q]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    rw [show q - j = (q - 1 - j) + 1 by omega]
    push_cast
    ring
  have hA : ∑ j ∈ range q, (j : ℝ)⁻¹ ≤ ∑ j ∈ range q, ((j : ℝ) + 1)⁻¹ := by
    obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    push_cast
    simp only [inv_zero, add_zero]
    have : 0 ≤ ((n : ℝ) + 1)⁻¹ := by positivity
    linarith
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [mem_range, hq, ↓reduceIte]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hB]
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have : ∑ j ∈ range q, (j : ℝ)⁻¹ + ∑ j ∈ range q, ((j : ℝ) + 1)⁻¹ ≤ 2 * (1 + Real.log q) := by
    linarith
  nlinarith


theorem farey_reciprocal_sum (x : AddCircle (1 : ℝ)) {q : ℕ} (hq : 0 < q) {δ : ℝ}
    (hδ : 0 < δ) :
    ∑ a ∈ range q, (if δ ≤ ‖x - (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ))‖ then
        1 / ‖x - (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ))‖ else 0) ≤
      1 / δ + 4 * q * (1 + Real.log q) := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  set c : ℤ := round ((q : ℝ) * y) with hc
  have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
  let J : ℕ → ℕ := fun a => ((c - a) % (q : ℤ)).toNat
  have hJ : ∀ a, ((J a : ℕ) : ℤ) = (c - a) % (q : ℤ) := fun a =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ hqZ.ne')
  have hJlt : ∀ a, J a < q := fun a => by
    have h1 := Int.emod_lt_of_pos (c - a) hqZ
    have h2 := hJ a
    omega
  have hinj : Set.InjOn J (range q : Set ℕ) := by
    intro a1 ha1 a2 ha2 h
    have ha1' : a1 < q := mem_range.mp ha1
    have ha2' : a2 < q := mem_range.mp ha2
    have hmod : (c - a1) % (q : ℤ) = (c - a2) % (q : ℤ) := by
      rw [← hJ a1, ← hJ a2, h]
    have hdvd : (q : ℤ) ∣ (c - a2) - (c - a1) := Int.ModEq.dvd hmod
    have habs : |(c - (a2 : ℤ)) - (c - a1)| < q := abs_lt.mpr ⟨by omega, by omega⟩
    have h0 := Int.eq_zero_of_abs_lt_dvd hdvd habs
    omega
  have hFnn : ∀ j : ℕ, 0 ≤ (if j = 0 then 1 / δ else 0) +
      2 * (q : ℝ) * ((j : ℝ)⁻¹ + ((q - j : ℕ) : ℝ)⁻¹) := fun j => by
    have : 0 ≤ (if j = 0 then 1 / δ else 0) := by split_ifs <;> positivity
    positivity
  calc _ ≤ ∑ a ∈ range q, ((if J a = 0 then 1 / δ else 0) +
        2 * (q : ℝ) * (((J a : ℕ) : ℝ)⁻¹ + ((q - J a : ℕ) : ℝ)⁻¹)) :=
        sum_le_sum fun a _ => G4_term_le y hq hδ (hJ a) (hJlt a)
    _ = ∑ j ∈ (range q).image J, ((if j = 0 then 1 / δ else 0) +
        2 * (q : ℝ) * ((j : ℝ)⁻¹ + ((q - j : ℕ) : ℝ)⁻¹)) := by
      rw [sum_image hinj]
    _ ≤ ∑ j ∈ range q, ((if j = 0 then 1 / δ else 0) +
        2 * (q : ℝ) * ((j : ℝ)⁻¹ + ((q - j : ℕ) : ℝ)⁻¹)) := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => hFnn j)
      intro j hj
      obtain ⟨a, _, rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (hJlt a)
    _ ≤ _ := G4_F_sum hq δ

theorem G4_inner_bound {X : ℝ} (hX : 0 < X) {Q q q₀ a₀ : ℕ} (hq : 0 < q) (hqQ : q ≤ Q)
    (hq₀ : 0 < q₀) (ha₀ : a₀ < q₀) (hcop₀ : a₀.Coprime q₀) {β : ℝ}
    (hβ : |β| ≤ 1 / (2 * Q * q₀)) :
    ‖∑ a ∈ ((range q).filter (fun a => a.Coprime q)).filter (fun a => (q, a) ≠ (q₀, a₀)),
          expKernel X (((β + (a₀ : ℝ) / q₀ : ℝ) : AddCircle (1 : ℝ)) -
            (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ)))‖ ≤
      q * q₀ + 2 * q * (1 + Real.log q) := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hq₀R : (0 : ℝ) < q₀ := Nat.cast_pos.mpr hq₀
  have hδpos : (0 : ℝ) < 1 / (2 * q * q₀) := by positivity
  have hβ' : |β| ≤ 1 / (2 * q * q₀) := by
    refine hβ.trans ?_
    have hqQR : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
    gcongr
  calc _ ≤ ∑ a ∈ ((range q).filter (fun a => a.Coprime q)).filter (fun a => (q, a) ≠ (q₀, a₀)),
          ‖expKernel X (((β + (a₀ : ℝ) / q₀ : ℝ) : AddCircle (1 : ℝ)) -
            (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ)))‖ := norm_sum_le _ _
    _ ≤ ∑ a ∈ ((range q).filter (fun a => a.Coprime q)).filter (fun a => (q, a) ≠ (q₀, a₀)),
          (1 / 2) * (if 1 / (2 * (q : ℝ) * q₀) ≤ ‖((β + (a₀ : ℝ) / q₀ : ℝ) : AddCircle (1 : ℝ)) -
            (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ))‖ then
            1 / ‖((β + (a₀ : ℝ) / q₀ : ℝ) : AddCircle (1 : ℝ)) -
              (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ))‖ else 0) := by
      refine sum_le_sum fun a ha => ?_
      simp only [mem_filter, mem_range] at ha
      obtain ⟨⟨ha, hcop⟩, hne⟩ := ha
      have hsep := rational_separation hq ha hcop hq₀ ha₀ hcop₀ hne hβ'
      have hpos := lt_of_lt_of_le hδpos hsep
      have hne0 := norm_pos_iff.mp hpos
      simp only [hsep, ↓reduceIte]
      calc _ ≤ _ := expKernel_norm_le hX hne0
        _ = _ := by field_simp
    _ ≤ ∑ a ∈ range q,
          (1 / 2) * (if 1 / (2 * (q : ℝ) * q₀) ≤ ‖((β + (a₀ : ℝ) / q₀ : ℝ) : AddCircle (1 : ℝ)) -
            (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ))‖ then
            1 / ‖((β + (a₀ : ℝ) / q₀ : ℝ) : AddCircle (1 : ℝ)) -
              (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ))‖ else 0) := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _ |>.trans (filter_subset _ _))
        (fun a _ _ => ?_)
      have : 0 ≤ (if 1 / (2 * (q : ℝ) * q₀) ≤ ‖((β + (a₀ : ℝ) / q₀ : ℝ) : AddCircle (1 : ℝ)) -
            (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ))‖ then
            1 / ‖((β + (a₀ : ℝ) / q₀ : ℝ) : AddCircle (1 : ℝ)) -
              (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ))‖ else 0) := by
        split_ifs <;> positivity
      positivity
    _ ≤ (1 / 2) * (1 / (1 / (2 * (q : ℝ) * q₀)) + 4 * q * (1 + Real.log q)) := by
      rw [← mul_sum]
      gcongr
      exact farey_reciprocal_sum _ hq hδpos
    _ = q * q₀ + 2 * q * (1 + Real.log q) := by
      field_simp
      ring

theorem G4_q_term {X : ℝ} (hX : 0 < X) {Q q q₀ a₀ : ℕ} (hq : 1 ≤ q) (hqQ : q ≤ Q)
    (hq₀ : 0 < q₀) (ha₀ : a₀ < q₀) (hcop₀ : a₀.Coprime q₀) {β : ℝ}
    (hβ : |β| ≤ 1 / (2 * Q * q₀)) :
    ‖((moebius q : ℤ) : ℂ) / (q.totient : ℂ) *
        ∑ a ∈ ((range q).filter (fun a => a.Coprime q)).filter (fun a => (q, a) ≠ (q₀, a₀)),
          expKernel X (((β + (a₀ : ℝ) / q₀ : ℝ) : AddCircle (1 : ℝ)) -
            (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ)))‖ ≤
      4 * (1 + Real.log Q) * (q₀ + 1 + Real.log Q) := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hφ : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have hc : ‖((moebius q : ℤ) : ℂ) / (q.totient : ℂ)‖ ≤ 1 / q.totient := by
    rw [norm_div, Complex.norm_intCast, Complex.norm_natCast]
    gcongr
    exact_mod_cast abs_moebius_le_one
  have hS := G4_inner_bound hX (by omega : 0 < q) hqQ hq₀ ha₀ hcop₀ hβ
  have hratio := Conjectures.Goldbach.DeepThreeQuartersFromFareyError_aux.totient_ratio_le q hq
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hlogqQ : Real.log q ≤ Real.log Q := Real.log_le_log hq0 (by exact_mod_cast hqQ)
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hdiv : Real.log q / Real.log 2 ≤ 2 * Real.log q := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hr2 : (q : ℝ) / q.totient ≤ 2 * (1 + Real.log Q) := by linarith
  have hq₀R : (0 : ℝ) ≤ q₀ := Nat.cast_nonneg _
  rw [norm_mul]
  calc _ ≤ (1 / (q.totient : ℝ)) * (q * q₀ + 2 * q * (1 + Real.log q)) :=
        mul_le_mul hc hS (norm_nonneg _) (by positivity)
    _ = ((q : ℝ) / q.totient) * (q₀ + 2 + 2 * Real.log q) := by
      field_simp
      ring
    _ ≤ (2 * (1 + Real.log Q)) * (2 * (q₀ + 1 + Real.log Q)) :=
        mul_le_mul hr2 (by linarith) (by linarith) (by linarith)
    _ = _ := by ring

theorem off_center_model_bound {X : ℝ} (hX : 0 < X) {Q q₀ a₀ : ℕ} (hQ : 1 ≤ Q)
    (hq₀ : 0 < q₀) (ha₀ : a₀ < q₀) (hcop₀ : a₀.Coprime q₀) {β : ℝ}
    (hβ : |β| ≤ 1 / (2 * Q * q₀)) :
    ‖∑ q ∈ Icc 1 Q, ((moebius q : ℤ) : ℂ) / (q.totient : ℂ) *
        ∑ a ∈ ((range q).filter (fun a => a.Coprime q)).filter (fun a => (q, a) ≠ (q₀, a₀)),
          expKernel X (((β + (a₀ : ℝ) / q₀ : ℝ) : AddCircle (1 : ℝ)) -
            (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ)))‖ ≤
      4 * Q * (1 + Real.log Q) * (q₀ + 1 + Real.log Q) := by
  calc _ ≤ ∑ q ∈ Icc 1 Q, ‖((moebius q : ℤ) : ℂ) / (q.totient : ℂ) *
        ∑ a ∈ ((range q).filter (fun a => a.Coprime q)).filter (fun a => (q, a) ≠ (q₀, a₀)),
          expKernel X (((β + (a₀ : ℝ) / q₀ : ℝ) : AddCircle (1 : ℝ)) -
            (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ)))‖ := norm_sum_le _ _
    _ ≤ ∑ q ∈ Icc 1 Q, 4 * (1 + Real.log Q) * (q₀ + 1 + Real.log Q) := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hq1, hqQ⟩ := mem_Icc.mp hq
      exact G4_q_term hX hq1 hqQ hq₀ ha₀ hcop₀ hβ
    _ = _ := by
      rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
      ring

/-! ## Group 5: uniform approximation of the short damped series -/

/-- Split off the term `(q₀, a₀)` from a double sum over reduced fractions. -/
theorem split_special_term (f : ℕ → ℕ → ℂ) (Q q₀ a₀ : ℕ) (hq₀ : 0 < q₀) (ha₀ : a₀ < q₀)
    (hcop₀ : a₀.Coprime q₀) :
    ∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (fun a => a.Coprime q), f q a =
      (if q₀ ≤ Q then f q₀ a₀ else 0) +
        ∑ q ∈ Icc 1 Q, ∑ a ∈ ((range q).filter (fun a => a.Coprime q)).filter
          (fun a => (q, a) ≠ (q₀, a₀)), f q a := by
  have h1 : ∀ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (fun a => a.Coprime q), f q a =
      (if q = q₀ then f q a₀ else 0) + ∑ a ∈ ((range q).filter (fun a => a.Coprime q)).filter
          (fun a => (q, a) ≠ (q₀, a₀)), f q a := by
    intro q _
    rw [← Finset.sum_filter_add_sum_filter_not ((range q).filter (fun a => a.Coprime q))
      (fun a => (q, a) ≠ (q₀, a₀)), add_comm]
    congr 1
    split_ifs with h
    · subst h
      rw [Finset.sum_eq_single_of_mem a₀]
      · simp only [mem_filter, mem_range, ne_eq, not_not]
        exact ⟨⟨ha₀, hcop₀⟩, trivial⟩
      · intro b hb hne
        simp only [mem_filter, ne_eq, not_not, Prod.mk.injEq] at hb
        exact absurd hb.2.2 hne
    · apply Finset.sum_eq_zero
      intro a ha
      simp only [mem_filter, ne_eq, not_not, Prod.mk.injEq] at ha
      exact absurd ha.2.1 h
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_ite_eq']
  congr 1
  by_cases h : q₀ ≤ Q
  · have hm : q₀ ∈ Icc 1 Q := mem_Icc.mpr ⟨hq₀, h⟩
    simp only [hm, h, ↓reduceIte]
  · have hm : q₀ ∉ Icc 1 Q := fun hm => h (mem_Icc.mp hm).2
    simp only [hm, h, ↓reduceIte]

theorem G5_one_le_logScale {X : ℝ} (hX : 1 ≤ X) : 1 ≤ logScale X := by
  unfold logScale
  linarith [Real.log_nonneg hX]

theorem G5_totient_ratio_log {X : ℝ} {q : ℕ} (hX : 1 ≤ X) (hq : 0 < q)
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

theorem G5_moebius_div_totient_norm_le {q : ℕ} (hq : 0 < q) :
    ‖((moebius q : ℤ) : ℂ) / (q.totient : ℂ)‖ ≤ 1 := by
  rw [norm_div, Complex.norm_intCast, Complex.norm_natCast]
  have hφ : (1 : ℝ) ≤ (q.totient : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.totient_pos.mpr hq).ne'
  have hμ : |((moebius q : ℤ) : ℝ)| ≤ 1 := by
    rw [← Int.cast_abs]
    exact_mod_cast abs_moebius_le_one
  rw [div_le_one (by linarith)]
  linarith

set_option maxHeartbeats 1000000 in
theorem sup_model_error
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 256 ≤ X → ∀ Q : ℕ, X ^ (1 / 4 : ℝ) ≤ Q →
      (Q : ℝ) ≤ X ^ (1 / 4 : ℝ) + 1 → ∀ x : AddCircle (1 : ℝ),
        ‖positiveFrequencySeries (mangoldtWeight X) x -
          positiveFrequencySeries (modelWeight X Q) x‖ ≤ C * X ^ (3 / 4 : ℝ) * logScale X := by
  obtain ⟨C₁, hC₁, hloc⟩ := rational_arc_log hGRH
  refine ⟨C₁ + 40, by linarith, ?_⟩
  intro X hX Q hQ1 hQ2 x
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hX4 : 4 ≤ X := by linarith
  set t := X ^ (1 / 4 : ℝ) with ht_def
  have ht0 : 0 ≤ t := Real.rpow_nonneg hX0.le _
  have ht4 : t ^ 4 = X := by
    rw [ht_def, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; norm_num
  have hsq : Real.sqrt X = t ^ 2 := by
    rw [← ht4, show t ^ 4 = (t ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have h34 : X ^ (3 / 4 : ℝ) = t ^ 3 := by
    rw [ht_def, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; norm_num
  have htge : 4 ≤ t := by
    by_contra h
    have : t ^ 4 < 4 ^ 4 := pow_lt_pow_left₀ (not_le.mp h) ht0 (by norm_num)
    linarith
  have hL1 : 1 ≤ logScale X := G5_one_le_logScale hX1
  have hQpos : (0 : ℝ) < Q := by linarith
  have hQnat : 0 < Q := by exact_mod_cast hQpos
  have hQ1' : 1 ≤ Q := hQnat
  have hs16 : (16 : ℝ) ≤ Real.sqrt X := by rw [hsq]; nlinarith only [htge]
  -- rational approximation of `x`
  have hMpos : 0 < ⌊Real.sqrt X⌋₊ := Nat.floor_pos.mpr (by linarith)
  obtain ⟨⟨q₀, a₀⟩, hi, β, hx, hβ⟩ := exists_rational_arc_approximation x ⌊Real.sqrt X⌋₊ hMpos
  obtain ⟨hq₀, hq₀M, ha₀, hcop₀⟩ := mem_majorArcIndices.mp hi
  simp only at hq₀ hq₀M ha₀ hcop₀ hβ
  have hq₀R : (0 : ℝ) < q₀ := Nat.cast_pos.mpr hq₀
  have hq₀1 : (1 : ℝ) ≤ q₀ := by exact_mod_cast hq₀
  have hq₀s : (q₀ : ℝ) ≤ Real.sqrt X :=
    (Nat.cast_le.mpr hq₀M).trans (Nat.floor_le (Real.sqrt_nonneg _))
  have hM1 : Real.sqrt X < (⌊Real.sqrt X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hM0 : (1 : ℝ) ≤ (⌊Real.sqrt X⌋₊ : ℝ) := by exact_mod_cast hMpos
  have hβ1 : |β| ≤ (2 / Real.sqrt X) / q₀ := by
    refine hβ.trans ?_
    rw [div_div]
    calc 1 / (((⌊Real.sqrt X⌋₊ : ℝ) + 1) * q₀) ≤ 1 / (Real.sqrt X * q₀) :=
          one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hM1.le hq₀R.le)
      _ ≤ 2 / (Real.sqrt X * q₀) :=
          div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have h2Q : 2 * (Q : ℝ) ≤ (⌊Real.sqrt X⌋₊ : ℝ) + 1 := by
    have : 2 * (Q : ℝ) ≤ t ^ 2 := by nlinarith only [hQ2, htge]
    linarith [hsq ▸ hM1]
  have hβ2 : |β| ≤ 1 / (2 * Q * q₀) := by
    refine hβ.trans ?_
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right h2Q hq₀R.le)
  have hβ3 : |β| ≤ 1 / 2 := by
    refine hβ.trans ?_
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith only [hM0, hq₀1]
  -- the arc approximation of the long series
  have hA : ‖positiveFrequencySeries (mangoldtWeight X)
      (((β + (a₀ : ℝ) / q₀ : ℝ) : AddCircle (1 : ℝ))) - majorProfile X q₀ β‖ ≤
      C₁ * X ^ (3 / 4 : ℝ) * logScale X :=
    hloc X (q₀, a₀) β hX hq₀ hcop₀ hq₀s hβ1
  have hx' : x = (((β + (a₀ : ℝ) / q₀ : ℝ) : AddCircle (1 : ℝ))) := hx
  subst hx'
  set y : AddCircle (1 : ℝ) := (((β + (a₀ : ℝ) / q₀ : ℝ) : AddCircle (1 : ℝ))) with hy
  -- decomposition of the model
  set B := ∑ q ∈ Icc 1 Q, ((moebius q : ℤ) : ℂ) / (q.totient : ℂ) *
        ∑ a ∈ ((range q).filter (fun a => a.Coprime q)).filter (fun a => (q, a) ≠ (q₀, a₀)),
          expKernel X (y - (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ))) with hB
  have hV : positiveFrequencySeries (modelWeight X Q) y =
      (if q₀ ≤ Q then ((moebius q₀ : ℤ) : ℂ) / (q₀.totient : ℂ) *
        expKernel X (y - (((a₀ : ℝ) / q₀ : ℝ) : AddCircle (1 : ℝ))) else 0) + B := by
    rw [model_series_closed_form hX0 Q y, hB]
    simp_rw [Finset.mul_sum]
    exact split_special_term (fun q a => ((moebius q : ℤ) : ℂ) / (q.totient : ℂ) *
      expKernel X (y - (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ)))) Q q₀ a₀ hq₀ ha₀ hcop₀
  have hBbd : ‖B‖ ≤ 4 * Q * (1 + Real.log Q) * (q₀ + 1 + Real.log Q) :=
    off_center_model_bound hX0 hQ1' hq₀ ha₀ hcop₀ hβ2
  have hlogQ0 : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ1')
  have h2Qt : 2 * (Q : ℝ) ≤ t ^ 2 := by nlinarith only [hQ2, htge]
  have ht24 : t ^ 2 ≤ t ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hq₀t : (q₀ : ℝ) ≤ t ^ 2 := hsq ▸ hq₀s
  have hQX : (Q : ℝ) ≤ X := by rw [← ht4]; linarith
  have hBbd' : ‖B‖ ≤ 16 * t ^ 3 * logScale X := by
    refine hBbd.trans ?_
    have e1 : 4 * (Q : ℝ) ≤ 8 * t := by linarith
    have e2 : 1 + Real.log Q ≤ logScale X := by
      have := Real.log_le_log hQpos hQX
      unfold logScale; linarith
    have e3 : (q₀ : ℝ) + 1 + Real.log Q ≤ 2 * t ^ 2 := by
      have := Real.log_le_sub_one_of_pos hQpos
      linarith
    calc 4 * (Q : ℝ) * (1 + Real.log Q) * (q₀ + 1 + Real.log Q)
        ≤ (8 * t) * logScale X * (2 * t ^ 2) :=
          mul_le_mul (mul_le_mul e1 e2 (by linarith) (by linarith)) e3 (by positivity)
            (by positivity)
      _ = 16 * t ^ 3 * logScale X := by ring
  have hy0 : y - (((a₀ : ℝ) / q₀ : ℝ) : AddCircle (1 : ℝ)) = ((β : ℝ) : AddCircle (1 : ℝ)) := by
    rw [hy, ← AddCircle.coe_sub, add_sub_cancel_right]
  rw [hV, h34]
  rw [h34] at hA
  have hP : 1 ≤ t ^ 3 * logScale X := by
    have : (1 : ℝ) ≤ t ^ 3 := one_le_pow₀ (by linarith)
    exact one_le_mul_of_one_le_of_one_le this hL1
  by_cases hq₀Q : q₀ ≤ Q
  · simp only [hq₀Q, ↓reduceIte]
    rw [hy0]
    set E := expKernel X ((β : ℝ) : AddCircle (1 : ℝ))
    set z : ℂ := ((X⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (β : ℂ) * I
    have hE : ‖E - 1 / z‖ ≤ 10 := expKernel_sub_inv_le hX4 hβ3
    have hprof : majorProfile X q₀ β = ((moebius q₀ : ℤ) : ℂ) / (q₀.totient : ℂ) * (1 / z) := by
      rw [majorProfile, div_eq_mul_one_div]
    have hsplit : positiveFrequencySeries (mangoldtWeight X) y -
        (((moebius q₀ : ℤ) : ℂ) / (q₀.totient : ℂ) * E + B) =
        (positiveFrequencySeries (mangoldtWeight X) y - majorProfile X q₀ β) -
          ((moebius q₀ : ℤ) : ℂ) / (q₀.totient : ℂ) * (E - 1 / z) - B := by
      rw [hprof]; ring
    rw [hsplit]
    have hmid : ‖((moebius q₀ : ℤ) : ℂ) / (q₀.totient : ℂ) * (E - 1 / z)‖ ≤ 10 := by
      rw [norm_mul]
      calc _ ≤ 1 * 10 := mul_le_mul (G5_moebius_div_totient_norm_le hq₀) hE (norm_nonneg _)
            (by norm_num)
        _ = 10 := by ring
    calc _ ≤ ‖(positiveFrequencySeries (mangoldtWeight X) y - majorProfile X q₀ β) -
          ((moebius q₀ : ℤ) : ℂ) / (q₀.totient : ℂ) * (E - 1 / z)‖ + ‖B‖ := norm_sub_le _ _
      _ ≤ (‖positiveFrequencySeries (mangoldtWeight X) y - majorProfile X q₀ β‖ +
          ‖((moebius q₀ : ℤ) : ℂ) / (q₀.totient : ℂ) * (E - 1 / z)‖) + ‖B‖ := by
          gcongr; exact norm_sub_le _ _
      _ ≤ (C₁ * t ^ 3 * logScale X + 10) + 16 * t ^ 3 * logScale X := by gcongr
      _ ≤ (C₁ + 40) * t ^ 3 * logScale X := by linarith
  · simp only [hq₀Q, ↓reduceIte, zero_add]
    have hlt : Q < q₀ := by omega
    have hprof : ‖majorProfile X q₀ β‖ ≤ 2 * t ^ 3 * logScale X := by
      have hr := minor_profile_le_ratio (b := β) hX0 hq₀ hQnat (Or.inl hlt)
      have hq₀X : (q₀ : ℝ) ≤ X := by rw [← ht4]; linarith
      have h1 := G5_totient_ratio_log hX1 hq₀ hq₀X
      have h2 : X / (Q : ℝ) ≤ t ^ 3 := by
        rw [div_le_iff₀ hQpos, ← ht4]
        have := mul_le_mul_of_nonneg_left hQ1 (show 0 ≤ t ^ 3 by positivity)
        calc t ^ 4 = t ^ 3 * t := by ring
          _ ≤ _ := this
      calc _ ≤ ((q₀ : ℝ) / (q₀.totient : ℝ)) * (X / (Q : ℝ)) := hr
        _ ≤ (2 * logScale X) * t ^ 3 :=
          mul_le_mul h1 h2 (by positivity) (by linarith)
        _ = 2 * t ^ 3 * logScale X := by ring
    have hsplit : positiveFrequencySeries (mangoldtWeight X) y - B =
        (positiveFrequencySeries (mangoldtWeight X) y - majorProfile X q₀ β) +
          majorProfile X q₀ β - B := by ring
    rw [hsplit]
    calc _ ≤ ‖(positiveFrequencySeries (mangoldtWeight X) y - majorProfile X q₀ β) +
          majorProfile X q₀ β‖ + ‖B‖ := norm_sub_le _ _
      _ ≤ (‖positiveFrequencySeries (mangoldtWeight X) y - majorProfile X q₀ β‖ +
          ‖majorProfile X q₀ β‖) + ‖B‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ (C₁ * t ^ 3 * logScale X + 2 * t ^ 3 * logScale X) + 16 * t ^ 3 * logScale X := by
          gcongr
      _ ≤ (C₁ + 40) * t ^ 3 * logScale X := by linarith

/-! ## Group 6: residue-class decomposition of the main term -/

theorem G6_rationalPhase_periodic {q : ℕ} (hq : 0 < q) (k t a : ℕ) :
    rationalPhase (k + q * t) q a = rationalPhase k q a := by
  unfold rationalPhase
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have h : -2 * (Real.pi : ℂ) * I * ((k + q * t : ℕ) : ℂ) * (a : ℂ) / q =
      -2 * (Real.pi : ℂ) * I * (k : ℂ) * (a : ℂ) / q +
        ((-((t * a : ℕ) : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I) := by
    push_cast
    field_simp
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem G6_ramanujanC_periodic {q : ℕ} (hq : 0 < q) (k t : ℕ) :
    ramanujanC q (k + q * t) = ramanujanC q k := by
  unfold ramanujanC
  exact sum_congr rfl (fun a _ => G6_rationalPhase_periodic hq k t a)

theorem class_decomposition (Q A n : ℕ) (w : ℕ → ℝ) :
    ∑ m ∈ Ioo A n, ((vonMangoldt m * w m : ℝ) : ℂ) * ramModel Q (n - m) =
      ∑ q ∈ Icc 1 Q, ((moebius q : ℤ) : ℂ) / (q.totient : ℂ) *
        ∑ b ∈ range q, ramanujanC q (n - b) *
          ((∑ m ∈ (Ioo A n).filter (fun m => m % q = b), vonMangoldt m * w m : ℝ) : ℂ) := by
  simp only [ramModel, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro q hq
  have hq0 : 0 < q := (mem_Icc.mp hq).1
  rw [← Finset.sum_fiberwise_of_maps_to (s := Ioo A n) (t := range q) (g := fun m => m % q)
    (fun m _ => mem_range.mpr (Nat.mod_lt m hq0))]
  apply sum_congr rfl
  intro b _
  rw [Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro m hm
  obtain ⟨hmI, hmb⟩ := mem_filter.mp hm
  have hmn : m < n := (mem_Ioo.mp hmI).2
  have hbm : b ≤ m := hmb ▸ Nat.mod_le m q
  have key : ramanujanC q (n - m) = ramanujanC q (n - b) := by
    have hdec : n - b = (n - m) + q * (m / q) := by
      have := Nat.mod_add_div m q
      omega
    rw [hdec, G6_ramanujanC_periodic hq0]
  rw [key]
  ring

theorem G6_conj_phase (n q a : ℕ) :
    (starRingEnd ℂ) (rationalPhase n q a) =
      Complex.exp (2 * (Real.pi : ℂ) * I * (n : ℂ) * (a : ℂ) / q) := by
  unfold rationalPhase
  rw [← Complex.exp_conj]
  simp only [map_div₀, map_mul, map_neg, map_ofNat, map_natCast, Complex.conj_I,
    Complex.conj_ofReal]
  congr 1
  ring

theorem G6_phase_sub {n q a b : ℕ} (hbn : b ≤ n) :
    rationalPhase (n - b) q a =
      rationalPhase n q a * (starRingEnd ℂ) (rationalPhase a q b) := by
  rw [G6_conj_phase]
  unfold rationalPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast [Nat.cast_sub hbn]
  ring

theorem ramanujan_class_sum {q n : ℕ} (hq : 0 < q) (hqn : q ≤ n) :
    ∑ b ∈ (range q).filter (fun b => b.Coprime q), ramanujanC q (n - b) =
      ((moebius q : ℤ) : ℂ) * ramanujanC q n := by
  unfold ramanujanC
  have h1 : ∀ b ∈ (range q).filter (fun b => b.Coprime q),
      ∑ a ∈ (range q).filter (fun a => a.Coprime q), rationalPhase (n - b) q a =
        ∑ a ∈ (range q).filter (fun a => a.Coprime q),
          rationalPhase n q a * (starRingEnd ℂ) (rationalPhase a q b) := by
    intro b hb
    have hbq : b < q := mem_range.mp (mem_filter.mp hb).1
    exact sum_congr rfl (fun a _ => G6_phase_sub (by omega))
  rw [sum_congr rfl h1, sum_comm, mul_sum]
  apply sum_congr rfl
  intro a ha
  rw [← mul_sum, ← map_sum, coprime_ramanujan_eq_moebius hq (mem_filter.mp ha).2,
    map_intCast, mul_comm]

/-! ## Group 7: GRH in progressions with a monotone weight -/

theorem G7_abel_aux (a w : ℕ → ℝ) {A B : ℕ} {E : ℝ}
    (hpartial : ∀ x, A ≤ x → x ≤ B → |∑ m ∈ Ioc A x, a m| ≤ E)
    (hmono : ∀ m₁ m₂, A < m₁ → m₁ ≤ m₂ → m₂ ≤ B → w m₁ ≤ w m₂) :
    ∀ k, A + 1 ≤ k → k ≤ B →
      |∑ m ∈ Ioc A k, a m * w m - (∑ m ∈ Ioc A k, a m) * w k| ≤ E * (w k - w (A + 1)) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro _
    rw [Finset.sum_Ioc_succ_top le_rfl, Finset.sum_Ioc_succ_top le_rfl, Finset.Ioc_self,
      Finset.sum_empty, Finset.sum_empty]
    simp
  | succ k hk ih =>
    intro hkB
    have ih' := ih (by omega)
    have hS := hpartial k (by omega) (by omega)
    have hd : 0 ≤ w (k + 1) - w k :=
      sub_nonneg.mpr (hmono k (k + 1) (by omega) (by omega) hkB)
    rw [Finset.sum_Ioc_succ_top (by omega), Finset.sum_Ioc_succ_top (by omega)]
    have heq : ∑ m ∈ Ioc A k, a m * w m + a (k + 1) * w (k + 1) -
        (∑ m ∈ Ioc A k, a m + a (k + 1)) * w (k + 1) =
        (∑ m ∈ Ioc A k, a m * w m - (∑ m ∈ Ioc A k, a m) * w k) -
          (∑ m ∈ Ioc A k, a m) * (w (k + 1) - w k) := by ring
    rw [heq]
    have h2 : |(∑ m ∈ Ioc A k, a m) * (w (k + 1) - w k)| ≤ E * (w (k + 1) - w k) := by
      rw [abs_mul, abs_of_nonneg hd]
      exact mul_le_mul_of_nonneg_right hS hd
    calc _ ≤ |∑ m ∈ Ioc A k, a m * w m - (∑ m ∈ Ioc A k, a m) * w k| +
          |(∑ m ∈ Ioc A k, a m) * (w (k + 1) - w k)| := abs_sub _ _
      _ ≤ E * (w k - w (A + 1)) + E * (w (k + 1) - w k) := add_le_add ih' h2
      _ = E * (w (k + 1) - w (A + 1)) := by ring

theorem abel_monotone_bound (a w : ℕ → ℝ) {A B : ℕ} (hAB : A ≤ B) {E : ℝ}
    (hpartial : ∀ x, A ≤ x → x ≤ B → |∑ m ∈ Ioc A x, a m| ≤ E)
    (hmono : ∀ m₁ m₂, A < m₁ → m₁ ≤ m₂ → m₂ ≤ B → w m₁ ≤ w m₂)
    (h0 : ∀ m, A < m → m ≤ B → 0 ≤ w m) (h1 : ∀ m, A < m → m ≤ B → w m ≤ 1) :
    |∑ m ∈ Ioc A B, a m * w m| ≤ 2 * E := by
  have hE : 0 ≤ E := le_trans (abs_nonneg _) (hpartial A le_rfl hAB)
  rcases Nat.eq_or_lt_of_le hAB with h | h
  · subst h
    simp only [Finset.Ioc_self, Finset.sum_empty, abs_zero]
    linarith
  · have hk := G7_abel_aux a w hpartial hmono B (by omega) le_rfl
    have hS := hpartial B hAB le_rfl
    have hw0 := h0 (A + 1) (by omega) (by omega)
    have hwB1 := h1 B h le_rfl
    have hwB0 := h0 B h le_rfl
    have h2 : |(∑ m ∈ Ioc A B, a m) * w B| ≤ E := by
      rw [abs_mul, abs_of_nonneg hwB0]
      calc _ ≤ E * w B := mul_le_mul_of_nonneg_right hS hwB0
        _ ≤ E * 1 := mul_le_mul_of_nonneg_left hwB1 hE
        _ = E := mul_one E
    have h3 : E * (w B - w (A + 1)) ≤ E := mul_le_of_le_one_right hE (by linarith)
    calc |∑ m ∈ Ioc A B, a m * w m|
        = |(∑ m ∈ Ioc A B, a m * w m - (∑ m ∈ Ioc A B, a m) * w B) +
            (∑ m ∈ Ioc A B, a m) * w B| := by rw [sub_add_cancel]
      _ ≤ |∑ m ∈ Ioc A B, a m * w m - (∑ m ∈ Ioc A B, a m) * w B| +
            |(∑ m ∈ Ioc A B, a m) * w B| := abs_add_le _ _
      _ ≤ 2 * E := by linarith

theorem progression_partial_bound
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q b x N : ℕ), 0 < q → b < q → b.Coprime q → x ≤ N → 2 ≤ N →
      |∑ m ∈ (range (x + 1)).filter (fun m => m % q = b), vonMangoldt m -
          (x : ℝ) / (q.totient : ℝ)| ≤
        C * Real.sqrt N * (Real.log (2 * q * N)) ^ 2 + 1 := by
  obtain ⟨C, hC, hb⟩ := Conjectures.Goldbach.GrhProgressionError hGRH
  refine ⟨C, hC, ?_⟩
  intro q b x N hq hbq hcop hxN hN
  have hφ : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hlogN : 0 ≤ Real.log (2 * q * N) := Real.log_nonneg (by nlinarith)
  have hmain : 0 ≤ C * Real.sqrt N * (Real.log (2 * q * N)) ^ 2 :=
    mul_nonneg (mul_nonneg hC.le (Real.sqrt_nonneg _)) (sq_nonneg _)
  by_cases hx : 2 ≤ x
  · have h := hb q b x hq hcop hx
    rw [Nat.mod_eq_of_lt hbq] at h
    have hxr : (2 : ℝ) ≤ x := by exact_mod_cast hx
    have hxNr : (x : ℝ) ≤ N := by exact_mod_cast hxN
    have h1 : Real.sqrt x ≤ Real.sqrt N := Real.sqrt_le_sqrt hxNr
    have h2 : Real.log (2 * q * x) ≤ Real.log (2 * q * N) :=
      Real.log_le_log (by positivity) (by gcongr)
    have h3 : 0 ≤ Real.log (2 * q * x) := Real.log_nonneg (by nlinarith)
    have h4 : (Real.log (2 * q * x)) ^ 2 ≤ (Real.log (2 * q * N)) ^ 2 :=
      pow_le_pow_left₀ h3 h2 2
    have h5 : C * Real.sqrt x * (Real.log (2 * q * x)) ^ 2 ≤
        C * Real.sqrt N * (Real.log (2 * q * N)) ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 hC.le) h4 (sq_nonneg _)
        (mul_nonneg hC.le (Real.sqrt_nonneg _))
    linarith
  · have hsum : ∑ m ∈ (range (x + 1)).filter (fun m => m % q = b), vonMangoldt m = 0 := by
      apply Finset.sum_eq_zero
      intro m hm
      have : m < 2 := by
        simp only [Finset.mem_filter, Finset.mem_range] at hm
        omega
      interval_cases m <;> simp
    rw [hsum]
    have hx1 : (x : ℝ) ≤ 1 := by exact_mod_cast (by omega : x ≤ 1)
    have hfin : |(0 : ℝ) - x / q.totient| ≤ 1 := by
      rw [zero_sub, abs_neg, abs_of_nonneg (by positivity), div_le_one (by linarith)]
      linarith
    linarith

theorem class_weighted_error
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q b A B N : ℕ) (w : ℕ → ℝ), 0 < q → b < q → b.Coprime q →
      A ≤ B → B ≤ N → 2 ≤ N →
      (∀ m₁ m₂, A < m₁ → m₁ ≤ m₂ → m₂ ≤ B → w m₁ ≤ w m₂) →
      (∀ m, A < m → m ≤ B → 0 ≤ w m) → (∀ m, A < m → m ≤ B → w m ≤ 1) →
      |∑ m ∈ (Ioc A B).filter (fun m => m % q = b), vonMangoldt m * w m -
          (1 / (q.totient : ℝ)) * ∑ m ∈ Ioc A B, w m| ≤
        C * Real.sqrt N * (Real.log (2 * q * N)) ^ 2 + 4 := by
  obtain ⟨C0, hC0, hP⟩ := progression_partial_bound hGRH
  refine ⟨4 * C0, by positivity, ?_⟩
  intro q b A B N w hq hbq hcop hAB hBN hN hmono h0 h1
  set L := C0 * Real.sqrt N * (Real.log (2 * q * N)) ^ 2 + 1 with hL
  set f : ℕ → ℝ := fun m => if m % q = b then vonMangoldt m else 0 with hf
  set a : ℕ → ℝ := fun m => f m - 1 / (q.totient : ℝ) with ha
  have hsplit : ∀ x, A ≤ x →
      ∑ m ∈ range (x + 1), f m = ∑ m ∈ range (A + 1), f m + ∑ m ∈ Ioc A x, f m := by
    intro x hx
    induction x, hx using Nat.le_induction with
    | base => rw [Finset.Ioc_self, Finset.sum_empty, add_zero]
    | succ k hk ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_Ioc_succ_top hk]
      ring
  have hfilt : ∀ x, ∑ m ∈ (range (x + 1)).filter (fun m => m % q = b), vonMangoldt m =
      ∑ m ∈ range (x + 1), f m := by
    intro x
    rw [Finset.sum_filter]
  have hpart : ∀ x, A ≤ x → x ≤ B → |∑ m ∈ Ioc A x, a m| ≤ 2 * L := by
    intro x hAx hxB
    have hx := hP q b x N hq hbq hcop (le_trans hxB hBN) hN
    have hA := hP q b A N hq hbq hcop (le_trans hAB hBN) hN
    rw [hfilt] at hx hA
    have hsum : ∑ m ∈ Ioc A x, a m =
        (∑ m ∈ range (x + 1), f m - (x : ℝ) / q.totient) -
          (∑ m ∈ range (A + 1), f m - (A : ℝ) / q.totient) := by
      rw [hsplit x hAx, ha]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
      rw [Nat.cast_sub hAx]
      ring
    rw [hsum]
    calc _ ≤ |∑ m ∈ range (x + 1), f m - (x : ℝ) / q.totient| +
          |∑ m ∈ range (A + 1), f m - (A : ℝ) / q.totient| := abs_sub _ _
      _ ≤ L + L := add_le_add hx hA
      _ = 2 * L := by ring
  have habel := abel_monotone_bound a w hAB hpart hmono h0 h1
  have hlhs : ∑ m ∈ (Ioc A B).filter (fun m => m % q = b), vonMangoldt m * w m -
      (1 / (q.totient : ℝ)) * ∑ m ∈ Ioc A B, w m = ∑ m ∈ Ioc A B, a m * w m := by
    rw [ha, hf]
    simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_filter, ite_mul,
      zero_mul]
  rw [hlhs]
  calc _ ≤ 2 * (2 * L) := habel
    _ = 4 * C0 * Real.sqrt N * (Real.log (2 * q * N)) ^ 2 + 4 := by rw [hL]; ring

theorem noncoprime_class_mass {q A n N : ℕ} (w : ℕ → ℝ) (hq : 0 < q) (hnN : n ≤ N)
    (hN : 2 ≤ N) (h0 : ∀ m, 0 ≤ w m) (h1 : ∀ m, m < n → w m ≤ 1) :
    ∑ b ∈ (range q).filter (fun b => ¬ b.Coprime q),
        ∑ m ∈ (Ioo A n).filter (fun m => m % q = b), vonMangoldt m * w m ≤
      (Real.log q / Real.log 2) * Real.log N := by
  have hcop_iff : ∀ m, (m % q).Coprime q ↔ m.Coprime q := by
    intro m
    unfold Nat.Coprime
    rw [Nat.gcd_comm m q, Nat.gcd_rec q m]
  have hfib := Finset.sum_fiberwise_eq_sum_filter (Ioo A n)
    ((range q).filter (fun b => ¬ b.Coprime q)) (fun m => m % q)
    (fun m => vonMangoldt m * w m)
  rw [hfib]
  have hlogs := GoldbachDensityProgression.sum_vonMangoldt_not_coprime_le_logs q N hq
    (by omega)
  calc _ ≤ ∑ m ∈ (Ioo A n).filter (fun m => m % q ∈ (range q).filter (fun b => ¬ b.Coprime q)),
        vonMangoldt m := by
        apply Finset.sum_le_sum
        intro m hm
        have hmn : m < n := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hm).1).2
        exact mul_le_of_le_one_right vonMangoldt_nonneg (h1 m hmn)
    _ ≤ ∑ m ∈ (range (N + 1)).filter (fun m => ¬ m.Coprime q), vonMangoldt m := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro m hm
          simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_range] at hm ⊢
          refine ⟨by omega, ?_⟩
          rw [← hcop_iff]
          exact hm.2.2
        · intro m _ _
          exact vonMangoldt_nonneg
    _ ≤ (Real.log q / Real.log 2) * Real.log N := hlogs

/-! ## Group 8: absolute bounds for Ramanujan sums -/

theorem G8_prod_filter_dvd_gcd {q : ℕ} (hq : Squarefree q) (k : ℕ) :
    (∏ p ∈ q.primeFactors.filter (fun p => p ∣ k), p) ≤ Nat.gcd k q := by
  have hq0 : q ≠ 0 := hq.ne_zero
  apply Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hq0))
  apply Nat.dvd_gcd
  · apply Finset.prod_primes_dvd
    · intro p hp
      exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).prime
    · intro p hp
      exact (Finset.mem_filter.mp hp).2
  · conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hq]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)

theorem ramanujanC_norm_le_gcd {q : ℕ} (hq : Squarefree q) (k : ℕ) :
    ‖ramanujanC q k‖ ≤ (Nat.gcd k q : ℝ) := by
  have h := squarefree_ramanujan_sum q.primeFactors
    (fun p hp => Nat.prime_of_mem_primeFactors hp) k
  rw [Nat.prod_primeFactors_of_squarefree hq] at h
  unfold ramanujanC
  rw [h, norm_prod]
  calc ∏ p ∈ q.primeFactors, ‖(if p ∣ k then (p : ℂ) else 0) - 1‖
      ≤ ∏ p ∈ q.primeFactors, (if p ∣ k then (p : ℝ) else 1) := by
        apply Finset.prod_le_prod₀
        · intro p _; exact norm_nonneg _
        · intro p hp
          have hp1 : (1 : ℝ) ≤ p := by
            exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
          split_ifs with hpk
          · rw [show (p : ℂ) - 1 = ((p - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg (by linarith)]
            linarith
          · simp
    _ = ∏ p ∈ q.primeFactors.filter (fun p => p ∣ k), (p : ℝ) := by
        rw [Finset.prod_filter]
    _ = ((∏ p ∈ q.primeFactors.filter (fun p => p ∣ k), p : ℕ) : ℝ) := by
        push_cast; rfl
    _ ≤ (Nat.gcd k q : ℝ) := by exact_mod_cast G8_prod_filter_dvd_gcd hq k

theorem G8_mod_inv {q n x : ℕ} (hx : x < q) (hqn : q ≤ n) :
    (n - (n - x) % q) % q = x := by
  have h := Nat.div_add_mod (n - x) q
  have h2 : n - (n - x) % q = x + q * ((n - x) / q) := by
    generalize (n - x) % q = r at h ⊢
    generalize q * ((n - x) / q) = m at h ⊢
    omega
  rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

theorem G8_sum_gcd_shift {q n : ℕ} (hqn : q ≤ n) :
    ∑ b ∈ range q, Nat.gcd (n - b) q = ∑ j ∈ range q, Nat.gcd q j := by
  apply Finset.sum_nbij' (fun b => (n - b) % q) (fun j => (n - j) % q)
  · intro b hb
    simp only [mem_range] at hb ⊢
    exact Nat.mod_lt _ (by omega)
  · intro b hb
    simp only [mem_range] at hb ⊢
    exact Nat.mod_lt _ (by omega)
  · intro b hb
    simp only [mem_range] at hb
    exact G8_mod_inv hb hqn
  · intro b hb
    simp only [mem_range] at hb
    exact G8_mod_inv hb hqn
  · intro b _
    rw [Nat.gcd_comm q, ← Nat.gcd_rec, Nat.gcd_comm]

theorem G8_sum_gcd_range (q : ℕ) :
    ∑ j ∈ range q, Nat.gcd q j ≤ q * q.divisors.card := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  rw [← Finset.sum_fiberwise_of_maps_to (s := range q) (t := q.divisors)
    (g := fun j => Nat.gcd q j)]
  · rw [Finset.card_eq_sum_ones, Finset.mul_sum, mul_one]
    apply Finset.sum_le_sum
    intro d hd
    have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
    rw [Finset.sum_congr rfl (fun j hj => (Finset.mem_filter.mp hj).2), Finset.sum_const,
      smul_eq_mul, ← Nat.totient_div_of_dvd hdq]
    calc (q / d).totient * d ≤ (q / d) * d := Nat.mul_le_mul_right _ (Nat.totient_le _)
      _ = q := Nat.div_mul_cancel hdq
  · intro j _
    exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, hq.ne'⟩

theorem sum_gcd_le {q n : ℕ} (hqn : q ≤ n) :
    ∑ b ∈ range q, (Nat.gcd (n - b) q : ℝ) ≤ q * (q.divisors.card : ℝ) := by
  have h := G8_sum_gcd_shift hqn ▸ G8_sum_gcd_range q
  exact_mod_cast h
theorem G8_card_divisors_eq {Q q : ℕ} (hq : q ∈ Icc 1 Q) :
    q.divisors.card = ((Icc 1 Q).filter (fun d => d ∣ q)).card := by
  congr 1
  ext d
  simp only [Nat.mem_divisors, mem_filter, mem_Icc] at hq ⊢
  constructor
  · rintro ⟨hd, _⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans hq.2⟩, hd⟩
  · rintro ⟨_, hd⟩
    exact ⟨hd, by omega⟩

theorem G8_sum_card_divisors_nat (Q : ℕ) :
    ∑ q ∈ Icc 1 Q, q.divisors.card = ∑ d ∈ Icc 1 Q, Q / d := by
  rw [Finset.sum_congr rfl (fun q hq => G8_card_divisors_eq hq)]
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.card_filter]
  have hI : Icc 1 Q = Ioc 0 Q := by
    ext x
    simp only [mem_Icc, mem_Ioc]
    omega
  rw [hI, Nat.Ioc_filter_dvd_card_eq_div]

theorem sum_card_divisors_le (Q : ℕ) :
    ∑ q ∈ Icc 1 Q, (q.divisors.card : ℝ) ≤ Q * (1 + Real.log Q) := by
  have h1 : ∑ q ∈ Icc 1 Q, (q.divisors.card : ℝ) = ∑ d ∈ Icc 1 Q, ((Q / d : ℕ) : ℝ) := by
    rw [← Nat.cast_sum, ← Nat.cast_sum, G8_sum_card_divisors_nat]
  have hH : ∑ d ∈ Icc 1 Q, ((d : ℝ))⁻¹ ≤ 1 + Real.log Q := by
    have := harmonic_le_one_add_log Q
    rw [harmonic_eq_sum_Icc] at this
    push_cast at this
    exact this
  rw [h1]
  calc ∑ d ∈ Icc 1 Q, ((Q / d : ℕ) : ℝ) ≤ ∑ d ∈ Icc 1 Q, (Q : ℝ) * (d : ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro d _
        rw [← div_eq_mul_inv]
        exact Nat.cast_div_le
    _ = Q * ∑ d ∈ Icc 1 Q, ((d : ℝ))⁻¹ := by rw [Finset.mul_sum]
    _ ≤ Q * (1 + Real.log Q) := mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _)

theorem G8_log_ratio {q Q : ℕ} (hq : 1 ≤ q) (hqQ : q ≤ Q) :
    1 + Real.log q / Real.log 2 ≤ 2 * (1 + Real.log Q) := by
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlq : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  have hlqQ : Real.log q ≤ Real.log Q :=
    Real.log_le_log (by exact_mod_cast hq) (by exact_mod_cast hqQ)
  have : Real.log q / Real.log 2 ≤ 2 * Real.log q := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

theorem G8_term_le {Q n q : ℕ} (hQn : Q ≤ n) (hq : q ∈ Icc 1 Q) :
    ‖((moebius q : ℤ) : ℂ) / (q.totient : ℂ)‖ * ∑ b ∈ range q, ‖ramanujanC q (n - b)‖ ≤
      2 * (1 + Real.log Q) * (q.divisors.card : ℝ) := by
  rw [mem_Icc] at hq
  have hQ1 : (0 : ℝ) ≤ 1 + Real.log Q := by
    have := Real.log_natCast_nonneg Q; linarith
  by_cases hsq : Squarefree q
  · have hphi : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hnorm : ‖((moebius q : ℤ) : ℂ) / (q.totient : ℂ)‖ ≤ 1 / (q.totient : ℝ) := by
      rw [norm_div, Complex.norm_intCast, Complex.norm_natCast]
      apply div_le_div_of_nonneg_right _ hphi.le
      exact_mod_cast abs_moebius_le_one
    have hinner : ∑ b ∈ range q, ‖ramanujanC q (n - b)‖ ≤ q * (q.divisors.card : ℝ) :=
      (Finset.sum_le_sum (fun b _ => ramanujanC_norm_le_gcd hsq (n - b))).trans
        (sum_gcd_le (hq.2.trans hQn))
    have hratio :=
      Conjectures.Goldbach.DeepThreeQuartersFromFareyError_aux.totient_ratio_le q hq.1
    calc _ ≤ 1 / (q.totient : ℝ) * (q * (q.divisors.card : ℝ)) :=
          mul_le_mul hnorm hinner (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
      _ = (q / (q.totient : ℝ)) * (q.divisors.card : ℝ) := by ring
      _ ≤ (1 + Real.log q / Real.log 2) * (q.divisors.card : ℝ) :=
          mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _)
      _ ≤ 2 * (1 + Real.log Q) * (q.divisors.card : ℝ) :=
          mul_le_mul_of_nonneg_right (G8_log_ratio hq.1 hq.2) (Nat.cast_nonneg _)
  · rw [moebius_eq_zero_of_not_squarefree hsq]
    simp only [Int.cast_zero, zero_div, norm_zero, zero_mul]
    exact mul_nonneg (mul_nonneg (by norm_num) hQ1) (Nat.cast_nonneg _)

theorem ramanujan_abs_class_total {Q n : ℕ} (hQn : Q ≤ n) :
    ∑ q ∈ Icc 1 Q, ‖((moebius q : ℤ) : ℂ) / (q.totient : ℂ)‖ *
        ∑ b ∈ range q, ‖ramanujanC q (n - b)‖ ≤
      2 * Q * (1 + Real.log Q) ^ 2 := by
  have hQ1 : (0 : ℝ) ≤ 1 + Real.log Q := by
    have := Real.log_natCast_nonneg Q; linarith
  calc _ ≤ ∑ q ∈ Icc 1 Q, 2 * (1 + Real.log Q) * (q.divisors.card : ℝ) :=
        Finset.sum_le_sum (fun q hq => G8_term_le hQn hq)
    _ = 2 * (1 + Real.log Q) * ∑ q ∈ Icc 1 Q, (q.divisors.card : ℝ) := by rw [Finset.mul_sum]
    _ ≤ 2 * (1 + Real.log Q) * (Q * (1 + Real.log Q)) :=
        mul_le_mul_of_nonneg_left (sum_card_divisors_le Q) (mul_nonneg (by norm_num) hQ1)
    _ = 2 * Q * (1 + Real.log Q) ^ 2 := by ring

/-! ## Group 9: the truncated singular series and the damped window mass -/

theorem G9_totient_prod (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p).totient = ∏ p ∈ s, (p - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs' : ∀ p ∈ s, p.Prime := fun p hp => hs p (mem_insert_of_mem hp)
    have hpa : a.Prime := hs a (mem_insert_self _ _)
    have hcop : a.Coprime (∏ p ∈ s, p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      exact (Nat.coprime_primes hpa (hs' p hp)).mpr (fun e => ha (e ▸ hp))
    rw [prod_insert ha, prod_insert ha, Nat.totient_mul hcop, Nat.totient_prime hpa, ih hs']

theorem G9_moebius_prod (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    moebius (∏ p ∈ s, p) = (-1 : ℤ) ^ s.card := by
  rw [isMultiplicative_moebius.map_prod_of_prime s hs, ← prod_const]
  exact prod_congr rfl (fun p hp => moebius_apply_prime (hs p hp))

theorem G9_term (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (n : ℕ) :
    ((moebius (∏ p ∈ s, p) : ℤ) : ℂ) / ((∏ p ∈ s, p).totient : ℂ) *
        (((moebius (∏ p ∈ s, p) : ℤ) : ℂ) * ramanujanC (∏ p ∈ s, p) n /
          ((∏ p ∈ s, p).totient : ℂ)) =
      ((localProduct n s : ℝ) : ℂ) := by
  have hR : ramanujanC (∏ p ∈ s, p) n = ∏ p ∈ s, ((if p ∣ n then (p : ℂ) else 0) - 1) := by
    unfold ramanujanC
    rw [← squarefree_ramanujan_sum s hs n]
  have hφ : (((∏ p ∈ s, p).totient : ℕ) : ℂ) = ∏ p ∈ s, ((p : ℂ) - 1) := by
    rw [G9_totient_prod s hs, Nat.cast_prod]
    refine prod_congr rfl (fun p hp => ?_)
    rw [Nat.cast_sub (hs p hp).one_le, Nat.cast_one]
  have hμ : ((moebius (∏ p ∈ s, p) : ℤ) : ℂ) * ((moebius (∏ p ∈ s, p) : ℤ) : ℂ) = 1 := by
    rw [G9_moebius_prod s hs, ← Int.cast_mul, ← mul_pow]
    norm_num
  have hne : ∀ p ∈ s, ((p : ℂ) - 1) ≠ 0 := by
    intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hs p hp).two_le
    intro h
    have h' : ((p : ℝ) : ℂ) - 1 = 0 := by simpa using h
    have h'' : (p : ℝ) - 1 = 0 := by exact_mod_cast h'
    linarith
  have hφne : ∏ p ∈ s, ((p : ℂ) - 1) ≠ 0 := prod_ne_zero_iff.mpr hne
  have hL : ((moebius (∏ p ∈ s, p) : ℤ) : ℂ) / ((∏ p ∈ s, p).totient : ℂ) *
        (((moebius (∏ p ∈ s, p) : ℤ) : ℂ) * ramanujanC (∏ p ∈ s, p) n /
          ((∏ p ∈ s, p).totient : ℂ)) =
      ramanujanC (∏ p ∈ s, p) n / (((∏ p ∈ s, p).totient : ℂ) ^ 2) := by
    rw [hφ]
    field_simp
    linear_combination (ramanujanC (∏ p ∈ s, p) n) * hμ
  rw [hL, hR, hφ, ← prod_pow, ← prod_div_distrib, localProduct, Complex.ofReal_prod]
  refine prod_congr rfl (fun p hp => ?_)
  have hp1 := hne p hp
  unfold localTerm
  split_ifs with hd
  · push_cast
    field_simp
  · push_cast
    ring

theorem ramanujan_singular_eq (n Q : ℕ) :
    ∑ q ∈ Icc 1 Q, ((moebius q : ℤ) : ℂ) / (q.totient : ℂ) *
        (((moebius q : ℤ) : ℂ) * ramanujanC q n / (q.totient : ℂ)) =
      (truncatedSingular n Q : ℂ) := by
  classical
  have hL : ∑ q ∈ Icc 1 Q, ((moebius q : ℤ) : ℂ) / (q.totient : ℂ) *
        (((moebius q : ℤ) : ℂ) * ramanujanC q n / (q.totient : ℂ)) =
      ∑ q ∈ (Icc 1 Q).filter (fun q => moebius q ≠ 0), ((moebius q : ℤ) : ℂ) / (q.totient : ℂ) *
        (((moebius q : ℤ) : ℂ) * ramanujanC q n / (q.totient : ℂ)) := by
    refine (Finset.sum_filter_of_ne ?_).symm
    intro q _ h hμ
    apply h
    rw [hμ]
    simp
  have hR : (truncatedSingular n Q : ℂ) =
      ∑ s ∈ ((primesThrough Q).powerset).filter (fun s => modulusOf s ≤ Q),
        ((localProduct n s : ℝ) : ℂ) := by
    unfold truncatedSingular
    rw [Complex.ofReal_sum, Finset.sum_filter]
    refine sum_congr rfl (fun s _ => ?_)
    split_ifs <;> simp
  rw [hL, hR]
  apply Finset.sum_nbij' Nat.primeFactors modulusOf
  · intro q hq
    simp only [mem_filter, mem_Icc] at hq
    have hsq : Squarefree q := moebius_ne_zero_iff_squarefree.mp hq.2
    simp only [mem_filter, mem_powerset]
    refine ⟨?_, ?_⟩
    · intro p hp
      have hp' := Nat.mem_primeFactors.mp hp
      have hle : p ≤ q := Nat.le_of_dvd (by omega) hp'.2.1
      simp only [primesThrough, mem_filter, mem_range]
      exact ⟨by omega, hp'.1⟩
    · unfold modulusOf
      rw [Nat.prod_primeFactors_of_squarefree hsq]
      exact hq.1.2
  · intro s hs
    simp only [mem_filter, mem_powerset] at hs
    have hprime : ∀ p ∈ s, p.Prime := fun p hp =>
      (mem_filter.mp (hs.1 hp)).2
    simp only [mem_filter, mem_Icc]
    refine ⟨⟨?_, hs.2⟩, ?_⟩
    · exact Nat.one_le_iff_ne_zero.mpr
        (prod_ne_zero_iff.mpr (fun p hp => (hprime p hp).ne_zero))
    · unfold modulusOf
      rw [G9_moebius_prod s hprime]
      exact pow_ne_zero _ (by norm_num)
  · intro q hq
    simp only [mem_filter, mem_Icc] at hq
    exact Nat.prod_primeFactors_of_squarefree (moebius_ne_zero_iff_squarefree.mp hq.2)
  · intro s hs
    simp only [mem_filter, mem_powerset] at hs
    exact Nat.primeFactors_prod (fun p hp => (mem_filter.mp (hs.1 hp)).2)
  · intro q hq
    simp only [mem_filter, mem_Icc] at hq
    have hsq : Squarefree q := moebius_ne_zero_iff_squarefree.mp hq.2
    have hq' : q = ∏ p ∈ q.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hsq).symm
    have h := G9_term q.primeFactors (fun p hp => (Nat.mem_primeFactors.mp hp).1) n
    rw [← hq'] at h
    exact h

theorem truncatedSingular_half :
    ∃ N₀ : ℕ, ∀ N Q n : ℕ, N₀ ≤ N → (N : ℝ) ^ (3 / 16 : ℝ) ≤ Q → 0 < n → n ≤ N →
      Even n → 1 / 2 ≤ truncatedSingular n Q := by
  obtain ⟨C, hC, herr⟩ := truncated_singular_error (by norm_num : (0 : ℝ) < 1 / 32)
  have htop1 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have htop2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 16)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨K1, hK1⟩ := Filter.eventually_atTop.mp (htop1.eventually_ge_atTop (2 * C))
  obtain ⟨K2, hK2⟩ := Filter.eventually_atTop.mp (htop2.eventually_ge_atTop 2)
  refine ⟨max (max K1 K2) 1, ?_⟩
  intro N Q n hN hQ hn hnN heven
  have hK1N : K1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hK2N : K2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have h1N : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast h1N
  have hA : 2 * C ≤ (N : ℝ) ^ (1 / 16 : ℝ) := hK1 N hK1N
  have hB : 2 ≤ (N : ℝ) ^ (3 / 16 : ℝ) := hK2 N hK2N
  have hQ2r : (2 : ℝ) ≤ Q := hB.trans hQ
  have hQ2 : 2 ≤ Q := by exact_mod_cast hQ2r
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hsq : (N : ℝ) ^ (3 / 32 : ℝ) ≤ Real.sqrt Q := by
    rw [Real.sqrt_eq_rpow]
    calc (N : ℝ) ^ (3 / 32 : ℝ) = ((N : ℝ) ^ (3 / 16 : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_mul hN0.le]; norm_num
      _ ≤ (Q : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hQ (by norm_num)
  have hn32 : (n : ℝ) ^ (1 / 32 : ℝ) ≤ (N : ℝ) ^ (1 / 32 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hnN) (by norm_num)
  have hsplit : (N : ℝ) ^ (1 / 16 : ℝ) * (N : ℝ) ^ (1 / 32 : ℝ) = (N : ℝ) ^ (3 / 32 : ℝ) := by
    rw [← Real.rpow_add hN0]; norm_num
  have hsp : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ0
  have hbound : C * (n : ℝ) ^ (1 / 32 : ℝ) / Real.sqrt Q ≤ 1 / 2 := by
    rw [div_le_iff₀ hsp]
    have h := mul_le_mul hA hn32 (by positivity) (by positivity)
    nlinarith
  have hh := (abs_le.mp ((herr n Q hn (by omega)).trans hbound)).2
  have hl := singular_product_lower heven Q hQ2
  have hg : 1 ≤ (Q : ℝ) / ((Q : ℝ) - 1) := (le_div_iff₀ (by linarith)).2 (by linarith)
  linarith

theorem exp_window_sum_lower {A n H : ℕ} (hH : 1 ≤ H) (hA : A + H < n) :
    (H : ℝ) / 3 ≤ ∑ m ∈ Ioo A n, Real.exp (-((n : ℝ) - m) / H) := by
  have hsub : Ico (n - H) n ⊆ Ioo A n := by
    intro m hm
    simp only [mem_Ico, mem_Ioo] at hm ⊢
    omega
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  have he : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
    have h := Real.exp_one_lt_d9
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos 1) (by linarith)
  have hterm : ∀ m ∈ Ico (n - H) n, (1 / 3 : ℝ) ≤ Real.exp (-((n : ℝ) - m) / H) := by
    intro m hm
    rw [mem_Ico] at hm
    have h1 : (n : ℝ) ≤ m + H := by exact_mod_cast (show n ≤ m + H by omega)
    have h2 : -1 ≤ -((n : ℝ) - m) / H := by
      rw [le_div_iff₀ hHr]; linarith
    exact he.trans (Real.exp_le_exp.mpr h2)
  have hcard : n - (n - H) = H := by omega
  calc (H : ℝ) / 3 = ∑ m ∈ Ico (n - H) n, (1 / 3 : ℝ) := by
        rw [sum_const, Nat.card_Ico, hcard, nsmul_eq_mul]; ring
    _ ≤ ∑ m ∈ Ico (n - H) n, Real.exp (-((n : ℝ) - m) / H) := sum_le_sum hterm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => (Real.exp_pos _).le)

/-! ## Group 10a: explicit decomposition of the main term -/

/-- Per-modulus estimate behind `main_term_decomposition`. -/
theorem G10a_per_q {q n : ℕ} (hq : 0 < q) (hqn : q ≤ n) (S : ℕ → ℝ) {G E Bnd : ℝ}
    (hE : 0 ≤ E)
    (hcop : ∀ b ∈ (range q).filter (fun b => b.Coprime q), |S b - G / (q.totient : ℝ)| ≤ E)
    (hS0 : ∀ b, 0 ≤ S b)
    (hnc : ∑ b ∈ (range q).filter (fun b => ¬ b.Coprime q), S b ≤ Bnd) :
    ‖((moebius q : ℤ) : ℂ) / (q.totient : ℂ) * ∑ b ∈ range q, ramanujanC q (n - b) * (S b : ℂ) -
        (G : ℂ) * (((moebius q : ℤ) : ℂ) / (q.totient : ℂ) *
          (((moebius q : ℤ) : ℂ) * ramanujanC q n / (q.totient : ℂ)))‖ ≤
      E * (‖((moebius q : ℤ) : ℂ) / (q.totient : ℂ)‖ *
        ∑ b ∈ range q, ‖ramanujanC q (n - b)‖) + Bnd := by
  set a : ℂ := ((moebius q : ℤ) : ℂ) / (q.totient : ℂ) with ha
  set P := (range q).filter (fun b => b.Coprime q) with hP
  set R := (range q).filter (fun b => ¬ b.Coprime q) with hR
  have hφpos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hsplit : ∑ b ∈ range q, ramanujanC q (n - b) * (S b : ℂ) =
      ∑ b ∈ P, ramanujanC q (n - b) * (S b : ℂ) + ∑ b ∈ R, ramanujanC q (n - b) * (S b : ℂ) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hcopsplit : ∑ b ∈ P, ramanujanC q (n - b) * (S b : ℂ) =
      (∑ b ∈ P, ramanujanC q (n - b)) * ((G / (q.totient : ℝ) : ℝ) : ℂ) +
        ∑ b ∈ P, ramanujanC q (n - b) * ((S b - G / (q.totient : ℝ) : ℝ) : ℂ) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [← mul_add]
    congr 1
    push_cast
    ring
  have hcs : ∑ b ∈ P, ramanujanC q (n - b) = ((moebius q : ℤ) : ℂ) * ramanujanC q n :=
    ramanujan_class_sum hq hqn
  have hkey : a * ∑ b ∈ range q, ramanujanC q (n - b) * (S b : ℂ) -
      (G : ℂ) * (a * (((moebius q : ℤ) : ℂ) * ramanujanC q n / (q.totient : ℂ))) =
      a * ∑ b ∈ P, ramanujanC q (n - b) * ((S b - G / (q.totient : ℝ) : ℝ) : ℂ) +
        a * ∑ b ∈ R, ramanujanC q (n - b) * (S b : ℂ) := by
    rw [hsplit, hcopsplit, hcs]
    have hc : ((G / (q.totient : ℝ) : ℝ) : ℂ) = (G : ℂ) / (q.totient : ℂ) := by
      push_cast; ring
    rw [hc]
    ring
  rw [hkey]
  have hnorm_a : ‖a‖ ≤ 1 / (q.totient : ℝ) := by
    rw [ha, norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (norm_moebius_le q) hφpos.le
  have h1 : ‖a * ∑ b ∈ P, ramanujanC q (n - b) * ((S b - G / (q.totient : ℝ) : ℝ) : ℂ)‖ ≤
      E * (‖a‖ * ∑ b ∈ range q, ‖ramanujanC q (n - b)‖) := by
    rw [norm_mul]
    have hs : ‖∑ b ∈ P, ramanujanC q (n - b) * ((S b - G / (q.totient : ℝ) : ℝ) : ℂ)‖ ≤
        E * ∑ b ∈ range q, ‖ramanujanC q (n - b)‖ := by
      calc ‖∑ b ∈ P, ramanujanC q (n - b) * ((S b - G / (q.totient : ℝ) : ℝ) : ℂ)‖
          ≤ ∑ b ∈ P, ‖ramanujanC q (n - b) * ((S b - G / (q.totient : ℝ) : ℝ) : ℂ)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ b ∈ P, E * ‖ramanujanC q (n - b)‖ := by
            refine Finset.sum_le_sum (fun b hb => ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
            exact mul_le_mul_of_nonneg_right (hcop b hb) (norm_nonneg _)
        _ = E * ∑ b ∈ P, ‖ramanujanC q (n - b)‖ := by rw [Finset.mul_sum]
        _ ≤ E * ∑ b ∈ range q, ‖ramanujanC q (n - b)‖ := by
            refine mul_le_mul_of_nonneg_left ?_ hE
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => norm_nonneg _)
    calc ‖a‖ * ‖∑ b ∈ P, ramanujanC q (n - b) * ((S b - G / (q.totient : ℝ) : ℝ) : ℂ)‖
        ≤ ‖a‖ * (E * ∑ b ∈ range q, ‖ramanujanC q (n - b)‖) :=
          mul_le_mul_of_nonneg_left hs (norm_nonneg _)
      _ = E * (‖a‖ * ∑ b ∈ range q, ‖ramanujanC q (n - b)‖) := by ring
  have h2 : ‖a * ∑ b ∈ R, ramanujanC q (n - b) * (S b : ℂ)‖ ≤ Bnd := by
    rw [norm_mul]
    calc ‖a‖ * ‖∑ b ∈ R, ramanujanC q (n - b) * (S b : ℂ)‖
        ≤ ‖a‖ * ∑ b ∈ R, ‖ramanujanC q (n - b)‖ * S b := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl (fun b _ => ?_)))
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hS0 b)]
      _ = ∑ b ∈ R, (‖a‖ * ‖ramanujanC q (n - b)‖) * S b := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun b _ => by ring)
      _ ≤ ∑ b ∈ R, S b := by
          refine Finset.sum_le_sum (fun b _ => ?_)
          have hc := ramanujanC_norm_le q (n - b)
          have hac : ‖a‖ * ‖ramanujanC q (n - b)‖ ≤ 1 := by
            calc ‖a‖ * ‖ramanujanC q (n - b)‖ ≤ (1 / (q.totient : ℝ)) * (q.totient : ℝ) :=
                  mul_le_mul hnorm_a hc (norm_nonneg _) (by positivity)
              _ = 1 := by field_simp
          calc ‖a‖ * ‖ramanujanC q (n - b)‖ * S b ≤ 1 * S b :=
                mul_le_mul_of_nonneg_right hac (hS0 b)
            _ = S b := one_mul _
      _ ≤ Bnd := hnc
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add h1 h2

theorem main_term_decomposition
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N A n Q : ℕ) (w : ℕ → ℝ), 2 ≤ N → A < n → n ≤ N → Q ≤ n →
      (∀ m, 0 ≤ w m) → (∀ m, m < n → w m ≤ 1) →
      (∀ m₁ m₂, m₁ ≤ m₂ → m₂ < n → w m₁ ≤ w m₂) →
      ‖∑ m ∈ Ioo A n, ((vonMangoldt m * w m : ℝ) : ℂ) * ramModel Q (n - m) -
          (((∑ m ∈ Ioo A n, w m) * truncatedSingular n Q : ℝ) : ℂ)‖ ≤
        (C * Real.sqrt N * (Real.log (2 * Q * N)) ^ 2 + 4) * (2 * Q * (1 + Real.log Q) ^ 2) +
          Q * (Real.log Q / Real.log 2) * Real.log N := by
  obtain ⟨C, hC, hcw⟩ := class_weighted_error hGRH
  refine ⟨C, hC, ?_⟩
  intro N A n Q w hN hAn hnN hQn h0 h1 hmono
  rw [class_decomposition Q A n w]
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hE : 0 ≤ C * Real.sqrt N * (Real.log (2 * Q * N)) ^ 2 + 4 := by positivity
  have hIoc : Ioc A (n - 1) = Ioo A n := by
    ext m
    simp only [mem_Ioc, mem_Ioo]
    omega
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hper : ∀ q ∈ Icc 1 Q,
      ‖((moebius q : ℤ) : ℂ) / (q.totient : ℂ) * ∑ b ∈ range q, ramanujanC q (n - b) *
          ((∑ m ∈ (Ioo A n).filter (fun m => m % q = b), vonMangoldt m * w m : ℝ) : ℂ) -
        ((∑ m ∈ Ioo A n, w m : ℝ) : ℂ) * (((moebius q : ℤ) : ℂ) / (q.totient : ℂ) *
          (((moebius q : ℤ) : ℂ) * ramanujanC q n / (q.totient : ℂ)))‖ ≤
      (C * Real.sqrt N * (Real.log (2 * Q * N)) ^ 2 + 4) *
        (‖((moebius q : ℤ) : ℂ) / (q.totient : ℂ)‖ * ∑ b ∈ range q, ‖ramanujanC q (n - b)‖) +
        (Real.log Q / Real.log 2) * Real.log N := by
    intro q hq
    obtain ⟨hq1, hqQ⟩ := mem_Icc.mp hq
    have hq0 : 0 < q := hq1
    have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    have hQr : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
    refine G10a_per_q hq0 (hqQ.trans hQn)
      (fun b => ∑ m ∈ (Ioo A n).filter (fun m => m % q = b), vonMangoldt m * w m) hE ?_ ?_ ?_
    · intro b hb
      obtain ⟨hbr, hbc⟩ := mem_filter.mp hb
      have hcwb := hcw q b A (n - 1) N w hq0 (mem_range.mp hbr) hbc (by omega) (by omega) hN
        (fun m₁ m₂ _ h₂ h₃ => hmono m₁ m₂ h₂ (by omega))
        (fun m _ _ => h0 m) (fun m _ h => h1 m (by omega))
      rw [hIoc] at hcwb
      have hlog : Real.log (2 * q * N) ^ 2 ≤ Real.log (2 * Q * N) ^ 2 := by
        have hpos : (0 : ℝ) < 2 * q * N := by positivity
        have hl0 : 0 ≤ Real.log (2 * q * N) := Real.log_nonneg (by nlinarith)
        exact pow_le_pow_left₀ hl0 (Real.log_le_log hpos (by gcongr)) 2
      have heq : (∑ m ∈ (Ioo A n).filter (fun m => m % q = b), vonMangoldt m * w m) -
          (∑ m ∈ Ioo A n, w m) / (q.totient : ℝ) =
          (∑ m ∈ (Ioo A n).filter (fun m => m % q = b), vonMangoldt m * w m) -
          1 / (q.totient : ℝ) * ∑ m ∈ Ioo A n, w m := by ring
      show |(∑ m ∈ (Ioo A n).filter (fun m => m % q = b), vonMangoldt m * w m) -
          (∑ m ∈ Ioo A n, w m) / (q.totient : ℝ)| ≤ _
      rw [heq]
      refine hcwb.trans ?_
      have hCs : 0 ≤ C * Real.sqrt N := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hlog hCs]
    · intro b
      exact Finset.sum_nonneg (fun m _ => mul_nonneg vonMangoldt_nonneg (h0 m))
    · refine (noncoprime_class_mass w hq0 hnN hN h0 h1).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ hlogN
      exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hQr) hlog2.le
  have hsing := ramanujan_singular_eq n Q
  have hrw : ((((∑ m ∈ Ioo A n, w m) * truncatedSingular n Q : ℝ)) : ℂ) =
      ∑ q ∈ Icc 1 Q, ((∑ m ∈ Ioo A n, w m : ℝ) : ℂ) *
        (((moebius q : ℤ) : ℂ) / (q.totient : ℂ) *
          (((moebius q : ℤ) : ℂ) * ramanujanC q n / (q.totient : ℂ))) := by
    rw [← Finset.mul_sum, hsing]
    push_cast
    ring
  rw [hrw, ← Finset.sum_sub_distrib]
  have htot := ramanujan_abs_class_total hQn
  have hcard : ((Icc 1 Q).card : ℝ) = Q := by simp
  calc _ ≤ _ := norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum hper
    _ = (C * Real.sqrt N * (Real.log (2 * Q * N)) ^ 2 + 4) *
          ∑ q ∈ Icc 1 Q, ‖((moebius q : ℤ) : ℂ) / (q.totient : ℂ)‖ *
            ∑ b ∈ range q, ‖ramanujanC q (n - b)‖ +
          Q * ((Real.log Q / Real.log 2) * Real.log N) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hcard]
    _ ≤ (C * Real.sqrt N * (Real.log (2 * Q * N)) ^ 2 + 4) * (2 * Q * (1 + Real.log Q) ^ 2) +
          Q * ((Real.log Q / Real.log 2) * Real.log N) := by
        gcongr
    _ = _ := by ring

/-! ## Group 10b: pointwise lower bound for the main term -/

/-- Crude logarithmic simplification of the main-term error. -/
theorem G10b_err_simp {C x q rr : ℝ} (hC : 0 < C) (hx : 3 ≤ x) (hq1 : 1 ≤ q) (hqx : q ≤ x)
    (hq2 : q ≤ 2 * rr) :
    (C * Real.sqrt x * (Real.log (2 * q * x)) ^ 2 + 4) * (2 * q * (1 + Real.log q) ^ 2) +
        q * (Real.log q / Real.log 2) * Real.log x ≤
      rr * ((144 * C + 68) * Real.sqrt x * (Real.log x) ^ 4) := by
  have hL1 : 1 ≤ Real.log x :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
  have hlq0 : 0 ≤ Real.log q := Real.log_nonneg hq1
  have hlqx : Real.log q ≤ Real.log x := Real.log_le_log (by linarith) hqx
  have h2qx : 2 * q * x ≤ x ^ 3 := by
    have h1 : 2 * q ≤ x * x := by nlinarith
    calc 2 * q * x ≤ (x * x) * x := by gcongr
      _ = x ^ 3 := by ring
  have hl2qx : Real.log (2 * q * x) ≤ 3 * Real.log x := by
    calc Real.log (2 * q * x) ≤ Real.log (x ^ 3) := Real.log_le_log (by positivity) h2qx
      _ = 3 * Real.log x := by rw [Real.log_pow]; norm_num
  have hl2qx0 : 0 ≤ Real.log (2 * q * x) := Real.log_nonneg (by nlinarith)
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hratio : Real.log q / Real.log 2 ≤ 2 * Real.log x := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hratio0 : 0 ≤ Real.log q / Real.log 2 := div_nonneg hlq0 (by linarith)
  have hsx : 1 ≤ Real.sqrt x := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  have hrr : 0 ≤ rr := by linarith
  have hq0 : 0 ≤ q := by linarith
  have hone : 1 + Real.log q ≤ 2 * Real.log x := by linarith
  have step1 :
      (C * Real.sqrt x * (Real.log (2 * q * x)) ^ 2 + 4) * (2 * q * (1 + Real.log q) ^ 2) +
          q * (Real.log q / Real.log 2) * Real.log x ≤
        (C * Real.sqrt x * (3 * Real.log x) ^ 2 + 4) * (2 * (2 * rr) * (2 * Real.log x) ^ 2) +
          (2 * rr) * (2 * Real.log x) * Real.log x := by
    have hA : (Real.log (2 * q * x)) ^ 2 ≤ (3 * Real.log x) ^ 2 :=
      pow_le_pow_left₀ hl2qx0 hl2qx 2
    have hB : (1 + Real.log q) ^ 2 ≤ (2 * Real.log x) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hone 2
    have hA' : C * Real.sqrt x * (Real.log (2 * q * x)) ^ 2 + 4 ≤
        C * Real.sqrt x * (3 * Real.log x) ^ 2 + 4 := by
      have : 0 ≤ C * Real.sqrt x := by positivity
      nlinarith
    have hB' : 2 * q * (1 + Real.log q) ^ 2 ≤ 2 * (2 * rr) * (2 * Real.log x) ^ 2 := by
      have h0 : 0 ≤ (1 + Real.log q) ^ 2 := by positivity
      calc 2 * q * (1 + Real.log q) ^ 2 ≤ 2 * (2 * rr) * (1 + Real.log q) ^ 2 := by
            gcongr
        _ ≤ 2 * (2 * rr) * (2 * Real.log x) ^ 2 := by gcongr
    have hC' : q * (Real.log q / Real.log 2) * Real.log x ≤
        (2 * rr) * (2 * Real.log x) * Real.log x := by
      have hLx0 : 0 ≤ Real.log x := by linarith
      calc q * (Real.log q / Real.log 2) * Real.log x ≤
          (2 * rr) * (Real.log q / Real.log 2) * Real.log x := by gcongr
        _ ≤ (2 * rr) * (2 * Real.log x) * Real.log x := by gcongr
    have hP0 : 0 ≤ C * Real.sqrt x * (Real.log (2 * q * x)) ^ 2 + 4 := by positivity
    have hQ0 : 0 ≤ 2 * (2 * rr) * (2 * Real.log x) ^ 2 := by positivity
    have := mul_le_mul hA' hB' (by positivity) (le_trans hP0 hA')
    linarith
  have hL2 : (Real.log x) ^ 2 ≤ Real.sqrt x * (Real.log x) ^ 4 := by
    have h1 : (Real.log x) ^ 2 ≤ (Real.log x) ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
    have h2 : (Real.log x) ^ 4 ≤ Real.sqrt x * (Real.log x) ^ 4 := by
      have : 0 ≤ (Real.log x) ^ 4 := by positivity
      nlinarith
    linarith
  calc _ ≤ (C * Real.sqrt x * (3 * Real.log x) ^ 2 + 4) * (2 * (2 * rr) * (2 * Real.log x) ^ 2) +
          (2 * rr) * (2 * Real.log x) * Real.log x := step1
    _ = rr * (144 * C * Real.sqrt x * (Real.log x) ^ 4 + 68 * (Real.log x) ^ 2) := by ring
    _ ≤ rr * (144 * C * Real.sqrt x * (Real.log x) ^ 4 + 68 * (Real.sqrt x * (Real.log x) ^ 4)) := by
        gcongr
    _ = rr * ((144 * C + 68) * Real.sqrt x * (Real.log x) ^ 4) := by ring

/-- The final polynomial comparison `r · K √x L⁴ ≤ r⁴ / 24`. -/
theorem G10b_final {K L sx r τ : ℝ} (hK : 0 ≤ K) (hτ1 : 1 ≤ τ) (hτK : 24 * K * 128 ^ 4 ≤ τ)
    (hL0 : 0 ≤ L) (hL : L ≤ 128 * τ) (hsx : sx = τ ^ 64) (hr : τ ^ 24 ≤ r) :
    r * (K * sx * L ^ 4) ≤ r ^ 4 / 24 := by
  have hτ0 : 0 ≤ τ := by linarith
  have hr0 : 0 ≤ r := le_trans (by positivity) hr
  have h1 : K * sx * L ^ 4 ≤ K * τ ^ 64 * (128 * τ) ^ 4 := by
    rw [hsx]
    gcongr
  have h4 : τ ≤ τ ^ 4 := le_self_pow₀ hτ1 (by norm_num)
  have h2 : 24 * (K * τ ^ 64 * (128 * τ) ^ 4) ≤ τ ^ 72 := by
    calc 24 * (K * τ ^ 64 * (128 * τ) ^ 4) = (24 * K * 128 ^ 4) * τ ^ 68 := by ring
      _ ≤ τ ^ 4 * τ ^ 68 := by gcongr; linarith
      _ = τ ^ 72 := by ring
  have h3 : τ ^ 72 ≤ r ^ 3 := by
    calc τ ^ 72 = (τ ^ 24) ^ 3 := by ring
      _ ≤ r ^ 3 := by gcongr
  calc r * (K * sx * L ^ 4) ≤ r * (r ^ 3 / 24) := by
        gcongr
        linarith
    _ = r ^ 4 / 24 := by ring

theorem main_term_lower
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2) :
    ∃ N₀ : ℕ, ∀ N H n Q : ℕ, N₀ ≤ N → N ^ 3 ≤ H ^ 4 → 4 * H < N →
      (H : ℝ) ^ (1 / 4 : ℝ) ≤ Q → (Q : ℝ) ≤ (H : ℝ) ^ (1 / 4 : ℝ) + 1 →
      N - H < n → n ≤ N → Even n →
      (H : ℝ) / 8 ≤
        (∑ m ∈ Ioo (N - 2 * H) n, (vonMangoldt m : ℂ) * modelWeight (H : ℝ) Q (n - m)).re := by
  obtain ⟨C, hC, hdec⟩ := main_term_decomposition hGRH
  obtain ⟨N₁, hsing⟩ := truncatedSingular_half
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 144 * C + 68 := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hKdef]; positivity
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = max 1 (24 * K * 128 ^ 4) := ⟨_, rfl⟩
  refine ⟨max (max N₁ 3) ⌈T ^ 128⌉₊, ?_⟩
  intro N H n Q hN hpow h4H hQlo hQhi hnlo hnhi heven
  have hN₁ : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN₃ : 3 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNT : T ^ 128 ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hN)
  have hx3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN₃
  have hx0 : (0 : ℝ) ≤ (N : ℝ) := by linarith
  have hh0 : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg _
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℝ, τ = (N : ℝ) ^ ((1 : ℝ) / 128) := ⟨_, rfl⟩
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = (H : ℝ) ^ ((1 : ℝ) / 4) := ⟨_, rfl⟩
  have hτpow : τ ^ 128 = (N : ℝ) := by
    rw [hτdef, ← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  have hrpow : r ^ 4 = (H : ℝ) := by
    rw [hrdef, ← Real.rpow_natCast, ← Real.rpow_mul hh0]; norm_num
  have hτ0 : 0 ≤ τ := by rw [hτdef]; exact Real.rpow_nonneg hx0 _
  have hr0 : 0 ≤ r := by rw [hrdef]; exact Real.rpow_nonneg hh0 _
  have hxh : (N : ℝ) ^ 3 ≤ (H : ℝ) ^ 4 := by exact_mod_cast hpow
  have hτr : τ ^ 24 ≤ r := by
    have h1 : (τ ^ 24) ^ 16 ≤ r ^ 16 := by
      calc (τ ^ 24) ^ 16 = (τ ^ 128) ^ 3 := by ring
        _ = (N : ℝ) ^ 3 := by rw [hτpow]
        _ ≤ (H : ℝ) ^ 4 := hxh
        _ = (r ^ 4) ^ 4 := by rw [hrpow]
        _ = r ^ 16 := by ring
    exact le_of_pow_le_pow_left₀ (by norm_num) hr0 h1
  have hτT : T ≤ τ := by
    by_contra hlt
    rw [not_le] at hlt
    have : τ ^ 128 < T ^ 128 := by gcongr
    linarith
  have hτ1 : 1 ≤ τ := le_trans (by rw [hTdef]; exact le_max_left _ _) hτT
  have hτK : 24 * K * 128 ^ 4 ≤ τ := le_trans (by rw [hTdef]; exact le_max_right _ _) hτT
  have hr1 : 1 ≤ r := le_trans (one_le_pow₀ hτ1) hτr
  have hx316 : (N : ℝ) ^ (3 / 16 : ℝ) = τ ^ 24 := by
    rw [hτdef, ← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  -- facts about `Q`
  have hQr : r ≤ (Q : ℝ) := by rw [hrdef]; exact hQlo
  have hQr' : (Q : ℝ) ≤ r + 1 := by rw [hrdef]; exact hQhi
  have hQ1 : (1 : ℝ) ≤ Q := le_trans hr1 hQr
  have hQ2r : (Q : ℝ) ≤ 2 * r := by linarith
  have hrh : r ≤ (H : ℝ) := by
    calc r ≤ r ^ 4 := le_self_pow₀ hr1 (by norm_num)
      _ = (H : ℝ) := hrpow
  have hQH : Q ≤ H + 1 := by
    have : (Q : ℝ) ≤ ((H + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hH1 : 1 ≤ H := by
    have : (1 : ℝ) ≤ (H : ℝ) := le_trans hr1 hrh
    exact_mod_cast this
  have hQn : Q ≤ n := by omega
  have hQN : Q ≤ N := by omega
  have hQx : (Q : ℝ) ≤ (N : ℝ) := by exact_mod_cast hQN
  -- facts about the window
  have hAH : N - 2 * H + H < n := by omega
  have hAn : N - 2 * H < n := by omega
  have hn0 : 0 < n := by omega
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
  -- the weight
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℝ, w = fun m : ℕ => Real.exp (-((n : ℝ) - m) / H) := ⟨_, rfl⟩
  have hw0 : ∀ m, 0 ≤ w m := fun m => by rw [hw]; exact (Real.exp_pos _).le
  have hw1 : ∀ m, m < n → w m ≤ 1 := by
    intro m hm
    rw [hw]
    show Real.exp (-((n : ℝ) - m) / H) ≤ 1
    rw [Real.exp_le_one_iff]
    have : (m : ℝ) < n := by exact_mod_cast hm
    apply div_nonpos_of_nonpos_of_nonneg <;> linarith
  have hwmono : ∀ m₁ m₂, m₁ ≤ m₂ → m₂ < n → w m₁ ≤ w m₂ := by
    intro m₁ m₂ h12 _
    rw [hw]
    show Real.exp (-((n : ℝ) - m₁) / H) ≤ Real.exp (-((n : ℝ) - m₂) / H)
    apply Real.exp_le_exp.mpr
    have : (m₁ : ℝ) ≤ m₂ := by exact_mod_cast h12
    apply div_le_div_of_nonneg_right _ hHpos.le
    linarith
  have hdecomp := hdec N (N - 2 * H) n Q w (by omega) hAn hnhi hQn hw0 hw1 hwmono
  have hsig : 1 / 2 ≤ truncatedSingular n Q :=
    hsing N Q n hN₁ (by rw [hx316]; linarith) hn0 hnhi heven
  have hwsum : (H : ℝ) / 3 ≤ ∑ m ∈ Ioo (N - 2 * H) n, w m := by
    rw [hw]; exact exp_window_sum_lower hH1 hAH
  -- rewrite the sum
  have hsum_eq : ∑ m ∈ Ioo (N - 2 * H) n, (vonMangoldt m : ℂ) * modelWeight (H : ℝ) Q (n - m) =
      ∑ m ∈ Ioo (N - 2 * H) n, ((vonMangoldt m * w m : ℝ) : ℂ) * ramModel Q (n - m) := by
    apply Finset.sum_congr rfl
    intro m hm
    have hmn : m < n := (Finset.mem_Ioo.mp hm).2
    have hnm : n - m ≠ 0 := by omega
    simp only [modelWeight, hnm, ite_false, hw]
    rw [Nat.cast_sub hmn.le]
    push_cast
    ring
  -- the error is at most `H / 24`
  have herr := G10b_err_simp (rr := r) hC hx3 hQ1 hQx hQ2r
  have hL0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
  have hLτ : Real.log (N : ℝ) ≤ 128 * τ := by
    have hτpos : 0 < τ := by linarith
    rw [← hτpow, Real.log_pow]
    have := Real.log_le_sub_one_of_pos hτpos
    push_cast
    linarith
  have hsqrt : Real.sqrt (N : ℝ) = τ ^ 64 := by
    rw [← hτpow, show τ ^ 128 = (τ ^ 64) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hfin := G10b_final hK0 hτ1 hτK hL0 hLτ hsqrt hτr
  rw [← hKdef] at herr
  rw [hrpow] at hfin
  have hE : (C * Real.sqrt N * (Real.log (2 * Q * N)) ^ 2 + 4) * (2 * Q * (1 + Real.log Q) ^ 2) +
      Q * (Real.log Q / Real.log 2) * Real.log N ≤ (H : ℝ) / 24 := le_trans herr hfin
  -- conclude
  rw [hsum_eq]
  have hre := Complex.abs_re_le_norm
    (∑ m ∈ Ioo (N - 2 * H) n, ((vonMangoldt m * w m : ℝ) : ℂ) * ramModel Q (n - m) -
      (((∑ m ∈ Ioo (N - 2 * H) n, w m) * truncatedSingular n Q : ℝ) : ℂ))
  rw [Complex.sub_re, Complex.ofReal_re] at hre
  have hM : (H : ℝ) / 6 ≤ (∑ m ∈ Ioo (N - 2 * H) n, w m) * truncatedSingular n Q := by
    calc (H : ℝ) / 6 = ((H : ℝ) / 3) * (1 / 2) := by ring
      _ ≤ (∑ m ∈ Ioo (N - 2 * H) n, w m) * truncatedSingular n Q :=
        mul_le_mul hwsum hsig (by norm_num) (le_trans (by positivity) hwsum)
  have := (abs_le.mp hre).1
  linarith

/-! ## Group 11: assembly in the short range `N^(3/4) ≤ H < N/4` -/

theorem window_inequality {s H T D : ℝ} (hs : 0 ≤ s) (hH : 0 < H) (hT : T ≤ H / 16)
    (hD : 0 ≤ D) (h : s * (H / 8) ≤ s * T + D * Real.sqrt s) : s ≤ (16 * D / H) ^ 2 := by
  rcases hs.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · have hsq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hpos
    have hss : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs
    have hsT : s * T ≤ s * (H / 16) := mul_le_mul_of_nonneg_left hT hs
    have h1 : s * (H / 16) ≤ D * Real.sqrt s := by nlinarith
    have h2 : Real.sqrt s * (H / 16) ≤ D := by
      rw [← hss] at h1
      have h1' : Real.sqrt s * (Real.sqrt s * (H / 16)) ≤ Real.sqrt s * D := by
        nlinarith
      exact le_of_mul_le_mul_left h1' hsq
    have h3 : Real.sqrt s ≤ 16 * D / H := by
      rw [le_div_iff₀ hH]; linarith
    calc s = Real.sqrt s ^ 2 := (Real.sq_sqrt hs).symm
      _ ≤ (16 * D / H) ^ 2 := pow_le_pow_left₀ hsq.le h3 2

theorem eventually_sqrt_log_le (K : ℝ) :
    ∃ N₀ : ℕ, ∀ N H : ℕ, N₀ ≤ N → N ^ 3 ≤ H ^ 4 →
      K * Real.sqrt N * Real.log N ≤ (H : ℝ) / 16 := by
  refine ⟨⌈(128 * |K|) ^ 8⌉₊ + 1, ?_⟩
  intro N H hN hpow
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hx0 : (0 : ℝ) ≤ N := by linarith
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hx1
  have hsq0 : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have hKabs : K * Real.sqrt N * Real.log N ≤ |K| * Real.sqrt N * Real.log N := by
    have hk := le_abs_self K
    have hp := mul_nonneg hsq0 hlog0
    nlinarith
  refine le_trans hKabs ?_
  have hx3 : (N : ℝ) ^ 3 ≤ (H : ℝ) ^ 4 := by exact_mod_cast hpow
  have hl : Real.log (N : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) / (1 / 8) :=
    Real.log_le_rpow_div hx0 (by norm_num)
  set y : ℝ := (N : ℝ) ^ (1 / 8 : ℝ) with hy
  have hy0 : 0 ≤ y := Real.rpow_nonneg hx0 _
  have hl8 : Real.log (N : ℝ) ≤ 8 * y := by
    have : y / (1 / 8) = 8 * y := by ring
    linarith
  have hy8 : y ^ 8 = (N : ℝ) := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hx0]
    norm_num
  have hsqy : Real.sqrt (N : ℝ) = y ^ 4 := by
    rw [← hy8, show y ^ 8 = (y ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hHy : y ^ 6 ≤ (H : ℝ) := by
    have h24 : (y ^ 6) ^ 4 ≤ (H : ℝ) ^ 4 := by
      have : (y ^ 6) ^ 4 = (y ^ 8) ^ 3 := by ring
      rw [this, hy8]; exact hx3
    exact (pow_le_pow_iff_left₀ (by positivity) hH0 (by norm_num)).mp h24
  have hxK : (128 * |K|) ^ 8 ≤ (N : ℝ) := by
    have hc := Nat.le_ceil ((128 * |K|) ^ 8)
    have : ((⌈(128 * |K|) ^ 8⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
    push_cast at this
    linarith
  have hKy : 128 * |K| ≤ y := by
    rw [← hy8] at hxK
    exact (pow_le_pow_iff_left₀ (by positivity) hy0 (by norm_num)).mp hxK
  have hK0 : 0 ≤ |K| := abs_nonneg K
  rw [hsqy]
  have e1 : |K| * y ^ 4 * Real.log N ≤ |K| * y ^ 4 * (8 * y) :=
    mul_le_mul_of_nonneg_left hl8 (by positivity)
  have e2 : 128 * |K| * y ^ 5 ≤ y * y ^ 5 :=
    mul_le_mul_of_nonneg_right hKy (by positivity)
  have e3 : y * y ^ 5 = y ^ 6 := by ring
  nlinarith

theorem window_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N H : ℕ, N₀ ≤ N → N ^ 3 ≤ H ^ 4 → 4 * H < N →
      (((Ioc (N - H) N).filter (fun n => exceptional n)).card : ℝ) ≤
        C * Real.sqrt H * (Real.log N) ^ 4 := by
  obtain ⟨Cs, hCs, hsup⟩ := sup_model_error LFunction_eq_zero_re
  obtain ⟨Nm, hmain⟩ := main_term_lower LFunction_eq_zero_re
  obtain ⟨K, hK, hupper⟩ := exceptional_window_upper
  obtain ⟨Ne, hNe⟩ := eventually_sqrt_log_le K
  refine ⟨4608 * Cs ^ 2, by positivity, max (max Nm Ne) 65536, ?_⟩
  intro N H hN hpow h4H
  have hNm : Nm ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNe' : Ne ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN65 : 65536 ≤ N := le_trans (le_max_right _ _) hN
  have hH256 : 256 ≤ H := by
    by_contra hlt
    have hlt' : H < 256 := not_le.mp hlt
    have h1 : H ^ 4 ≤ 255 ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have h2 : 65536 ^ 3 ≤ N ^ 3 := Nat.pow_le_pow_left hN65 3
    norm_num at h1 h2
    omega
  have hHr : (256 : ℝ) ≤ H := by exact_mod_cast hH256
  have hH1 : (1 : ℝ) ≤ H := by linarith
  have hH0 : (0 : ℝ) < H := by linarith
  have hHN : (H : ℝ) ≤ N := by exact_mod_cast (show H ≤ N by omega)
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast (show 3 ≤ N by omega)
  have hlogN : 1 ≤ Real.log (N : ℝ) :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
  have hlogH : Real.log (H : ℝ) ≤ Real.log N := Real.log_le_log hH0 hHN
  have hlogH0 : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg hH1
  have hL0 : 0 ≤ logScale (H : ℝ) := by unfold logScale; linarith
  have hL3 : logScale (H : ℝ) ≤ 3 * Real.log N := by unfold logScale; linarith
  -- the truncation parameter
  obtain ⟨Q, hQ1, hQ2⟩ : ∃ Q : ℕ, (H : ℝ) ^ (1 / 4 : ℝ) ≤ Q ∧
      (Q : ℝ) ≤ (H : ℝ) ^ (1 / 4 : ℝ) + 1 := by
    refine ⟨⌊(H : ℝ) ^ (1 / 4 : ℝ)⌋₊ + 1, ?_, ?_⟩
    · push_cast; exact (Nat.lt_floor_add_one _).le
    · push_cast
      linarith [Nat.floor_le (Real.rpow_nonneg hH0.le (1 / 4 : ℝ))]
  have hmodel := modelWeight_summable hH0 Q
  have herr := errorWeight_summable hH1 Q
  have hmang := mangoldtWeight_summable hH1
  -- the error series and its sup bound
  have hEcont : Continuous (positiveFrequencySeries (errorWeight (H : ℝ) Q)) :=
    series_continuous herr
  have hEB : ∀ t, ‖positiveFrequencySeries (errorWeight (H : ℝ) Q) t‖ ≤
      Cs * (H : ℝ) ^ (3 / 4 : ℝ) * logScale H := by
    intro t
    rw [error_series_eq hH1 Q t]
    exact hsup H hHr Q hQ1 hQ2 t
  have hB0 : 0 ≤ Cs * (H : ℝ) ^ (3 / 4 : ℝ) * logScale H := by
    have := Real.rpow_nonneg hH0.le (3 / 4 : ℝ)
    positivity
  -- the three bilinear forms
  have hee : ∀ n : ℕ,
      ∑ m ∈ Ioc (N - 2 * H) N, (vonMangoldt m : ℂ) *
          fourierCoeff (positiveFrequencySeries (errorWeight (H : ℝ) Q)) ((n : ℤ) - m) =
        ∑ m ∈ Ioc (N - 2 * H) N, (vonMangoldt m : ℂ) *
          fourierCoeff (positiveFrequencySeries (mangoldtWeight (H : ℝ))) ((n : ℤ) - m) -
        ∑ m ∈ Ioc (N - 2 * H) N, (vonMangoldt m : ℂ) *
          fourierCoeff (positiveFrequencySeries (modelWeight (H : ℝ) Q)) ((n : ℤ) - m) := by
    intro n
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [← mul_sub, series_coeff_sub herr, series_coeff_sub hmang, series_coeff_sub hmodel]
    split_ifs
    · simp only [errorWeight]
    · simp
  -- main term lower bound
  have hu : ∀ n ∈ (Ioc (N - H) N).filter (fun n => exceptional n), (H : ℝ) / 8 ≤
      (∑ m ∈ Ioc (N - 2 * H) N, (vonMangoldt m : ℂ) *
          fourierCoeff (positiveFrequencySeries (modelWeight (H : ℝ) Q)) ((n : ℤ) - m)).re := by
    intro n hn
    rw [mem_filter, mem_Ioc] at hn
    obtain ⟨⟨hn1, hn2⟩, hex⟩ := hn
    have heven : Even n := Nat.even_iff.mpr hex.2.1
    have heq : ∑ m ∈ Ioc (N - 2 * H) N, (vonMangoldt m : ℂ) *
          fourierCoeff (positiveFrequencySeries (modelWeight (H : ℝ) Q)) ((n : ℤ) - m) =
        ∑ m ∈ Ioo (N - 2 * H) n, (vonMangoldt m : ℂ) * modelWeight (H : ℝ) Q (n - m) := by
      have h1 : ∑ m ∈ Ioc (N - 2 * H) N, (vonMangoldt m : ℂ) *
            fourierCoeff (positiveFrequencySeries (modelWeight (H : ℝ) Q)) ((n : ℤ) - m) =
          ∑ m ∈ Ioc (N - 2 * H) N, (vonMangoldt m : ℂ) *
            (if m ≤ n then modelWeight (H : ℝ) Q (n - m) else 0) :=
        Finset.sum_congr rfl (fun m _ => by rw [series_coeff_sub hmodel])
      have h2 : ∑ m ∈ Ioo (N - 2 * H) n, (vonMangoldt m : ℂ) * modelWeight (H : ℝ) Q (n - m) =
          ∑ m ∈ Ioo (N - 2 * H) n, (vonMangoldt m : ℂ) *
            (if m ≤ n then modelWeight (H : ℝ) Q (n - m) else 0) :=
        Finset.sum_congr rfl (fun m hm => by rw [if_pos (le_of_lt (mem_Ioo.mp hm).2)])
      rw [h1, h2]
      symm
      apply Finset.sum_subset
      · intro m hm
        rw [mem_Ioo] at hm
        rw [mem_Ioc]
        omega
      · intro m hm hnot
        rw [mem_Ioc] at hm
        rw [mem_Ioo] at hnot
        by_cases hmn : m ≤ n
        · have hmeq : n - m = 0 := by omega
          rw [if_pos hmn, hmeq]
          simp [modelWeight]
        · rw [if_neg hmn, mul_zero]
    rw [heq]
    exact hmain N H n Q hNm hpow h4H hQ1 hQ2 hn1 hn2 heven
  -- exceptional upper bound
  have hT : K * Real.sqrt N * Real.log N ≤ (H : ℝ) / 16 := hNe N H hNe' hpow
  have ht : ∀ n ∈ (Ioc (N - H) N).filter (fun n => exceptional n),
      (∑ m ∈ Ioc (N - 2 * H) N, (vonMangoldt m : ℂ) *
          fourierCoeff (positiveFrequencySeries (mangoldtWeight (H : ℝ))) ((n : ℤ) - m)).re ≤
        K * Real.sqrt N * Real.log N := by
    intro n hn
    rw [mem_filter, mem_Ioc] at hn
    exact le_trans (Complex.re_le_norm _) (hupper H (N - 2 * H) N n hH1 hn.2 hn.1.2)
  -- duality
  have hdual := circle_duality _ hEcont hEB ((Ioc (N - H) N).filter (fun n => exceptional n))
    (Ioc (N - 2 * H) N) (fun m => vonMangoldt m)
  simp only [hee] at hdual
  set S := (Ioc (N - H) N).filter (fun n => exceptional n) with hS
  set Ssq := ∑ m ∈ Ioc (N - 2 * H) N, (vonMangoldt m) ^ 2 with hSsq
  have hSsq0 : 0 ≤ Ssq := Finset.sum_nonneg (fun m _ => sq_nonneg _)
  have hSsqle : Ssq ≤ 2 * (H : ℝ) * (Real.log N) ^ 2 := by
    have := vonMangoldt_sq_sum_le (N - 2 * H) N
    rw [show N - (N - 2 * H) = 2 * H by omega] at this
    push_cast at this
    exact this
  set D := Cs * (H : ℝ) ^ (3 / 4 : ℝ) * logScale H * Real.sqrt Ssq with hD
  have hD0 : 0 ≤ D := mul_nonneg hB0 (Real.sqrt_nonneg _)
  set tt : ℕ → ℂ := fun n => ∑ m ∈ Ioc (N - 2 * H) N, (vonMangoldt m : ℂ) *
      fourierCoeff (positiveFrequencySeries (mangoldtWeight (H : ℝ))) ((n : ℤ) - m) with htt
  set uu : ℕ → ℂ := fun n => ∑ m ∈ Ioc (N - 2 * H) N, (vonMangoldt m : ℂ) *
      fourierCoeff (positiveFrequencySeries (modelWeight (H : ℝ) Q)) ((n : ℤ) - m) with huu
  have hsum_u : (S.card : ℝ) * ((H : ℝ) / 8) ≤ ∑ n ∈ S, (uu n).re := by
    have := Finset.card_nsmul_le_sum S (fun n => (uu n).re) ((H : ℝ) / 8) hu
    simpa [nsmul_eq_mul] using this
  have hsum_t : ∑ n ∈ S, (tt n).re ≤ (S.card : ℝ) * (K * Real.sqrt N * Real.log N) := by
    have := Finset.sum_le_card_nsmul S (fun n => (tt n).re) _ ht
    simpa [nsmul_eq_mul] using this
  have hsplit : ∑ n ∈ S, (uu n).re =
      ∑ n ∈ S, (tt n).re - (∑ n ∈ S, (tt n - uu n)).re := by
    rw [Complex.re_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [Complex.sub_re]; ring
  have hre : -(∑ n ∈ S, (tt n - uu n)).re ≤ ‖∑ n ∈ S, (tt n - uu n)‖ := by
    have h1 := Complex.abs_re_le_norm (∑ n ∈ S, (tt n - uu n))
    have h2 := neg_le_abs (∑ n ∈ S, (tt n - uu n)).re
    linarith
  have hkey : (S.card : ℝ) * ((H : ℝ) / 8) ≤
      (S.card : ℝ) * (K * Real.sqrt N * Real.log N) + D * Real.sqrt (S.card : ℝ) := by
    have hdual' : ‖∑ n ∈ S, (tt n - uu n)‖ ≤ D * Real.sqrt (S.card : ℝ) := hdual
    linarith
  have hs := window_inequality (Nat.cast_nonneg _) hH0 hT hD0 hkey
  refine le_trans hs ?_
  -- final arithmetic
  have h34 : ((H : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = (H : ℝ) * Real.sqrt H := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hH0.le, Real.sqrt_eq_rpow,
      ← Real.rpow_one_add' hH0.le (by norm_num)]
    norm_num
  have hD2 : (16 * D / H) ^ 2 =
      256 * Cs ^ 2 * Real.sqrt H * (logScale H) ^ 2 * (Ssq / H) := by
    rw [div_pow, mul_pow, hD, mul_pow, Real.sq_sqrt hSsq0, mul_pow, mul_pow, h34]
    field_simp
    ring
  have hSsqH : Ssq / H ≤ 2 * (Real.log N) ^ 2 := by
    rw [div_le_iff₀ hH0]; linarith
  have hL2 : (logScale (H : ℝ)) ^ 2 ≤ (3 * Real.log N) ^ 2 := pow_le_pow_left₀ hL0 hL3 2
  rw [hD2]
  have hsqH : 0 ≤ Real.sqrt (H : ℝ) := Real.sqrt_nonneg _
  have hSsqH0 : 0 ≤ Ssq / H := div_nonneg hSsq0 hH0.le
  calc 256 * Cs ^ 2 * Real.sqrt H * (logScale H) ^ 2 * (Ssq / H)
      ≤ 256 * Cs ^ 2 * Real.sqrt H * (3 * Real.log N) ^ 2 * (2 * (Real.log N) ^ 2) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hL2 (by positivity)) hSsqH hSsqH0
        positivity
    _ = 4608 * Cs ^ 2 * Real.sqrt H * (Real.log N) ^ 4 := by ring

end

end ExceptionLocalizedSquareRootProof

theorem Conjectures.Goldbach.ExceptionLocalizedSquareRoot : (by
  classical
  exact ∀ Θ : ℝ, 1 / 2 ≤ Θ → Θ < 11 / 12 →
    (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (z : ℂ), χ.IsPrimitive → 0 < z.re → z.re < 1 → DirichletCharacter.LFunction χ z = 0 → z.re ≤ Θ) →
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ H : ℕ, H ≤ N → N^3 ≤ H^4 →
        (((Finset.Ioc (N-H) N).filter (fun n : ℕ => 4 ≤ n ∧ Even n ∧
          ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n)).card : ℝ) ≤
          C * Real.sqrt (H : ℝ) * (Real.log (N : ℝ))^100) := by
  intro Θ hΘ₁ hΘ₂ hzero
  obtain ⟨C₁, hC₁, N₁, hwin⟩ := ExceptionLocalizedSquareRootProof.window_bound
  obtain ⟨C₂, hC₂, N₂, hglob⟩ :=
    Conjectures.Goldbach.LiLiuSquareRootExceptionalSet Θ hΘ₁ hΘ₂ hzero
  refine ⟨C₁ + 2 * C₂, by positivity, max (max N₁ N₂) 3, ?_⟩
  intro N hN H hHN hpow
  have hN₁ : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN₂ : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN₃ : 3 ≤ N := le_trans (le_max_right _ _) hN
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN₃
  have hlog : 1 ≤ Real.log (N : ℝ) :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
  have hpow100 : (Real.log (N : ℝ)) ^ 4 ≤ (Real.log (N : ℝ)) ^ 100 :=
    pow_le_pow_right₀ hlog (by norm_num)
  have hlog100 : 0 ≤ (Real.log (N : ℝ)) ^ 100 := by positivity
  have hsqH : 0 ≤ Real.sqrt (H : ℝ) := Real.sqrt_nonneg _
  by_cases hsmall : 4 * H < N
  · -- short range: localized bound
    have hsub := hwin N H hN₁ hpow hsmall
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (le_trans hsub ?_)
    · intro n hn
      simp only [Finset.mem_filter] at hn ⊢
      exact ⟨hn.1, ExceptionLocalizedSquareRootProof.exceptional_of_target hn.2.1 hn.2.2.1
        hn.2.2.2⟩
    · have h1 : C₁ * Real.sqrt (H : ℝ) * (Real.log (N : ℝ)) ^ 4 ≤
          C₁ * Real.sqrt (H : ℝ) * (Real.log (N : ℝ)) ^ 100 :=
        mul_le_mul_of_nonneg_left hpow100 (by positivity)
      have h2 : 0 ≤ 2 * C₂ * Real.sqrt (H : ℝ) * (Real.log (N : ℝ)) ^ 100 := by positivity
      have h3 : (C₁ + 2 * C₂) * Real.sqrt (H : ℝ) * (Real.log (N : ℝ)) ^ 100 =
          C₁ * Real.sqrt (H : ℝ) * (Real.log (N : ℝ)) ^ 100 +
            2 * C₂ * Real.sqrt (H : ℝ) * (Real.log (N : ℝ)) ^ 100 := by ring
      linarith
  · -- long range: global bound
    have hN4 : N ≤ 4 * H := by omega
    have hglobN := hglob N hN₂
    have hsqrt : Real.sqrt (N : ℝ) ≤ 2 * Real.sqrt (H : ℝ) := by
      have h4 : (N : ℝ) ≤ 4 * (H : ℝ) := by exact_mod_cast hN4
      calc Real.sqrt (N : ℝ) ≤ Real.sqrt (4 * (H : ℝ)) := Real.sqrt_le_sqrt h4
        _ = 2 * Real.sqrt (H : ℝ) := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (le_trans hglobN ?_)
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hn ⊢
      exact ⟨⟨hn.2.1, hn.1.2⟩, hn.2.2.1, hn.2.2.2⟩
    · have h1 : C₂ * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 100 ≤
          C₂ * (2 * Real.sqrt (H : ℝ)) * (Real.log (N : ℝ)) ^ 100 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt hC₂.le) hlog100
      have h2 : 0 ≤ C₁ * Real.sqrt (H : ℝ) * (Real.log (N : ℝ)) ^ 100 := by positivity
      have h3 : (C₁ + 2 * C₂) * Real.sqrt (H : ℝ) * (Real.log (N : ℝ)) ^ 100 =
          C₁ * Real.sqrt (H : ℝ) * (Real.log (N : ℝ)) ^ 100 +
            C₂ * (2 * Real.sqrt (H : ℝ)) * (Real.log (N : ℝ)) ^ 100 := by ring
      linarith
