import Mathlib
import Conjectures.Goldbach.RedTeamBSpectralRealLowRank

namespace KwSqrtLower

open MeasureTheory

theorem energy_pos : 0 < RTSpec.energy := by
  rcases RTSpec.energy_nonneg.lt_or_eq with h | h
  · exact h
  · exfalso
    have h0 : ∫ u : ℝ, deriv RTSpec.rho u ^ 2 = 0 := h.symm
    have hae : (fun u : ℝ => deriv RTSpec.rho u ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun u => sq_nonneg _) RTSpec.deriv_rho_sq_integrable).mp h0
    have hcont : Continuous (fun u : ℝ => deriv RTSpec.rho u ^ 2) :=
      RTSpec.deriv_rho_continuous.pow 2
    have heq : (fun u : ℝ => deriv RTSpec.rho u ^ 2) = 0 :=
      (Continuous.ae_eq_iff_eq volume hcont continuous_const).mp hae
    have hd : ∀ u : ℝ, deriv RTSpec.rho u = 0 := by
      intro u
      have h1 : deriv RTSpec.rho u ^ 2 = 0 := congrFun heq u
      exact pow_eq_zero_iff (two_ne_zero) |>.mp h1
    have hconst := is_const_of_deriv_eq_zero RTSpec.rho_differentiable hd (0 : ℝ) (1 / 2)
    have hpos : 0 < RTSpec.rho (1 / 2) := RTSpec.rho_pos (by norm_num) (by norm_num)
    have hzero : RTSpec.rho 0 = 0 := by
      by_contra hne
      have := RTSpec.rho_supp hne
      exact lt_irrefl _ this.1
    rw [hzero] at hconst
    exact hpos.ne hconst

theorem numeric_core (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ X : ℝ, 1 ≤ X ∧ ∀ x : ℝ, X ≤ x → ∀ l : ℝ, 0 ≤ l → l ≤ δ * x →
      (A * (1 + B * l ^ 2)) ^ 2 ≤ A * (1 + B * x ^ 4) := by
  have hAB : 0 < A * B := mul_pos hA hB
  refine ⟨min 1 (1 / (2 * (A * B))), lt_min one_pos (by positivity), min_le_left _ _,
    1 + 8 * A + 4 * A / B, ?_, ?_⟩
  · have : 0 < 4 * A / B := by positivity
    linarith
  intro x hx l hl0 hl
  set δ := min 1 (1 / (2 * (A * B))) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ 1 / (2 * (A * B)) := min_le_right _ _
  have hq : 0 < 4 * A / B := by positivity
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hx2 : x ≤ x ^ 2 := by nlinarith
  have hx4 : x ^ 2 ≤ x ^ 4 := by nlinarith [sq_nonneg (x ^ 2 - x), sq_nonneg x]
  have h8 : 8 * A ≤ x ^ 2 := by linarith
  have h4 : 4 * A / B ≤ x ^ 4 := by linarith
  have h4' : 4 * A ≤ B * x ^ 4 := by
    rw [div_le_iff₀ hB] at h4
    linarith
  -- δ ^ 4 * (A * B) ≤ 1 / 2
  have hδsq : δ ^ 2 ≤ 1 := by nlinarith
  have hδ4 : δ ^ 4 ≤ δ := by
    have h3 : δ ^ 3 ≤ 1 := by
      have : δ ^ 3 = δ ^ 2 * δ := by ring
      nlinarith
    have : δ ^ 4 = δ ^ 3 * δ := by ring
    nlinarith
  have hδAB : δ ^ 4 * (A * B) ≤ 1 / 2 := by
    have h1 : δ * (A * B) ≤ 1 / (2 * (A * B)) * (A * B) :=
      mul_le_mul_of_nonneg_right hδ2 hAB.le
    have h2 : 1 / (2 * (A * B)) * (A * B) = 1 / 2 := by
      field_simp
    have h3 : δ ^ 4 * (A * B) ≤ δ * (A * B) := mul_le_mul_of_nonneg_right hδ4 hAB.le
    linarith
  -- l ^ 2 ≤ δ ^ 2 * x ^ 2
  have hl2 : l ^ 2 ≤ δ ^ 2 * x ^ 2 := by
    have : l ^ 2 ≤ (δ * x) ^ 2 := pow_le_pow_left₀ hl0 hl 2
    calc l ^ 2 ≤ (δ * x) ^ 2 := this
      _ = δ ^ 2 * x ^ 2 := by ring
  have hl2' : l ^ 2 ≤ x ^ 2 := by
    have : δ ^ 2 * x ^ 2 ≤ 1 * x ^ 2 := mul_le_mul_of_nonneg_right hδsq (sq_nonneg x)
    linarith
  have hl4 : l ^ 4 ≤ δ ^ 4 * x ^ 4 := by
    have h1 : (l ^ 2) ^ 2 ≤ (δ ^ 2 * x ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg l) hl2 2
    calc l ^ 4 = (l ^ 2) ^ 2 := by ring
      _ ≤ (δ ^ 2 * x ^ 2) ^ 2 := h1
      _ = δ ^ 4 * x ^ 4 := by ring
  -- main estimate: A * (1 + B l^2)^2 ≤ 1 + B x^4
  have hkey : A * (1 + B * l ^ 2) ^ 2 ≤ 1 + B * x ^ 4 := by
    have e1 : A * (1 + B * l ^ 2) ^ 2 = A + 2 * (A * B) * l ^ 2 + (A * B) * B * l ^ 4 := by ring
    have t1 : 2 * (A * B) * l ^ 2 ≤ 2 * (A * B) * x ^ 2 :=
      mul_le_mul_of_nonneg_left hl2' (by positivity)
    have t2 : (A * B) * B * l ^ 4 ≤ (A * B) * B * (δ ^ 4 * x ^ 4) :=
      mul_le_mul_of_nonneg_left hl4 (by positivity)
    have t3 : (A * B) * B * (δ ^ 4 * x ^ 4) = (δ ^ 4 * (A * B)) * (B * x ^ 4) := by ring
    have t4 : (δ ^ 4 * (A * B)) * (B * x ^ 4) ≤ 1 / 2 * (B * x ^ 4) :=
      mul_le_mul_of_nonneg_right hδAB (by positivity)
    have t5 : 2 * (A * B) * x ^ 2 ≤ 1 / 4 * (B * x ^ 4) := by
      have : (8 * A) * (B * x ^ 2) ≤ x ^ 2 * (B * x ^ 2) :=
        mul_le_mul_of_nonneg_right h8 (by positivity)
      nlinarith
    rw [e1]
    linarith
  calc (A * (1 + B * l ^ 2)) ^ 2 = A * (A * (1 + B * l ^ 2) ^ 2) := by ring
    _ ≤ A * (1 + B * x ^ 4) := mul_le_mul_of_nonneg_left hkey hA.le

theorem abstract_step (A E M : ℝ) (hA : 0 < A) (hE : 0 < E) (hM : 0 < M) :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∃ l : ℕ, 1 ≤ l ∧ (l : ℝ) ≤ (k : ℝ) ∧
      (l : ℝ) ≤ Real.sqrt (k : ℝ) ∧ ⌈c * Real.sqrt (k : ℝ)⌉₊ ≤ 2 * l ∧
      A * (1 + 256 * (l : ℝ) ^ 2 * E / M) ≤
        Real.sqrt (A * (1 + 256 * (k : ℝ) ^ 2 * E / M)) := by
  have hB : 0 < 256 * E / M := by positivity
  obtain ⟨δ, hδ0, hδ1, X, hX1, hcore⟩ := numeric_core A (256 * E / M) hA hB
  refine ⟨δ, hδ0, ⌈(max X (2 / δ)) ^ 2⌉₊, ?_⟩
  intro k hk
  have hY0 : 0 ≤ max X (2 / δ) := le_trans (by linarith) (le_max_left _ _)
  have hkY : (max X (2 / δ)) ^ 2 ≤ (k : ℝ) := by
    have h1 : (max X (2 / δ)) ^ 2 ≤ (⌈(max X (2 / δ)) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈(max X (2 / δ)) ^ 2⌉₊ : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hsY : max X (2 / δ) ≤ Real.sqrt (k : ℝ) := Real.le_sqrt_of_sq_le hkY
  have hsX : X ≤ Real.sqrt (k : ℝ) := le_trans (le_max_left _ _) hsY
  have hs2 : 2 ≤ δ * Real.sqrt (k : ℝ) := by
    have h1 : 2 / δ ≤ Real.sqrt (k : ℝ) := le_trans (le_max_right _ _) hsY
    rw [div_le_iff₀ hδ0] at h1
    linarith
  have hs1 : 1 ≤ Real.sqrt (k : ℝ) := le_trans hX1 hsX
  have hsk : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk0
    nlinarith
  have hδs0 : 0 ≤ δ * Real.sqrt (k : ℝ) := by linarith
  refine ⟨⌊δ * Real.sqrt (k : ℝ)⌋₊, ?_, ?_, ?_, ?_, ?_⟩
  · apply Nat.le_floor
    simp only [Nat.cast_one]
    linarith
  · have h1 : (⌊δ * Real.sqrt (k : ℝ)⌋₊ : ℝ) ≤ δ * Real.sqrt (k : ℝ) := Nat.floor_le hδs0
    have h2 : δ * Real.sqrt (k : ℝ) ≤ 1 * Real.sqrt (k : ℝ) :=
      mul_le_mul_of_nonneg_right hδ1 (by linarith)
    linarith
  · have h1 : (⌊δ * Real.sqrt (k : ℝ)⌋₊ : ℝ) ≤ δ * Real.sqrt (k : ℝ) := Nat.floor_le hδs0
    have h2 : δ * Real.sqrt (k : ℝ) ≤ 1 * Real.sqrt (k : ℝ) :=
      mul_le_mul_of_nonneg_right hδ1 (by linarith)
    linarith
  · apply Nat.ceil_le.mpr
    have h1 : δ * Real.sqrt (k : ℝ) < (⌊δ * Real.sqrt (k : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (1 : ℝ) ≤ (⌊δ * Real.sqrt (k : ℝ)⌋₊ : ℝ) := by
      have : 1 ≤ ⌊δ * Real.sqrt (k : ℝ)⌋₊ := by
        apply Nat.le_floor
        simp only [Nat.cast_one]
        linarith
      exact_mod_cast this
    push_cast
    linarith
  · have hfl : (⌊δ * Real.sqrt (k : ℝ)⌋₊ : ℝ) ≤ δ * Real.sqrt (k : ℝ) := Nat.floor_le hδs0
    have hmain := hcore (Real.sqrt (k : ℝ)) hsX (⌊δ * Real.sqrt (k : ℝ)⌋₊ : ℝ)
      (Nat.cast_nonneg _) hfl
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hpow : Real.sqrt (k : ℝ) ^ 4 = (k : ℝ) ^ 2 := by
      have hsq : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hk0
      calc Real.sqrt (k : ℝ) ^ 4 = (Real.sqrt (k : ℝ) ^ 2) ^ 2 := by ring
        _ = (k : ℝ) ^ 2 := by rw [hsq]
    rw [hpow] at hmain
    apply Real.le_sqrt_of_sq_le
    have e1 : A * (1 + 256 * (⌊δ * Real.sqrt (k : ℝ)⌋₊ : ℝ) ^ 2 * E / M) =
        A * (1 + 256 * E / M * (⌊δ * Real.sqrt (k : ℝ)⌋₊ : ℝ) ^ 2) := by ring
    have e2 : A * (1 + 256 * (k : ℝ) ^ 2 * E / M) = A * (1 + 256 * E / M * (k : ℝ) ^ 2) := by ring
    rw [e1, e2]
    exact hmain

theorem large_N (K : ℕ) : ∃ N₂ : ℕ, ∀ N : ℕ, N₂ ≤ N →
    K ≤ max 1 ⌊Real.log (N : ℝ) ^ 2⌋₊ ∧
      ∀ l : ℕ, (l : ℝ) ≤ Real.sqrt ((max 1 ⌊Real.log (N : ℝ) ^ 2⌋₊ : ℕ) : ℝ) → l ^ 3 ≤ N := by
  refine ⟨⌈Real.exp ((K : ℝ) + 256)⌉₊, ?_⟩
  intro N hN
  have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have hNexp : Real.exp ((K : ℝ) + 256) ≤ (N : ℝ) := by
    have h1 : Real.exp ((K : ℝ) + 256) ≤ (⌈Real.exp ((K : ℝ) + 256)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈Real.exp ((K : ℝ) + 256)⌉₊ : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hNexp
  have hlog : (K : ℝ) + 256 ≤ Real.log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le hNpos]
    exact hNexp
  set t := Real.log (N : ℝ) with ht
  have ht1 : 1 ≤ t := by linarith
  have htsq : t ≤ t ^ 2 := by nlinarith
  have hfloor : K ≤ ⌊t ^ 2⌋₊ := by
    apply Nat.le_floor
    linarith
  refine ⟨le_trans hfloor (le_max_right _ _), ?_⟩
  intro l hl
  -- the natural number max 1 (floor (t^2)) is at most t^2
  have hmax : ((max 1 ⌊t ^ 2⌋₊ : ℕ) : ℝ) ≤ t ^ 2 := by
    have h1 : (⌊t ^ 2⌋₊ : ℝ) ≤ t ^ 2 := Nat.floor_le (sq_nonneg t)
    rcases max_cases 1 ⌊t ^ 2⌋₊ with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
      simp only [Nat.cast_one]
      linarith
    · rw [h]
      exact h1
  have hsqrt : Real.sqrt ((max 1 ⌊t ^ 2⌋₊ : ℕ) : ℝ) ≤ t := by
    rw [Real.sqrt_le_left (by linarith)]
    exact hmax
  have hlt : (l : ℝ) ≤ t := le_trans hl hsqrt
  have hl0 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
  -- t^3 ≤ exp t for t ≥ 256
  have hexp : t ^ 3 ≤ Real.exp t := by
    have h1 : t / 4 + 1 ≤ Real.exp (t / 4) := Real.add_one_le_exp _
    have h2 : Real.exp t = Real.exp (t / 4) ^ 4 := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have h3 : (t / 4) ^ 4 ≤ Real.exp (t / 4) ^ 4 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 4
    have h4 : t ^ 3 ≤ (t / 4) ^ 4 := by
      have : (t / 4) ^ 4 = t ^ 3 * (t / 256) := by ring
      rw [this]
      have h5 : 1 ≤ t / 256 := by
        rw [le_div_iff₀ (by norm_num)]
        linarith
      have h6 : 0 ≤ t ^ 3 := by positivity
      nlinarith
    rw [h2]
    linarith
  have hNt : Real.exp t = (N : ℝ) := Real.exp_log hNpos
  have hcube : (l : ℝ) ^ 3 ≤ (N : ℝ) := by
    have : (l : ℝ) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ hl0 hlt 3
    linarith
  exact_mod_cast hcube

theorem div_step (s a b : ℝ) (hs : 0 ≤ s) (ha : 0 < a) (hab : a ≤ b) :
    s / (4 * b) ≤ s / (4 * a) := by
  apply div_le_div_of_nonneg_left hs (by positivity)
  linarith

theorem cent_step (m s l k : ℝ) (hm : 0 ≤ m * s) (hl : 0 < l) (hlk : l ≤ k) :
    m * s / (32 * k) ≤ m * s / (32 * l) := by
  apply div_le_div_of_nonneg_left hm (by positivity)
  linarith

end KwSqrtLower

theorem Conjectures.Goldbach.LiLiuMissPositiveRankSqrtLower : (by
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
    let k : ℕ → ℕ := fun N => max 1 ⌊(Real.log N) ^ 2⌋₊
    let mass : ℝ := ∫ u : ℝ, rho u ^ 2
    let energy : ℝ := ∫ u : ℝ, deriv rho u ^ 2
    let U : ℕ → ℝ := fun l =>
      Real.exp 2 / (2 * Real.pi) * (1 + 256 * (l : ℝ) ^ 2 * energy / mass)
    let rankAtLeast : (ℕ → ℝ) → ℕ → ℝ → Prop := fun mu l t =>
      ∃ ix : Fin l → ℕ, Function.Injective ix ∧ ∀ i, t < mu (ix i)
    let centralMass : ℕ → ℝ := fun N =>
      (∑ m ∈ (Finset.Ico 1 N).filter (fun m : ℕ =>
        (m : ℝ) / N ∈ Set.Icc (3 / 8 : ℝ) (5 / 8)),
        theta m * theta (N - m)) / N
    ∃ c : ℝ, 0 < c ∧ Multipliable twin ∧ 0 < mass ∧ ∃ N₀ : ℕ,
      ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Even N → Real.exp 10 < (N : ℝ) →
        localGRH N → centralMass N ≤ mass * sigma N / (32 * (k N : ℝ)) →
        ∃ (basis : HilbertBasis ℕ ℂ (H N)) (mu : ℕ → ℝ), spectrum N basis mu ∧
          rankAtLeast mu ⌈c * Real.sqrt (k N : ℝ)⌉₊ (sigma N / (4 * Real.sqrt (U (k N))))) := by
  classical
  have hR := Conjectures.Goldbach.RedTeamBSpectralRealLowRank
  dsimp only at hR ⊢
  obtain ⟨hmult, hmass, N₁, hR⟩ := hR
  obtain ⟨c, hc, K, hK⟩ := KwSqrtLower.abstract_step (Real.exp 2 / (2 * Real.pi))
    RTSpec.energy RTSpec.mass (by positivity) KwSqrtLower.energy_pos RTSpec.mass_pos
  obtain ⟨N₂, hN₂⟩ := KwSqrtLower.large_N K
  refine ⟨c, hc, hmult, hmass, max N₁ N₂, ?_⟩
  intro N inst hN hEven hLarge hGRH hcent
  have hsig : 1 ≤ GoldbachSpectral.singular N := GoldbachSpectral.singular_lower N
  have hsig0 : 0 ≤ GoldbachSpectral.singular N := le_trans zero_le_one hsig
  obtain ⟨basis, mu, hspec, hrank⟩ :=
    hR N (le_trans (le_max_left _ _) hN) hEven hLarge hGRH hsig
  refine ⟨basis, mu, hspec, ?_⟩
  obtain ⟨hKk, hcube⟩ := hN₂ N (le_trans (le_max_right _ _) hN)
  obtain ⟨l, hl1, hlk, hlsqrt, hceil, hU⟩ := hK _ hKk
  have hl0 : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl1
  have hUpos : 0 < RTSpec.U l := by
    have h1 := RTSpec.mass_pos
    have h2 := RTSpec.energy_nonneg
    unfold RTSpec.U
    positivity
  have hcent' := le_trans hcent
    (KwSqrtLower.cent_step RTSpec.mass (GoldbachSpectral.singular N) (l : ℝ) _
      (mul_nonneg RTSpec.mass_pos.le hsig0) hl0 hlk)
  obtain ⟨ix, hinj, hix⟩ := hrank l hl1 (hcube l hlsqrt) hcent'
  refine ⟨fun i => ix (Fin.castLE hceil i), fun a b hab => ?_, fun i => ?_⟩
  · exact Fin.castLE_injective hceil (hinj hab)
  · exact lt_of_le_of_lt
      (KwSqrtLower.div_step (GoldbachSpectral.singular N) (RTSpec.U l) _ hsig0 hUpos hU)
      (hix (Fin.castLE hceil i))
