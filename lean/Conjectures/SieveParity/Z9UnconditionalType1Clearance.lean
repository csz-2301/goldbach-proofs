import Mathlib
import Conjectures.SieveParity.Z9UnconditionalType1Clearance.OmittedEulerSW
import Conjectures.SieveParity.Z9UnconditionalType1Clearance.DivisorMoments
import Conjectures.SieveParity.Z9UnconditionalType1Clearance.Stratification
import Conjectures.SieveParity.Z9UnconditionalType1Clearance.LargeSieveCore

/-!
Unconditional double-large-sieve Type-I doubly-centered variance clearance
for `L-sieve-parity-z9-unconditional-type1-clearance`.
-/

open Complex Real Z9DivisorMoments Z9OmittedEulerSW Z9Stratification Z9LargeSieveCore
open scoped BigOperators

private lemma sq_add_le_two_sq (u v : ℝ) : (u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := by
  nlinarith only [sq_nonneg (u - v)]

private lemma sq_sub_le_two_sq (u v : ℝ) : (u - v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := by
  nlinarith only [sq_nonneg (u + v)]

private lemma z9_linear_comb (lhs s row_t s_lo s_hi i_lo i_hi h_sm h_lg b_row b_hir b_him b_sm b_lg : ℝ)
    (h1 : lhs ≤ 2 * s + 2 * row_t) (h2 : row_t ≤ b_row)
    (h3 : s ≤ 2 * s_lo + 2 * s_hi) (h4 : s_hi ≤ b_hir)
    (h5 : s_lo = i_lo + i_hi) (h6 : i_hi ≤ b_him)
    (h7 : i_lo ≤ 2 * h_sm + 2 * h_lg) (h8 : h_sm ≤ b_sm) (h9 : h_lg ≤ b_lg) :
    lhs ≤ 2 * b_row + 4 * b_hir + 4 * b_him + 8 * b_sm + 8 * b_lg := by
  linarith only [h1, h2, h3, h4, h5, h6, h7, h8, h9]

private lemma variance_le_second_moment {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hs : 0 < (s.card : ℝ)) :
    let mean : ℝ := (∑ x ∈ s, f x) / (s.card : ℝ)
    (∑ x ∈ s, (f x - mean) ^ 2) / (s.card : ℝ) ≤ (∑ x ∈ s, (f x) ^ 2) / (s.card : ℝ) := by
  intro mean
  have hsum : ∑ x ∈ s, (f x - mean) ^ 2 =
      (∑ x ∈ s, (f x) ^ 2) - (s.card : ℝ) * mean ^ 2 := by
    have hexp : ∑ x ∈ s, (f x - mean) ^ 2 =
        (∑ x ∈ s, (f x) ^ 2) - 2 * mean * (∑ x ∈ s, f x) + (s.card : ℝ) * mean ^ 2 := by
      have h1 : ∀ x, (f x - mean) ^ 2 = (f x) ^ 2 - 2 * mean * f x + mean ^ 2 := fun x => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul]
    have hmean_mul : ∑ x ∈ s, f x = (s.card : ℝ) * mean := by
      dsimp [mean]; field_simp [hs.ne']
    rw [hexp, hmean_mul]; ring
  apply div_le_div_of_nonneg_right _ hs.le
  rw [hsum]
  have hnn : 0 ≤ (s.card : ℝ) * mean ^ 2 := mul_nonneg hs.le (sq_nonneg _)
  linarith only [hnn]

private lemma doubly_centered_var_split (M L : ℕ) (hM_pos : 1 ≤ M)
    (A_mat : ℕ → ℕ → ℝ) (muN : ℕ → ℝ) :
    let μM : ℝ := (∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc L (2 * L), A_mat m n) / ((M * L : ℕ) : ℝ)
    let colMean (n : ℕ) : ℝ := (∑ m ∈ Finset.Ioc M (2 * M), A_mat m n) / (M : ℝ)
    let rowMean (m : ℕ) : ℝ := (∑ n ∈ Finset.Ioc L (2 * L), A_mat m n) / (L : ℝ)
    let S (m : ℕ) : ℝ := ∑ n ∈ Finset.Ioc L (2 * L), A_mat m n * muN n
    (∑ m ∈ Finset.Ioc M (2 * M),
        (∑ n ∈ Finset.Ioc L (2 * L), (A_mat m n - rowMean m - colMean n + μM) * muN n) ^ 2) / (M : ℝ) ≤
      2 * ((∑ m ∈ Finset.Ioc M (2 * M), (S m) ^ 2) / (M : ℝ)) +
      2 * (((∑ m ∈ Finset.Ioc M (2 * M), (rowMean m) ^ 2) / (M : ℝ)) *
        (∑ n ∈ Finset.Ioc L (2 * L), muN n) ^ 2) := by
  intro μM colMean rowMean S
  have hM_rpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hcardM : ((Finset.Ioc M (2 * M)).card : ℝ) = (M : ℝ) := by
    rw [Nat.card_Ioc]; exact_mod_cast (show 2 * M - M = M by omega)
  let S_bar : ℝ := (∑ m ∈ Finset.Ioc M (2 * M), S m) / (M : ℝ)
  have hcol_sum : ∑ n ∈ Finset.Ioc L (2 * L), colMean n * muN n = S_bar := by
    dsimp only [colMean, S_bar, S]
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hrow_eq : ∀ m,
      ∑ n ∈ Finset.Ioc L (2 * L), (A_mat m n - rowMean m - colMean n + μM) * muN n =
        (S m - S_bar) - (rowMean m - μM) * (∑ n ∈ Finset.Ioc L (2 * L), muN n) := by
    intro m
    have h1 : ∀ n, (A_mat m n - rowMean m - colMean n + μM) * muN n =
        A_mat m n * muN n - colMean n * muN n - (rowMean m - μM) * muN n := fun n => by ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hcol_sum]
  have hpt : ∀ m ∈ Finset.Ioc M (2 * M),
      (∑ n ∈ Finset.Ioc L (2 * L), (A_mat m n - rowMean m - colMean n + μM) * muN n) ^ 2 ≤
        2 * (S m - S_bar) ^ 2 + 2 * ((rowMean m - μM) ^ 2 * (∑ n ∈ Finset.Ioc L (2 * L), muN n) ^ 2) := by
    intro m _
    rw [hrow_eq m]
    exact (sq_sub_le_two_sq _ _).trans_eq (by rw [mul_pow])
  have hsum1 := (div_le_div_of_nonneg_right (Finset.sum_le_sum hpt) hM_rpos.le)
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsum1
  have hvar_S : (∑ m ∈ Finset.Ioc M (2 * M), (S m - S_bar) ^ 2) / (M : ℝ) ≤
      (∑ m ∈ Finset.Ioc M (2 * M), (S m) ^ 2) / (M : ℝ) := by
    have hv := variance_le_second_moment (Finset.Ioc M (2 * M)) S (by rw [hcardM]; exact hM_rpos)
    simpa only [hcardM, S_bar] using hv
  have hμM_eq : μM = (∑ m ∈ Finset.Ioc M (2 * M), rowMean m) / (M : ℝ) := by
    dsimp only [μM, rowMean]
    rw [← Finset.sum_div, div_div, Nat.cast_mul, mul_comm (L : ℝ)]
  have hvar_row : (∑ m ∈ Finset.Ioc M (2 * M), (rowMean m - μM) ^ 2) / (M : ℝ) ≤
      (∑ m ∈ Finset.Ioc M (2 * M), (rowMean m) ^ 2) / (M : ℝ) := by
    have hv := variance_le_second_moment (Finset.Ioc M (2 * M)) rowMean (by rw [hcardM]; exact hM_rpos)
    simpa only [hcardM, hμM_eq] using hv
  have hterm2 := mul_le_mul_of_nonneg_right hvar_row (sq_nonneg (∑ n ∈ Finset.Ioc L (2 * L), muN n))
  have hadd_div :
      (2 * ∑ m ∈ Finset.Ioc M (2 * M), (S m - S_bar) ^ 2 +
        2 * ((∑ m ∈ Finset.Ioc M (2 * M), (rowMean m - μM) ^ 2) *
          (∑ n ∈ Finset.Ioc L (2 * L), muN n) ^ 2)) / (M : ℝ) =
      2 * ((∑ m ∈ Finset.Ioc M (2 * M), (S m - S_bar) ^ 2) / (M : ℝ)) +
      2 * (((∑ m ∈ Finset.Ioc M (2 * M), (rowMean m - μM) ^ 2) / (M : ℝ)) *
        (∑ n ∈ Finset.Ioc L (2 * L), muN n) ^ 2) := by ring
  rw [hadd_div] at hsum1
  exact hsum1.trans (add_le_add (mul_le_mul_of_nonneg_left hvar_S (by norm_num))
    (mul_le_mul_of_nonneg_left hterm2 (by norm_num)))

theorem Conjectures.SieveParity.Z9UnconditionalType1Clearance : (letI := Classical.propDecidable; ∀ (δ A C_coef : ℝ) (k : ℕ), 0 < δ → δ < 1 / 2 → 0 < A → 0 ≤ C_coef → ∃ B K N0 : ℝ, 0 < B ∧ 0 < K ∧ Real.exp 2 ≤ N0 ∧ ∀ (N M L : ℕ) (c : ℕ → ℝ), Even N → N0 ≤ (N : ℝ) → (N : ℝ) ^ δ ≤ (M : ℝ) → (N : ℝ) ^ δ ≤ (L : ℝ) → (M : ℝ) * (L : ℝ) ≤ (N : ℝ) / 4 → (∀ r : ℕ, 1 ≤ r → |c r| ≤ ((Nat.divisors r).card : ℝ) ^ k * (Real.log (N : ℝ)) ^ C_coef) → let D : ℕ := ⌊Real.sqrt ((M * L : ℕ) : ℝ) / (Real.log (N : ℝ)) ^ B⌋₊; let A_D (m n : ℕ) : ℝ := ∑ r ∈ (Finset.Icc 1 D).filter (fun r => r ∣ (N - m * n)), c r; let μM : ℝ := (∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc L (2 * L), A_D m n) / ((M * L : ℕ) : ℝ); let muN (n : ℕ) : ℝ := (ArithmeticFunction.moebius n : ℝ); let colMean (n : ℕ) : ℝ := (∑ m ∈ Finset.Ioc M (2 * M), A_D m n) / (M : ℝ); let rowMean (m : ℕ) : ℝ := (∑ n ∈ Finset.Ioc L (2 * L), A_D m n) / (L : ℝ); (∑ m ∈ Finset.Ioc M (2 * M), (∑ n ∈ Finset.Ioc L (2 * L), (A_D m n - rowMean m - colMean n + μM) * muN n) ^ 2) / (M : ℝ) ≤ K * ((L : ℝ) ^ 2) / (Real.log (N : ℝ)) ^ A) := by
  classical
  intro δ A C_coef k hδ0 hδ1 hA hC
  -- 1. High tau(r) tail
  obtain ⟨B_τ, K_hi_r, N0_hi_r, hBτ, hK_hi_r, hN0_hi_r, hhi_r⟩ :=
    box_high_tau_r_tail δ A C_coef k hδ0 hδ1 hA hC
  let C_star : ℝ := (k : ℝ) * B_τ + C_coef
  have hCs : 0 ≤ C_star := by dsimp [C_star]; positivity
  -- 2. rowMean second moment and high tau(m) tail
  obtain ⟨B_m, K_row, E_row, K_hi_m, N0_box, hBm, hKrow, hErow, hK_hi_m, hN0_box, hbox⟩ :=
    box_rowMean_and_high_tau_m_bounds δ A C_coef k hδ0 hδ1 hA hC
  -- 3. Unconditional Mobius dyadic sum bound for the rowMean term
  obtain ⟨C_mu, N0_mu, hCmu, hN0_mu, hmu_bd⟩ :=
    moebius_dyadic_sum_bound δ ((A + E_row) / 2) hδ0 (by positivity)
  -- 4. Large-conductor L2 clearance
  obtain ⟨B₀, B_D, K_lg, N0_lg, hB₀, hB_D, hKlg, hN0_lg, hlg⟩ :=
    H_large_L2_bound δ A B_m C_star hδ0 hδ1 hA hBm.le hCs
  -- 5. Small-conductor pointwise clearance
  obtain ⟨K_sm, N0_sm, hKsm, hN0_sm, hsm⟩ :=
    H_small_pointwise_bound δ (A / 2) B_m B₀ C_star hδ0 hδ1 (by positivity) hBm.le hB₀.le hCs
  -- Assemble parameters B, K, N0
  let B_box : ℝ := C_coef + (2 ^ k : ℕ) + A / 2 + 2
  let B : ℝ := max B_box B_D
  let K : ℝ := 2 * (K_row * C_mu ^ 2) + 4 * K_hi_r + 4 * K_hi_m + 8 * K_sm ^ 2 + 8 * K_lg
  let N0 : ℝ := max N0_hi_r (max N0_box (max N0_mu (max N0_lg N0_sm)))
  refine ⟨B, K, N0, lt_of_lt_of_le hB_D (le_max_right _ _), by dsimp [K]; positivity,
    le_trans hN0_hi_r (le_max_left _ _), ?_⟩
  intro N M L c _hEven hN hM hL hML hc D A_D_loc μM muN colMean rowMean
  have hN_hi_r : N0_hi_r ≤ (N : ℝ) := (le_max_left _ _).trans hN
  have hN_box : N0_box ≤ (N : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN_mu : N0_mu ≤ (N : ℝ) := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  have hN_lg : N0_lg ≤ (N : ℝ) :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hN
  have hN_sm : N0_sm ≤ (N : ℝ) :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hN
  have hN_e2 : Real.exp 2 ≤ (N : ℝ) := hN0_hi_r.trans hN_hi_r
  have hlogN_ge2 : 2 ≤ Real.log (N : ℝ) := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hN_e2
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith only [hlogN_ge2]
  have hN_ge2 : 2 ≤ N := by
    have : (2 : ℝ) ≤ (N : ℝ) := by
      have he1 := Real.exp_one_gt_d9
      have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith only [he1, he2, hN_e2]
    exact_mod_cast this
  have hM_pos : 1 ≤ M := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ δ := Real.one_le_rpow (by exact_mod_cast le_trans (by norm_num : 1 ≤ 2) hN_ge2) hδ0.le
    exact_mod_cast h1.trans hM
  have hL_pos : 1 ≤ L := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ δ := Real.one_le_rpow (by exact_mod_cast le_trans (by norm_num : 1 ≤ 2) hN_ge2) hδ0.le
    exact_mod_cast h1.trans hL
  have hM_rpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hL_rpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have h4ML : 4 * M * L ≤ N := by
    have : (4 * M * L : ℝ) ≤ (N : ℝ) := by linarith only [hML]
    exact_mod_cast this
  have hD_le : (D : ℝ) ≤ Real.sqrt ((M * L : ℕ) : ℝ) / (Real.log (N : ℝ)) ^ B :=
    Nat.floor_le (by positivity)
  have hD_box : (D : ℝ) ≤ Real.sqrt ((M * L : ℕ) : ℝ) / (Real.log (N : ℝ)) ^ B_box :=
    hD_le.trans (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogN_ge2]) (le_max_left _ _)))
  have hD_lg : (D : ℝ) ≤ Real.sqrt ((M * L : ℕ) : ℝ) / (Real.log (N : ℝ)) ^ B_D :=
    hD_le.trans (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogN_ge2]) (le_max_right _ _)))
  have hDN : D ≤ N := by
    have hden : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ B_D :=
      Real.one_le_rpow (by linarith only [hlogN_ge2]) hB_D.le
    have h1 : (D : ℝ) ≤ Real.sqrt ((M * L : ℕ) : ℝ) := hD_lg.trans (div_le_self (Real.sqrt_nonneg _) hden)
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (by norm_num : 1 ≤ 2) hN_ge2
    have hsq : ((M * L : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by push_cast; nlinarith only [hML, hN1]
    have h2 : Real.sqrt ((M * L : ℕ) : ℝ) ≤ (N : ℝ) :=
      (Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_sq (by positivity)])
    exact_mod_cast h1.trans h2
  have hA_D_eq : ∀ m n, A_D_loc m n = Z9Stratification.A_D D N c m n := fun m n => by
    dsimp only [A_D_loc, Z9Stratification.A_D]
    congr 1; ext r; simp only [Finset.mem_filter]
  have hcardM : ((Finset.Ioc M (2 * M)).card : ℝ) = (M : ℝ) := by
    rw [Nat.card_Ioc]; exact_mod_cast (show 2 * M - M = M by omega)
  -- Step A: Algebraic doubly-centered decomposition into variance of row sums + rowMean * ∑ μ(n)
  let S (m : ℕ) : ℝ := ∑ n ∈ Finset.Ioc L (2 * L), A_D_loc m n * muN n
  have hsplit_var :
      (∑ m ∈ Finset.Ioc M (2 * M),
          (∑ n ∈ Finset.Ioc L (2 * L), (A_D_loc m n - rowMean m - colMean n + μM) * muN n) ^ 2) / (M : ℝ) ≤
        2 * ((∑ m ∈ Finset.Ioc M (2 * M), (S m) ^ 2) / (M : ℝ)) +
        2 * (((∑ m ∈ Finset.Ioc M (2 * M), (rowMean m) ^ 2) / (M : ℝ)) *
          (∑ n ∈ Finset.Ioc L (2 * L), muN n) ^ 2) :=
    doubly_centered_var_split M L hM_pos A_D_loc muN
  -- Step B: Bound the rowMean * ∑ μ(n) term!
  have hrow_term :
      ((∑ m ∈ Finset.Ioc M (2 * M), (rowMean m) ^ 2) / (M : ℝ)) *
          (∑ n ∈ Finset.Ioc L (2 * L), muN n) ^ 2 ≤
        (K_row * C_mu ^ 2) * ((L : ℝ) ^ 2) / (Real.log (N : ℝ)) ^ A := by
    have hbox_c := hbox N M L D c hN_box hM hL hML hD_box hc
    have hrow_eq_AD : ∀ m, rowMean m = (∑ n ∈ Finset.Ioc L (2 * L), Z9Stratification.A_D D N c m n) / (L : ℝ) := fun m => by
      dsimp only [rowMean]; congr 1; exact Finset.sum_congr rfl fun n _ => hA_D_eq m n
    have hrow_bd : (∑ m ∈ Finset.Ioc M (2 * M), (rowMean m) ^ 2) / (M : ℝ) ≤
        K_row * (Real.log (N : ℝ)) ^ E_row := by
      simp_rw [hrow_eq_AD]; exact hbox_c.1
    have h2L_le_N : 2 * (L : ℝ) ≤ (N : ℝ) := by
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
      nlinarith only [hML, hM1]
    have hmu1 := hmu_bd N L hN_mu hL h2L_le_N
    have hmu_sq : (∑ n ∈ Finset.Ioc L (2 * L), muN n) ^ 2 ≤
        C_mu ^ 2 * ((L : ℝ) ^ 2) / (Real.log (N : ℝ)) ^ (A + E_row) := by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hmu1 2
      rw [sq_abs, div_pow, mul_pow, ← Real.rpow_natCast ((Real.log (N : ℝ)) ^ ((A + E_row) / 2)) 2,
        ← Real.rpow_mul hlogN_pos.le, show (A + E_row) / 2 * ((2 : ℕ) : ℝ) = A + E_row by push_cast; ring] at hsq
      exact hsq
    calc
      _ ≤ (K_row * (Real.log (N : ℝ)) ^ E_row) *
            (C_mu ^ 2 * ((L : ℝ) ^ 2) / (Real.log (N : ℝ)) ^ (A + E_row)) :=
          mul_le_mul hrow_bd hmu_sq (sq_nonneg _) (by positivity)
      _ = (K_row * C_mu ^ 2) * ((L : ℝ) ^ 2) / (Real.log (N : ℝ)) ^ A := by
          rw [Real.rpow_add hlogN_pos]
          field_simp [(Real.rpow_pos_of_pos hlogN_pos E_row).ne', (Real.rpow_pos_of_pos hlogN_pos A).ne']
  -- Step C: Split c = c_lo + c_hi at tau(r) ≤ (log N)^B_τ!
  let c_hi (r : ℕ) : ℝ := if (Real.log (N : ℝ)) ^ B_τ < (tau r : ℝ) then c r else 0
  let c_lo (r : ℕ) : ℝ := if (Real.log (N : ℝ)) ^ B_τ < (tau r : ℝ) then 0 else c r
  let S_hi (m : ℕ) : ℝ := ∑ n ∈ Finset.Ioc L (2 * L), Z9Stratification.A_D D N c_hi m n * muN n
  let S_lo (m : ℕ) : ℝ := ∑ n ∈ Finset.Ioc L (2 * L), Z9Stratification.A_D D N c_lo m n * muN n
  have hS_add : ∀ m, S m = S_lo m + S_hi m := by
    intro m
    dsimp only [S, S_lo, S_hi]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hA_D_eq m n, ← add_mul]
    congr 1
    unfold Z9Stratification.A_D
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [c_lo, c_hi]; split_ifs <;> ring
  have hS_split :
      (∑ m ∈ Finset.Ioc M (2 * M), (S m) ^ 2) / (M : ℝ) ≤
        2 * ((∑ m ∈ Finset.Ioc M (2 * M), (S_lo m) ^ 2) / (M : ℝ)) +
        2 * ((∑ m ∈ Finset.Ioc M (2 * M), (S_hi m) ^ 2) / (M : ℝ)) := by
    have hpt : ∀ m ∈ Finset.Ioc M (2 * M), (S m) ^ 2 ≤ 2 * (S_lo m) ^ 2 + 2 * (S_hi m) ^ 2 := by
      intro m _
      rw [hS_add m]
      exact sq_add_le_two_sq (S_lo m) (S_hi m)
    have h1 := div_le_div_of_nonneg_right (Finset.sum_le_sum hpt) hM_rpos.le
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    exact h1.trans_eq (by ring)
  have hS_hi_bd :
      (∑ m ∈ Finset.Ioc M (2 * M), (S_hi m) ^ 2) / (M : ℝ) ≤
        K_hi_r * ((L : ℝ) ^ 2) / (Real.log (N : ℝ)) ^ A :=
    hhi_r N M L D c hN_hi_r hM hL hML hD_box hc
  -- Step D: Split S_lo over m into I_lo (tau m ≤ (log N)^B_m) and I_hi ((log N)^B_m < tau m)!
  let I_lo := (Finset.Ioc M (2 * M)).filter (fun m => (tau m : ℝ) ≤ (Real.log (N : ℝ)) ^ B_m)
  let I_hi := (Finset.Ioc M (2 * M)).filter (fun m => (Real.log (N : ℝ)) ^ B_m < (tau m : ℝ))
  have hI_split :
      (∑ m ∈ Finset.Ioc M (2 * M), (S_lo m) ^ 2) / (M : ℝ) =
        (∑ m ∈ I_lo, (S_lo m) ^ 2) / (M : ℝ) + (∑ m ∈ I_hi, (S_lo m) ^ 2) / (M : ℝ) := by
    rw [← add_div]
    congr 1
    have hnot : I_hi = (Finset.Ioc M (2 * M)).filter (fun m => ¬ (tau m : ℝ) ≤ (Real.log (N : ℝ)) ^ B_m) := by
      ext m; simp only [I_hi, Finset.mem_filter, not_le]
    rw [hnot]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hc_lo_div : ∀ r : ℕ, 1 ≤ r → |c_lo r| ≤ ((tau r : ℝ) ^ k) * (Real.log (N : ℝ)) ^ C_coef := by
    intro r hr; dsimp only [c_lo]; split_ifs
    · rw [abs_zero]; positivity
    · exact hc r hr
  have hc_lo_star : ∀ r : ℕ, 1 ≤ r → |c_lo r| ≤ (Real.log (N : ℝ)) ^ C_star := by
    intro r hr; dsimp only [c_lo]
    by_cases hgt : (Real.log (N : ℝ)) ^ B_τ < (tau r : ℝ)
    · rw [if_pos hgt, abs_zero]; positivity
    · rw [if_neg hgt]
      have hle : (tau r : ℝ) ≤ (Real.log (N : ℝ)) ^ B_τ := not_lt.mp hgt
      calc
        |c r| ≤ ((tau r : ℝ) ^ k) * (Real.log (N : ℝ)) ^ C_coef := hc r hr
        _ ≤ (((Real.log (N : ℝ)) ^ B_τ) ^ k) * (Real.log (N : ℝ)) ^ C_coef :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle k) (by positivity)
        _ = (Real.log (N : ℝ)) ^ C_star := by
            dsimp only [C_star]
            rw [← Real.rpow_natCast ((Real.log (N : ℝ)) ^ B_τ) k,
              ← Real.rpow_mul hlogN_pos.le, ← Real.rpow_add hlogN_pos, mul_comm B_τ]
  have hI_hi_bd :
      (∑ m ∈ I_hi, (S_lo m) ^ 2) / (M : ℝ) ≤
        K_hi_m * ((L : ℝ) ^ 2) / (Real.log (N : ℝ)) ^ A :=
    (hbox N M L D c_lo hN_box hM hL hML hD_box hc_lo_div).2
  -- Step E: On I_lo, split S_lo(m) = H_sm(m) + H_lg(m) via H_full_eq_band_split!
  let Q₀ : ℕ := ⌊(Real.log (N : ℝ)) ^ B₀⌋₊
  have hI_lo_split :
      (∑ m ∈ I_lo, (S_lo m) ^ 2) / (M : ℝ) ≤
        2 * ((∑ m ∈ I_lo, ‖H_band D N L (fun q => q ≤ Q₀) c_lo m‖ ^ 2) / (M : ℝ)) +
        2 * ((∑ m ∈ I_lo, ‖H_band D N L (fun q => ¬ q ≤ Q₀) c_lo m‖ ^ 2) / (M : ℝ)) := by
    have hpt : ∀ m ∈ I_lo,
        (S_lo m) ^ 2 ≤
          2 * ‖H_band D N L (fun q => q ≤ Q₀) c_lo m‖ ^ 2 +
          2 * ‖H_band D N L (fun q => ¬ q ≤ Q₀) c_lo m‖ ^ 2 := by
      intro m hm
      have hm_le : m ≤ 2 * M := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).2
      have hmN : m * (2 * L) ≤ N := by
        have h1 : m * (2 * L) ≤ (2 * M) * (2 * L) := Nat.mul_le_mul_right (2 * L) hm_le
        have h2 : (2 * M) * (2 * L) = 4 * M * L := by ring
        omega
      have heq := H_full_eq_band_split (D := D) (N := N) (L := L) (Q₀ := Q₀) (m := m) (c := c_lo) hmN
      have hnorm_eq : (S_lo m) ^ 2 = ‖((S_lo m : ℝ) : ℂ)‖ ^ 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [hnorm_eq]
      have htri : ‖((S_lo m : ℝ) : ℂ)‖ ≤
          ‖H_band D N L (fun q => q ≤ Q₀) c_lo m‖ + ‖H_band D N L (fun q => ¬ q ≤ Q₀) c_lo m‖ := by
        change ‖((∑ n ∈ Finset.Ioc L (2 * L), Z9Stratification.A_D D N c_lo m n * (ArithmeticFunction.moebius n : ℝ) : ℝ) : ℂ)‖ ≤ _
        rw [heq]; exact norm_add_le _ _
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      exact hsq.trans (sq_add_le_two_sq _ _)
    have h1 := div_le_div_of_nonneg_right (Finset.sum_le_sum hpt) hM_rpos.le
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    exact h1.trans_eq (by ring)
  have hH_sm_bd :
      (∑ m ∈ I_lo, ‖H_band D N L (fun q => q ≤ Q₀) c_lo m‖ ^ 2) / (M : ℝ) ≤
        K_sm ^ 2 * ((L : ℝ) ^ 2) / (Real.log (N : ℝ)) ^ A := by
    have hpt : ∀ m ∈ I_lo,
        ‖H_band D N L (fun q => q ≤ Q₀) c_lo m‖ ^ 2 ≤
          K_sm ^ 2 * ((L : ℝ) ^ 2) / (Real.log (N : ℝ)) ^ A := by
      intro m hm
      have hmf := Finset.mem_filter.mp hm
      have hbd := hsm N M L D c_lo m hN_sm hM hL hML hDN hc_lo_star hmf.1 hmf.2
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hbd 2
      rw [div_pow, mul_pow, ← Real.rpow_natCast ((Real.log (N : ℝ)) ^ (A / 2)) 2,
        ← Real.rpow_mul hlogN_pos.le, show A / 2 * ((2 : ℕ) : ℝ) = A by push_cast; ring] at hsq
      exact hsq
    have hcard_le : (I_lo.card : ℝ) ≤ (M : ℝ) := by
      rw [← hcardM]; exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    calc
      (∑ m ∈ I_lo, ‖H_band D N L (fun q => q ≤ Q₀) c_lo m‖ ^ 2) / (M : ℝ)
        ≤ (∑ _m ∈ I_lo, (K_sm ^ 2 * ((L : ℝ) ^ 2) / (Real.log (N : ℝ)) ^ A)) / (M : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum hpt) hM_rpos.le
      _ = ((I_lo.card : ℝ) / (M : ℝ)) * (K_sm ^ 2 * ((L : ℝ) ^ 2) / (Real.log (N : ℝ)) ^ A) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 1 * (K_sm ^ 2 * ((L : ℝ) ^ 2) / (Real.log (N : ℝ)) ^ A) :=
          mul_le_mul_of_nonneg_right ((div_le_one hM_rpos).mpr hcard_le) (by positivity)
      _ = _ := one_mul _
  have hH_lg_bd :
      (∑ m ∈ I_lo, ‖H_band D N L (fun q => ¬ q ≤ Q₀) c_lo m‖ ^ 2) / (M : ℝ) ≤
        K_lg * ((L : ℝ) ^ 2) / (Real.log (N : ℝ)) ^ A :=
    hlg N M L D c_lo hN_lg hM hL hML hD_lg hc_lo_star
  -- Step F: Final linear combination!
  have hfinal_sum := z9_linear_comb _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hsplit_var hrow_term hS_split hS_hi_bd hI_split hI_hi_bd hI_lo_split hH_sm_bd hH_lg_bd
  exact hfinal_sum.trans_eq (by dsimp only [K]; ring)
