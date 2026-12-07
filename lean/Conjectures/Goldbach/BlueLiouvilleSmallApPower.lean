import Conjectures.Goldbach.LiouvilleReflectedMoments
import Mathlib

open Filter Finset ArithmeticFunction
open scoped Classical Topology


private lemma abs_moebius_le_one (m : ℕ) : |(ArithmeticFunction.moebius m : ℝ)| ≤ 1 := by
  by_cases h : Squarefree m
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    push_cast
    rw [abs_pow, abs_neg, abs_one, one_pow]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
    simp

private lemma dyadic_j0_fixed_exponent :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ q r a x : ℕ, 0 < q → r < q → 0 < a → Nat.Coprime r q → Nat.Coprime N a →
        (q : ℝ) ≤ Real.log ((N : ℝ) + 2) → (a : ℝ) ≤ 4 * Real.log ((N : ℝ) + 2) ^ 3 →
        GoldbachOffline.DyadicBand.cutoff N ≤ x → 2 * x < N →
        |GoldbachOffline.MassWindows.window
            (GoldbachOffline.WeightedWindows.lambdaWeight
              (GoldbachOffline.BlueVMWindows.maskMoment N q r a 0 (Real.log (Real.log (N : ℝ)))))
            x (2 * x)| ≤ (C / (Real.log (N : ℝ)) ^ (1 / 640 : ℝ)) * (x : ℝ) := by
  have hGRH := GoldbachOffline.BlueDyadicOnly.tight_half_plane_of_pinned_GRH
  obtain ⟨k, hk, hV⟩ := GoldbachOffline.BlueVaughan.signed_dyadic_vaughan_tight_progressions
    (Θ := (3 / 4 : ℝ)) (by norm_num) (by norm_num)
    (GoldbachOffline.BlueDyadicOnly.tight_polylog_grh_of_half hGRH)
    0 (show (0 : ℝ) < 1 / 20 by norm_num)
  have hRows : GoldbachOffline.BlueDyadicOnly.GenuineTightPolylogProgressions (1 / 20 : ℝ) 0 k :=
    GoldbachOffline.SparseMarkedAssembly.genuine_tight_polylog_of_two_groups (j := 0) (k := k)
      (by omega)
      (fun K _ => GoldbachOffline.SparseMarkedAssembly.tight_first_group (j := 0) (by omega) k K)
      (fun K _ => GoldbachOffline.SparseMarkedAssembly.tight_second_group (j := 0) (by omega) k K)
  obtain ⟨C₀, hC₀, x₁, hRow⟩ := hRows
  obtain ⟨C, hC, x₀, _hx₀, hVaughan⟩ := hV hC₀
  have hmin : min ((1 / 20 : ℝ) / 2) (1 / 640 : ℝ) = (1 / 640 : ℝ) := by norm_num
  set δ : ℝ := 1 / 640
  refine ⟨C * 2 ^ δ, by positivity, ?_⟩
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hNat
  have hlogLog := Real.tendsto_log_atTop.comp hlog
  have hThreshold := GoldbachOffline.DyadicBand.eventually_all_blocks (eventually_ge_atTop (max x₀ x₁))
  filter_upwards [GoldbachOffline.DyadicBand.eventually_vaughan_band_geometry,
    GoldbachOffline.DyadicBand.eventually_tightBlockCaps,
    GoldbachOffline.BlueDyadicOnly.eventually_blue_residue_log_cap,
    GoldbachOffline.DyadicBand.eventually_band, hThreshold,
    hlogLog.eventually_ge_atTop 1, eventually_ge_atTop (2 : ℕ)]
    with N hGeo hTightGeo hLogGeo hBand hLarge hL hN
  intro hEven q r a x hq hr ha hqr hNa hqSize haSize hx hNx
  obtain ⟨Ch, hCh, hRoom, hChL, hNCh, hqRoom, haPool⟩ := hGeo x q a hx hqSize haSize
  have hx₁ : 1 ≤ x := by
    have := hBand.1
    omega
  have hPool := GoldbachOffline.SquareMask.pool_avoids_of_small (h := N) hx₁ ha haPool
  have hCaps := hTightGeo x a q Ch hx hqSize haSize hChL hNCh
  have hRLog := hLogGeo x q hx hqSize
  have : NeZero q := ⟨hq.ne'⟩
  have hx0 : x₀ ≤ x := (le_max_left x₀ x₁).trans (hLarge x hx)
  have hx1 : x₁ ≤ x := (le_max_right x₀ x₁).trans (hLarge x hx)
  have hUn : |∑ n ∈ Ioc x (2 * x), vonMangoldt n * GoldbachOffline.BlueVaughan.blueWeight q r N a 0 n| ≤
      C * (x : ℝ) * (Real.log (x : ℝ)) ^ (-δ) := by
    have htmp := hVaughan x N Ch a q r hx0 hCh hRoom hChL hNx hNCh ha hNa.symm hPool hqRoom hqr
      (fun J hJ q' N1 N2 hq' hqSize' hqH hNN hN₂ => by
        have he : 2 * GoldbachTypeI.q0z (3 / 4 : ℝ) = 1 / 20 := by
          norm_num [GoldbachTypeI.q0z]
        rw [he] at hqSize'
        have hhCh : (N : ℝ) ≤ (Ch : ℝ) * (x : ℝ) := by exact_mod_cast hNCh
        have hhPolylog : (N : ℝ) ≤ 65 * (x : ℝ) * (Real.log (x : ℝ)) ^ 6 := by
          refine hhCh.trans ((mul_le_mul_of_nonneg_right hChL (by positivity)).trans_eq ?_)
          rw [Real.rpow_ofNat]
          ring
        exact hRow x N a q r hx1 hNx hhPolylog hEven ha hNa.symm hPool hqRoom hqr hRLog hCaps
          J hJ q' N1 N2 hq' hqSize' hqH hNN hN₂)
    simpa only [hmin, δ] using htmp
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hxlog : Real.log (N : ℝ) / 2 ≤ Real.log (x : ℝ) := (hBand.2.2 x hx).1
  have hRate : (Real.log (x : ℝ)) ^ (-δ) ≤ (Real.log (N : ℝ) / 2) ^ (-δ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hxlog (by dsimp only [δ]; norm_num)
  rw [GoldbachOffline.BlueDyadicOnly.dyadic_maskMoment_eq_vaughan_div hr, pow_zero, div_one]
  calc
    |∑ n ∈ Ioc x (2 * x), vonMangoldt n * GoldbachOffline.BlueVaughan.blueWeight q r N a 0 n|
        ≤ C * (x : ℝ) * (Real.log (x : ℝ)) ^ (-δ) := hUn
    _ ≤ C * (x : ℝ) * (Real.log (N : ℝ) / 2) ^ (-δ) :=
          mul_le_mul_of_nonneg_left hRate (by positivity)
    _ = (C * 2 ^ δ / (Real.log (N : ℝ)) ^ δ) * (x : ℝ) := by
          rw [Real.rpow_neg (by positivity : 0 ≤ Real.log (N : ℝ) / 2),
            Real.div_rpow hlogN.le (by norm_num : (0 : ℝ) ≤ 2), inv_div]
          ring

private lemma card_primes_lt_le_five_div_log :
    ∀ᶠ N : ℕ in atTop, (((Finset.range N).filter Nat.Prime).card : ℝ) ≤
      5 * (N : ℝ) / Real.log (N : ℝ) := by
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hSmall := ((isLittleO_log_rpow_atTop (r := (1 / 2 : ℝ)) (by norm_num)).bound
    (show (0 : ℝ) < 1 by norm_num)).filter_mono hNat
  filter_upwards [eventually_ge_atTop (4 : ℕ), hSmall] with N hN hs
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hsub : (Finset.range N).filter Nat.Prime ⊆ (Finset.range (N + 1)).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  have hpi : (((Finset.range N).filter Nat.Prime).card : ℝ) ≤ (Nat.primeCounting N : ℝ) := by
    have h1 : ((Finset.range N).filter Nat.Prime).card ≤ ((Finset.range (N + 1)).filter Nat.Prime).card :=
      Finset.card_le_card hsub
    have h2 : ((Finset.range (N + 1)).filter Nat.Prime).card = Nat.primeCounting N := by
      rw [← Nat.primesLE_eq_filter_range, Nat.primesLE_card_eq_primeCounting]
    rw [h2] at h1
    exact_mod_cast h1
  have hcheb : (Nat.primeCounting N : ℝ) ≤
      Real.log 4 * (N : ℝ) / Real.log (Real.sqrt (N : ℝ)) + Real.sqrt (N : ℝ) := by
    have h := Chebyshev.pi_le_log4_mul_div hN1
    simpa only [Nat.floor_natCast] using h
  have hlog_sqrt : Real.log (Real.sqrt (N : ℝ)) = Real.log (N : ℝ) / 2 := Real.log_sqrt hN0.le
  have hlog4 : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  have hterm1 : Real.log 4 * (N : ℝ) / Real.log (Real.sqrt (N : ℝ)) ≤ 4 * (N : ℝ) / Real.log (N : ℝ) := by
    rw [hlog_sqrt]
    have hrew : Real.log 4 * (N : ℝ) / (Real.log (N : ℝ) / 2) = (2 * Real.log 4) * ((N : ℝ) / Real.log (N : ℝ)) := by
      field_simp
    have hrew2 : 4 * (N : ℝ) / Real.log (N : ℝ) = 4 * ((N : ℝ) / Real.log (N : ℝ)) := by ring
    rw [hrew, hrew2]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hlog_le_sqrt : Real.log (N : ℝ) ≤ Real.sqrt (N : ℝ) := by
    change ‖Real.log (N : ℝ)‖ ≤ 1 * ‖(N : ℝ) ^ (1 / 2 : ℝ)‖ at hs
    rw [Real.sqrt_eq_rpow]
    simpa only [Real.norm_eq_abs, abs_of_pos hlog_pos,
      abs_of_nonneg (Real.rpow_nonneg hN0.le _), one_mul] using hs
  have hterm2 : Real.sqrt (N : ℝ) ≤ (N : ℝ) / Real.log (N : ℝ) := by
    rw [le_div_iff₀ hlog_pos]
    calc
      Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_le_sqrt (Real.sqrt_nonneg _)
      _ = (N : ℝ) := Real.mul_self_sqrt hN0.le
  have hsum5 : 4 * (N : ℝ) / Real.log (N : ℝ) + (N : ℝ) / Real.log (N : ℝ) =
      5 * (N : ℝ) / Real.log (N : ℝ) := by ring
  linarith

private lemma moebius_square_small_ap_power :
  (by
    classical
    exact
      ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      let P := (Finset.range (N-1)).filter Nat.Prime
      ∀ y a q r : ℕ, y ≤ N-2 → 1 ≤ a → (a:ℝ) ≤ Real.log N → 1 ≤ q → (q:ℝ) ≤ Real.log N → r < q →
      |∑ p ∈ P.filter (fun p => p ≤ y ∧ p % q = r ∧ a^2 ∣ N-p), (ArithmeticFunction.moebius ((N-p)/a^2) : ℝ)| ≤ K*N/(Real.log N)^(1+1/640:ℝ)) := by
  obtain ⟨C, hC, hDyadic⟩ := dyadic_j0_fixed_exponent
  set K : ℝ := GoldbachOffline.DebtScale.bottomCoeff + 4 * C + 21
  have hK_pos : 0 < K := by
    have hb := GoldbachOffline.DebtScale.bottomCoeff_nonneg
    dsimp only [K]
    linarith
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hNat
  have hlogLog := Real.tendsto_log_atTop.comp hlog
  have hlogSq := ((isLittleO_log_rpow_atTop (r := (1 / 2 : ℝ)) (by norm_num)).bound
    (show (0 : ℝ) < 1 by norm_num)).filter_mono hNat
  have hAll : ∀ᶠ N : ℕ in atTop,
      4 ≤ N ∧
      1 ≤ Real.log (N : ℝ) ∧
      1 ≤ Real.log (Real.log (N : ℝ)) ∧
      (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) ∧
      (((Finset.range N).filter Nat.Prime).card : ℝ) ≤ 5 * (N : ℝ) / Real.log (N : ℝ) ∧
      GoldbachOffline.FiniteSignedBudget.scalarDebt N (GoldbachOffline.DyadicBand.cutoff N)
        (Real.log (N : ℝ) / 2) (C / (Real.log (N : ℝ)) ^ (1 / 640 : ℝ)) ≤
        GoldbachOffline.DebtScale.bottomCoeff * (N : ℝ) / (Real.log (N : ℝ)) ^ 4 +
          4 * C * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 + 1 / 640 : ℝ) ∧
      (0 < GoldbachOffline.DyadicBand.cutoff N ∧
        GoldbachOffline.DyadicBand.cutoff N ≤ N ∧
        ∀ x : ℕ, GoldbachOffline.DyadicBand.cutoff N ≤ x →
          Real.log (N : ℝ) / 2 ≤ Real.log (x : ℝ) ∧
          (N : ℝ) ≤ 64 * (x : ℝ) * (Real.log (x : ℝ)) ^ 6 ∧ 16 * N ≤ x ^ 2) ∧
      (Even N → ∀ q r a x : ℕ, 0 < q → r < q → 0 < a → Nat.Coprime r q → Nat.Coprime N a →
        (q : ℝ) ≤ Real.log ((N : ℝ) + 2) → (a : ℝ) ≤ 4 * Real.log ((N : ℝ) + 2) ^ 3 →
        GoldbachOffline.DyadicBand.cutoff N ≤ x → 2 * x < N →
        |GoldbachOffline.MassWindows.window
            (GoldbachOffline.WeightedWindows.lambdaWeight
              (GoldbachOffline.BlueVMWindows.maskMoment N q r a 0 (Real.log (Real.log (N : ℝ)))))
            x (2 * x)| ≤ (C / (Real.log (N : ℝ)) ^ (1 / 640 : ℝ)) * (x : ℝ)) := by
    filter_upwards [eventually_ge_atTop (4 : ℕ), hlog.eventually_ge_atTop 1,
      hlogLog.eventually_ge_atTop 1, hlogSq, card_primes_lt_le_five_div_log,
      GoldbachOffline.DebtScale.eventually_scalar_debt C (1 / 640 : ℝ) hC,
      GoldbachOffline.DyadicBand.eventually_band, hDyadic]
      with N hN4 hlog1 hLL1 hls hpi hdebt hband hdy
    change 1 ≤ Real.log (N : ℝ) at hlog1
    change 1 ≤ Real.log (Real.log (N : ℝ)) at hLL1
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
    have hlog_le_sqrt : Real.log (N : ℝ) ≤ Real.sqrt (N : ℝ) := by
      change ‖Real.log (N : ℝ)‖ ≤ 1 * ‖(N : ℝ) ^ (1 / 2 : ℝ)‖ at hls
      rw [Real.sqrt_eq_rpow]
      simpa only [Real.norm_eq_abs, abs_of_pos hlog_pos,
        abs_of_nonneg (Real.rpow_nonneg hN0.le _), one_mul] using hls
    have hlog2_le_N : (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) := by
      calc
        (Real.log (N : ℝ)) ^ 2 ≤ (Real.sqrt (N : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hlog_pos.le hlog_le_sqrt 2
        _ = (N : ℝ) := Real.sq_sqrt hN0.le
    exact ⟨hN4, hlog1, hLL1, hlog2_le_N, hpi, hdebt, hband, hdy⟩
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hAll
  refine ⟨K, hK_pos, max N₁ 4, le_max_right N₁ 4, ?_⟩
  intro N hN hEven
  dsimp only
  obtain ⟨hN4, hlog1, hLL1, hlog2_le_N, hpi, hdebt, hband, hdy⟩ := hN₁ N ((le_max_left N₁ 4).trans hN)
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hpow_le_2 : (Real.log (N : ℝ)) ^ (1 + 1 / 640 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hlog1 (by norm_num)
  have hpow_le_4 : (Real.log (N : ℝ)) ^ (1 + 1 / 640 : ℝ) ≤ (Real.log (N : ℝ)) ^ 4 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hlog1 (by norm_num)
  have hone_le_target : (1 : ℝ) ≤ K * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 + 1 / 640 : ℝ) := by
    have hK1 : (1 : ℝ) ≤ K := by
      have hb := GoldbachOffline.DebtScale.bottomCoeff_nonneg
      dsimp only [K]
      linarith
    have h1 : (Real.log (N : ℝ)) ^ (1 + 1 / 640 : ℝ) ≤ (N : ℝ) := le_trans hpow_le_2 hlog2_le_N
    have h2 : (1 : ℝ) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ (1 + 1 / 640 : ℝ) :=
      (one_le_div (Real.rpow_pos_of_pos hlog_pos _)).mpr h1
    have h3 : (N : ℝ) / (Real.log (N : ℝ)) ^ (1 + 1 / 640 : ℝ) ≤
        K * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 + 1 / 640 : ℝ) := by
      rw [mul_div_assoc]
      exact le_mul_of_one_le_left (by positivity) hK1
    exact le_trans h2 h3
  intro y a q r hy ha1 haLog hq1 hqLog hrq
  set P := (Finset.range (N - 1)).filter Nat.Prime
  set S := P.filter (fun p => p ≤ y ∧ p % q = r ∧ a ^ 2 ∣ N - p)
  have hcard_le_one_bound : S.card ≤ 1 →
      |∑ p ∈ S, (ArithmeticFunction.moebius ((N - p) / a ^ 2) : ℝ)| ≤
        K * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 + 1 / 640 : ℝ) := by
    intro hcard1
    have htri : |∑ p ∈ S, (ArithmeticFunction.moebius ((N - p) / a ^ 2) : ℝ)| ≤ (S.card : ℝ) := by
      calc
        |∑ p ∈ S, (ArithmeticFunction.moebius ((N - p) / a ^ 2) : ℝ)|
            ≤ ∑ p ∈ S, |(ArithmeticFunction.moebius ((N - p) / a ^ 2) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ S, (1 : ℝ) := Finset.sum_le_sum fun p _ => abs_moebius_le_one _
        _ = (S.card : ℝ) := by simp
    have hcard1_r : (S.card : ℝ) ≤ 1 := by exact_mod_cast hcard1
    exact le_trans (le_trans htri hcard1_r) hone_le_target
  by_cases hrc : Nat.Coprime r q
  · by_cases hNa : Nat.Coprime N a
    · have hS_eq : S = GoldbachOffline.DampedLayers.selected N 0 y q r a := by
        ext p
        simp only [S, P, GoldbachOffline.DampedLayers.selected, Finset.mem_filter,
          Finset.mem_range, Finset.mem_Ioc]
        constructor
        · rintro ⟨⟨hpN, hp_prime⟩, hpy, hmod, hdvd⟩
          exact ⟨⟨hp_prime.pos, hpy⟩, hp_prime, by omega, hmod, hdvd⟩
        · rintro ⟨⟨_, hpy⟩, hp_prime, _, hmod, hdvd⟩
          exact ⟨⟨by omega, hp_prime⟩, hpy, hmod, hdvd⟩
      have hsum_eq :
          ∑ p ∈ S, (ArithmeticFunction.moebius ((N - p) / a ^ 2) : ℝ) =
            GoldbachOffline.RawSigned.raw (GoldbachOffline.DampedLayers.selected N 0 y q r a)
              (fun p => (ArithmeticFunction.moebius ((N - p) / a ^ 2) : ℝ))
              (fun p => ArithmeticFunction.cardFactors ((N - p) / a ^ 2)) 0 := by
        rw [hS_eq]
        unfold GoldbachOffline.RawSigned.raw
        simp only [pow_zero, mul_one]
      have hlog_le : Real.log (N : ℝ) ≤ Real.log ((N : ℝ) + 2) :=
        Real.log_le_log hN0 (by linarith)
      have hqSize : (q : ℝ) ≤ Real.log ((N : ℝ) + 2) := le_trans hqLog hlog_le
      have haSize : (a : ℝ) ≤ 4 * Real.log ((N : ℝ) + 2) ^ 3 := by
        have hL2 : 1 ≤ Real.log ((N : ℝ) + 2) := le_trans hlog1 hlog_le
        have h1 : Real.log ((N : ℝ) + 2) ≤ Real.log ((N : ℝ) + 2) ^ 3 := by
          have := pow_le_pow_right₀ hL2 (show 1 ≤ 3 by decide)
          simpa only [pow_one] using this
        linarith [le_trans haLog hlog_le]
      have hwin := GoldbachOffline.BlueVMWindows.masked_moment_window N q r a 0
        (A := GoldbachOffline.DyadicBand.cutoff N)
        hband.1 (by omega : 2 ≤ N) (by omega : 0 ≤ 2)
        (γ := Real.log (N : ℝ) / 2) (η := C / (Real.log (N : ℝ)) ^ (1 / 640 : ℝ))
        (L := Real.log (Real.log (N : ℝ)))
        (by positivity) (hband.2.2 _ le_rfl).1 (by positivity) hLL1
        (fun x hx hNx => hdy hEven q r a x (by omega) hrq (by omega) hrc hNa hqSize haSize hx hNx)
        (Nat.zero_le y)
      rw [pow_zero, div_one, ← hsum_eq] at hwin
      have hmass : GoldbachOffline.BlueVMWindows.primeAbsMass N q r a 0 (Real.log (Real.log (N : ℝ))) ≤
          5 * (N : ℝ) / Real.log (N : ℝ) := by
        rw [GoldbachOffline.AbsoluteLayers.primeAbsMass_eq N q r a 0 (by linarith)]
        unfold GoldbachOffline.RawAbsolute.rawAbs
        simp only [pow_zero, mul_one]
        have hsub : GoldbachOffline.DampedLayers.selected N 0 (N - 1) q r a ⊆
            (Finset.range N).filter Nat.Prime := by
          intro p hp
          rw [GoldbachOffline.DampedLayers.selected, Finset.mem_filter] at hp
          rw [Finset.mem_filter, Finset.mem_range]
          exact ⟨hp.2.2.1, hp.2.1⟩
        calc
          ∑ p ∈ GoldbachOffline.DampedLayers.selected N 0 (N - 1) q r a,
              |(ArithmeticFunction.moebius ((N - p) / a ^ 2) : ℝ)|
              ≤ ∑ _p ∈ GoldbachOffline.DampedLayers.selected N 0 (N - 1) q r a, (1 : ℝ) :=
                Finset.sum_le_sum fun p _ => abs_moebius_le_one _
          _ = ((GoldbachOffline.DampedLayers.selected N 0 (N - 1) q r a).card : ℝ) := by simp
          _ ≤ (((Finset.range N).filter Nat.Prime).card : ℝ) := by
                exact_mod_cast Finset.card_le_card hsub
          _ ≤ 5 * (N : ℝ) / Real.log (N : ℝ) := hpi
      have hterm3 : 2 * (Real.log 2 / (Real.log (N : ℝ) / 2)) *
          GoldbachOffline.BlueVMWindows.primeAbsMass N q r a 0 (Real.log (Real.log (N : ℝ))) ≤
          20 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
        have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        have hcoef : 2 * (Real.log 2 / (Real.log (N : ℝ) / 2)) ≤ 4 / Real.log (N : ℝ) := by
          have hrew : 2 * (Real.log 2 / (Real.log (N : ℝ) / 2)) = (4 * Real.log 2) / Real.log (N : ℝ) := by
            field_simp [hlog_pos.ne']
            ring
          rw [hrew]
          exact div_le_div_of_nonneg_right (by linarith) hlog_pos.le
        have hmass_nn : 0 ≤ GoldbachOffline.BlueVMWindows.primeAbsMass N q r a 0 (Real.log (Real.log (N : ℝ))) := by
          rw [GoldbachOffline.AbsoluteLayers.primeAbsMass_eq N q r a 0 (by linarith)]
          unfold GoldbachOffline.RawAbsolute.rawAbs
          exact Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (by positivity)
        calc
          2 * (Real.log 2 / (Real.log (N : ℝ) / 2)) *
              GoldbachOffline.BlueVMWindows.primeAbsMass N q r a 0 (Real.log (Real.log (N : ℝ)))
              ≤ (4 / Real.log (N : ℝ)) * (5 * (N : ℝ) / Real.log (N : ℝ)) :=
                mul_le_mul hcoef hmass hmass_nn (by positivity)
          _ = 20 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by ring
      have hwin' : |∑ p ∈ S, (ArithmeticFunction.moebius ((N - p) / a ^ 2) : ℝ)| ≤
          GoldbachOffline.FiniteSignedBudget.scalarDebt N (GoldbachOffline.DyadicBand.cutoff N)
            (Real.log (N : ℝ) / 2) (C / (Real.log (N : ℝ)) ^ (1 / 640 : ℝ)) +
            2 * (Real.log 2 / (Real.log (N : ℝ) / 2)) *
              GoldbachOffline.BlueVMWindows.primeAbsMass N q r a 0 (Real.log (Real.log (N : ℝ))) := by
        refine hwin.trans_eq ?_
        unfold GoldbachOffline.FiniteSignedBudget.scalarDebt
        ring
      have hdiv4 : GoldbachOffline.DebtScale.bottomCoeff * (N : ℝ) / (Real.log (N : ℝ)) ^ 4 ≤
          GoldbachOffline.DebtScale.bottomCoeff * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 + 1 / 640 : ℝ) := by
        have hb := GoldbachOffline.DebtScale.bottomCoeff_nonneg
        exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hlog_pos _) hpow_le_4
      have hdiv2 : 20 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤
          20 * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 + 1 / 640 : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hlog_pos _) hpow_le_2
      have hsum_K :
          GoldbachOffline.DebtScale.bottomCoeff * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 + 1 / 640 : ℝ) +
            4 * C * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 + 1 / 640 : ℝ) +
            20 * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 + 1 / 640 : ℝ) ≤
          K * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 + 1 / 640 : ℝ) := by
        have hpos_term : (0 : ℝ) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ (1 + 1 / 640 : ℝ) := by positivity
        have hrew : K * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 + 1 / 640 : ℝ) =
            GoldbachOffline.DebtScale.bottomCoeff * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 + 1 / 640 : ℝ) +
              4 * C * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 + 1 / 640 : ℝ) +
              20 * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 + 1 / 640 : ℝ) +
              (N : ℝ) / (Real.log (N : ℝ)) ^ (1 + 1 / 640 : ℝ) := by
          dsimp only [K]
          ring
        linarith
      linarith
    · apply hcard_le_one_bound
      set g := Nat.gcd N a
      have hg_ne1 : g ≠ 1 := hNa
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right N (by omega)
      have hg2 : 2 ≤ g := by omega
      have hsub : S ⊆ {g} := by
        intro p hp
        rw [Finset.mem_singleton]
        simp only [S, P, Finset.mem_filter, Finset.mem_range] at hp
        have hg_dvd_N : g ∣ N := Nat.gcd_dvd_left N a
        have hg_dvd_a : g ∣ a := Nat.gcd_dvd_right N a
        have hg_dvd_a2 : g ∣ a ^ 2 := dvd_trans hg_dvd_a (dvd_pow_self a (by norm_num))
        have hg_dvd_sub : g ∣ N - p := dvd_trans hg_dvd_a2 hp.2.2.2
        have hg_dvd_p : g ∣ p := by
          have hp_le : p ≤ N := by omega
          have hadd : (N - p) + p = N := Nat.sub_add_cancel hp_le
          exact (Nat.dvd_add_right hg_dvd_sub).mp (hadd.symm ▸ hg_dvd_N)
        rcases (Nat.dvd_prime hp.1.2).mp hg_dvd_p with h1 | h2
        · omega
        · exact h2.symm
      exact le_trans (Finset.card_le_card hsub) (by simp)
  · apply hcard_le_one_bound
    set g := Nat.gcd r q
    have hg_ne1 : g ≠ 1 := hrc
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right r (by omega)
    have hg2 : 2 ≤ g := by omega
    have hsub : S ⊆ {g} := by
      intro p hp
      rw [Finset.mem_singleton]
      simp only [S, P, Finset.mem_filter, Finset.mem_range] at hp
      have hg_dvd_r : g ∣ r := Nat.gcd_dvd_left r q
      have hg_dvd_q : g ∣ q := Nat.gcd_dvd_right r q
      have hg_dvd_p : g ∣ p := by
        have hdiv : q * (p / q) + p % q = p := Nat.div_add_mod p q
        rw [hp.2.2.1] at hdiv
        rw [← hdiv]
        exact dvd_add (dvd_mul_of_dvd_left hg_dvd_q _) hg_dvd_r
      rcases (Nat.dvd_prime hp.1.2).mp hg_dvd_p with h1 | h2
      · omega
      · exact h2.symm
    exact le_trans (Finset.card_le_card hsub) (by simp)


private lemma totient_sq_eq (a : ℕ) (ha : 0 < a) :
    (a ^ 2).totient = a * a.totient := by
  have h := Nat.totient_gcd_mul_totient_mul a a
  rw [Nat.gcd_self, ← sq] at h
  have hpos : 0 < a.totient := Nat.totient_pos.mpr ha
  have h1 : a.totient * (a ^ 2).totient = a.totient * (a * a.totient) := by
    linarith
  exact Nat.eq_of_mul_eq_mul_left hpos h1

private lemma prod_primes_primeFactors (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    (∏ p ∈ T, p).primeFactors = T := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | insert p s hps ih =>
    have hp : p.Prime := hT p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hT q (Finset.mem_insert_of_mem hq)
    have hprod_ne : (∏ q ∈ s, q) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro q hq
      exact (hs q hq).ne_zero
    rw [Finset.prod_insert hps, Nat.primeFactors_mul hp.ne_zero hprod_ne,
      hp.primeFactors, ih hs]
    ext x
    simp

private lemma prod_primes_dvd_of_subset {a : ℕ} (T : Finset ℕ)
    (hT : T ⊆ a.primeFactors) : ∏ p ∈ T, p ∣ a := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | insert p s hps ih =>
    have hp_mem : p ∈ a.primeFactors := hT (Finset.mem_insert_self p s)
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd : p ∣ a := Nat.dvd_of_mem_primeFactors hp_mem
    have hs_sub : s ⊆ a.primeFactors := fun q hq => hT (Finset.mem_insert_of_mem hq)
    have hs_dvd : ∏ q ∈ s, q ∣ a := ih hs_sub
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (hs_sub hq)
      have hne : p ≠ q := fun heq => hps (heq ▸ hq)
      exact (Nat.coprime_primes hp hq_prime).mpr hne
    rw [Finset.prod_insert hps]
    exact hcop.mul_dvd_of_dvd_of_dvd hp_dvd hs_dvd

private lemma prod_sub_one_sq_ge (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    (∏ p ∈ T, (p : ℝ)) ≤ 4 * ∏ p ∈ T, ((p : ℝ) - 1) ^ 2 := by
  classical
  have hodd : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 3 ≤ p) →
      (∏ p ∈ S, (p : ℝ)) ≤ ∏ p ∈ S, ((p : ℝ) - 1) ^ 2 := by
    intro S
    induction S using Finset.induction with
    | empty => intro _; simp
    | insert p s hps ih =>
      intro hS
      rw [Finset.prod_insert hps, Finset.prod_insert hps]
      have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p (Finset.mem_insert_self p s)).2
      have hp_le : (p : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
      have hs_le := ih fun q hq => hS q (Finset.mem_insert_of_mem hq)
      have hs_nn : (0 : ℝ) ≤ ∏ q ∈ s, (q : ℝ) := Finset.prod_nonneg fun q _ => Nat.cast_nonneg q
      exact mul_le_mul hp_le hs_le hs_nn (sq_nonneg _)
  by_cases h2 : 2 ∈ T
  · have hT' : ∀ p ∈ T.erase 2, p.Prime ∧ 3 ≤ p := by
      intro p hp
      have hne : p ≠ 2 := (Finset.mem_erase.mp hp).1
      have hp_prime : p.Prime := hT p (Finset.mem_erase.mp hp).2
      have h2le : 2 ≤ p := hp_prime.two_le
      exact ⟨hp_prime, by omega⟩
    have hle := hodd (T.erase 2) hT'
    rw [← Finset.mul_prod_erase T (fun p => (p : ℝ)) h2]
    rw [← Finset.mul_prod_erase T (fun p => ((p : ℝ) - 1) ^ 2) h2]
    have hnonneg : (0 : ℝ) ≤ ∏ p ∈ T.erase 2, ((p : ℝ) - 1) ^ 2 :=
      Finset.prod_nonneg fun p _ => sq_nonneg _
    norm_num
    nlinarith
  · have hT' : ∀ p ∈ T, p.Prime ∧ 3 ≤ p := by
      intro p hp
      have hp_prime : p.Prime := hT p hp
      have h2le : 2 ≤ p := hp_prime.two_le
      have hne : p ≠ 2 := fun heq => h2 (heq ▸ hp)
      exact ⟨hp_prime, by omega⟩
    have hle := hodd T hT'
    have hnonneg : (0 : ℝ) ≤ ∏ p ∈ T, ((p : ℝ) - 1) ^ 2 :=
      Finset.prod_nonneg fun p _ => sq_nonneg _
    linarith

private lemma div_totient_le_sum_divisors (a : ℕ) (ha : 0 < a) :
    (a : ℝ) / (a.totient : ℝ) ≤ ∑ d ∈ a.divisors, (2 : ℝ) / Real.sqrt (d : ℝ) := by
  classical
  have hmul : a.totient * ∏ p ∈ a.primeFactors, p = a * ∏ p ∈ a.primeFactors, (p - 1) :=
    Nat.totient_mul_prod_primeFactors a
  have hmul_r : (a.totient : ℝ) * ∏ p ∈ a.primeFactors, (p : ℝ) =
      (a : ℝ) * ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) := by
    have h1 : ((a.totient * ∏ p ∈ a.primeFactors, p : ℕ) : ℝ) =
        ((a * ∏ p ∈ a.primeFactors, (p - 1) : ℕ) : ℝ) := by exact_mod_cast hmul
    push_cast at h1
    rw [h1]
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    have h1le : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_lt.le
    rw [Nat.cast_sub h1le, Nat.cast_one]
  have hphi_pos : (0 : ℝ) < (a.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr ha
  have hprod_sub_pos : (0 : ℝ) < ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) := by
    refine Finset.prod_pos fun p hp => ?_
    have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith
  have hratio : (a : ℝ) / (a.totient : ℝ) =
      ∏ p ∈ a.primeFactors, (1 + (1 : ℝ) / ((p : ℝ) - 1)) := by
    have h1 : (a : ℝ) / (a.totient : ℝ) =
        (∏ p ∈ a.primeFactors, (p : ℝ)) / (∏ p ∈ a.primeFactors, ((p : ℝ) - 1)) := by
      rw [div_eq_div_iff hphi_pos.ne' hprod_sub_pos.ne']
      linarith
    rw [h1, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hne : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [hratio, Finset.prod_one_add]
  have hterm : ∀ T ∈ a.primeFactors.powerset,
      (∏ p ∈ T, (1 : ℝ) / ((p : ℝ) - 1)) ≤ (2 : ℝ) / Real.sqrt ((∏ p ∈ T, p : ℕ) : ℝ) := by
    intro T hT
    have hTsub : T ⊆ a.primeFactors := Finset.mem_powerset.mp hT
    have hTprime : ∀ p ∈ T, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hTsub hp)
    have hprod_pos : (0 : ℝ) < ∏ p ∈ T, ((p : ℝ) - 1) := by
      refine Finset.prod_pos fun p hp => ?_
      have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hTprime p hp).two_le
      linarith
    have hprod_nat_pos : (0 : ℝ) < ((∏ p ∈ T, p : ℕ) : ℝ) := by
      have : 0 < ∏ p ∈ T, p := Finset.prod_pos fun p hp => (hTprime p hp).pos
      exact_mod_cast this
    have hsqrt_pos : 0 < Real.sqrt ((∏ p ∈ T, p : ℕ) : ℝ) := Real.sqrt_pos.mpr hprod_nat_pos
    have hprod_inv : ∏ p ∈ T, (1 : ℝ) / ((p : ℝ) - 1) = (1 : ℝ) / ∏ p ∈ T, ((p : ℝ) - 1) := by
      rw [Finset.prod_div_distrib, Finset.prod_const_one]
    rw [hprod_inv, div_le_div_iff₀ hprod_pos hsqrt_pos]
    have hsq := prod_sub_one_sq_ge T hTprime
    have hsq' : ((∏ p ∈ T, p : ℕ) : ℝ) ≤ (2 * ∏ p ∈ T, ((p : ℝ) - 1)) ^ 2 := by
      have hcast : ((∏ p ∈ T, p : ℕ) : ℝ) = ∏ p ∈ T, (p : ℝ) := by push_cast; rfl
      rw [hcast, mul_pow, ← Finset.prod_pow]
      linarith
    have hsqrt_le : Real.sqrt ((∏ p ∈ T, p : ℕ) : ℝ) ≤ 2 * ∏ p ∈ T, ((p : ℝ) - 1) := by
      have h1 := Real.sqrt_le_sqrt hsq'
      rwa [Real.sqrt_sq (by positivity)] at h1
    linarith
  calc
    ∑ T ∈ a.primeFactors.powerset, ∏ p ∈ T, (1 : ℝ) / ((p : ℝ) - 1)
        ≤ ∑ T ∈ a.primeFactors.powerset, (2 : ℝ) / Real.sqrt ((∏ p ∈ T, p : ℕ) : ℝ) :=
          Finset.sum_le_sum hterm
    _ = ∑ d ∈ a.primeFactors.powerset.image (fun T => ∏ p ∈ T, p), (2 : ℝ) / Real.sqrt (d : ℝ) := by
          symm
          refine Finset.sum_image fun T₁ hT₁ T₂ hT₂ heq => ?_
          have h1 := prod_primes_primeFactors T₁ (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT₁ hp))
          have h2 := prod_primes_primeFactors T₂ (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT₂ hp))
          rw [← h1, ← h2, heq]
    _ ≤ ∑ d ∈ a.divisors, (2 : ℝ) / Real.sqrt (d : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ => by positivity)
          intro d hd
          rcases Finset.mem_image.mp hd with ⟨T, hT, rfl⟩
          rw [Nat.mem_divisors]
          exact ⟨prod_primes_dvd_of_subset T (Finset.mem_powerset.mp hT), ha.ne'⟩

private lemma sum_inv_sq_Ioc_le (M N : ℕ) (hM : 1 ≤ M) :
    ∑ k ∈ Finset.Ioc M N, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / (M : ℝ) := by
  by_cases hle : M ≤ N
  · have hstep : ∀ k ∈ Finset.Ioc M N,
        (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
      intro k hk
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by
        have : 2 ≤ k := by
          have := (Finset.mem_Ioc.mp hk).1
          omega
        exact_mod_cast this
      have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
      have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
      rw [div_sub_div _ _ hk1_pos.ne' hk_pos.ne']
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have htele : ∀ n : ℕ,
        ∑ k ∈ Finset.Ioc M (M + n), ((1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ)) =
          1 / (M : ℝ) - 1 / ((M + n : ℕ) : ℝ) := by
      intro n
      induction n with
      | zero => rw [add_zero, Finset.Ioc_self, Finset.sum_empty]; ring
      | succ t ih =>
        rw [show M + (t + 1) = (M + t) + 1 by omega]
        rw [Finset.sum_Ioc_succ_top (by omega)]
        rw [ih]
        push_cast
        ring
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hle
    have h1 := Finset.sum_le_sum hstep
    rw [htele n] at h1
    have hpos : (0 : ℝ) ≤ 1 / ((M + n : ℕ) : ℝ) := by positivity
    linarith
  · have hempty : Finset.Ioc M N = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty]
    positivity

private lemma sum_inv_sq_Ioc_zero_le (N : ℕ) :
    ∑ k ∈ Finset.Ioc 0 N, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 := by
  by_cases hN : N = 0
  · subst hN; rw [Finset.Ioc_self, Finset.sum_empty]; norm_num
  · have hsplit : Finset.Ioc 0 N = insert 1 (Finset.Ioc 1 N) := by
      ext k
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have h1 := sum_inv_sq_Ioc_le 1 N le_rfl
    norm_num at h1 ⊢
    linarith

private lemma sum_inv_mul_sqrt_le (B : ℕ) :
    ∑ d ∈ Finset.Icc 1 B, (1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ)) ≤ 3 := by
  by_cases hB : B = 0
  · subst hB; simp
  · have hsplit : Finset.Icc 1 B = insert 1 (Finset.Ioc 1 B) := by
      ext d
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hstep : ∀ d ∈ Finset.Ioc 1 B,
        (1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ)) ≤
          2 * (1 / Real.sqrt ((d - 1 : ℕ) : ℝ) - 1 / Real.sqrt (d : ℝ)) := by
      intro d hd
      have hd2 : 2 ≤ d := by
        have := (Finset.mem_Ioc.mp hd).1
        omega
      have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
      have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by
        have : 1 ≤ d - 1 := by omega
        positivity
      have hs : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
      have hs1 : 0 < Real.sqrt ((d - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hd1_pos
      have hs_le : Real.sqrt ((d - 1 : ℕ) : ℝ) ≤ Real.sqrt (d : ℝ) := by
        apply Real.sqrt_le_sqrt
        exact_mod_cast Nat.sub_le d 1
      have hdiff_sq : (Real.sqrt (d : ℝ) - Real.sqrt ((d - 1 : ℕ) : ℝ)) *
          (Real.sqrt (d : ℝ) + Real.sqrt ((d - 1 : ℕ) : ℝ)) = 1 := by
        have h1 : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
        have h2 : Real.sqrt ((d - 1 : ℕ) : ℝ) ^ 2 = ((d - 1 : ℕ) : ℝ) := Real.sq_sqrt hd1_pos.le
        have h3 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
        nlinarith
      have hsum_le : Real.sqrt (d : ℝ) + Real.sqrt ((d - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (d : ℝ) := by
        linarith
      have hdiff_ge : 1 ≤ (Real.sqrt (d : ℝ) - Real.sqrt ((d - 1 : ℕ) : ℝ)) * (2 * Real.sqrt (d : ℝ)) := by
        have hnn : 0 ≤ Real.sqrt (d : ℝ) - Real.sqrt ((d - 1 : ℕ) : ℝ) := by linarith
        nlinarith
      have hmul_le : Real.sqrt ((d - 1 : ℕ) : ℝ) * Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
        have : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hd_pos.le
        nlinarith
      rw [div_sub_div _ _ hs1.ne' hs.ne']
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have hsqd : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hd_pos.le
      nlinarith
    have htele : ∀ n : ℕ,
        ∑ d ∈ Finset.Ioc 1 (1 + n),
          ((2 : ℝ) * (1 / Real.sqrt ((d - 1 : ℕ) : ℝ) - 1 / Real.sqrt (d : ℝ))) =
          2 * (1 - 1 / Real.sqrt ((1 + n : ℕ) : ℝ)) := by
      intro n
      induction n with
      | zero => rw [add_zero, Finset.Ioc_self, Finset.sum_empty]; norm_num
      | succ t ih =>
        rw [show 1 + (t + 1) = (1 + t) + 1 by omega]
        rw [Finset.sum_Ioc_succ_top (by omega)]
        rw [ih]
        simp only [Nat.add_sub_cancel]
        ring
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ B)
    have h1 := Finset.sum_le_sum hstep
    rw [htele n] at h1
    have hnn : (0 : ℝ) ≤ 1 / Real.sqrt ((1 + n : ℕ) : ℝ) := by positivity
    have h1term : (1 : ℝ) / (((1 : ℕ) : ℝ) * Real.sqrt ((1 : ℕ) : ℝ)) = 1 := by norm_num
    rw [h1term]
    linarith

private lemma liouville_square_totient_tail :
  (by
    classical
    exact
      ∃ K : ℝ, 0 < K ∧ ∀ A B : ℕ, 1 ≤ A → ∑ a ∈ Finset.Ioc A B, (1:ℝ)/(a^2).totient ≤ K/A) := by
  refine ⟨12, by norm_num, ?_⟩
  intro A B hA
  have hA_pos : (0 : ℝ) < (A : ℝ) := by positivity
  have hstep1 :
      ∑ a ∈ Finset.Ioc A B, (1 : ℝ) / ((a ^ 2).totient : ℝ) ≤
        ∑ a ∈ Finset.Ioc A B, ∑ d ∈ a.divisors, (2 : ℝ) / (Real.sqrt (d : ℝ) * (a : ℝ) ^ 2) := by
    refine Finset.sum_le_sum fun a ha => ?_
    have ha_pos : 0 < a := by
      have := (Finset.mem_Ioc.mp ha).1
      omega
    have ha_r : (0 : ℝ) < (a : ℝ) := by positivity
    rw [totient_sq_eq a ha_pos]
    have hphi_pos : (0 : ℝ) < (a.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr ha_pos
    have h1 : (1 : ℝ) / ((a * a.totient : ℕ) : ℝ) = ((a : ℝ) / (a.totient : ℝ)) / ((a : ℝ) ^ 2) := by
      push_cast
      field_simp
    rw [h1]
    have h2 := div_totient_le_sum_divisors a ha_pos
    have h3 : ((a : ℝ) / (a.totient : ℝ)) / ((a : ℝ) ^ 2) ≤
        (∑ d ∈ a.divisors, (2 : ℝ) / Real.sqrt (d : ℝ)) / ((a : ℝ) ^ 2) :=
      div_le_div_of_nonneg_right h2 (sq_nonneg _)
    refine le_trans h3 (le_of_eq ?_)
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ => by ring
  have hswap :
      ∑ a ∈ Finset.Ioc A B, ∑ d ∈ a.divisors, (2 : ℝ) / (Real.sqrt (d : ℝ) * (a : ℝ) ^ 2) =
        ∑ d ∈ Finset.Icc 1 B,
          (2 : ℝ) / ((d : ℝ) ^ 2 * Real.sqrt (d : ℝ)) *
            ∑ k ∈ Finset.Ioc (A / d) (B / d), (1 : ℝ) / ((k : ℝ) ^ 2) := by
    have hinner : ∀ a ∈ Finset.Ioc A B,
        ∑ d ∈ a.divisors, (2 : ℝ) / (Real.sqrt (d : ℝ) * (a : ℝ) ^ 2) =
          ∑ d ∈ Finset.Icc 1 B, if d ∣ a then (2 : ℝ) / (Real.sqrt (d : ℝ) * (a : ℝ) ^ 2) else 0 := by
      intro a ha
      have ha_pos : 0 < a := by
        have := (Finset.mem_Ioc.mp ha).1
        omega
      have ha_le : a ≤ B := (Finset.mem_Ioc.mp ha).2
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hd, _⟩
        have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd ha_pos
        have hd_le : d ≤ B := le_trans (Nat.le_of_dvd ha_pos hd) ha_le
        exact ⟨⟨hd_pos, hd_le⟩, hd⟩
      · rintro ⟨_, hd⟩
        exact ⟨hd, ha_pos.ne'⟩
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_nbij' (fun a => a / d) (fun k => d * k) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_Ioc] at ha
      rw [Finset.mem_Ioc]
      have hmul : d * (a / d) = a := Nat.mul_div_cancel' ha.2
      constructor
      · exact (Nat.div_lt_iff_lt_mul hd_pos).mpr (by rw [mul_comm, hmul]; exact ha.1.1)
      · exact Nat.div_le_div_right ha.1.2
    · intro k hk
      rw [Finset.mem_Ioc] at hk
      rw [Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨?_, ?_⟩, dvd_mul_right d k⟩
      · have := (Nat.div_lt_iff_lt_mul hd_pos).mp hk.1
        rw [mul_comm] at this
        exact this
      · have := (Nat.le_div_iff_mul_le hd_pos).mp hk.2
        rw [mul_comm] at this
        exact this
    · intro a ha
      rw [Finset.mem_filter] at ha
      exact Nat.mul_div_cancel' ha.2
    · intro k _
      exact Nat.mul_div_cancel_left k hd_pos
    · intro a ha
      rw [Finset.mem_filter] at ha
      have hmul : d * (a / d) = a := Nat.mul_div_cancel' ha.2
      have hmul_r : (d : ℝ) * ((a / d : ℕ) : ℝ) = (a : ℝ) := by exact_mod_cast hmul
      rw [← hmul_r]
      ring
  have hstep2 :
      ∑ d ∈ Finset.Icc 1 B,
        (2 : ℝ) / ((d : ℝ) ^ 2 * Real.sqrt (d : ℝ)) *
          ∑ k ∈ Finset.Ioc (A / d) (B / d), (1 : ℝ) / ((k : ℝ) ^ 2) ≤
        ∑ d ∈ Finset.Icc 1 B, (4 : ℝ) / (A : ℝ) * ((1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ))) := by
    refine Finset.sum_le_sum fun d hd => ?_
    have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
    have hd_r : (0 : ℝ) < (d : ℝ) := by positivity
    have hsqrt_r : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_r
    have hinner_le :
        ∑ k ∈ Finset.Ioc (A / d) (B / d), (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 * (d : ℝ) / (A : ℝ) := by
      by_cases hdA : d ≤ A
      · have hAd_pos : 1 ≤ A / d := (Nat.le_div_iff_mul_le hd_pos).mpr (by omega)
        have h1 := sum_inv_sq_Ioc_le (A / d) (B / d) hAd_pos
        have h2 : (1 : ℝ) / ((A / d : ℕ) : ℝ) ≤ 2 * (d : ℝ) / (A : ℝ) := by
          have hAd_r : (0 : ℝ) < ((A / d : ℕ) : ℝ) := by positivity
          rw [div_le_div_iff₀ hAd_r hA_pos]
          have hdiv_lt : A < d * (A / d + 1) := by
            have := Nat.lt_div_mul_add (a := A) hd_pos
            linarith
          have h2le : A ≤ 2 * d * (A / d) := by
            have : A / d + 1 ≤ 2 * (A / d) := by omega
            have : d * (A / d + 1) ≤ d * (2 * (A / d)) := Nat.mul_le_mul_left d this
            linarith
          have h2le_r : (A : ℝ) ≤ 2 * (d : ℝ) * ((A / d : ℕ) : ℝ) := by exact_mod_cast h2le
          linarith
        exact le_trans h1 h2
      · have hAd0 : A / d = 0 := Nat.div_eq_of_lt (by omega)
        rw [hAd0]
        have h1 := sum_inv_sq_Ioc_zero_le (B / d)
        have h2 : (2 : ℝ) ≤ 2 * (d : ℝ) / (A : ℝ) := by
          rw [le_div_iff₀ hA_pos]
          have : (A : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : A ≤ d)
          linarith
        exact le_trans h1 h2
    have hcoeff_nn : (0 : ℝ) ≤ (2 : ℝ) / ((d : ℝ) ^ 2 * Real.sqrt (d : ℝ)) := by positivity
    calc
      (2 : ℝ) / ((d : ℝ) ^ 2 * Real.sqrt (d : ℝ)) *
          ∑ k ∈ Finset.Ioc (A / d) (B / d), (1 : ℝ) / ((k : ℝ) ^ 2)
          ≤ (2 : ℝ) / ((d : ℝ) ^ 2 * Real.sqrt (d : ℝ)) * (2 * (d : ℝ) / (A : ℝ)) :=
            mul_le_mul_of_nonneg_left hinner_le hcoeff_nn
      _ = (4 : ℝ) / (A : ℝ) * ((1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ))) := by
            field_simp
            ring
  calc
    ∑ a ∈ Finset.Ioc A B, (1 : ℝ) / ((a ^ 2).totient : ℝ)
        ≤ ∑ a ∈ Finset.Ioc A B, ∑ d ∈ a.divisors, (2 : ℝ) / (Real.sqrt (d : ℝ) * (a : ℝ) ^ 2) := hstep1
    _ = ∑ d ∈ Finset.Icc 1 B,
          (2 : ℝ) / ((d : ℝ) ^ 2 * Real.sqrt (d : ℝ)) *
            ∑ k ∈ Finset.Ioc (A / d) (B / d), (1 : ℝ) / ((k : ℝ) ^ 2) := hswap
    _ ≤ ∑ d ∈ Finset.Icc 1 B, (4 : ℝ) / (A : ℝ) * ((1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ))) := hstep2
    _ = (4 : ℝ) / (A : ℝ) * ∑ d ∈ Finset.Icc 1 B, (1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ)) := by
          rw [Finset.mul_sum]
    _ ≤ (4 : ℝ) / (A : ℝ) * 3 := by
          exact mul_le_mul_of_nonneg_left (sum_inv_mul_sqrt_le B) (by positivity)
    _ = (12 : ℝ) / (A : ℝ) := by ring


private lemma liouville_eq_sum_moebius_sq (N m : ℕ) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    (ArithmeticFunction.liouville m : ℝ) =
      ∑ a ∈ Finset.Icc 1 (Nat.sqrt N), if a ^ 2 ∣ m then (ArithmeticFunction.moebius (m / a ^ 2) : ℝ) else 0 := by
  have hm0 : m ≠ 0 := by omega
  set b : ℕ := ∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2)
  have hb_pos : 0 < b := Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hm_prod : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
    have h := Nat.prod_factorization_pow_eq_self hm0
    rw [Finsupp.prod, Nat.support_factorization] at h
    exact h.symm
  have hb2_dvd : b ^ 2 ∣ m := by
    rw [hm_prod]
    have hb2_eq : b ^ 2 = ∏ p ∈ m.primeFactors, p ^ (2 * (m.factorization p / 2)) := by
      dsimp only [b]
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [← pow_mul, mul_comm]
    rw [hb2_eq]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p _ => ?_
    exact Nat.pow_dvd_pow p (by omega)
  have hb_le_sqrt : b ≤ Nat.sqrt N := by
    rw [Nat.le_sqrt]
    have hle : b ^ 2 ≤ m := Nat.le_of_dvd (by omega) hb2_dvd
    have : b * b = b ^ 2 := (sq b).symm
    omega
  have hb_mem : b ∈ Finset.Icc 1 (Nat.sqrt N) := Finset.mem_Icc.mpr ⟨hb_pos, hb_le_sqrt⟩
  set s : ℕ := m / b ^ 2
  have hs_mul : b ^ 2 * s = m := Nat.mul_div_cancel' hb2_dvd
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hs_mul
    exact hm0 hs_mul.symm
  have hs_sqfree : Squarefree s := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hp2
    have hp_dvd_m : p ∣ m := dvd_trans (dvd_trans (dvd_mul_right p p) hp2) (Nat.div_dvd_of_dvd hb2_dvd)
    have hp_mem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp_dvd_m, hm0⟩
    have hpb : b.factorization p = m.factorization p / 2 := by
      dsimp only [b]
      have hne_q : ∀ q ∈ m.primeFactors, q ^ (m.factorization q / 2) ≠ 0 :=
        fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero
      rw [Nat.factorization_prod hne_q]
      have hsum_app : ∀ (t : Finset ℕ) (f : ℕ → ℕ →₀ ℕ), (∑ q ∈ t, f q) p = ∑ q ∈ t, f q p := by
        intro t f
        induction t using Finset.induction with
        | empty => simp
        | insert a u hau ih => rw [Finset.sum_insert hau, Finset.sum_insert hau, Finsupp.add_apply, ih]
      rw [hsum_app]
      rw [Finset.sum_eq_single p]
      · rw [Nat.Prime.factorization_pow hp, Finsupp.single_eq_same]
      · intro q hq hqp
        rw [Nat.Prime.factorization_pow (Nat.prime_of_mem_primeFactors hq), Finsupp.single_eq_of_ne hqp.symm]
      · intro hnot; exact False.elim (hnot hp_mem)
    have hfac_add : m.factorization p = 2 * b.factorization p + s.factorization p := by
      have h1 := Nat.factorization_mul (pow_ne_zero 2 hb_pos.ne') hs0
      rw [hs_mul] at h1
      have h2 := congrArg (fun f : ℕ →₀ ℕ => f p) h1
      simp only [Finsupp.coe_add, Pi.add_apply, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at h2
      exact h2
    have hs_ge2 : 2 ≤ s.factorization p := by
      have hp2' : p ^ 2 ∣ s := by simpa [sq] using hp2
      exact (Nat.Prime.pow_dvd_iff_le_factorization hp hs0).mp hp2'
    omega
  have hsingle : ∀ a ∈ Finset.Icc 1 (Nat.sqrt N), a ≠ b →
      (if a ^ 2 ∣ m then (ArithmeticFunction.moebius (m / a ^ 2) : ℝ) else 0) = 0 := by
    intro a ha hab
    by_cases ha2 : a ^ 2 ∣ m
    · simp only [ha2, ↓reduceIte]
      have ha_pos : 0 < a := (Finset.mem_Icc.mp ha).1
      have hnot_sq : ¬ Squarefree (m / a ^ 2) := by
        intro hsq_a
        have hma_mul : a ^ 2 * (m / a ^ 2) = m := Nat.mul_div_cancel' ha2
        have hma0 : m / a ^ 2 ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hma_mul
          exact hm0 hma_mul.symm
        have heq_fac : ∀ p : ℕ, a.factorization p = b.factorization p := by
          intro p
          by_cases hp : p.Prime
          · have h1 := Nat.factorization_mul (pow_ne_zero 2 ha_pos.ne') hma0
            rw [hma_mul] at h1
            have h1p := congrArg (fun f : ℕ →₀ ℕ => f p) h1
            simp only [Finsupp.coe_add, Pi.add_apply, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at h1p
            have h2 := Nat.factorization_mul (pow_ne_zero 2 hb_pos.ne') hs0
            rw [hs_mul] at h2
            have h2p := congrArg (fun f : ℕ →₀ ℕ => f p) h2
            simp only [Finsupp.coe_add, Pi.add_apply, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at h2p
            have hle1 : (m / a ^ 2).factorization p ≤ 1 := hsq_a.natFactorization_le_one p
            have hle2 : s.factorization p ≤ 1 := hs_sqfree.natFactorization_le_one p
            omega
          · rw [Nat.factorization_eq_zero_of_not_prime a hp, Nat.factorization_eq_zero_of_not_prime b hp]
        have heq_ab : a = b := by
          have ha_eq := Nat.prod_factorization_pow_eq_self ha_pos.ne'
          have hb_eq := Nat.prod_factorization_pow_eq_self hb_pos.ne'
          have hfac_eq : a.factorization = b.factorization := Finsupp.ext heq_fac
          rw [← ha_eq, ← hb_eq, hfac_eq]
        exact hab heq_ab
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_sq]
      simp
    · simp only [ha2, ↓reduceIte]
  rw [Finset.sum_eq_single b hsingle (fun hnot => False.elim (hnot hb_mem))]
  simp only [hb2_dvd, ↓reduceIte]
  rw [ArithmeticFunction.moebius_apply_of_squarefree hs_sqfree,
    ArithmeticFunction.liouville_apply hm0]
  have hcf_mul : ArithmeticFunction.cardFactors m =
      2 * ArithmeticFunction.cardFactors b + ArithmeticFunction.cardFactors s := by
    have h1 := ArithmeticFunction.cardFactors_mul (pow_ne_zero 2 hb_pos.ne') hs0
    rw [hs_mul] at h1
    rw [h1, ArithmeticFunction.cardFactors_pow]
  rw [hcf_mul, pow_add, pow_mul]
  push_cast
  norm_num

private lemma invLogPrefix_le_four_div_log (N : ℕ) (hN : 4 ≤ N)
    (hlog_le_sqrt : Real.log (N : ℝ) ≤ Real.sqrt (N : ℝ)) :
    GoldbachOffline.PrimePowerMark.invLogPrefix N ≤ 4 * (N : ℝ) / Real.log (N : ℝ) := by
  unfold GoldbachOffline.PrimePowerMark.invLogPrefix
  have hN0 : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  set M := Nat.sqrt N
  have hM_le : M ≤ N := Nat.sqrt_le_self N
  have hM_r : (M : ℝ) ≤ Real.sqrt (N : ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    have : M * M ≤ N := Nat.sqrt_le N
    have h1 : (M : ℝ) * (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
    nlinarith
  have hsplit : Finset.Icc 2 N =
      (Finset.Icc 2 N).filter (fun n => n ≤ M) ∪ (Finset.Icc 2 N).filter (fun n => ¬ (n ≤ M)) := by
    ext n
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint ((Finset.Icc 2 N).filter (fun n => n ≤ M))
      ((Finset.Icc 2 N).filter (fun n => ¬ (n ≤ M))) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  rw [hsplit, Finset.sum_union hdisj]
  have hlow : ∑ n ∈ (Finset.Icc 2 N).filter (fun n => n ≤ M), (Real.log (n : ℝ))⁻¹ ≤
      2 * (N : ℝ) / Real.log (N : ℝ) := by
    have hterm : ∀ n ∈ (Finset.Icc 2 N).filter (fun n => n ≤ M), (Real.log (n : ℝ))⁻¹ ≤ 2 := by
      intro n hn
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      have hlogn : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn2
      have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
      rw [inv_le_comm₀ hlogn_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hcard : ((Finset.Icc 2 N).filter (fun n => n ≤ M)).card ≤ M := by
      have hsub : (Finset.Icc 2 N).filter (fun n => n ≤ M) ⊆ Finset.Icc 1 M := by
        intro n hn
        rw [Finset.mem_filter, Finset.mem_Icc] at hn
        exact Finset.mem_Icc.mpr ⟨by omega, hn.2⟩
      exact le_trans (Finset.card_le_card hsub) (by simp)
    have hsqrt_div : Real.sqrt (N : ℝ) ≤ (N : ℝ) / Real.log (N : ℝ) := by
      rw [le_div_iff₀ hlog_pos]
      calc
        Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_le_sqrt (Real.sqrt_nonneg _)
        _ = (N : ℝ) := Real.mul_self_sqrt hN0.le
    calc
      ∑ n ∈ (Finset.Icc 2 N).filter (fun n => n ≤ M), (Real.log (n : ℝ))⁻¹
          ≤ ∑ _n ∈ (Finset.Icc 2 N).filter (fun n => n ≤ M), (2 : ℝ) := Finset.sum_le_sum hterm
      _ = (((Finset.Icc 2 N).filter (fun n => n ≤ M)).card : ℝ) * 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) * 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by norm_num)
      _ ≤ Real.sqrt (N : ℝ) * 2 := mul_le_mul_of_nonneg_right hM_r (by norm_num)
      _ ≤ ((N : ℝ) / Real.log (N : ℝ)) * 2 := mul_le_mul_of_nonneg_right hsqrt_div (by norm_num)
      _ = 2 * (N : ℝ) / Real.log (N : ℝ) := by ring
  have hhigh : ∑ n ∈ (Finset.Icc 2 N).filter (fun n => ¬ (n ≤ M)), (Real.log (n : ℝ))⁻¹ ≤
      2 * (N : ℝ) / Real.log (N : ℝ) := by
    have hterm : ∀ n ∈ (Finset.Icc 2 N).filter (fun n => ¬ (n ≤ M)),
        (Real.log (n : ℝ))⁻¹ ≤ 2 / Real.log (N : ℝ) := by
      intro n hn
      have hnM : M < n := by
        have := (Finset.mem_filter.mp hn).2
        omega
      have hsqrt_lt : Real.sqrt (N : ℝ) ≤ (n : ℝ) := by
        have hlt_sq : N < n * n := by
          have h0 := Nat.lt_succ_sqrt N
          have h1 : N.sqrt.succ ≤ n := hnM
          have h2 : N.sqrt.succ * N.sqrt.succ ≤ n * n := Nat.mul_le_mul h1 h1
          exact lt_of_lt_of_le h0 h2
        have hsq_r : (N : ℝ) ≤ (n : ℝ) ^ 2 := by
          have : (N : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast hlt_sq.le
          push_cast at this
          nlinarith
        exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg n, hsq_r⟩
      have hlogn : Real.log (N : ℝ) / 2 ≤ Real.log (n : ℝ) := by
        rw [← Real.log_sqrt hN0.le]
        exact Real.log_le_log (Real.sqrt_pos.mpr hN0) hsqrt_lt
      have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
      rw [inv_eq_one_div, div_le_div_iff₀ hlogn_pos hlog_pos]
      linarith
    have hcard : ((Finset.Icc 2 N).filter (fun n => ¬ (n ≤ M))).card ≤ N := by
      have hsub : (Finset.Icc 2 N).filter (fun n => ¬ (n ≤ M)) ⊆ Finset.Icc 1 N := by
        intro n hn
        rw [Finset.mem_filter, Finset.mem_Icc] at hn
        exact Finset.mem_Icc.mpr ⟨by omega, hn.1.2⟩
      exact le_trans (Finset.card_le_card hsub) (by simp)
    calc
      ∑ n ∈ (Finset.Icc 2 N).filter (fun n => ¬ (n ≤ M)), (Real.log (n : ℝ))⁻¹
          ≤ ∑ _n ∈ (Finset.Icc 2 N).filter (fun n => ¬ (n ≤ M)), (2 / Real.log (N : ℝ)) :=
            Finset.sum_le_sum hterm
      _ = (((Finset.Icc 2 N).filter (fun n => ¬ (n ≤ M))).card : ℝ) * (2 / Real.log (N : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (2 / Real.log (N : ℝ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = 2 * (N : ℝ) / Real.log (N : ℝ) := by ring
  have hsum4 : 2 * (N : ℝ) / Real.log (N : ℝ) + 2 * (N : ℝ) / Real.log (N : ℝ) =
      4 * (N : ℝ) / Real.log (N : ℝ) := by ring
  linarith

private lemma card_filter_sq_dvd_le (N a : ℕ) (ha : 1 ≤ a) :
    (((Finset.range N).filter (fun p => a ^ 2 ∣ N - p)).card : ℝ) ≤ (N : ℝ) / ((a : ℝ) ^ 2) := by
  have ha2_pos : 0 < a ^ 2 := by positivity
  have hcard : ((Finset.range N).filter (fun p => a ^ 2 ∣ N - p)).card ≤ N / a ^ 2 := by
    have hinj : Set.InjOn (fun p => (N - p) / a ^ 2)
        ((Finset.range N).filter (fun p => a ^ 2 ∣ N - p) : Set ℕ) := by
      intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hp₁ hp₂
      have h1 : a ^ 2 * ((N - p₁) / a ^ 2) = N - p₁ := Nat.mul_div_cancel' hp₁.2
      have h2 : a ^ 2 * ((N - p₂) / a ^ 2) = N - p₂ := Nat.mul_div_cancel' hp₂.2
      dsimp only at heq
      have hsub_eq : N - p₁ = N - p₂ := by rw [← h1, ← h2, heq]
      omega
    have hmaps : Set.MapsTo (fun p => (N - p) / a ^ 2)
        ((Finset.range N).filter (fun p => a ^ 2 ∣ N - p) : Set ℕ)
        (Finset.Icc 1 (N / a ^ 2) : Set ℕ) := by
      intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hp
      simp only [Finset.mem_coe, Finset.mem_Icc]
      refine ⟨?_, Nat.div_le_div_right (Nat.sub_le N p)⟩
      by_contra h0
      have hdiv0 : (N - p) / a ^ 2 = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
      have hmul : a ^ 2 * ((N - p) / a ^ 2) = N - p := Nat.mul_div_cancel' hp.2
      rw [hdiv0, mul_zero] at hmul
      omega
    calc
      ((Finset.range N).filter (fun p => a ^ 2 ∣ N - p)).card
          ≤ (Finset.Icc 1 (N / a ^ 2)).card := Finset.card_le_card_of_injOn _ hmaps hinj
      _ = N / a ^ 2 := by simp
  have h1 : (((Finset.range N).filter (fun p => a ^ 2 ∣ N - p)).card : ℝ) ≤ ((N / a ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast hcard
  have h2 : ((N / a ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / ((a : ℝ) ^ 2) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (a : ℝ) ^ 2)]
    have hnat : (N / a ^ 2) * a ^ 2 ≤ N := Nat.div_mul_le_self N (a ^ 2)
    exact_mod_cast hnat
  exact le_trans h1 h2


private lemma range2_term_bound
    (N a : ℕ) (S : Finset ℕ) (G Cerr : ℝ)
    (hG_pos : 0 < G) (hN4 : 4 ≤ N) (ha1 : 1 ≤ a) (ha_le : (a : ℝ) ≤ (Real.log (N : ℝ)) ^ 2)
    (hlog2 : 2 ≤ Real.log (N : ℝ))
    (hlog_le_sqrt : Real.log (N : ℝ) ≤ Real.sqrt (N : ℝ))
    (hlog4_le_N : 2 * (Real.log (N : ℝ)) ^ 4 ≤ (N : ℝ))
    (hCerr : Cerr = 2 * ((Real.log 2)⁻¹ * (4 * G + 1) + 40 / (11 * Real.log 2)))
    (hS : ∀ p ∈ S, p < N - 1 ∧ p.Prime)
    (hAP : ∀ (M b H L U : ℕ), 0 < M → b.Coprime M → L ≤ U → U ≤ H →
      |((GoldbachOffline.PrimePowerMark.primeAPWindow L U M b).card : ℝ) -
        (GoldbachOffline.PrimePowerMark.invLogPrefix U -
          GoldbachOffline.PrimePowerMark.invLogPrefix L) / (M.totient : ℝ)| ≤
        (2 * ((Real.log 2)⁻¹ * (G * (Real.log (2 * (M : ℝ) * (H : ℝ))) ^ 2 + 1) +
          (40 : ℝ) / (11 * Real.log 2))) * (U : ℝ) ^ (31 / 40 : ℝ)) :
    |∑ p ∈ S.filter (fun p => a ^ 2 ∣ N - p), (ArithmeticFunction.moebius ((N - p) / a ^ 2) : ℝ)| ≤
      (4 * (N : ℝ) / Real.log (N : ℝ)) * (1 / ((a ^ 2).totient : ℝ)) +
        Cerr * (Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (31 / 40 : ℝ) + 1 := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hfa_card :
      |∑ p ∈ S.filter (fun p => a ^ 2 ∣ N - p), (ArithmeticFunction.moebius ((N - p) / a ^ 2) : ℝ)| ≤
        ((S.filter (fun p => a ^ 2 ∣ N - p)).card : ℝ) := by
    calc
      |∑ p ∈ S.filter (fun p => a ^ 2 ∣ N - p), (ArithmeticFunction.moebius ((N - p) / a ^ 2) : ℝ)|
          ≤ ∑ p ∈ S.filter (fun p => a ^ 2 ∣ N - p), |(ArithmeticFunction.moebius ((N - p) / a ^ 2) : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ S.filter (fun p => a ^ 2 ∣ N - p), (1 : ℝ) :=
            Finset.sum_le_sum fun p _ => abs_moebius_le_one _
      _ = ((S.filter (fun p => a ^ 2 ∣ N - p)).card : ℝ) := by simp
  by_cases hNa : Nat.Coprime N a
  · have hNa2 : Nat.Coprime N (a ^ 2) := hNa.pow_right 2
    have hsub : S.filter (fun p => a ^ 2 ∣ N - p) ⊆
        GoldbachOffline.PrimePowerMark.primeAPWindow 0 N (a ^ 2) N := by
      intro p hp
      rw [Finset.mem_filter] at hp
      have hpS := hS p hp.1
      rw [GoldbachOffline.PrimePowerMark.primeAPWindow, Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨hpS.2.pos, by omega⟩, hpS.2, ?_⟩
      have hp_le : p ≤ N := by omega
      exact (Nat.modEq_iff_dvd' hp_le).mpr hp.2
    have hap := hAP (a ^ 2) N N 0 N (by positivity) hNa2 (Nat.zero_le N) le_rfl
    have hinv0 : GoldbachOffline.PrimePowerMark.invLogPrefix 0 = 0 := by
      unfold GoldbachOffline.PrimePowerMark.invLogPrefix
      simp
    rw [hinv0, sub_zero] at hap
    have hcard_le : ((GoldbachOffline.PrimePowerMark.primeAPWindow 0 N (a ^ 2) N).card : ℝ) ≤
        GoldbachOffline.PrimePowerMark.invLogPrefix N / ((a ^ 2).totient : ℝ) +
          (2 * ((Real.log 2)⁻¹ * (G * (Real.log (2 * ((a ^ 2 : ℕ) : ℝ) * (N : ℝ))) ^ 2 + 1) +
            (40 : ℝ) / (11 * Real.log 2))) * (N : ℝ) ^ (31 / 40 : ℝ) := by
      linarith [(abs_le.mp hap).2]
    have hinv_le := invLogPrefix_le_four_div_log N hN4 hlog_le_sqrt
    have hmain_le : GoldbachOffline.PrimePowerMark.invLogPrefix N / ((a ^ 2).totient : ℝ) ≤
        (4 * (N : ℝ) / Real.log (N : ℝ)) * (1 / ((a ^ 2).totient : ℝ)) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right hinv_le (Nat.cast_nonneg _)
    have hlog_arg : Real.log (2 * ((a ^ 2 : ℕ) : ℝ) * (N : ℝ)) ≤ 2 * Real.log (N : ℝ) := by
      have ha2_le : 2 * ((a ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) := by
        have ha2_r : ((a ^ 2 : ℕ) : ℝ) ≤ (Real.log (N : ℝ)) ^ 4 := by
          rw [Nat.cast_pow]
          have hsq := pow_le_pow_left₀ (Nat.cast_nonneg a) ha_le 2
          linarith [show ((Real.log (N : ℝ)) ^ 2) ^ 2 = (Real.log (N : ℝ)) ^ 4 by ring]
        linarith
      have hmul_le : 2 * ((a ^ 2 : ℕ) : ℝ) * (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
      have h1 := Real.log_le_log (by positivity : 0 < 2 * ((a ^ 2 : ℕ) : ℝ) * (N : ℝ)) hmul_le
      rw [Real.log_pow] at h1
      simpa using h1
    have hlog_sq : (Real.log (2 * ((a ^ 2 : ℕ) : ℝ) * (N : ℝ))) ^ 2 ≤ 4 * (Real.log (N : ℝ)) ^ 2 := by
      have hnn : 0 ≤ Real.log (2 * ((a ^ 2 : ℕ) : ℝ) * (N : ℝ)) := by
        apply Real.log_nonneg
        have ha1r : (1 : ℝ) ≤ ((a ^ 2 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow 2 a (by omega)
        have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
        nlinarith
      have hsq := pow_le_pow_left₀ hnn hlog_arg 2
      linarith [show (2 * Real.log (N : ℝ)) ^ 2 = 4 * (Real.log (N : ℝ)) ^ 2 by ring]
    have herr_le :
        2 * ((Real.log 2)⁻¹ * (G * (Real.log (2 * ((a ^ 2 : ℕ) : ℝ) * (N : ℝ))) ^ 2 + 1) +
          (40 : ℝ) / (11 * Real.log 2)) ≤ Cerr * (Real.log (N : ℝ)) ^ 2 := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hLsq1 : 1 ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
      have h1 : G * (Real.log (2 * ((a ^ 2 : ℕ) : ℝ) * (N : ℝ))) ^ 2 + 1 ≤
          (4 * G + 1) * (Real.log (N : ℝ)) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hlog_sq hG_pos.le
        nlinarith
      have h2 : (Real.log 2)⁻¹ * (G * (Real.log (2 * ((a ^ 2 : ℕ) : ℝ) * (N : ℝ))) ^ 2 + 1) ≤
          (Real.log 2)⁻¹ * (4 * G + 1) * (Real.log (N : ℝ)) ^ 2 := by
        have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hlog2_pos.le)
        linarith
      have h3 : (40 : ℝ) / (11 * Real.log 2) ≤ (40 : ℝ) / (11 * Real.log 2) * (Real.log (N : ℝ)) ^ 2 :=
        le_mul_of_one_le_right (by positivity) hLsq1
      rw [hCerr]
      linarith
    have hcard_sub : ((S.filter (fun p => a ^ 2 ∣ N - p)).card : ℝ) ≤
        ((GoldbachOffline.PrimePowerMark.primeAPWindow 0 N (a ^ 2) N).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have herr_mul := mul_le_mul_of_nonneg_right herr_le (Real.rpow_nonneg hN0.le (31 / 40 : ℝ))
    linarith
  · set g := Nat.gcd N a
    have hg_ne1 : g ≠ 1 := hNa
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right N (by omega)
    have hg2 : 2 ≤ g := by omega
    have hsub : S.filter (fun p => a ^ 2 ∣ N - p) ⊆ {g} := by
      intro p hp
      rw [Finset.mem_singleton]
      rw [Finset.mem_filter] at hp
      have hpS := hS p hp.1
      have hg_dvd_N : g ∣ N := Nat.gcd_dvd_left N a
      have hg_dvd_a : g ∣ a := Nat.gcd_dvd_right N a
      have hg_dvd_a2 : g ∣ a ^ 2 := dvd_trans hg_dvd_a (dvd_pow_self a (by norm_num))
      have hg_dvd_sub : g ∣ N - p := dvd_trans hg_dvd_a2 hp.2
      have hg_dvd_p : g ∣ p := by
        have hp_le : p ≤ N := by omega
        have hadd : (N - p) + p = N := Nat.sub_add_cancel hp_le
        exact (Nat.dvd_add_right hg_dvd_sub).mp (hadd.symm ▸ hg_dvd_N)
      rcases (Nat.dvd_prime hpS.2).mp hg_dvd_p with h1 | h2
      · omega
      · exact h2.symm
    have hcard1 : ((S.filter (fun p => a ^ 2 ∣ N - p)).card : ℝ) ≤ 1 := by
      have : (S.filter (fun p => a ^ 2 ∣ N - p)).card ≤ 1 :=
        le_trans (Finset.card_le_card hsub) (by simp)
      exact_mod_cast this
    have hnn1 : (0 : ℝ) ≤ (4 * (N : ℝ) / Real.log (N : ℝ)) * (1 / ((a ^ 2).totient : ℝ)) := by positivity
    have hCerr_nn : 0 ≤ Cerr := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      rw [hCerr]; positivity
    have hnn2 : (0 : ℝ) ≤ Cerr * (Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (31 / 40 : ℝ) := by positivity
    linarith

theorem Conjectures.Goldbach.BlueLiouvilleSmallApPower :
  (by
    classical
    exact
      ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      let P := (Finset.range (N-1)).filter Nat.Prime
      ∀ y q r : ℕ, y ≤ N-2 → 1 ≤ q → (q:ℝ) ≤ Real.log N → r < q →
      |∑ p ∈ P.filter (fun p => p ≤ y ∧ p % q = r), (ArithmeticFunction.liouville (N-p) : ℝ)| ≤ K*N/(Real.log N)^(1+1/1280:ℝ)) := by
  obtain ⟨Kmob, hKmob_pos, Nmob, _hNmob4, hMob⟩ := moebius_square_small_ap_power
  obtain ⟨Ktot, hKtot_pos, hTot⟩ := liouville_square_totient_tail
  obtain ⟨G, hG_pos, hAP⟩ := GoldbachOffline.PrimePowerMark.primeAP_window_qbb_uniform
    GoldbachOffline.BlueDyadicOnly.tight_half_plane_of_pinned_GRH
  set Cerr : ℝ := 2 * ((Real.log 2)⁻¹ * (4 * G + 1) + 40 / (11 * Real.log 2))
  have hCerr_pos : 0 < Cerr := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp only [Cerr]
    positivity
  set K : ℝ := Kmob + 8 * Ktot + 4
  have hK_pos : 0 < K := by dsimp only [K]; linarith
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hNat
  have hlog1280 := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 1280 by norm_num)).comp hlog
  have hlog4 := ((isLittleO_log_rpow_atTop (r := (1 / 4 : ℝ)) (by norm_num)).bound
    (show (0 : ℝ) < 1 / 2 by norm_num)).filter_mono hNat
  have hlog6 := ((isLittleO_log_rpow_atTop (r := (9 / 240 : ℝ)) (by norm_num)).bound
    (show (0 : ℝ) < (1 / (Cerr + 1)) ^ (1 / 6 : ℝ) by positivity)).filter_mono hNat
  have hAll : ∀ᶠ N : ℕ in atTop,
      max Nmob 4 ≤ N ∧
      2 ≤ Real.log (N : ℝ) ∧
      2 ≤ (Real.log (N : ℝ)) ^ (1 / 1280 : ℝ) ∧
      (Real.log (N : ℝ)) ^ 2 ≤ Real.sqrt (N : ℝ) ∧
      2 * (Real.log (N : ℝ)) ^ 4 ≤ (N : ℝ) ∧
      Cerr * (Real.log (N : ℝ)) ^ 6 * (N : ℝ) ^ (31 / 40 : ℝ) ≤ (N : ℝ) := by
    filter_upwards [eventually_ge_atTop (max Nmob 4), hlog.eventually_ge_atTop 2,
      hlog1280.eventually_ge_atTop 2, hlog4, hlog6] with N hN hlog2 h1280 hl4 hl6
    change 2 ≤ Real.log (N : ℝ) at hlog2
    change 2 ≤ (Real.log (N : ℝ)) ^ (1 / 1280 : ℝ) at h1280
    have hN0 : (0 : ℝ) < (N : ℝ) := by
      have : 4 ≤ N := le_trans (le_max_right Nmob 4) hN
      positivity
    have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
    have hl4' : Real.log (N : ℝ) ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := by
      change ‖Real.log (N : ℝ)‖ ≤ (1 / 2 : ℝ) * ‖(N : ℝ) ^ (1 / 4 : ℝ)‖ at hl4
      simpa only [Real.norm_eq_abs, abs_of_pos hlog_pos,
        abs_of_nonneg (Real.rpow_nonneg hN0.le _)] using hl4
    have hlog2_le_sqrt : (Real.log (N : ℝ)) ^ 2 ≤ Real.sqrt (N : ℝ) := by
      have hsq := pow_le_pow_left₀ hlog_pos.le hl4' 2
      rw [mul_pow, ← Real.rpow_mul_natCast hN0.le] at hsq
      have hhalf : (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 := by norm_num
      rw [hhalf, ← Real.sqrt_eq_rpow] at hsq
      linarith [Real.sqrt_nonneg (N : ℝ)]
    have hlog4_le_N : 2 * (Real.log (N : ℝ)) ^ 4 ≤ (N : ℝ) := by
      have h4 := pow_le_pow_left₀ hlog_pos.le hl4' 4
      rw [mul_pow, ← Real.rpow_mul_natCast hN0.le] at h4
      have hone : (1 / 4 : ℝ) * (4 : ℕ) = 1 := by norm_num
      rw [hone, Real.rpow_one] at h4
      linarith
    have hlog6_le : Cerr * (Real.log (N : ℝ)) ^ 6 * (N : ℝ) ^ (31 / 40 : ℝ) ≤ (N : ℝ) := by
      change ‖Real.log (N : ℝ)‖ ≤ (1 / (Cerr + 1)) ^ (1 / 6 : ℝ) * ‖(N : ℝ) ^ (9 / 240 : ℝ)‖ at hl6
      have hl6' : Real.log (N : ℝ) ≤ (1 / (Cerr + 1)) ^ (1 / 6 : ℝ) * (N : ℝ) ^ (9 / 240 : ℝ) := by
        simpa only [Real.norm_eq_abs, abs_of_pos hlog_pos,
          abs_of_nonneg (Real.rpow_nonneg hN0.le _)] using hl6
      have h6 := pow_le_pow_left₀ hlog_pos.le hl6' 6
      rw [mul_pow, ← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ 1 / (Cerr + 1)),
        ← Real.rpow_mul_natCast hN0.le] at h6
      have hexp1 : (1 / 6 : ℝ) * (6 : ℕ) = 1 := by norm_num
      have hexp2 : (9 / 240 : ℝ) * (6 : ℕ) = 9 / 40 := by norm_num
      rw [hexp1, hexp2, Real.rpow_one] at h6
      have hmul : Cerr * (Real.log (N : ℝ)) ^ 6 ≤ (N : ℝ) ^ (9 / 40 : ℝ) := by
        have h1 : Cerr * (1 / (Cerr + 1)) ≤ 1 := by
          rw [mul_one_div, div_le_one (by linarith)]
          linarith
        calc
          Cerr * (Real.log (N : ℝ)) ^ 6 ≤ Cerr * ((1 / (Cerr + 1)) * (N : ℝ) ^ (9 / 40 : ℝ)) :=
            mul_le_mul_of_nonneg_left h6 hCerr_pos.le
          _ = (Cerr * (1 / (Cerr + 1))) * (N : ℝ) ^ (9 / 40 : ℝ) := by ring
          _ ≤ 1 * (N : ℝ) ^ (9 / 40 : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hN0.le _)
          _ = (N : ℝ) ^ (9 / 40 : ℝ) := one_mul _
      calc
        Cerr * (Real.log (N : ℝ)) ^ 6 * (N : ℝ) ^ (31 / 40 : ℝ)
            ≤ (N : ℝ) ^ (9 / 40 : ℝ) * (N : ℝ) ^ (31 / 40 : ℝ) :=
              mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hN0.le _)
        _ = (N : ℝ) ^ ((9 / 40 : ℝ) + 31 / 40) := (Real.rpow_add hN0 _ _).symm
        _ = (N : ℝ) := by norm_num
    exact ⟨hN, hlog2, h1280, hlog2_le_sqrt, hlog4_le_N, hlog6_le⟩
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hAll
  refine ⟨K, hK_pos, max N₁ 4, le_max_right N₁ 4, ?_⟩
  intro N hN hEven
  dsimp only
  obtain ⟨hN_mob, hlog2, h1280, hlog2_le_sqrt, hlog4_le_N, hlog6_le⟩ :=
    hN₁ N ((le_max_left N₁ 4).trans hN)
  have hN4 : 4 ≤ N := le_trans (le_max_right Nmob 4) hN_mob
  have hN0 : (0 : ℝ) < (N : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hlog1 : 1 ≤ Real.log (N : ℝ) := by linarith
  have hlog_le_sqrt : Real.log (N : ℝ) ≤ Real.sqrt (N : ℝ) := by
    have h1 : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
    exact le_trans h1 hlog2_le_sqrt
  set K₁ : ℕ := ⌊(Real.log (N : ℝ)) ^ (1 / 1280 : ℝ)⌋₊
  set K₂ : ℕ := ⌊(Real.log (N : ℝ)) ^ 2⌋₊
  have hK₁_ge2 : 2 ≤ K₁ := Nat.le_floor (by simpa using h1280)
  have hK₁_le_r : (K₁ : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 / 1280 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hlog_pos.le _)
  have hK₁_ge_half : (Real.log (N : ℝ)) ^ (1 / 1280 : ℝ) / 2 ≤ (K₁ : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((Real.log (N : ℝ)) ^ (1 / 1280 : ℝ))
    have hK1_r : (2 : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hK₁_ge2
    linarith
  have hK₂_le_r : (K₂ : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := Nat.floor_le (sq_nonneg _)
  have hK₂_ge_half : (Real.log (N : ℝ)) ^ 2 / 2 ≤ (K₂ : ℝ) := by
    have h2 : (4 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
    have hK2_ge2 : 2 ≤ K₂ := Nat.le_floor (by norm_num; linarith)
    have hlt := Nat.lt_floor_add_one ((Real.log (N : ℝ)) ^ 2)
    have hK2_r : (2 : ℝ) ≤ (K₂ : ℝ) := by exact_mod_cast hK2_ge2
    linarith
  have hK₁_le_K₂ : K₁ ≤ K₂ := by
    apply Nat.floor_mono
    have h1 : (Real.log (N : ℝ)) ^ (1 / 1280 : ℝ) ≤ (Real.log (N : ℝ)) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hlog1 (by norm_num)
    simpa only [Real.rpow_ofNat] using h1
  have hK₂_le_sqrt : K₂ ≤ Nat.sqrt N := by
    rw [Nat.le_sqrt]
    have hsq : (K₂ : ℝ) ^ 2 ≤ (N : ℝ) := by
      calc
        (K₂ : ℝ) ^ 2 ≤ (Real.sqrt (N : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (le_trans hK₂_le_r hlog2_le_sqrt) 2
        _ = (N : ℝ) := Real.sq_sqrt hN0.le
    have hsq_nat : K₂ * K₂ ≤ N := by
      have : ((K₂ * K₂ : ℕ) : ℝ) ≤ (N : ℝ) := by push_cast; nlinarith
      exact_mod_cast this
    exact hsq_nat
  have hpow_le_2 : (Real.log (N : ℝ)) ^ (1 + 1 / 1280 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hlog1 (by norm_num)
  have hN_div_2_le : (N : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤
      (N : ℝ) / (Real.log (N : ℝ)) ^ (1 + 1 / 1280 : ℝ) :=
    div_le_div_of_nonneg_left hN0.le (Real.rpow_pos_of_pos hlog_pos _) hpow_le_2
  intro y q r hy hq1 hqLog hrq
  set P := (Finset.range (N - 1)).filter Nat.Prime
  set S := P.filter (fun p => p ≤ y ∧ p % q = r)
  have hswap :
      ∑ p ∈ S, (ArithmeticFunction.liouville (N - p) : ℝ) =
        ∑ a ∈ Finset.Icc 1 (Nat.sqrt N),
          ∑ p ∈ S.filter (fun p => a ^ 2 ∣ N - p), (ArithmeticFunction.moebius ((N - p) / a ^ 2) : ℝ) := by
    calc
      ∑ p ∈ S, (ArithmeticFunction.liouville (N - p) : ℝ)
          = ∑ p ∈ S, ∑ a ∈ Finset.Icc 1 (Nat.sqrt N),
              if a ^ 2 ∣ N - p then (ArithmeticFunction.moebius ((N - p) / a ^ 2) : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun p hp => ?_
            have hpN : p < N - 1 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
            exact liouville_eq_sum_moebius_sq N (N - p) (by omega) (by omega)
      _ = ∑ a ∈ Finset.Icc 1 (Nat.sqrt N), ∑ p ∈ S,
              if a ^ 2 ∣ N - p then (ArithmeticFunction.moebius ((N - p) / a ^ 2) : ℝ) else 0 :=
            Finset.sum_comm
      _ = ∑ a ∈ Finset.Icc 1 (Nat.sqrt N),
            ∑ p ∈ S.filter (fun p => a ^ 2 ∣ N - p), (ArithmeticFunction.moebius ((N - p) / a ^ 2) : ℝ) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            exact (Finset.sum_filter _ _).symm
  rw [hswap]
  set f : ℕ → ℝ := fun a =>
    ∑ p ∈ S.filter (fun p => a ^ 2 ∣ N - p), (ArithmeticFunction.moebius ((N - p) / a ^ 2) : ℝ)
  have hsplit3 :
      ∑ a ∈ Finset.Icc 1 (Nat.sqrt N), f a =
        (∑ a ∈ Finset.Icc 1 K₁, f a) + (∑ a ∈ Finset.Ioc K₁ K₂, f a) +
          (∑ a ∈ Finset.Ioc K₂ (Nat.sqrt N), f a) := by
    have h12 : Finset.Icc 1 K₂ = Finset.Icc 1 K₁ ∪ Finset.Ioc K₁ K₂ := by
      ext a; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hd12 : Disjoint (Finset.Icc 1 K₁) (Finset.Ioc K₁ K₂) := by
      rw [Finset.disjoint_left]; intro a h1 h2
      rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega
    have h23 : Finset.Icc 1 (Nat.sqrt N) = Finset.Icc 1 K₂ ∪ Finset.Ioc K₂ (Nat.sqrt N) := by
      ext a; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hd23 : Disjoint (Finset.Icc 1 K₂) (Finset.Ioc K₂ (Nat.sqrt N)) := by
      rw [Finset.disjoint_left]; intro a h1 h2
      rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega
    rw [h23, Finset.sum_union hd23, h12, Finset.sum_union hd12]
  rw [hsplit3]
  have hrange1 : |∑ a ∈ Finset.Icc 1 K₁, f a| ≤ Kmob * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 + 1 / 1280 : ℝ) := by
    have hterm : ∀ a ∈ Finset.Icc 1 K₁, |f a| ≤ Kmob * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 + 1 / 640 : ℝ) := by
      intro a ha
      rw [Finset.mem_Icc] at ha
      have haLog : (a : ℝ) ≤ Real.log (N : ℝ) := by
        have h1 : (a : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast ha.2
        have h2 : (Real.log (N : ℝ)) ^ (1 / 1280 : ℝ) ≤ Real.log (N : ℝ) := by
          have := Real.rpow_le_rpow_of_exponent_le hlog1 (show (1 / 1280 : ℝ) ≤ 1 by norm_num)
          simpa only [Real.rpow_one] using this
        exact le_trans (le_trans h1 hK₁_le_r) h2
      have hfeq : S.filter (fun p => a ^ 2 ∣ N - p) =
          P.filter (fun p => p ≤ y ∧ p % q = r ∧ a ^ 2 ∣ N - p) := by
        ext p; simp only [S, Finset.mem_filter]; tauto
      dsimp only [f]
      rw [hfeq]
      exact hMob N (le_trans (le_max_left Nmob 4) hN_mob) hEven y a q r hy ha.1 haLog hq1 hqLog hrq
    calc
      |∑ a ∈ Finset.Icc 1 K₁, f a| ≤ ∑ a ∈ Finset.Icc 1 K₁, |f a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ Finset.Icc 1 K₁, (Kmob * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 + 1 / 640 : ℝ)) :=
            Finset.sum_le_sum hterm
      _ = (K₁ : ℝ) * (Kmob * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 + 1 / 640 : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]; simp
      _ ≤ (Real.log (N : ℝ)) ^ (1 / 1280 : ℝ) *
            (Kmob * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 + 1 / 640 : ℝ)) :=
            mul_le_mul_of_nonneg_right hK₁_le_r (by positivity)
      _ = Kmob * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 + 1 / 1280 : ℝ) := by
            have hadd : (Real.log (N : ℝ)) ^ (1 + 1 / 640 : ℝ) =
                (Real.log (N : ℝ)) ^ (1 / 1280 : ℝ) * (Real.log (N : ℝ)) ^ (1 + 1 / 1280 : ℝ) := by
              rw [← Real.rpow_add hlog_pos]
              congr 1; norm_num
            rw [hadd]
            have hne1 : (Real.log (N : ℝ)) ^ (1 / 1280 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hlog_pos _).ne'
            have hne2 : (Real.log (N : ℝ)) ^ (1 + 1 / 1280 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hlog_pos _).ne'
            field_simp [hne1, hne2]
  have hrange2 : |∑ a ∈ Finset.Ioc K₁ K₂, f a| ≤
      (8 * Ktot + 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 + 1 / 1280 : ℝ) := by
    have hterm : ∀ a ∈ Finset.Ioc K₁ K₂,
        |f a| ≤ (4 * (N : ℝ) / Real.log (N : ℝ)) * (1 / ((a ^ 2).totient : ℝ)) +
          Cerr * (Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (31 / 40 : ℝ) + 1 := by
      intro a ha
      rw [Finset.mem_Ioc] at ha
      exact range2_term_bound N a S G Cerr hG_pos hN4 (by omega)
        (le_trans (by exact_mod_cast ha.2) hK₂_le_r)
        hlog2 hlog_le_sqrt hlog4_le_N rfl
        (fun p hp => by
          simp only [S, P, Finset.mem_filter, Finset.mem_range] at hp
          exact hp.1)
        hAP
    have hsum_step :
        |∑ a ∈ Finset.Ioc K₁ K₂, f a| ≤
          (4 * (N : ℝ) / Real.log (N : ℝ)) * (∑ a ∈ Finset.Ioc K₁ K₂, (1 : ℝ) / ((a ^ 2).totient : ℝ)) +
            ((Finset.Ioc K₁ K₂).card : ℝ) * (Cerr * (Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (31 / 40 : ℝ) + 1) := by
      calc
        |∑ a ∈ Finset.Ioc K₁ K₂, f a| ≤ ∑ a ∈ Finset.Ioc K₁ K₂, |f a| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a ∈ Finset.Ioc K₁ K₂,
              ((4 * (N : ℝ) / Real.log (N : ℝ)) * (1 / ((a ^ 2).totient : ℝ)) +
                (Cerr * (Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (31 / 40 : ℝ) + 1)) := by
              refine Finset.sum_le_sum fun a ha => ?_
              linarith [hterm a ha]
        _ = (4 * (N : ℝ) / Real.log (N : ℝ)) * (∑ a ∈ Finset.Ioc K₁ K₂, (1 : ℝ) / ((a ^ 2).totient : ℝ)) +
              ((Finset.Ioc K₁ K₂).card : ℝ) * (Cerr * (Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (31 / 40 : ℝ) + 1) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have htot_bd := hTot K₁ K₂ (by omega)
    have hmain_part :
        (4 * (N : ℝ) / Real.log (N : ℝ)) * (∑ a ∈ Finset.Ioc K₁ K₂, (1 : ℝ) / ((a ^ 2).totient : ℝ)) ≤
          8 * Ktot * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 + 1 / 1280 : ℝ) := by
      have hK1_inv : Ktot / (K₁ : ℝ) ≤ 2 * Ktot / (Real.log (N : ℝ)) ^ (1 / 1280 : ℝ) := by
        have hK1_pos : (0 : ℝ) < (K₁ : ℝ) := by exact_mod_cast (show 0 < K₁ by omega)
        rw [div_le_div_iff₀ hK1_pos (Real.rpow_pos_of_pos hlog_pos _)]
        nlinarith
      calc
        (4 * (N : ℝ) / Real.log (N : ℝ)) * (∑ a ∈ Finset.Ioc K₁ K₂, (1 : ℝ) / ((a ^ 2).totient : ℝ))
            ≤ (4 * (N : ℝ) / Real.log (N : ℝ)) * (Ktot / (K₁ : ℝ)) :=
              mul_le_mul_of_nonneg_left htot_bd (by positivity)
        _ ≤ (4 * (N : ℝ) / Real.log (N : ℝ)) * (2 * Ktot / (Real.log (N : ℝ)) ^ (1 / 1280 : ℝ)) :=
              mul_le_mul_of_nonneg_left hK1_inv (by positivity)
        _ = 8 * Ktot * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 + 1 / 1280 : ℝ) := by
              have hadd : (Real.log (N : ℝ)) ^ (1 + 1 / 1280 : ℝ) =
                  Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ (1 / 1280 : ℝ) := by
                rw [Real.rpow_add hlog_pos, Real.rpow_one]
              rw [hadd]
              ring
    have hcard_Ioc : ((Finset.Ioc K₁ K₂).card : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by
      have h1 : (Finset.Ioc K₁ K₂).card ≤ K₂ := by rw [Nat.card_Ioc]; omega
      exact le_trans (by exact_mod_cast h1) hK₂_le_r
    have herr_part1 : ((Finset.Ioc K₁ K₂).card : ℝ) * (Cerr * (Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (31 / 40 : ℝ)) ≤
        (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hlog_pos)]
      calc
        ((Finset.Ioc K₁ K₂).card : ℝ) * (Cerr * (Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (31 / 40 : ℝ)) *
            (Real.log (N : ℝ)) ^ 2
            ≤ (Real.log (N : ℝ)) ^ 2 * (Cerr * (Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (31 / 40 : ℝ)) *
                (Real.log (N : ℝ)) ^ 2 := by
              have h1 := mul_le_mul_of_nonneg_right hcard_Ioc (by positivity : 0 ≤ Cerr * (Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (31 / 40 : ℝ))
              exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ = Cerr * (Real.log (N : ℝ)) ^ 6 * (N : ℝ) ^ (31 / 40 : ℝ) := by ring
        _ ≤ (N : ℝ) := hlog6_le
    have herr_part2 : ((Finset.Ioc K₁ K₂).card : ℝ) * 1 ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
      rw [mul_one, le_div_iff₀ (sq_pos_of_pos hlog_pos)]
      calc
        ((Finset.Ioc K₁ K₂).card : ℝ) * (Real.log (N : ℝ)) ^ 2
            ≤ (Real.log (N : ℝ)) ^ 2 * (Real.log (N : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_right hcard_Ioc (sq_nonneg _)
        _ = (Real.log (N : ℝ)) ^ 4 := by ring
        _ ≤ (N : ℝ) := by linarith [sq_nonneg ((Real.log (N : ℝ)) ^ 2)]
    have hcomb_r2 :
        8 * Ktot * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 + 1 / 1280 : ℝ) +
          (N : ℝ) / (Real.log (N : ℝ)) ^ (1 + 1 / 1280 : ℝ) +
          (N : ℝ) / (Real.log (N : ℝ)) ^ (1 + 1 / 1280 : ℝ) =
        (8 * Ktot + 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 + 1 / 1280 : ℝ) := by ring
    linarith
  have hrange3 : |∑ a ∈ Finset.Ioc K₂ (Nat.sqrt N), f a| ≤
      2 * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 + 1 / 1280 : ℝ) := by
    have hterm : ∀ a ∈ Finset.Ioc K₂ (Nat.sqrt N), |f a| ≤ (N : ℝ) / ((a : ℝ) ^ 2) := by
      intro a ha
      rw [Finset.mem_Ioc] at ha
      have hsub : S.filter (fun p => a ^ 2 ∣ N - p) ⊆ (Finset.range N).filter (fun p => a ^ 2 ∣ N - p) := by
        intro p hp
        simp only [S, P, Finset.mem_filter, Finset.mem_range] at hp ⊢
        exact ⟨by omega, hp.2⟩
      dsimp only [f]
      calc
        |∑ p ∈ S.filter (fun p => a ^ 2 ∣ N - p), (ArithmeticFunction.moebius ((N - p) / a ^ 2) : ℝ)|
            ≤ ∑ p ∈ S.filter (fun p => a ^ 2 ∣ N - p), |(ArithmeticFunction.moebius ((N - p) / a ^ 2) : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ S.filter (fun p => a ^ 2 ∣ N - p), (1 : ℝ) :=
              Finset.sum_le_sum fun p _ => abs_moebius_le_one _
        _ = ((S.filter (fun p => a ^ 2 ∣ N - p)).card : ℝ) := by simp
        _ ≤ (((Finset.range N).filter (fun p => a ^ 2 ∣ N - p)).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hsub
        _ ≤ (N : ℝ) / ((a : ℝ) ^ 2) := card_filter_sq_dvd_le N a (by omega)
    have hK2_pos : 1 ≤ K₂ := by omega
    have hK2_r_pos : (0 : ℝ) < (K₂ : ℝ) := by exact_mod_cast hK2_pos
    have hsum_sq := sum_inv_sq_Ioc_le K₂ (Nat.sqrt N) hK2_pos
    have hinv_K2 : (N : ℝ) / (K₂ : ℝ) ≤ 2 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
      rw [div_le_div_iff₀ hK2_r_pos (sq_pos_of_pos hlog_pos)]
      nlinarith
    calc
      |∑ a ∈ Finset.Ioc K₂ (Nat.sqrt N), f a|
          ≤ ∑ a ∈ Finset.Ioc K₂ (Nat.sqrt N), |f a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ Finset.Ioc K₂ (Nat.sqrt N), (N : ℝ) / ((a : ℝ) ^ 2) := Finset.sum_le_sum hterm
      _ = (N : ℝ) * ∑ a ∈ Finset.Ioc K₂ (Nat.sqrt N), (1 : ℝ) / ((a : ℝ) ^ 2) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by ring
      _ ≤ (N : ℝ) * (1 / (K₂ : ℝ)) := mul_le_mul_of_nonneg_left hsum_sq hN0.le
      _ = (N : ℝ) / (K₂ : ℝ) := by ring
      _ ≤ 2 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := hinv_K2
      _ ≤ 2 * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 + 1 / 1280 : ℝ) := by
            have := mul_le_mul_of_nonneg_left hN_div_2_le (by norm_num : (0 : ℝ) ≤ 2)
            linarith [show 2 * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) = 2 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 by ring,
              show 2 * ((N : ℝ) / (Real.log (N : ℝ)) ^ (1 + 1 / 1280 : ℝ)) = 2 * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 + 1 / 1280 : ℝ) by ring]
  have htri1 := abs_add_le ((∑ a ∈ Finset.Icc 1 K₁, f a) + (∑ a ∈ Finset.Ioc K₁ K₂, f a))
    (∑ a ∈ Finset.Ioc K₂ (Nat.sqrt N), f a)
  have htri2 := abs_add_le (∑ a ∈ Finset.Icc 1 K₁, f a) (∑ a ∈ Finset.Ioc K₁ K₂, f a)
  have hKsum :
      Kmob * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 + 1 / 1280 : ℝ) +
        (8 * Ktot + 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 + 1 / 1280 : ℝ) +
        2 * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 + 1 / 1280 : ℝ) =
      K * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 + 1 / 1280 : ℝ) := by
    dsimp only [K]
    ring
  linarith
