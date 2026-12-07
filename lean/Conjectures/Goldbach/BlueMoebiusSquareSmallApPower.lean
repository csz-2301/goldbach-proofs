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

theorem Conjectures.Goldbach.BlueMoebiusSquareSmallApPower :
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
