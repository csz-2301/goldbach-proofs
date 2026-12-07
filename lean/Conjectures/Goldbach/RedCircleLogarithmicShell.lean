import Mathlib
import Conjectures.Goldbach.RedTeamACirclePrimorialCutoffGap
import Conjectures.Goldbach.RedTeamBCircleSignedMiss

open private P5Signed.completion_J_bound P5Signed.completion_J from Conjectures.Goldbach.RedTeamBCircleSignedMiss

namespace PCShell
open PCGap Finset
noncomputable section

/-! ### Definitions -/

/-- The divisor weight of the sets of primes up to y with product at most X (= G - Hi y X). -/
def D (y X : ℕ) : ℝ :=
  ∑ T ∈ (PP y).powerset.filter (fun T => ∏ p ∈ T, p ≤ X), ∏ p ∈ T, xw p

/-- The singular-series coefficients at the divisors of n up to X. -/
def Dv (n X : ℕ) : ℝ := ∑ q ∈ (Icc 1 X).filter (fun q => q ∣ n), gS (n : ℤ) q

/-- The absolute singular-series coefficients at the non-divisors of n up to X. -/
def ND (n X : ℕ) : ℝ := ∑ q ∈ (Icc 1 X).filter (fun q => ¬ q ∣ n), |gS (n : ℤ) q|

/-- The smooth part: sets of primes up to z with product at most z. -/
def smooth (z : ℕ) : ℝ :=
  ∑ S ∈ (PP z).powerset.filter (fun S => ∏ p ∈ S, p ≤ z), ∏ p ∈ S, xw p

/-- The primes in the block (z ^ k, z ^ (k + 1)]. -/
def blk (k z : ℕ) : Finset ℕ := (Ioc (z ^ k) (z ^ (k + 1))).filter Nat.Prime

/-! ### Group G1: the sinc kernel and the lower bound of the model -/

/-- The real part of the kernel integral: n - 1/(2r) - 1 ≤ Re J(n, r). -/
theorem J_re_ge {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 2) :
    (n : ℝ) - 1 / (2 * r) - 1 ≤
      (∫ b in -r..r, (P5Signed.v n b) ^ 2 * P5Signed.e (-(n : ℝ) * b)).re := by
  have h := P5Signed.completion_J_bound hn hr hr'
  have h2 : ‖(∫ b in -r..r, (P5Signed.v n b) ^ 2 * P5Signed.e (-(n : ℝ) * b)) - n‖ ≤
      1 / (2 * r) + 1 := h
  have h3 := Complex.abs_re_le_norm
    ((∫ b in -r..r, (P5Signed.v n b) ^ 2 * P5Signed.e (-(n : ℝ) * b)) - n)
  rw [Complex.sub_re, Complex.natCast_re] at h3
  have := (abs_le.mp (h3.trans h2)).1
  linarith

theorem G1_pf_dvd_nonneg {n q : ℕ} (hq : q ∣ n) (hs : Squarefree q) : 0 ≤ gS (n : ℤ) q := by
  have h := (gS_mult (n : ℤ)).map_prod_of_subset_primeFactors q q.primeFactors subset_rfl
  rw [Nat.prod_primeFactors_of_squarefree hs] at h
  rw [h]
  apply Finset.prod_nonneg
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpd : p ∣ n := (Nat.dvd_of_mem_primeFactors hp).trans hq
  rw [gS_prime _ hpp, ite_eq_left (Int.natCast_dvd_natCast.mpr hpd)]
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_lt.le
  exact div_nonneg (by linarith) (sq_nonneg _)

/-- The coefficient gS is nonnegative at every divisor of n. -/
theorem gS_nonneg_of_dvd {n q : ℕ} (hq : q ∣ n) : 0 ≤ gS (n : ℤ) q := by
  by_cases hs : Squarefree q
  · exact G1_pf_dvd_nonneg hq hs
  · rw [gS_not_squarefree _ _ hs]

theorem G1_re_lower {n Q q : ℕ} (hn : 2 ≤ n) (hQ1 : 1 ≤ Q) (hQ : 2 * Q ≤ n) (hq1 : 1 ≤ q) :
    (n : ℝ) - (q : ℝ) * n / (2 * Q) - 1 ≤
      (∫ b in -(P5Signed.rad n Q q 1)..(P5Signed.rad n Q q 1),
        (P5Signed.v n b) ^ 2 * P5Signed.e (-(n : ℝ) * b)).re := by
  obtain ⟨_, h1⟩ := c2_rad_bounds n Q q (by omega) hQ hq1
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ1
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq1
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hpos : 0 < P5Signed.rad n Q q 1 := by
    unfold P5Signed.rad; positivity
  have h := J_re_ge (n := n) (by omega) hpos h1
  have heq : 1 / (2 * P5Signed.rad n Q q 1) = (q : ℝ) * n / (2 * Q) := by
    unfold P5Signed.rad; field_simp
  rw [heq] at h
  exact h

/-- Lower bound of the model at the cutoff Q: divisor terms up to Q / K carry the kernel weight
n - n/(2K) - 1, the other divisor terms are nonnegative, the non-divisor terms cost at most n each. -/
theorem model_lower (n Q K : ℕ) (hn : 2 ≤ n) (hQ1 : 1 ≤ Q) (hQ : 2 * Q ≤ n) (hK : 1 ≤ K) :
    ((n : ℝ) - (n : ℝ) / (2 * (K : ℝ)) - 1) * Dv n (Q / K) - (n : ℝ) * ND n Q ≤
      P5Signed.model n Q 1 := by
  set J : ℕ → ℝ := fun q => (∫ b in -(P5Signed.rad n Q q 1)..(P5Signed.rad n Q q 1),
    (P5Signed.v n b) ^ 2 * P5Signed.e (-(n : ℝ) * b)).re with hJ
  have hmodel : P5Signed.model n Q 1 = ∑ q ∈ Icc 1 Q, gS (n : ℤ) q * J q := by
    unfold P5Signed.model P5Signed.den
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [coeff_eq n q (mem_Icc.mp hq).1, Complex.re_ofReal_mul]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ1
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  rw [hmodel, ← Finset.sum_filter_add_sum_filter_not (Icc 1 Q) (fun q => q ∣ n)]
  have hnd : -((n : ℝ) * ND n Q) ≤
      ∑ q ∈ (Icc 1 Q).filter (fun q => ¬ q ∣ n), gS (n : ℤ) q * J q := by
    unfold ND
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun q hq => ?_
    have hq1 := (mem_Icc.mp (mem_filter.mp hq).1).1
    obtain ⟨h0, h1⟩ := c2_rad_bounds n Q q (by omega) hQ hq1
    have hJn : |J q| ≤ n := (Complex.abs_re_le_norm _).trans (c2_norm_J_le n h0 h1)
    have hab : |gS (n : ℤ) q * J q| ≤ n * |gS (n : ℤ) q| := by
      calc |gS (n : ℤ) q * J q| = |gS (n : ℤ) q| * |J q| := abs_mul _ _
        _ ≤ |gS (n : ℤ) q| * n := mul_le_mul_of_nonneg_left hJn (abs_nonneg _)
        _ = n * |gS (n : ℤ) q| := mul_comm _ _
    linarith [neg_abs_le (gS (n : ℤ) q * J q)]
  have hd : ((n : ℝ) - n / (2 * K) - 1) * Dv n (Q / K) ≤
      ∑ q ∈ (Icc 1 Q).filter (fun q => q ∣ n), gS (n : ℤ) q * J q := by
    unfold Dv
    rw [Finset.mul_sum]
    calc _ ≤ ∑ q ∈ (Icc 1 (Q / K)).filter (fun q => q ∣ n), gS (n : ℤ) q * J q := by
          refine Finset.sum_le_sum fun q hq => ?_
          obtain ⟨⟨hq1, hqQ⟩, hqn⟩ := by simpa only [mem_filter, mem_Icc] using hq
          have hqK : q * K ≤ Q := (Nat.le_div_iff_mul_le (by omega)).mp hqQ
          have hqK' : (q : ℝ) * K ≤ Q := by exact_mod_cast hqK
          have hJq := G1_re_lower hn hQ1 hQ hq1
          have hle : (q : ℝ) * n / (2 * Q) ≤ n / (2 * K) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          have hg := gS_nonneg_of_dvd hqn
          have hJ2 : (n : ℝ) - n / (2 * K) - 1 ≤ J q := by
            simp only [hJ]; linarith
          calc ((n : ℝ) - n / (2 * K) - 1) * gS (n : ℤ) q ≤ J q * gS (n : ℤ) q :=
                mul_le_mul_of_nonneg_right hJ2 hg
            _ = gS (n : ℤ) q * J q := mul_comm _ _
      _ ≤ _ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro q hq
            simp only [mem_filter, mem_Icc] at hq ⊢
            exact ⟨⟨hq.1.1, hq.1.2.trans (Nat.div_le_self _ _)⟩, hq.2⟩
          · intro q hq _
            simp only [mem_filter, mem_Icc] at hq
            obtain ⟨⟨hq1, hqQ⟩, hqn⟩ := hq
            have hqQ' : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
            have hJq := G1_re_lower hn hQ1 hQ hq1
            have hle : (q : ℝ) * n / (2 * Q) ≤ n / 2 := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
            have hJ0 : 0 ≤ J q := by simp only [hJ]; linarith
            exact mul_nonneg (gS_nonneg_of_dvd hqn) hJ0
  linarith

/-! ### Group G2: divisor bookkeeping for the primorial -/

/-- At a product of primes up to y, the coefficient of the primorial is the product of the weights. -/
theorem gS_prim_prod (y : ℕ) {T : Finset ℕ} (hT : T ⊆ PP y) :
    gS ((prim y : ℕ) : ℤ) (∏ p ∈ T, p) = ∏ p ∈ T, xw p := by
  have hpf : (∏ p ∈ T, p).primeFactors = T :=
    Nat.primeFactors_prod (fun p hp => c3_PP_prime (hT hp))
  rw [(gS_mult _).map_prod_of_subset_primeFactors (∏ p ∈ T, p) T (by rw [hpf])]
  refine Finset.prod_congr rfl (fun p hpT => ?_)
  have hp : p.Prime := c3_PP_prime (hT hpT)
  have hdv : p ∣ prim y := by
    rw [c3_prim_eq]
    exact Finset.dvd_prod_of_mem _ (hT hpT)
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  rw [gS_prime _ hp, ite_eq_left (Int.natCast_dvd_natCast.mpr hdv)]
  unfold xw
  rw [div_eq_div_iff (by positivity) hp1.ne']
  ring

/-- The divisor coefficients dominate the divisor weight. -/
theorem Dv_ge_D (y X : ℕ) : D y X ≤ Dv (prim y) X := by
  unfold D Dv
  have e1 : ∑ T ∈ (PP y).powerset.filter (fun T => ∏ p ∈ T, p ≤ X), ∏ p ∈ T, xw p =
      ∑ T ∈ (PP y).powerset.filter (fun T => ∏ p ∈ T, p ≤ X),
        gS ((prim y : ℕ) : ℤ) (∏ p ∈ T, p) := by
    refine Finset.sum_congr rfl (fun T hT => ?_)
    exact (gS_prim_prod y (mem_powerset.mp (mem_filter.mp hT).1)).symm
  have hinj : Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p)
      (((PP y).powerset.filter (fun T => ∏ p ∈ T, p ≤ X) : Finset (Finset ℕ)) :
        Set (Finset ℕ)) := by
    intro A hA B hB hAB
    have hA' := mem_powerset.mp (mem_filter.mp (Finset.mem_coe.mp hA)).1
    have hB' := mem_powerset.mp (mem_filter.mp (Finset.mem_coe.mp hB)).1
    have hAB' : (∏ p ∈ A, p) = ∏ p ∈ B, p := hAB
    calc A = (∏ p ∈ A, p).primeFactors :=
          (Nat.primeFactors_prod (fun p hp => c3_PP_prime (hA' hp))).symm
      _ = (∏ p ∈ B, p).primeFactors := by rw [hAB']
      _ = B := Nat.primeFactors_prod (fun p hp => c3_PP_prime (hB' hp))
  have e2 : ∑ q ∈ ((PP y).powerset.filter (fun T => ∏ p ∈ T, p ≤ X)).image
        (fun T : Finset ℕ => ∏ p ∈ T, p), gS ((prim y : ℕ) : ℤ) q =
      ∑ T ∈ (PP y).powerset.filter (fun T => ∏ p ∈ T, p ≤ X),
        gS ((prim y : ℕ) : ℤ) (∏ p ∈ T, p) := Finset.sum_image hinj
  rw [e1, ← e2]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro q hq
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hT1, hT2⟩ := mem_filter.mp hT
    have hTP := mem_powerset.mp hT1
    have hpos : 0 < ∏ p ∈ T, p := Finset.prod_pos (fun p hp => (c3_PP_prime (hTP hp)).pos)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos, hT2⟩, ?_⟩
    rw [c3_prim_eq]
    exact Finset.prod_dvd_prod_of_subset T (PP y) (fun p => p) hTP
  · intro q hq _
    exact gS_nonneg_of_dvd (mem_filter.mp hq).2

/-- The absolute coefficient sum splits into divisors and non-divisors. -/
theorem abs_split (n Q : ℕ) : ∑ q ∈ Icc 1 Q, |gS (n : ℤ) q| = Dv n Q + ND n Q := by
  unfold Dv ND
  rw [← Finset.sum_filter_add_sum_filter_not (Icc 1 Q) (fun q => q ∣ n)]
  congr 1
  refine Finset.sum_congr rfl (fun q hq => ?_)
  exact abs_of_nonneg (gS_nonneg_of_dvd (mem_filter.mp hq).2)

theorem D_add_Hi (y X : ℕ) : D y X + Hi y X = G (PP y) := by
  unfold D Hi G
  rw [Finset.prod_one_add,
    ← Finset.sum_filter_add_sum_filter_not (PP y).powerset (fun T => ∏ p ∈ T, p ≤ X)]
  congr 1
  exact Finset.sum_congr (Finset.filter_congr (fun T _ => not_le.symm)) (fun _ _ => rfl)

theorem D_le_G (y X : ℕ) : D y X ≤ G (PP y) := by
  have h := D_add_Hi y X
  have hHi : 0 ≤ Hi y X := by
    unfold Hi
    exact Finset.sum_nonneg fun T hT => Finset.prod_nonneg fun p hp =>
      c4_xw_nonneg (c4_mem_PP.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1) hp)).2.one_lt.le
  linarith

/-- The bound of PCGap.arith_bound at the primorial (the F5 step of PCGap.final). -/
theorem arith_prim (y : ℕ) (hy : 3 ≤ y) (Q : ℕ) :
    ∑ q ∈ Icc 1 Q, |gS ((prim y : ℕ) : ℤ) q| ≤ G (PP y) * (1 + 2 / ((y : ℝ) - 1)) - Hi y Q := by
  have hdvd := (prim_facts y (by omega)).2.1
  exact arith_bound (gS ((prim y : ℕ) : ℤ)) (gS_mult _) (gS_not_squarefree _) y hy
    (by
      intro p hp hpy
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
        have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
        linarith
      rw [gS_prime _ hp, ite_eq_left ((hdvd p hp).mpr hpy)]
      unfold xw
      rw [div_eq_div_iff (by positivity) hp1.ne']
      ring)
    (by
      intro p hp hpy
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
        have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
        linarith
      rw [gS_prime _ hp, ite_eq_right (fun h => by have h' := (hdvd p hp).mp h; omega)]
      unfold xw
      rw [abs_div, abs_neg, abs_one, abs_of_pos (by positivity), one_div_pow])
    Q

theorem ND_le (y : ℕ) (hy : 3 ≤ y) (Q : ℕ) : ND (prim y) Q ≤ 2 * G (PP y) / ((y : ℝ) - 1) := by
  have h1 := abs_split (prim y) Q
  have h2 := arith_prim y hy Q
  have h3 := Dv_ge_D y Q
  have h4 := D_add_Hi y Q
  have h5 : G (PP y) * (1 + 2 / ((y : ℝ) - 1)) = G (PP y) + 2 * G (PP y) / ((y : ℝ) - 1) := by
    ring
  linarith

theorem model_upper (y Q : ℕ) (hy : 3 ≤ y) (hQ : 2 * Q ≤ prim y) :
    P5Signed.model (prim y) Q 1 ≤
      ((prim y : ℕ) : ℝ) * (D y Q + 2 * G (PP y) / ((y : ℝ) - 1)) := by
  have h1 := model_le (prim y) Q (Nat.pos_of_ne_zero (c3_prim_ne_zero y)) hQ
  have h2 := arith_prim y hy Q
  have h4 := D_add_Hi y Q
  have hn : (0 : ℝ) ≤ ((prim y : ℕ) : ℝ) := Nat.cast_nonneg _
  have h5 : G (PP y) * (1 + 2 / ((y : ℝ) - 1)) - Hi y Q =
      D y Q + 2 * G (PP y) / ((y : ℝ) - 1) := by
    rw [← h4]; ring
  rw [← h5]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hn)

/-! ### Group G3: the smooth part and the squarefree harmonic sum -/

theorem smooth_ge_sqfree (z : ℕ) :
    ∑ s ∈ (Icc 1 z).filter Squarefree, (1 : ℝ) / (s : ℝ) ≤ smooth z := by
  have hinj : Set.InjOn Nat.primeFactors (((Icc 1 z).filter Squarefree : Finset ℕ) : Set ℕ) := by
    intro a ha b hb hab
    have ha' : Squarefree a := (mem_filter.mp (Finset.mem_coe.mp ha)).2
    have hb' : Squarefree b := (mem_filter.mp (Finset.mem_coe.mp hb)).2
    calc a = ∏ p ∈ a.primeFactors, p := (Nat.prod_primeFactors_of_squarefree ha').symm
      _ = ∏ p ∈ b.primeFactors, p := by rw [hab]
      _ = b := Nat.prod_primeFactors_of_squarefree hb'
  have e2 : ∑ s ∈ (Icc 1 z).filter Squarefree, (1 : ℝ) / (s : ℝ) ≤
      ∑ s ∈ (Icc 1 z).filter Squarefree, ∏ p ∈ s.primeFactors, xw p := by
    apply Finset.sum_le_sum
    intro s hs
    have hsq : Squarefree s := (mem_filter.mp hs).2
    have e : (1 : ℝ) / (s : ℝ) = ∏ p ∈ s.primeFactors, (1 : ℝ) / (p : ℝ) := by
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
      rw [Nat.cast_prod]
      simp only [one_div]
      rw [Finset.prod_inv_distrib]
    rw [e]
    exact Finset.prod_le_prod₀ (fun p hp => by positivity)
      (fun p hp => (c4_xw_bounds (Nat.prime_of_mem_primeFactors hp).two_le).1)
  have e3 : ∑ T ∈ ((Icc 1 z).filter Squarefree).image Nat.primeFactors, ∏ p ∈ T, xw p =
      ∑ s ∈ (Icc 1 z).filter Squarefree, ∏ p ∈ s.primeFactors, xw p :=
    Finset.sum_image hinj
  have e4 : ∑ T ∈ ((Icc 1 z).filter Squarefree).image Nat.primeFactors, ∏ p ∈ T, xw p ≤
      smooth z := by
    unfold smooth
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro T hT
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hT
      obtain ⟨hq1, hq2⟩ := mem_filter.mp hq
      have hqz : q ≤ z := (mem_Icc.mp hq1).2
      refine mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩
      · intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hle := Nat.le_of_mem_primeFactors hp
        exact c4_mem_PP.mpr ⟨by omega, hpp⟩
      · rw [Nat.prod_primeFactors_of_squarefree hq2]
        exact hqz
    · intro T hT _
      have hTU := mem_powerset.mp (mem_filter.mp hT).1
      exact Finset.prod_nonneg (fun p hp =>
        c4_xw_nonneg (c4_mem_PP.mp (hTU hp)).2.one_lt.le)
  linarith

theorem G3_inv_sq_le (z : ℕ) : ∑ b ∈ Icc 1 z, (1 : ℝ) / ((b : ℝ) ^ 2) ≤ 2 := by
  have h := sum_Ioo_inv_sq_le (α := ℝ) 0 (z + 1)
  have e : Icc 1 z = Ioo 0 (z + 1) := by
    ext b; simp only [mem_Icc, mem_Ioo]; omega
  rw [e]
  have h2 : (2 : ℝ) / ((0 : ℕ) + 1 : ℝ) = 2 := by norm_num
  simpa [one_div] using h

theorem harmonic_le_sqfree (z : ℕ) :
    ∑ m ∈ Icc 1 z, (1 : ℝ) / (m : ℝ) ≤ 2 * ∑ s ∈ (Icc 1 z).filter Squarefree, (1 : ℝ) / (s : ℝ) := by
  set A := (Icc 1 z).filter Squarefree with hA
  set Dm := (A ×ˢ Icc 1 z).filter (fun ab : ℕ × ℕ => ab.2 ^ 2 * ab.1 ≤ z) with hDm
  have hsub : Icc 1 z ⊆ Dm.image (fun ab : ℕ × ℕ => ab.2 ^ 2 * ab.1) := by
    intro m hm
    obtain ⟨hm1, hm2⟩ := mem_Icc.mp hm
    obtain ⟨a, b, ha, hb, hab, hsq⟩ := Nat.sq_mul_squarefree_of_pos (by omega : 0 < m)
    have hale : a ≤ m := by
      rw [← hab]; exact Nat.le_mul_of_pos_left a (by positivity)
    have hble : b ≤ m := by
      rw [← hab]
      calc b ≤ b ^ 2 := Nat.le_self_pow (by norm_num) b
        _ ≤ b ^ 2 * a := Nat.le_mul_of_pos_right _ ha
    refine mem_image.mpr ⟨(a, b), ?_, hab⟩
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨ha, by omega⟩, hsq⟩,
      mem_Icc.mpr ⟨hb, by omega⟩⟩, by simp only; omega⟩
  have h1 : ∑ m ∈ Icc 1 z, (1 : ℝ) / (m : ℝ) ≤
      ∑ m ∈ Dm.image (fun ab : ℕ × ℕ => ab.2 ^ 2 * ab.1), (1 : ℝ) / (m : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have h2 : ∑ m ∈ Dm.image (fun ab : ℕ × ℕ => ab.2 ^ 2 * ab.1), (1 : ℝ) / (m : ℝ) ≤
      ∑ ab ∈ Dm, (1 : ℝ) / ((ab.2 ^ 2 * ab.1 : ℕ) : ℝ) :=
    Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)
  have h3 : ∑ ab ∈ Dm, (1 : ℝ) / ((ab.2 ^ 2 * ab.1 : ℕ) : ℝ) ≤
      ∑ ab ∈ A ×ˢ Icc 1 z, (1 : ℝ) / ((ab.2 ^ 2 * ab.1 : ℕ) : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  have h4 : ∑ ab ∈ A ×ˢ Icc 1 z, (1 : ℝ) / ((ab.2 ^ 2 * ab.1 : ℕ) : ℝ) =
      (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) * ∑ b ∈ Icc 1 z, (1 : ℝ) / ((b : ℝ) ^ 2) := by
    rw [Finset.sum_mul_sum, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    push_cast
    rw [one_div, one_div, one_div, mul_inv, mul_comm]
  have hA0 : 0 ≤ ∑ a ∈ A, (1 : ℝ) / (a : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
  have h5 := G3_inv_sq_le z
  have h6 : (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) * ∑ b ∈ Icc 1 z, (1 : ℝ) / ((b : ℝ) ^ 2) ≤
      (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) * 2 := mul_le_mul_of_nonneg_left h5 hA0
  linarith

theorem log_le_harm (z : ℕ) : Real.log ((z : ℝ) + 1) ≤ ∑ m ∈ Icc 1 z, (1 : ℝ) / (m : ℝ) := by
  have h := log_add_one_le_harmonic z
  rw [harmonic_eq_sum_Icc, Rat.cast_sum] at h
  simpa [one_div, Rat.cast_inv, Rat.cast_natCast] using h

theorem smooth_lower (z : ℕ) : Real.log ((z : ℝ) + 1) / 2 ≤ smooth z := by
  have h1 := smooth_ge_sqfree z
  have h2 := harmonic_le_sqfree z
  have h3 := log_le_harm z
  linarith

/-! ### Group G4: analytic inputs -/

/-- Elementary symmetric sums of the weights on a Mertens block (mirror of PCGap.c4_core). -/
theorem block_es (k m : ℕ) (hk : 2 ≤ k) : ∃ z₁ : ℕ, ∀ z ≥ z₁,
    (1 / (4 * ((k : ℝ) + 1))) ^ m / (m.factorial : ℝ) ≤ c4_es xw (blk k z) m := by
  obtain ⟨z₀, _, hmert⟩ := c4_mertens
  refine ⟨max z₀ (8 * (k + 1) * m + 2), ?_⟩
  intro z hz
  have hz0 : z₀ ≤ z := (le_max_left _ _).trans hz
  have hz8 : 8 * (k + 1) * m + 2 ≤ z := (le_max_right _ _).trans hz
  have hmem : ∀ p ∈ blk k z, p.Prime ∧ z ^ k < p ∧ p ≤ z ^ (k + 1) := by
    intro p hp
    unfold blk at hp
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp
    exact ⟨hp.2, hp.1.1, hp.1.2⟩
  have hx : ∀ p ∈ blk k z, 0 ≤ xw p :=
    fun p hp => c4_xw_nonneg (hmem p hp).1.one_lt.le
  have hzpos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hδ : ∀ p ∈ blk k z, xw p ≤ 2 / (z : ℝ) := by
    intro p hp
    obtain ⟨hpp, hp1, _⟩ := hmem p hp
    have hzp : z ≤ p := (Nat.le_self_pow (by omega) z).trans hp1.le
    have hzp' : (z : ℝ) ≤ (p : ℝ) := by exact_mod_cast hzp
    exact (c4_xw_bounds hpp.two_le).2.trans
      (div_le_div_of_nonneg_left (by norm_num) hzpos hzp')
  obtain ⟨hS1, _⟩ := c4_S_bounds (z ^ k) (z ^ (k + 1))
  obtain ⟨hm1, _⟩ := hmert z hz0 k hk
  have hSlow : 1 / (2 * ((k : ℝ) + 1)) ≤ ∑ p ∈ blk k z, xw p := hm1.trans hS1
  have hz8' : 8 * ((k : ℝ) + 1) * (m : ℝ) ≤ (z : ℝ) := by
    have h : ((8 * (k + 1) * m : ℕ) : ℝ) ≤ (z : ℝ) := by
      exact_mod_cast (by omega : 8 * (k + 1) * m ≤ z)
    push_cast at h
    linarith
  have hKδ := c4_delta_real (by positivity) hz8' hzpos hSlow
  have hE := c4_es_lower _ hx hδ (by positivity) m hKδ m le_rfl
  refine le_trans ?_ hE
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  have h2 : 1 / (4 * ((k : ℝ) + 1)) = 1 / (2 * ((k : ℝ) + 1)) / 2 := by
    field_simp
    ring
  linarith

/-- G4b: the weight xw p is at most 1 / p + 2 / p ^ 2. -/
theorem G4b_xw_le {p : ℕ} (hp : 2 ≤ p) : xw p ≤ 1 / (p:ℝ) + 2 * ((p:ℝ) ^ 2)⁻¹ := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hp1 : (0:ℝ) < (p:ℝ) - 1 := by linarith
  have hp0 : (0:ℝ) < (p:ℝ) := by linarith
  unfold xw
  rw [div_le_iff₀ hp1]
  have ht : (p:ℝ) * (1 / (p:ℝ)) = 1 := by field_simp
  have hsq : ((p:ℝ) ^ 2)⁻¹ = (1 / (p:ℝ)) * (1 / (p:ℝ)) := by field_simp
  rw [hsq]
  have htle : 1 / (p:ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hp0 (by norm_num)]; linarith
  have htpos : 0 < 1 / (p:ℝ) := by positivity
  set t := 1 / (p:ℝ)
  nlinarith

/-- Mertens' third theorem, upper half: G(PP y) ≤ C log y. -/
theorem G_le_log : ∃ C : ℝ, 0 < C ∧ ∀ y : ℕ, 3 ≤ y → G (PP y) ≤ C * Real.log y := by
  obtain ⟨C, hC, hM⟩ := ErdosStraus.PrimeEstimates.Mertens.mertensSecond
  set M := ErdosStraus.PrimeEstimates.Mertens.mertensSecondConstant
  refine ⟨Real.exp (|M| + C + 4), Real.exp_pos _, fun y hy => ?_⟩
  have hy3 : (3:ℝ) ≤ y := by exact_mod_cast hy
  have hlog1 : 1 ≤ Real.log y := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hlogpos : 0 < Real.log y := by linarith
  have h1 := hM (y:ℝ) (by linarith)
  rw [Nat.floor_natCast] at h1
  have hrec : ErdosStraus.PrimeEstimates.Mertens.primeReciprocalSum y
      = ∑ p ∈ PP y, 1 / (p:ℝ) := rfl
  rw [hrec] at h1
  have hCl : C / Real.log y ≤ C := div_le_self hC.le hlog1
  have hS1 : ∑ p ∈ PP y, 1 / (p:ℝ) ≤ Real.log (Real.log y) + |M| + C := by
    have := (abs_le.mp h1).2
    linarith [le_abs_self M]
  have hsq : ∑ p ∈ PP y, ((p:ℝ) ^ 2)⁻¹ ≤ 2 := by
    calc ∑ p ∈ PP y, ((p:ℝ) ^ 2)⁻¹ ≤ ∑ i ∈ Ioo 0 (y + 1), ((i:ℝ) ^ 2)⁻¹ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp
            simp only [PP, mem_filter, mem_range] at hp
            simp only [mem_Ioo]
            exact ⟨hp.2.pos, hp.1⟩
          · intro i _ _; positivity
      _ ≤ 2 / (((0:ℕ):ℝ) + 1) := sum_Ioo_inv_sq_le 0 (y + 1)
      _ = 2 := by norm_num
  have hxw : ∑ p ∈ PP y, xw p ≤ Real.log (Real.log y) + (|M| + C + 4) := by
    calc ∑ p ∈ PP y, xw p ≤ ∑ p ∈ PP y, (1 / (p:ℝ) + 2 * ((p:ℝ) ^ 2)⁻¹) := by
          apply Finset.sum_le_sum
          intro p hp
          simp only [PP, mem_filter, mem_range] at hp
          exact G4b_xw_le hp.2.two_le
      _ = ∑ p ∈ PP y, 1 / (p:ℝ) + 2 * ∑ p ∈ PP y, ((p:ℝ) ^ 2)⁻¹ := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := by linarith
  have hG := c4_G_le_exp (s := PP y) (fun p hp => by
    simp only [PP, mem_filter, mem_range] at hp
    exact hp.2.one_lt.le)
  calc G (PP y) ≤ Real.exp (∑ p ∈ PP y, xw p) := hG
    _ ≤ Real.exp (Real.log (Real.log y) + (|M| + C + 4)) := Real.exp_le_exp.mpr hxw
    _ = Real.exp (|M| + C + 4) * Real.log y := by
        rw [Real.exp_add, Real.exp_log hlogpos, mul_comm]

/-- Chebyshev: the base L of the cutoffs is at least y / 2 for large y. -/
theorem L_ge : ∃ Y : ℕ, ∀ y ≥ Y, y ≤ 2 * Nat.log 2 (prim y + 2) := by
  have h1 : ∀ᶠ n : ℕ in Filter.atTop, (3 / 4 : ℝ) < Real.log (primorial n) / n :=
    Nat.tendsto_log_primorial_div_atTop.eventually (lt_mem_nhds (by norm_num))
  obtain ⟨Y, hY⟩ := Filter.eventually_atTop.mp (h1.and (Filter.eventually_ge_atTop 8))
  refine ⟨Y, fun y hy => ?_⟩
  obtain ⟨ha, hb⟩ := hY y hy
  have hy0 : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
  rw [lt_div_iff₀ hy0, ← c4_prim_eq] at ha
  have hlt : prim y + 2 < 2 ^ (Nat.log 2 (prim y + 2) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) (prim y + 2)
  generalize Nat.log 2 (prim y + 2) = L at hlt ⊢
  have hP : (0 : ℝ) < ((prim y : ℕ) : ℝ) := by
    rw [c4_prim_eq]
    exact_mod_cast primorial_pos y
  have hlt' : ((prim y : ℕ) : ℝ) < (2 : ℝ) ^ (L + 1) := by
    exact_mod_cast (by omega : prim y < 2 ^ (L + 1))
  have hlog := Real.log_lt_log hP hlt'
  rw [Real.log_pow] at hlog
  have h2 := Real.log_two_lt_d9
  have hL0 : (0 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h3 : ((L + 1 : ℕ) : ℝ) * Real.log 2 ≤ ((L + 1 : ℕ) : ℝ) * 0.7 :=
    mul_le_mul_of_nonneg_left (by linarith) hL0
  by_contra hcon
  have hc : 2 * L + 1 ≤ y := by omega
  have hc' : 2 * (L : ℝ) + 1 ≤ (y : ℝ) := by exact_mod_cast hc
  push_cast at h3 hlog
  linarith

/-! ### Group G5: the window family -/

theorem union_sum' {x : ℕ → ℝ} {s0 P : Finset ℕ} (hd : Disjoint s0 P)
    {A0 A F : Finset (Finset ℕ)} (hA0 : ∀ T ∈ A0, T ⊆ s0) (hA : ∀ T ∈ A, T ⊆ P)
    (hF : ∀ T0 ∈ A0, ∀ T1 ∈ A, T0 ∪ T1 ∈ F)
    (hx : ∀ T ∈ F, 0 ≤ ∏ p ∈ T, x p) :
    (∑ T0 ∈ A0, ∏ p ∈ T0, x p) * (∑ T1 ∈ A, ∏ p ∈ T1, x p) ≤ ∑ T ∈ F, ∏ p ∈ T, x p := by
  have key : ∀ X ∈ A0 ×ˢ A, (X.1 ∪ X.2) \ P = X.1 ∧ (X.1 ∪ X.2) ∩ P = X.2 := by
    intro X hX
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hX
    have h1' := hA0 _ h1
    have h2' := hA _ h2
    constructor
    · ext p
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨h | h, hp⟩
        · exact h
        · exact absurd (h2' h) hp
      · intro h
        exact ⟨Or.inl h, fun hp => Finset.disjoint_left.mp hd (h1' h) hp⟩
    · ext p
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h | h, hp⟩
        · exact absurd hp (Finset.disjoint_left.mp hd (h1' h))
        · exact h
      · intro h
        exact ⟨Or.inr h, h2' h⟩
  have hinj : ∀ X ∈ A0 ×ˢ A, ∀ Y ∈ A0 ×ˢ A,
      X.1 ∪ X.2 = Y.1 ∪ Y.2 → X = Y := by
    intro X hX Y hY hXY
    have hX' := key X hX
    have hY' := key Y hY
    rw [hXY] at hX'
    exact Prod.ext (hX'.1.symm.trans hY'.1) (hX'.2.symm.trans hY'.2)
  have hsub : (A0 ×ˢ A).image (fun X : Finset ℕ × Finset ℕ => X.1 ∪ X.2) ⊆ F := by
    intro T hT
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hX
    exact hF _ h1 _ h2
  calc (∑ T0 ∈ A0, ∏ p ∈ T0, x p) * (∑ T1 ∈ A, ∏ p ∈ T1, x p)
      = ∑ X ∈ A0 ×ˢ A, (∏ p ∈ X.1, x p) * ∏ p ∈ X.2, x p := by
        rw [Finset.sum_mul_sum, Finset.sum_product]
    _ = ∑ X ∈ A0 ×ˢ A, ∏ p ∈ X.1 ∪ X.2, x p := by
        apply Finset.sum_congr rfl
        intro X hX
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hX
        rw [Finset.prod_union]
        exact Finset.disjoint_of_subset_left (hA0 _ h1)
          (Finset.disjoint_of_subset_right (hA _ h2) hd)
    _ = ∑ T ∈ (A0 ×ˢ A).image (fun X : Finset ℕ × Finset ℕ => X.1 ∪ X.2),
          ∏ p ∈ T, x p := (Finset.sum_image (f := fun T => ∏ p ∈ T, x p) hinj).symm
    _ ≤ ∑ T ∈ F, ∏ p ∈ T, x p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun T hT _ => hx T hT)

theorem D_window_ge {y X1 X2 : ℕ} (h12 : X1 ≤ X2) {F : Finset (Finset ℕ)}
    (hF : ∀ T ∈ F, T ⊆ PP y ∧ X1 < ∏ p ∈ T, p ∧ ∏ p ∈ T, p ≤ X2) :
    ∑ T ∈ F, ∏ p ∈ T, xw p ≤ D y X2 - D y X1 := by
  unfold D
  have hsub : (PP y).powerset.filter (fun T => ∏ p ∈ T, p ≤ X1) ⊆
      (PP y).powerset.filter (fun T => ∏ p ∈ T, p ≤ X2) := by
    intro T hT
    rw [Finset.mem_filter] at hT ⊢
    exact ⟨hT.1, hT.2.trans h12⟩
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro T hT
    obtain ⟨h1, h2, h3⟩ := hF T hT
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨⟨h1, h3⟩, fun h => absurd h.2 (not_le.mpr h2)⟩
  · intro T hT _
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_powerset] at hT
    exact Finset.prod_nonneg fun p hp => c4_xw_nonneg (c4_mem_PP.mp (hT.1.1 hp)).2.one_lt.le

theorem nat_zy {B z y L : ℕ} (hz : 2 ≤ z) (hzL : z ^ (2 * B + 3) ≤ L) (hLy : L ≤ 2 * y + 1) :
    z ^ (2 * B + 2) ≤ y := by
  have h1 : 2 * z ^ (2 * B + 2) ≤ z ^ (2 * B + 3) := by
    calc 2 * z ^ (2 * B + 2) = z ^ (2 * B + 2) * 2 := mul_comm _ _
      _ ≤ z ^ (2 * B + 2) * z := Nat.mul_le_mul_left _ hz
      _ = z ^ (2 * B + 3) := (pow_succ _ _).symm
  generalize z ^ (2 * B + 2) = a at h1 ⊢
  generalize z ^ (2 * B + 3) = b at h1 hzL
  omega

theorem nat_low {B z L P : ℕ} (hB : 1 ≤ B) (hz : 2 ^ ((2 * B + 3) * B) ≤ z)
    (hLz : L < (z + 1) ^ (2 * B + 3)) (hP : z ^ ((2 * B + 1) * (B + 1)) < P) : L ^ B < P := by
  have hB0 : B ≠ 0 := by omega
  have hz1 : 1 ≤ z := le_trans Nat.one_le_two_pow hz
  have h1 : L ^ B < ((z + 1) ^ (2 * B + 3)) ^ B := Nat.pow_lt_pow_left hLz hB0
  have h2 : (z + 1) ^ ((2 * B + 3) * B) ≤ (2 * z) ^ ((2 * B + 3) * B) :=
    Nat.pow_le_pow_left (by omega) _
  have h3 : 2 ^ ((2 * B + 3) * B) * z ^ ((2 * B + 3) * B) ≤ z * z ^ ((2 * B + 3) * B) :=
    Nat.mul_le_mul_right _ hz
  have h4 : z * z ^ ((2 * B + 3) * B) = z ^ ((2 * B + 1) * (B + 1)) := by
    rw [← pow_succ']; congr 1; ring
  calc L ^ B < ((z + 1) ^ (2 * B + 3)) ^ B := h1
    _ = (z + 1) ^ ((2 * B + 3) * B) := (pow_mul _ _ _).symm
    _ ≤ (2 * z) ^ ((2 * B + 3) * B) := h2
    _ = 2 ^ ((2 * B + 3) * B) * z ^ ((2 * B + 3) * B) := mul_pow _ _ _
    _ ≤ z * z ^ ((2 * B + 3) * B) := h3
    _ = z ^ ((2 * B + 1) * (B + 1)) := h4
    _ < P := hP

theorem nat_high {B z L K S U : ℕ} (hB : 1 ≤ B) (hK1 : 1 ≤ K) (hK : K ≤ z)
    (hzL : z ^ (2 * B + 3) ≤ L) (hS : S ≤ z) (hU : U ≤ (z ^ (2 * B + 2)) ^ (B + 1)) :
    S * U ≤ L ^ (B + 1) / K := by
  rw [Nat.le_div_iff_mul_le (by omega)]
  have hB0 : B ≠ 0 := by omega
  have hKz : K ≤ z ^ B := le_trans hK (Nat.le_self_pow hB0 z)
  calc S * U * K ≤ z * (z ^ (2 * B + 2)) ^ (B + 1) * z ^ B :=
        Nat.mul_le_mul (Nat.mul_le_mul hS hU) hKz
    _ = (z ^ (2 * B + 3)) ^ (B + 1) := by
        rw [← pow_mul, ← pow_mul, ← pow_succ', ← pow_add]; congr 1; ring
    _ ≤ L ^ (B + 1) := Nat.pow_le_pow_left hzL _

theorem window_core {B K y z L : ℕ} (hB : 1 ≤ B) (hK : 1 ≤ K) (hz2 : 2 ≤ z) (hzK : K ≤ z)
    (hzB : 2 ^ ((2 * B + 3) * B) ≤ z) (hzL : z ^ (2 * B + 3) ≤ L)
    (hLz : L < (z + 1) ^ (2 * B + 3)) (hLy : L ≤ 2 * y + 1) :
    smooth z * c4_es xw (blk (2 * B + 1) z) (B + 1) ≤ D y (L ^ (B + 1) / K) - D y (L ^ B) := by
  have hzy : z ^ (2 * B + 2) ≤ y := nat_zy hz2 hzL hLy
  have hzz : z ≤ z ^ (2 * B + 1) := Nat.le_self_pow (by omega) z
  have hzz2 : z ≤ z ^ (2 * B + 2) := Nat.le_self_pow (by omega) z
  have hzz3 : z ≤ z ^ (2 * B + 3) := Nat.le_self_pow (by omega) z
  have hmem : ∀ p ∈ blk (2 * B + 1) z,
      p.Prime ∧ z ^ (2 * B + 1) < p ∧ p ≤ z ^ (2 * B + 2) := by
    intro p hp
    unfold blk at hp
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp
    refine ⟨hp.2, hp.1.1, ?_⟩
    rw [show 2 * B + 2 = 2 * B + 1 + 1 by omega]
    exact hp.1.2
  have hd : Disjoint (PP z) (blk (2 * B + 1) z) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (c4_mem_PP.mp hp1).1
    have h2 := (hmem p hp2).2.1
    omega
  have hPz : PP z ⊆ PP y := c3_PP_mono (hzz2.trans hzy)
  have hblk : blk (2 * B + 1) z ⊆ PP y := fun p hp =>
    c4_mem_PP.mpr ⟨(hmem p hp).2.2.trans hzy, (hmem p hp).1⟩
  have hA0 : ∀ T ∈ (PP z).powerset.filter (fun S => ∏ p ∈ S, p ≤ z), T ⊆ PP z := fun T hT =>
    Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
  have hA : ∀ T ∈ (blk (2 * B + 1) z).powersetCard (B + 1), T ⊆ blk (2 * B + 1) z :=
    fun T hT => (Finset.mem_powersetCard.mp hT).1
  have hFmem : ∀ T ∈ (((PP z).powerset.filter (fun S => ∏ p ∈ S, p ≤ z)) ×ˢ
      ((blk (2 * B + 1) z).powersetCard (B + 1))).image
        (fun X : Finset ℕ × Finset ℕ => X.1 ∪ X.2),
      T ⊆ PP y ∧ L ^ B < ∏ p ∈ T, p ∧ ∏ p ∈ T, p ≤ L ^ (B + 1) / K := by
    intro T hT
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hX
    have hX1 := Finset.mem_filter.mp h1
    have hX1s : X.1 ⊆ PP z := Finset.mem_powerset.mp hX1.1
    obtain ⟨hX2s, hX2c⟩ := Finset.mem_powersetCard.mp h2
    have hdisj : Disjoint X.1 X.2 :=
      Finset.disjoint_of_subset_left hX1s (Finset.disjoint_of_subset_right hX2s hd)
    refine ⟨Finset.union_subset (hX1s.trans hPz) (hX2s.trans hblk), ?_, ?_⟩
    · rw [Finset.prod_union hdisj]
      have hlow : (z ^ (2 * B + 1) + 1) ^ (B + 1) ≤ ∏ p ∈ X.2, p :=
        c4_prod_ge hX2c fun p hp => (hmem p (hX2s hp)).2.1
      have hlt : (z ^ (2 * B + 1)) ^ (B + 1) < (z ^ (2 * B + 1) + 1) ^ (B + 1) :=
        Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega)
      rw [← pow_mul] at hlt
      have hpos : 0 < ∏ p ∈ X.1, p :=
        Finset.prod_pos fun p hp => (c4_mem_PP.mp (hX1s hp)).2.pos
      have hge : ∏ p ∈ X.2, p ≤ (∏ p ∈ X.1, p) * ∏ p ∈ X.2, p := Nat.le_mul_of_pos_left _ hpos
      exact nat_low hB hzB hLz (lt_of_lt_of_le hlt (hlow.trans hge))
    · rw [Finset.prod_union hdisj]
      have hup : ∏ p ∈ X.2, p ≤ (z ^ (2 * B + 2)) ^ (B + 1) := by
        rw [← hX2c]
        exact Finset.prod_le_pow_card _ _ _ fun p hp => (hmem p (hX2s hp)).2.2
      exact nat_high hB hK hzK hzL hX1.2 hup
  have h12 : L ^ B ≤ L ^ (B + 1) / K := by
    rw [Nat.le_div_iff_mul_le (by omega), pow_succ]
    exact Nat.mul_le_mul_left _ (hzK.trans (hzz3.trans hzL))
  have hW := D_window_ge h12 hFmem
  have hU := union_sum' (x := xw) hd hA0 hA
    (F := (((PP z).powerset.filter (fun S => ∏ p ∈ S, p ≤ z)) ×ˢ
      ((blk (2 * B + 1) z).powersetCard (B + 1))).image
        (fun X : Finset ℕ × Finset ℕ => X.1 ∪ X.2))
    (fun T0 h0 T1 h1 => Finset.mem_image.mpr ⟨(T0, T1), Finset.mem_product.mpr ⟨h0, h1⟩, rfl⟩)
    (fun T hT => Finset.prod_nonneg fun p hp =>
      c4_xw_nonneg (c4_mem_PP.mp ((hFmem T hT).1 hp)).2.one_lt.le)
  exact hU.trans hW

/-! ### The window lemma (proved from the lemmas above) -/

theorem window (B : ℕ) (hB : 2 ≤ B) : ∃ c : ℝ, 0 < c ∧ ∀ K : ℕ, 1 ≤ K → ∃ Y : ℕ, ∀ y ≥ Y,
    c * G (PP y) ≤
      D y ((Nat.log 2 (prim y + 2)) ^ (B + 1) / K) - D y ((Nat.log 2 (prim y + 2)) ^ B) := by
  obtain ⟨CG, hCG, hGle⟩ := G_le_log
  obtain ⟨z₁, hz₁⟩ := block_es (2 * B + 1) (B + 1) (by omega)
  obtain ⟨YL, hYL⟩ := L_ge
  have hεpos : 0 < (1 / (4 * (((2 * B + 1 : ℕ) : ℝ) + 1))) ^ (B + 1) / ((B + 1).factorial : ℝ) := by
    positivity
  refine ⟨(1 / (4 * (((2 * B + 1 : ℕ) : ℝ) + 1))) ^ (B + 1) / ((B + 1).factorial : ℝ) /
    (4 * (2 * (B : ℝ) + 3) * CG), by positivity, ?_⟩
  intro K hK
  obtain ⟨Z, hZ1, hZK, hZP, hZ2⟩ : ∃ Z : ℕ, z₁ ≤ Z ∧ K ≤ Z ∧ 2 ^ ((2 * B + 3) * B) ≤ Z ∧ 2 ≤ Z := by
    generalize 2 ^ ((2 * B + 3) * B) = P
    exact ⟨z₁ + K + P + 2, by omega, by omega, by omega, by omega⟩
  refine ⟨YL + 4 + 2 * Z ^ (2 * B + 3), ?_⟩
  intro y hy
  have hy4 : 4 ≤ y := by omega
  have hyL := hYL y (by omega)
  have hlog2 := asm_log2 y (by omega)
  generalize Nat.log 2 (prim y + 2) = L at *
  obtain ⟨z, hz1, hz2⟩ := c4_root (2 * B + 3) (by omega) L
  have hZL : Z ^ (2 * B + 3) ≤ L := by omega
  have hzZ : Z ≤ z := by
    by_contra hlt
    have h1 : (z + 1) ^ (2 * B + 3) ≤ Z ^ (2 * B + 3) := Nat.pow_le_pow_left (by omega) _
    omega
  have hcore := window_core (B := B) (K := K) (y := y) (z := z) (L := L) (by omega) hK
    (hZ2.trans hzZ) (hZK.trans hzZ) (hZP.trans hzZ) hz1 hz2 hlog2
  have hsm := smooth_lower z
  have hes := hz₁ z (hZ1.trans hzZ)
  have hGy := hGle y (by omega)
  generalize (1 / (4 * (((2 * B + 1 : ℕ) : ℝ) + 1))) ^ (B + 1) / ((B + 1).factorial : ℝ) = ε at *
  have hlogz : Real.log y ≤ 2 * (2 * (B : ℝ) + 3) * Real.log ((z : ℝ) + 1) := by
    have h1 : (y : ℝ) ≤ 2 * ((z : ℝ) + 1) ^ (2 * B + 3) := by
      have : y ≤ 2 * (z + 1) ^ (2 * B + 3) := by omega
      exact_mod_cast this
    have hy0 : (0 : ℝ) < y := by positivity
    have h2 := Real.log_le_log hy0 h1
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h2
    have h3 : Real.log 4 ≤ Real.log y :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hy4)
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      ring
    push_cast at h2
    linarith
  have hlz0 : 0 ≤ Real.log ((z : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg z : (0 : ℝ) ≤ z)])
  have hsm0 : 0 ≤ Real.log ((z : ℝ) + 1) / 2 := by positivity
  calc ε / (4 * (2 * (B : ℝ) + 3) * CG) * G (PP y)
      ≤ ε / (4 * (2 * (B : ℝ) + 3) * CG) * (CG * Real.log y) :=
        mul_le_mul_of_nonneg_left hGy (by positivity)
    _ = ε * Real.log y / (4 * (2 * (B : ℝ) + 3)) := by
        field_simp
    _ ≤ ε * (Real.log ((z : ℝ) + 1) / 2) := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hlogz hεpos.le]
    _ ≤ c4_es xw (blk (2 * B + 1) z) (B + 1) * smooth z :=
        mul_le_mul hes hsm hsm0 (hεpos.le.trans hes)
    _ = smooth z * c4_es xw (blk (2 * B + 1) z) (B + 1) := mul_comm _ _
    _ ≤ _ := hcore

/-! ### Final assembly (proved from the lemmas above) -/

/-- The final combination, with real variables only. -/
theorem fin_real {n G s a b c h t e0 e1 m0 m1 md0 md1 dv nd : ℝ}
    (hn : 0 ≤ n) (hG : 1 ≤ G) (hc : 0 < c)
    (h1 : |m1 - md1| ≤ e1) (h0 : |m0 - md0| ≤ e0)
    (hup : md0 ≤ n * (b + t)) (hlo : (n - h - 1) * dv - n * nd ≤ md1)
    (hnd : nd ≤ t) (hdv : a ≤ dv) (hcoef : 0 ≤ n - h - 1)
    (hW : c * G ≤ a - b) (ha : a ≤ G) (hs : s ≤ G)
    (he0 : e0 ≤ c / 8 * n) (he1 : e1 ≤ c / 8 * n) (hh0 : 0 ≤ h) (hh : h ≤ c / 8 * n)
    (hn1 : 1 ≤ c / 8 * n) (ht : 2 * t ≤ c / 8 * G) :
    c / 4 * n * s ≤ m1 - m0 := by
  have h1' := (abs_le.mp h1).1
  have h0' := (abs_le.mp h0).2
  have hG0 : 0 ≤ G := by linarith
  have p1 : (n - h - 1) * a ≤ (n - h - 1) * dv := mul_le_mul_of_nonneg_left hdv hcoef
  have p2 : n * nd ≤ n * t := mul_le_mul_of_nonneg_left hnd hn
  have p3 : h * a ≤ h * G := mul_le_mul_of_nonneg_left ha hh0
  have p4 : h * G ≤ c / 8 * n * G := mul_le_mul_of_nonneg_right hh hG0
  have p5 : 1 * G ≤ c / 8 * n * G := mul_le_mul_of_nonneg_right hn1 hG0
  have p6 : n * (2 * t) ≤ n * (c / 8 * G) := mul_le_mul_of_nonneg_left ht hn
  have p7 : n * (c * G) ≤ n * (a - b) := mul_le_mul_of_nonneg_left hW hn
  have p8 : c / 8 * n * 1 ≤ c / 8 * n * G := mul_le_mul_of_nonneg_left hG (by positivity)
  have p9 : c / 4 * n * s ≤ c / 4 * n * G := mul_le_mul_of_nonneg_left hs (by positivity)
  have p10 : 0 ≤ c * n * G := by positivity
  linarith [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10]

set_option maxHeartbeats 1000000 in
theorem shell_final : ∀ B : ℕ, 2 ≤ B → ∃ c : ℝ, 0 < c ∧ ∃ Y : ℕ, 2 ≤ Y ∧ ∀ y ≥ Y,
    c * ((prim y : ℕ) : ℝ) * P5Signed.ss (prim y) ≤
      P5Signed.major (prim y) ((Nat.log 2 (prim y + 2)) ^ (B + 1)) 1 -
        P5Signed.major (prim y) ((Nat.log 2 (prim y + 2)) ^ B) 1 := by
  intro B hB
  obtain ⟨cw, hcw, hwin⟩ := window B hB
  have hK1 : 1 ≤ ⌈4 / cw⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hKr : 4 / cw ≤ ((⌈4 / cw⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  obtain ⟨Yw, hYw⟩ := hwin ⌈4 / cw⌉₊ hK1
  obtain ⟨Kp, hKp, hpm⟩ := pm
  obtain ⟨Ya, hYa⟩ := prim_growth (8 * 9 ^ (B + 1) + 1) (2 * (B + 1))
  obtain ⟨Yb, hYb⟩ := prim_growth (⌈8 / cw⌉₊ + 3) 0
  obtain ⟨Yd, hYd⟩ := prim_growth ((⌈72 * Kp * 27 ^ (B + 1) / cw⌉₊) ^ 2) (6 * (B + 1) + 4)
  refine ⟨cw / 4, by positivity, max (max (max Yw Ya) (max Yb Yd)) (⌈32 / cw⌉₊ + 3), ?_, ?_⟩
  · exact le_trans (by omega) (le_max_right _ _)
  intro y hy
  simp only [ge_iff_le, max_le_iff] at hy
  obtain ⟨⟨⟨hyw, hya⟩, hyb, hyd⟩, hy32⟩ := hy
  have hy3 : 3 ≤ y := by omega
  have hy2 : 2 ≤ y := by omega
  obtain ⟨-, -, h4y⟩ := prim_facts y hy2
  have hlog2 := asm_log2 y hy2
  have F7b := (ss_bounds y hy3).2
  have hW := hYw y hyw
  have hG1 := G_ge_one y
  have hnb := hYb y hyb
  have hga := hYa y hya
  have hgd := hYd y hyd
  rw [pow_zero, mul_one] at hnb
  have hL1 : 1 ≤ Nat.log 2 (prim y + 2) := Nat.log_pos (by norm_num) (by omega)
  have hQ1le : (Nat.log 2 (prim y + 2)) ^ (B + 1) ≤ (3 * y) ^ (B + 1) :=
    Nat.pow_le_pow_left (by omega) _
  have hQ01 : (Nat.log 2 (prim y + 2)) ^ B ≤ (Nat.log 2 (prim y + 2)) ^ (B + 1) :=
    Nat.pow_le_pow_right hL1 (by omega)
  have hgeo1 : 2 * (2 * (Nat.log 2 (prim y + 2)) ^ (B + 1)) ^ 2 < prim y := by
    have h2 : (Nat.log 2 (prim y + 2)) ^ (B + 1) * (Nat.log 2 (prim y + 2)) ^ (B + 1) ≤
        9 ^ (B + 1) * y ^ (2 * (B + 1)) := by
      calc _ ≤ (3 * y) ^ (B + 1) * (3 * y) ^ (B + 1) := Nat.mul_le_mul hQ1le hQ1le
        _ = 9 ^ (B + 1) * y ^ (2 * (B + 1)) := by
          rw [← mul_pow, show 3 * y * (3 * y) = 9 * y ^ 2 by ring, mul_pow, ← pow_mul]
    have h3 : 0 < y ^ (2 * (B + 1)) := by positivity
    calc 2 * (2 * (Nat.log 2 (prim y + 2)) ^ (B + 1)) ^ 2
        = 8 * ((Nat.log 2 (prim y + 2)) ^ (B + 1) * (Nat.log 2 (prim y + 2)) ^ (B + 1)) := by
          ring
      _ ≤ 8 * (9 ^ (B + 1) * y ^ (2 * (B + 1))) := Nat.mul_le_mul_left 8 h2
      _ < 8 * (9 ^ (B + 1) * y ^ (2 * (B + 1))) + y ^ (2 * (B + 1)) :=
          Nat.lt_add_of_pos_right h3
      _ = (8 * 9 ^ (B + 1) + 1) * y ^ (2 * (B + 1)) := by ring
      _ ≤ prim y := hga
  have hgeo0 : 2 * (2 * (Nat.log 2 (prim y + 2)) ^ B) ^ 2 < prim y :=
    lt_of_le_of_lt (by gcongr) hgeo1
  have h2Q1 : 2 * (Nat.log 2 (prim y + 2)) ^ (B + 1) ≤ prim y := by
    have h5 : 2 * (Nat.log 2 (prim y + 2)) ^ (B + 1) ≤
        (2 * (Nat.log 2 (prim y + 2)) ^ (B + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _
    omega
  have h2Q0 : 2 * (Nat.log 2 (prim y + 2)) ^ B ≤ prim y := by omega
  have hQ1pos : 1 ≤ (Nat.log 2 (prim y + 2)) ^ (B + 1) := Nat.one_le_pow _ _ hL1
  have hup := model_upper y _ hy3 h2Q0
  have hlo := model_lower (prim y) _ ⌈4 / cw⌉₊ (by omega) hQ1pos h2Q1 hK1
  have hND := ND_le y hy3 ((Nat.log 2 (prim y + 2)) ^ (B + 1))
  have hDv := Dv_ge_D y ((Nat.log 2 (prim y + 2)) ^ (B + 1) / ⌈4 / cw⌉₊)
  have hDle := D_le_G y ((Nat.log 2 (prim y + 2)) ^ (B + 1) / ⌈4 / cw⌉₊)
  have F2_1 := geo (prim y) _ 1 (by norm_num) (by norm_num) hgeo1
  have F2_0 := geo (prim y) _ 1 (by norm_num) (by norm_num) hgeo0
  generalize prim y = n at *
  generalize Nat.log 2 (n + 2) = L at *
  generalize ⌈4 / cw⌉₊ = K at *
  have hn3 : 3 ≤ n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn3r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hlog1 : 1 ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le hnpos]
    have := Real.exp_one_lt_d9
    linarith
  have hQ1n : L ^ (B + 1) ≤ n := by omega
  have hQ0n : L ^ B ≤ n := by omega
  have F3_1 := hpm n (L ^ (B + 1)) 1 (by omega) hlog1 hQ1n (by norm_num) (by norm_num)
  have F3_0 := hpm n (L ^ B) 1 (by omega) hlog1 hQ0n (by norm_num) (by norm_num)
  have hsn0 := Real.sqrt_nonneg (n : ℝ)
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hnpos.le
  have hy0 : (0 : ℝ) ≤ (y : ℝ) := Nat.cast_nonneg y
  have hQ1r : ((L ^ (B + 1) : ℕ) : ℝ) ≤ (3 * (y : ℝ)) ^ (B + 1) := by exact_mod_cast hQ1le
  have hQ0r : ((L ^ B : ℕ) : ℝ) ≤ (3 * (y : ℝ)) ^ (B + 1) := by
    exact_mod_cast hQ01.trans hQ1le
  have hLr : Real.log (n : ℝ) ≤ 3 * (y : ℝ) := by
    have h1 : (n : ℝ) ≤ (4 : ℝ) ^ y := by exact_mod_cast h4y
    have h2 := Real.log_le_log hnpos h1
    rw [Real.log_pow] at h2
    have h3 : Real.log 4 ≤ 3 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
      linarith
    nlinarith
  have hbig : 72 * Kp * 27 ^ (B + 1) / cw * (y : ℝ) ^ (3 * (B + 1) + 2) ≤ Real.sqrt (n : ℝ) := by
    generalize hM : ⌈72 * Kp * 27 ^ (B + 1) / cw⌉₊ = M at hgd
    have h1 : (M * y ^ (3 * (B + 1) + 2)) ^ 2 ≤ n := by
      have e : (M * y ^ (3 * (B + 1) + 2)) ^ 2 = M ^ 2 * y ^ (6 * (B + 1) + 4) := by ring
      rw [e]; exact hgd
    have h2 : ((M * y ^ (3 * (B + 1) + 2) : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast h1
    have h3 : ((M * y ^ (3 * (B + 1) + 2) : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
      Real.le_sqrt_of_sq_le h2
    have h4 : 72 * Kp * 27 ^ (B + 1) / cw ≤ (M : ℝ) := by rw [← hM]; exact Nat.le_ceil _
    calc 72 * Kp * 27 ^ (B + 1) / cw * (y : ℝ) ^ (3 * (B + 1) + 2)
        ≤ (M : ℝ) * (y : ℝ) ^ (3 * (B + 1) + 2) := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = ((M * y ^ (3 * (B + 1) + 2) : ℕ) : ℝ) := by push_cast; ring
      _ ≤ Real.sqrt (n : ℝ) := h3
  have E1 := asm_e1 (B + 1) hKp hcw hsn0 hsq (Nat.cast_nonneg _) hQ1r (by linarith) hLr hy0 hbig
  have E0 := asm_e1 (B + 1) hKp hcw hsn0 hsq (Nat.cast_nonneg _) hQ0r (by linarith) hLr hy0 hbig
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hh0 : 0 ≤ (n : ℝ) / (2 * (K : ℝ)) := by positivity
  have hh : (n : ℝ) / (2 * (K : ℝ)) ≤ cw / 8 * n := by
    rw [div_le_iff₀ (by positivity)]
    have h4 : 4 ≤ (K : ℝ) * cw := (div_le_iff₀ hcw).mp hKr
    nlinarith [mul_le_mul_of_nonneg_left h4 hnpos.le]
  have hcoef : 0 ≤ (n : ℝ) - (n : ℝ) / (2 * (K : ℝ)) - 1 := by
    have hK1r : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    have h5 : (n : ℝ) / (2 * (K : ℝ)) ≤ (n : ℝ) / 2 :=
      div_le_div_of_nonneg_left hnpos.le (by norm_num) (by linarith)
    linarith
  have hn1 : 1 ≤ cw / 8 * n := by
    have h1 : 8 / cw ≤ ((⌈8 / cw⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have h2 : ((⌈8 / cw⌉₊ : ℕ) : ℝ) + 3 ≤ (n : ℝ) := by exact_mod_cast hnb
    have h3 : 8 / cw ≤ (n : ℝ) := by linarith
    have h4 := (div_le_iff₀ hcw).mp h3
    linarith
  have hy1r : 32 / cw + 3 ≤ (y : ℝ) := by
    have h1 : ((⌈32 / cw⌉₊ + 3 : ℕ) : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy32
    have h2 := Nat.le_ceil (32 / cw)
    push_cast at h1
    linarith
  have ht : 2 * (2 * G (PP y) / ((y : ℝ) - 1)) ≤ cw / 8 * G (PP y) := by
    have h32p : (0 : ℝ) < 32 / cw := by positivity
    have hy1 : 0 < (y : ℝ) - 1 := by linarith
    have h32 : 32 ≤ cw * ((y : ℝ) - 1) := by
      have h : 32 / cw ≤ (y : ℝ) - 1 := by linarith
      have := (div_le_iff₀ hcw).mp h
      linarith
    rw [show 2 * (2 * G (PP y) / ((y : ℝ) - 1)) = 4 * G (PP y) / ((y : ℝ) - 1) by ring,
      div_le_iff₀ hy1]
    have hG0 : 0 ≤ G (PP y) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h32 hG0]
  have h1 := F3_1
  rw [← F2_1] at h1
  have h0 := F3_0
  rw [← F2_0] at h0
  exact fin_real hnpos.le hG1 hcw h1 h0 hup hlo hND hDv hcoef hW hDle F7b E0 E1 hh0 hh hn1 ht

end
end PCShell

theorem Conjectures.Goldbach.RedCircleLogarithmicShell : (by
  classical
  exact
    let w := fun k : ℕ => if k.Prime then Real.log k else 0
    let e := fun x : ℝ => Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)
    let S := fun (n : ℕ) (t : ℝ) => ∑ k ∈ Finset.range (n+1), (w k : ℂ) * e (k*t)
    let A := fun (n Q : ℕ) (r : ℕ → ℕ → ℝ) => {t : ℝ | ∃ q a : ℕ,
      1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧ |t - (a:ℝ)/q| ≤ r q a * Q / ((q:ℝ)*n)}
    let R := fun n : ℕ => ∑ k ∈ Finset.range (n+1), w k * w (n-k)
    let twin := fun p : ℕ => if p.Prime ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
    let ss := fun n : ℕ => 2 * (∏' p : ℕ, twin p) *
      ∏ p ∈ n.primeFactors.filter (2 < ·), (((p:ℝ)-1)/((p:ℝ)-2))
    let minor := fun (n Q : ℕ) (u : ℝ) =>
      (intervalIntegral ((A n Q (fun _ _ => u))ᶜ.indicator
        (fun t => (S n t)^2 * e (-(n:ℝ)*t))) (0:ℝ) 1 MeasureTheory.volume).re
    let major := fun (n Q : ℕ) (u : ℝ) =>
      (intervalIntegral ((A n Q (fun _ _ => u)).indicator
        (fun t => (S n t)^2 * e (-(n:ℝ)*t))) (0:ℝ) 1 MeasureTheory.volume).re
    ∀ B : ℕ, 2 ≤ B → ∃ c : ℝ, 0 < c ∧ ∃ Y : ℕ, 2 ≤ Y ∧ ∀ y ≥ Y,
      let n := ∏ p ∈ (Finset.Icc 2 y).filter Nat.Prime, p
      let L := Nat.log 2 (n+2)
      c*(n : ℝ)*ss n ≤ major n (L^(B+1)) 1 - major n (L^B) 1) := by
  exact PCShell.shell_final
