import Conjectures.Goldbach.RedTeamALinnikShiftShadow

open Finset Real
open scoped BigOperators

namespace LinnikShiftShadow

theorem hlTotientSq (q : ℕ) : q ≤ 2 * (Nat.totient q)^2 ∧ (Odd q → q ≤ (Nat.totient q)^2) := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    rw [Nat.totient_prime_pow hp hk]
    have hp2 := hp.two_le
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hpj : 1 ≤ p^j := Nat.one_le_pow _ _ hp.pos
    have e : (p^j*(p-1))^2 = p^j * (p^j * (p-1)^2) := by ring
    rw [pow_succ, e]
    obtain ⟨m, hm⟩ : ∃ m, p = m + 2 := ⟨p-2, by omega⟩
    have hsub : p - 1 = m + 1 := by omega
    rw [hsub]
    constructor
    · have : p ≤ 2*(m+1)^2 := by rw [hm]; nlinarith
      calc p^j * p ≤ p^j * (2*(m+1)^2) := Nat.mul_le_mul_left _ this
        _ = 2 * (p^j * (m+1)^2) := by ring
        _ ≤ 2 * (p^j * (p^j * (m+1)^2)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega)))
    · intro hodd
      have hpo : Odd p := (Nat.odd_mul.mp hodd).2
      have p3 : 3 ≤ p := by
        rcases hpo with ⟨t, ht⟩; omega
      have : p ≤ (m+1)^2 := by rw [hm] at p3 ⊢; nlinarith
      calc p^j * p ≤ p^j * ((m+1)^2) := Nat.mul_le_mul_left _ this
        _ ≤ (p^j * (p^j * (m+1)^2)) :=
          Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
  | zero => simp
  | one => simp
  | coprime a b ha hb hab iha ihb =>
    rw [Nat.totient_mul hab]
    have e : (Nat.totient a * Nat.totient b)^2 = (Nat.totient a)^2 * (Nat.totient b)^2 := by ring
    rw [e]
    constructor
    · rcases Nat.even_or_odd a with ha2 | ha2
      · have hb2 : Odd b := by
          rcases Nat.even_or_odd b with hb2 | hb2
          · exfalso
            have d := Nat.dvd_gcd (even_iff_two_dvd.mp ha2) (even_iff_two_dvd.mp hb2)
            rw [Nat.Coprime.gcd_eq_one hab] at d
            omega
          · exact hb2
        calc a * b ≤ (2 * (Nat.totient a)^2) * (Nat.totient b)^2 := Nat.mul_le_mul iha.1 (ihb.2 hb2)
          _ = _ := by ring
      · calc a * b ≤ (Nat.totient a)^2 * (2 * (Nat.totient b)^2) := Nat.mul_le_mul (iha.2 ha2) ihb.1
          _ = _ := by ring
    · intro hodd
      obtain ⟨oa, ob⟩ := Nat.odd_mul.mp hodd
      exact Nat.mul_le_mul (iha.2 oa) (ihb.2 ob)

theorem hlInvTotient {q : ℕ} (hq : 1 ≤ q) : (1:ℝ)/(q.totient:ℝ) ≤ 2/sqrt q := by
  have hφ : 1 ≤ q.totient := Nat.totient_pos.mpr (by omega)
  have hφR : (1:ℝ) ≤ q.totient := by exact_mod_cast hφ
  have hb : (q:ℝ) ≤ 2*(q.totient:ℝ)^2 := by exact_mod_cast (hlTotientSq q).1
  have hs : sqrt (q:ℝ) ≤ 2*(q.totient:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith⟩
  have hqp : 0 < sqrt (q:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < q by omega))
  calc (1:ℝ)/(q.totient:ℝ) = 2/(2*(q.totient:ℝ)) := by field_simp
    _ ≤ 2/sqrt q := div_le_div_of_nonneg_left (by norm_num) hqp hs

theorem hlSumInvSqrt (Q : ℕ) : ∑ q ∈ Icc 1 Q, 1/sqrt (q:ℝ) ≤ 2*sqrt (Q:ℝ) := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [sum_Icc_succ_top (by omega)]
    have ha := sqrt_nonneg (Q:ℝ)
    have hb : 0 < sqrt ((Q+1:ℕ):ℝ) := Real.sqrt_pos.mpr (by positivity)
    have sa := sq_sqrt (show (0:ℝ) ≤ Q by positivity)
    have sb := sq_sqrt (show (0:ℝ) ≤ ((Q+1:ℕ):ℝ) by positivity)
    push_cast at sb hb ⊢
    have step : 1/sqrt ((Q:ℝ)+1) ≤ 2*sqrt ((Q:ℝ)+1) - 2*sqrt (Q:ℝ) := by
      rw [div_le_iff₀ hb]
      nlinarith [sq_nonneg (sqrt (Q:ℝ) - sqrt ((Q:ℝ)+1))]
    linarith


theorem hlResultFrom {n : ℕ} (hn : 16 ≤ n) (s : Bits)
    (hs : ∀ i ∈ observations n, |obs n i s - av (n+1) (obs n i)| ≤ (4*sqrt (log n)) * scale n i) :
    (∀ t : ℝ, ‖fourier n (fun k => h n s k - w n k) t‖ ≤ 256*sqrt n*(log n)^2) ∧
    ∀ m ≤ 2*n, m ≠ n → |repl n m s - orig n m| ≤
      256*(log n)^2*(1+sqrt ((pairs n m).card * log n)) := by
  have h1 : 1 ≤ n := by omega
  refine ⟨?_, ?_⟩
  · intro t
    obtain ⟨j,hj,hclose⟩ := near_grid h1 t
    let f := fun k => h n s k - w n k
    have hb (k : ℕ) : |f k| ≤ log n := by
      dsimp [f]
      exact abs_le.mpr ⟨by linarith [(h_bounds h1 s k).1,(w_bounds h1 k).2],
                         by linarith [(h_bounds h1 s k).2,(w_bounds h1 k).2]⟩
    have point (b : Bool) : |coord b (fourier n f (grid n j))| ≤ 33*sqrt n*(log n)^2 := by
      rw [grid_coord]
      have hmem : Sum.inr (j,b) ∈ observations n := by simp [observations,hj]
      have hh := hs (.inr (j,b)) hmem
      change |linear n (row n j b) s - av (n+1) (linear n (row n j b))| ≤ _ at hh
      have sz := (show _ ≤ _ from hh.trans (lin_size hn))
      have lb := linear_bias h1 _ (row_bound n j b)
      have tr := abs_sub_le (linear n (row n j b) s) (av (n+1) (linear n (row n j b))) (linearOrig n (row n j b))
      linarith [log_scale hn]
    have re := point false
    have im := point true
    change |(fourier n f (grid n j)).re| ≤ _ at re
    change |(fourier n f (grid n j)).im| ≤ _ at im
    have d := fourier_lipschitz h1 f hb (Int.fract t) (grid n j) hclose
    have tri := norm_add_le (fourier n f (Int.fract t)-fourier n f (grid n j)) (fourier n f (grid n j))
    rw [sub_add_cancel] at tri
    rw [fourier_fract]
    linarith [Complex.norm_le_abs_re_add_abs_im (fourier n f (grid n j)),log_scale hn,
      mul_nonneg (sqrt_nonneg (n:ℝ)) (sq_nonneg (log (n:ℝ)))]
  · intro m hm hmn
    by_cases hp : 0 < (pairs n m).card
    · have mem : Sum.inl m ∈ observations n := inl_mem_disjSum.mpr (mem_range.mpr (by omega))
      have hh := hs (.inl m) mem
      change |repl n m s - av (n+1) (repl n m)| ≤ _ at hh
      have tr := abs_sub_le (repl n m s) (av (n+1) (repl n m)) (orig n m)
      exact tr.trans ((add_le_add hh (repl_bias h1 hmn)).trans (conv_size hn hp))
    · have empty : pairs n m = ∅ := card_eq_zero.mp (by omega)
      simp [repl,orig,empty]
      positivity


def hlSet (q r y : ℕ) : Finset ℕ := (Icc 1 y).filter (fun k => k % q = r)

noncomputable def hlG (n : ℕ) : Bool → ℕ → ℝ
  | false, _ => 1
  | true, k => (ArithmeticFunction.moebius (n-k) : ℝ)

noncomputable def hlCoef (n q r y : ℕ) (b : Bool) (k : ℕ) : ℝ :=
  if k ∈ hlSet q r y then hlG n b k else 0

theorem hlG_bound (n : ℕ) (b : Bool) (k : ℕ) : |hlG n b k| ≤ 1 := by
  cases b with
  | false => simp [hlG]
  | true =>
    simp only [hlG]
    rw [← Int.cast_abs]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one

theorem hlCoef_bound (n q r y : ℕ) (b : Bool) (k : ℕ) : |hlCoef n q r y b k| ≤ 1 := by
  unfold hlCoef
  split_ifs
  · exact hlG_bound n b k
  · simp

theorem hlSet_card {q r y : ℕ} (hq : 0 < q) : (hlSet q r y).card ≤ y/q + 1 := by
  have := card_le_card_of_injOn (s := hlSet q r y) (t := range (y/q+1)) (fun k => k / q)
    (fun k hk => by
      have hk' := Finset.mem_coe.mp hk
      simp only [hlSet, mem_filter, mem_Icc] at hk'
      simp only [coe_range, Set.mem_Iio]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right hk'.1.2))
    (fun k hk l hl e => by
      simp only [hlSet, coe_filter, mem_Icc, Set.mem_setOf_eq] at hk hl
      have e' : k / q = l / q := e
      have a := Nat.div_add_mod k q
      have b := Nat.div_add_mod l q
      rw [hk.2, e'] at a
      rw [hl.2] at b
      omega)
  simpa using this

theorem hlSet_card_mul {n q r y : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q) (hqn : q ≤ n) (hy : y ≤ n+1) :
    (hlSet q r y).card * q ≤ 3*n := by
  have c := hlSet_card (r := r) (y := y) (show 0 < q by omega)
  have d := Nat.div_mul_le_self y q
  calc (hlSet q r y).card * q ≤ (y/q+1)*q := Nat.mul_le_mul_right _ c
    _ = y/q*q + q := by ring
    _ ≤ 3*n := by omega

theorem hlSupp_osc {n : ℕ} (hn : 1 ≤ n) (a : ℕ → ℝ) (ha : ∀ k, |a k| ≤ 1) (T : Finset ℕ)
    (hT : ∀ k, k ∉ T → a k = 0) :
    Osc (n+1) (fun i => if i ∈ T.image (orb n) then 4*log n else 0) (linear n a) := by
  classical
  intro i hi s t eq
  dsimp only
  by_cases act : i ∈ T.image (orb n)
  · rw [if_pos act]
    exact linear_osc hn a ha i hi s t eq
  · rw [if_neg act]
    have same : linear n a s = linear n a t := by
      apply sum_congr rfl
      intro k hk
      by_cases kT : k ∈ T
      · have ne : orb n k ≠ i := fun e => act (mem_image.mpr ⟨k, kT, e⟩)
        simp only [h, eq _ ne]
      · simp [hT k kT]
    rw [same, sub_self, abs_zero]

theorem hlSupp_var (n : ℕ) (T : Finset ℕ) :
    varBudget (n+1) (fun i => if i ∈ T.image (orb n) then 4*log n else 0) ≤
      16*(log n)^2 * T.card := by
  classical
  have hc : ((range (n+1)).filter (· ∈ T.image (orb n))).card ≤ T.card :=
    (card_le_card (show (range (n+1)).filter (· ∈ T.image (orb n)) ⊆ T.image (orb n) from
      fun k hk => (mem_filter.mp hk).2)).trans card_image_le
  have hcR : ((((range (n+1)).filter (· ∈ T.image (orb n))).card:ℕ):ℝ) ≤ T.card := by
    exact_mod_cast hc
  unfold varBudget
  simp only [ite_pow, zero_pow (by decide : 2 ≠ 0), ← sum_filter, sum_const, nsmul_eq_mul, mul_pow]
  nlinarith [mul_le_mul_of_nonneg_right hcR (sq_nonneg (log (n:ℝ)))]

abbrev HLObs := Observation ⊕ (ℕ × ℕ × ℕ × Bool)

def hlObsSet (n : ℕ) : Finset HLObs :=
  (observations n).disjSum ((Icc 1 n) ×ˢ (range n) ×ˢ (range (n+2)) ×ˢ (univ : Finset Bool))

noncomputable def hlObs (n : ℕ) : HLObs → Bits → ℝ
  | .inl o => obs n o
  | .inr (q, r, y, b) => linear n (hlCoef n q r y b)

noncomputable def hlOsc (n : ℕ) : HLObs → ℕ → ℝ
  | .inl o => oscBound n o
  | .inr (q, r, y, _) => fun i => if i ∈ (hlSet q r y).image (orb n) then 4*log n else 0

noncomputable def hlScale (n : ℕ) : HLObs → ℝ
  | .inl o => scale n o
  | .inr (q, _, _, _) => 7*log n*sqrt n/sqrt q

theorem hlSample {n : ℕ} (hn : 16 ≤ n) : ∃ s, ∀ i ∈ hlObsSet n,
    |hlObs n i s - av (n+1) (hlObs n i)| ≤ (4*sqrt (log n)) * hlScale n i := by
  have h1 : 1 ≤ n := by omega
  have hpos : 0 < log (n:ℝ) := by linarith [log_large hn]
  have hnR : (16:ℝ) ≤ n := by exact_mod_cast hn
  have hcard : (hlObsSet n).card = ((2*n+1) + n^2*2) + n*(n*((n+2)*2)) := by
    simp [hlObsSet, observations]
  have sm : 2*((hlObsSet n).card:ℝ) ≤ exp ((2*sqrt (log n))^2) := by
    rw [mul_pow, sq_sqrt hpos.le]
    have ec : exp ((2:ℝ)^2 * log n) = (n:ℝ)^4 := by
      rw [show (2:ℝ)^2 = (4:ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log (by positivity)]
    rw [ec, hcard]
    push_cast
    have n0 : (0:ℝ) ≤ n := by positivity
    have s3 : (16:ℝ)*(n:ℝ)^3 ≤ (n:ℝ)^4 := by
      have := mul_le_mul_of_nonneg_right hnR (pow_nonneg n0 3)
      nlinarith
    have s2 : (16:ℝ)*(n:ℝ)^2 ≤ (n:ℝ)^3 := by
      have := mul_le_mul_of_nonneg_right hnR (pow_nonneg n0 2)
      nlinarith
    have s1 : (16:ℝ)*(n:ℝ) ≤ (n:ℝ)^2 := by nlinarith
    nlinarith
  obtain ⟨s,hs⟩ := simultaneously (hlObsSet n) (n+1) (hlObs n) (hlOsc n) (hlScale n)
    (2*sqrt (log n)) (by positivity) sm (fun i hi => by
      rcases i with (m | ⟨j,b⟩) | ⟨q,r,y,b⟩
      · dsimp [hlScale, scale]; positivity
      · dsimp [hlScale, scale]; positivity
      · have hq : 1 ≤ q := by
          simp only [hlObsSet, inr_mem_disjSum, mem_product, mem_Icc] at hi
          exact hi.1.1
        dsimp [hlScale]
        have : 0 < sqrt (q:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < q by omega))
        have : 0 < sqrt (n:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < n by omega))
        positivity) (fun i _ => by
      rcases i with (m | ⟨j,b⟩) | ⟨q,r,y,b⟩
      · exact repl_osc h1 m
      · exact linear_osc h1 _ (row_bound n j b)
      · exact hlSupp_osc h1 _ (hlCoef_bound n q r y b) (hlSet q r y)
          (fun k hk => by simp [hlCoef, hk])) (fun i hi => by
      rcases i with (m | ⟨j,b⟩) | ⟨q,r,y,b⟩
      · exact repl_var n m
      · exact linear_var h1
      · simp only [hlObsSet, inr_mem_disjSum, mem_product, mem_Icc, mem_range] at hi
        obtain ⟨⟨hq1, hqn⟩, hr, hy, _⟩ := hi
        have cm := hlSet_card_mul (r := r) h1 hq1 hqn (show y ≤ n+1 by omega)
        have cmR : ((hlSet q r y).card:ℝ) * q ≤ 3*n := by exact_mod_cast cm
        have hqR : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
        refine (hlSupp_var n (hlSet q r y)).trans ?_
        dsimp only [hlOsc, hlScale]
        rw [div_pow, mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity),
          le_div_iff₀ hqR]
        nlinarith [mul_le_mul_of_nonneg_left cmR (sq_nonneg (log (n:ℝ)))])
  exact ⟨s, fun i hi => (hs i hi).trans_eq (by ring)⟩

theorem hlSum_supp (n : ℕ) (f : ℕ → ℝ) (hf : ∀ k, n < k → f k = 0) (T : Finset ℕ) (g : ℕ → ℝ) :
    ∑ k ∈ T, f k * g k = ∑ k ∈ range (n+1), f k * (if k ∈ T then g k else 0) := by
  classical
  rw [show ∑ k ∈ range (n+1), f k * (if k ∈ T then g k else 0) =
      ∑ k ∈ range (n+1), (if k ∈ T then f k * g k else 0) from
    sum_congr rfl (fun k _ => by split_ifs <;> simp)]
  rw [sum_ite_mem]
  symm
  apply sum_subset inter_subset_right
  intro k hkT hk
  have : n < k := by
    by_contra c
    exact hk (mem_inter.mpr ⟨mem_range.mpr (by omega), hkT⟩)
  simp [hf k this]

theorem hlDelta_zero {n : ℕ} (hn : 1 ≤ n) (s : Bits) (k : ℕ) (hk : n < k) :
    h n s k - w n k = 0 := by
  have hw : w n k = 0 := by simp [w, show ¬ k ≤ n by omega]
  have b := h_bounds hn s k
  rw [hw] at b ⊢
  linarith [b.1, b.2]

theorem hlProg {n : ℕ} (hn : 16 ≤ n) {s : Bits}
    (hs : ∀ i ∈ hlObsSet n, |hlObs n i s - av (n+1) (hlObs n i)| ≤ (4*sqrt (log n)) * hlScale n i)
    {q r y : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n) (hr : r < n) (hy : y ≤ n+1) (b : Bool) :
    |∑ k ∈ hlSet q r y, (h n s k - w n k) * hlG n b k| ≤ 29*(log n)^2*(sqrt n/sqrt q) := by
  have h1 : 1 ≤ n := by omega
  rw [hlSum_supp n _ (hlDelta_zero h1 s) (hlSet q r y) (hlG n b)]
  have eq : ∑ k ∈ range (n+1), (h n s k - w n k) * (if k ∈ hlSet q r y then hlG n b k else 0) =
      linear n (hlCoef n q r y b) s - linearOrig n (hlCoef n q r y b) := by
    unfold linear linearOrig hlCoef
    rw [← sum_sub_distrib]
    exact sum_congr rfl (fun k _ => by ring)
  rw [eq]
  have mem : (Sum.inr (q, r, y, b) : HLObs) ∈ hlObsSet n := by
    simp only [hlObsSet, inr_mem_disjSum, mem_product, mem_Icc, mem_range, mem_univ, and_true]
    exact ⟨⟨hq1, hqn⟩, hr, by omega⟩
  have hh := hs _ mem
  change |linear n (hlCoef n q r y b) s - av (n+1) (linear n (hlCoef n q r y b))| ≤
    (4*sqrt (log n)) * (7*log n*sqrt n/sqrt q) at hh
  have lb := linear_bias h1 _ (hlCoef_bound n q r y b)
  have tr := abs_sub_le (linear n (hlCoef n q r y b) s) (av (n+1) (linear n (hlCoef n q r y b)))
    (linearOrig n (hlCoef n q r y b))
  have hL := log_large hn
  have hsl : sqrt (log n) ≤ log n := sqrt_le_iff.mpr
    ⟨by linarith, by nlinarith [mul_nonneg (sub_nonneg.mpr hL) (show 0≤log (n:ℝ) by linarith)]⟩
  have hqp : 0 < sqrt (q:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < q by omega))
  have hX : 1 ≤ sqrt (n:ℝ)/sqrt q := (one_le_div hqp).mpr
    (Real.sqrt_le_sqrt (by exact_mod_cast hqn))
  set X := sqrt (n:ℝ)/sqrt q with hXdef
  have e2 : (4*sqrt (log n)) * (7*log n*sqrt n/sqrt q) = 28*(sqrt (log n)*log n)*X := by
    rw [hXdef]; ring
  rw [e2] at hh
  have m1 : sqrt (log n)*log n ≤ log n * log n :=
    mul_le_mul_of_nonneg_right hsl (by linarith)
  have m2 : log (n:ℝ) ≤ (log n)^2 * X := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right m1 (show (0:ℝ) ≤ X by linarith)]

theorem hlABound {n : ℕ} (hn : 16 ≤ n) {s : Bits}
    (hs : ∀ i ∈ hlObsSet n, |hlObs n i s - av (n+1) (hlObs n i)| ≤ (4*sqrt (log n)) * hlScale n i)
    {q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n) :
    (Finset.range ((n+1)*q+1)).sup' (by simp) (fun i =>
      if (i % q).Coprime q then
        |∑ k ∈ (Finset.Icc 1 (i/q)).filter (fun k => k % q = i % q), (h n s k - w n k)| else 0) +
    (Finset.range (n*q+1)).sup' (by simp) (fun i =>
      if (i % q).Coprime q then
        |∑ k ∈ (Finset.Icc 1 (i/q)).filter (fun k => k % q = i % q),
            (h n s k - w n k) * (ArithmeticFunction.moebius (n-k) : ℝ) -
          (∑ k ∈ Finset.Icc 1 (i/q), (h n s k - w n k) * (ArithmeticFunction.moebius (n-k) : ℝ)) /
            (q.totient:ℝ)| else 0)
    ≤ 116*(log n)^2*sqrt n*(1/sqrt q) := by
  have hL := log_large hn
  have hqp : 0 < sqrt (q:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < q by omega))
  have P0 : 0 ≤ 29*(log n)^2*(sqrt n/sqrt q) := by positivity
  have A : (Finset.range ((n+1)*q+1)).sup' (by simp) (fun i =>
      if (i % q).Coprime q then
        |∑ k ∈ (Finset.Icc 1 (i/q)).filter (fun k => k % q = i % q), (h n s k - w n k)| else 0)
      ≤ 29*(log n)^2*(sqrt n/sqrt q) := by
    apply Finset.sup'_le
    intro i hi
    split_ifs
    · have hi' : i ≤ q*(n+1) := by
        have := mem_range.mp hi; rw [mul_comm] at this; omega
      have hy : i/q ≤ n+1 := Nat.div_le_of_le_mul hi'
      have := hlProg hn hs hq1 hqn (r := i % q) (y := i/q)
        ((Nat.mod_lt _ (by omega)).trans_le hqn) hy false
      simp only [hlG, mul_one] at this
      exact this
    · exact P0
  have B : (Finset.range (n*q+1)).sup' (by simp) (fun i =>
      if (i % q).Coprime q then
        |∑ k ∈ (Finset.Icc 1 (i/q)).filter (fun k => k % q = i % q),
            (h n s k - w n k) * (ArithmeticFunction.moebius (n-k) : ℝ) -
          (∑ k ∈ Finset.Icc 1 (i/q), (h n s k - w n k) * (ArithmeticFunction.moebius (n-k) : ℝ)) /
            (q.totient:ℝ)| else 0)
      ≤ 29*(log n)^2*(sqrt n/sqrt q) + 29*(log n)^2*sqrt n*(2/sqrt q) := by
    apply Finset.sup'_le
    intro i hi
    split_ifs
    · have hi' : i ≤ q*n := by
        have := mem_range.mp hi; rw [mul_comm] at this; omega
      have hy : i/q ≤ n := Nat.div_le_of_le_mul hi'
      have p1 := hlProg hn hs hq1 hqn (r := i % q) (y := i/q)
        ((Nat.mod_lt _ (by omega)).trans_le hqn) (by omega) true
      have p2 := hlProg hn hs (le_refl 1) (by omega) (r := 0) (y := i/q) (by omega) (by omega) true
      have ee : hlSet 1 0 (i/q) = Finset.Icc 1 (i/q) := by
        unfold hlSet
        exact filter_true_of_mem (fun k _ => Nat.mod_one k)
      rw [ee] at p2
      simp only [hlG] at p1 p2
      rw [show hlSet q (i % q) (i/q) = (Finset.Icc 1 (i/q)).filter (fun k => k % q = i % q) from rfl] at p1
      set S1 := ∑ k ∈ (Finset.Icc 1 (i/q)).filter (fun k => k % q = i % q),
            (h n s k - w n k) * (ArithmeticFunction.moebius (n-k) : ℝ)
      set S2 := ∑ k ∈ Finset.Icc 1 (i/q), (h n s k - w n k) * (ArithmeticFunction.moebius (n-k) : ℝ)
      have hφ : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
      have it := hlInvTotient hq1
      simp only [Nat.cast_one, Real.sqrt_one, div_one] at p2
      have d : |S2/(q.totient:ℝ)| ≤ 29*(log n)^2*sqrt n*(2/sqrt q) := by
        rw [abs_div, abs_of_pos (by linarith : (0:ℝ) < q.totient)]
        calc |S2|/(q.totient:ℝ) = |S2| * (1/(q.totient:ℝ)) := by ring
          _ ≤ (29*(log n)^2*sqrt n) * (2/sqrt q) :=
            mul_le_mul p2 it (by positivity) (by positivity)
      calc |S1 - S2/(q.totient:ℝ)| ≤ |S1| + |S2/(q.totient:ℝ)| := abs_sub _ _
        _ ≤ _ := add_le_add p1 d
    · positivity
  have e : 29*(log n)^2*(sqrt n/sqrt q) = 29*(log n)^2*sqrt n*(1/sqrt q) := by ring
  have e2 : 29*(log n)^2*sqrt n*(2/sqrt q) = 58*(log n)^2*sqrt n*(1/sqrt q) := by ring
  rw [e] at A B
  rw [e2] at B
  linarith

end LinnikShiftShadow

theorem Conjectures.Goldbach.RedTeamAHuangLiTwistedShadow : (
by
  classical
  exact
    let e := fun x : ℝ => Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)
    let w := fun n p : ℕ => if p ≤ n ∧ p.Prime then Real.log p else 0
    let rep := fun (v : ℕ → ℝ) (m : ℕ) => ∑ k ∈ Finset.range (m+1), v k * v (m-k)
    let pairs := fun n m : ℕ => ((Finset.range (m+1)).filter (fun k =>
      k ≤ n ∧ m-k ≤ n ∧ k.Prime ∧ (m-k).Prime)).card
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, Even n →
      ∃ h : ℕ → ℝ, (∀ k, 0 ≤ h k ∧ h k ≤ 2*w n k) ∧ rep h n = 0 ∧
        (∀ t : ℝ, ‖∑ k ∈ Finset.range (n+1), ((h k - w n k : ℝ) : ℂ)*e (k*t)‖
          ≤ C * Real.sqrt n * (Real.log n)^2) ∧
        (∀ m ≤ 2*n, m ≠ n →
          |rep h m - rep (w n) m| ≤ C*(Real.log n)^2 *
            (1 + Real.sqrt ((pairs n m:ℝ)*Real.log n))) ∧
        (∀ Q : ℕ, 1 ≤ Q → Q ≤ n →
          let δ := fun k : ℕ => h k - w n k
          let v := fun k : ℕ => δ k * (ArithmeticFunction.moebius (n-k) : ℝ)
          let total := fun (f : ℕ → ℝ) (y : ℕ) => ∑ k ∈ Finset.Icc 1 y, f k
          let prog := fun (f : ℕ → ℝ) (q r y : ℕ) =>
            ∑ k ∈ (Finset.Icc 1 y).filter (fun k => k % q = r), f k
          let a := fun q : ℕ => (Finset.range ((n+1)*q+1)).sup' (by simp) (fun i =>
            if (i % q).Coprime q then |prog δ q (i % q) (i/q)| else 0)
          let b := fun q : ℕ => (Finset.range (n*q+1)).sup' (by simp) (fun i =>
            if (i % q).Coprime q then
              |prog v q (i % q) (i/q) - total v (i/q)/(q.totient:ℝ)| else 0)
          (∑ q ∈ Finset.Icc 1 Q, (a q + b q))
            ≤ C*Real.sqrt ((n:ℝ)*Q)*(Real.log n)^3)
) := by
  classical
  refine ⟨256, by norm_num, 16, ?_⟩
  intro n hn _
  have h1 : 1 ≤ n := by omega
  obtain ⟨s, hs2⟩ := LinnikShiftShadow.hlSample hn
  have hs : ∀ i ∈ LinnikShiftShadow.observations n,
      |LinnikShiftShadow.obs n i s - LinnikShiftShadow.av (n+1) (LinnikShiftShadow.obs n i)| ≤
        (4*Real.sqrt (Real.log n)) * LinnikShiftShadow.scale n i :=
    fun i hi => hs2 (.inl i) (Finset.inl_mem_disjSum.mpr hi)
  obtain ⟨hf, hr⟩ := LinnikShiftShadow.hlResultFrom hn s hs
  refine ⟨LinnikShiftShadow.h n s, fun k => LinnikShiftShadow.h_bounds h1 s k, ?_, hf, ?_, ?_⟩
  · apply Finset.sum_eq_zero
    intro k hk
    exact LinnikShiftShadow.killed n s k (by simpa using hk)
  · intro m hm hmn
    have hw (k : ℕ) (hk : ¬(k ≤ n ∧ k.Prime)) : LinnikShiftShadow.w n k = 0 := by
      simp [LinnikShiftShadow.w,hk]
    have hs (k : ℕ) (hk : ¬(k ≤ n ∧ k.Prime)) : LinnikShiftShadow.h n s k = 0 := by
      have b := LinnikShiftShadow.h_bounds h1 s k
      rw [hw k hk] at b
      linarith [b.1,b.2]
    change |(∑ k ∈ Finset.range (m+1), LinnikShiftShadow.h n s k * LinnikShiftShadow.h n s (m-k)) -
      ∑ k ∈ Finset.range (m+1), LinnikShiftShadow.w n k * LinnikShiftShadow.w n (m-k)| ≤ _
    rw [LinnikShiftShadow.unfiltered n m _ hs, LinnikShiftShadow.unfiltered n m _ hw]
    exact hr m hm hmn
  · intro Q hQ1 hQn δ v total prog a b
    have key : ∀ q ∈ Finset.Icc 1 Q, a q + b q ≤
        116*(Real.log n)^2*Real.sqrt n*(1/Real.sqrt q) := by
      intro q hq
      obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hq
      exact LinnikShiftShadow.hlABound hn hs2 hq1 (hqQ.trans hQn)
    have hL := LinnikShiftShadow.log_large hn
    have hL3 : (Real.log n)^2 ≤ (Real.log n)^3 := by nlinarith [sq_nonneg (Real.log (n:ℝ))]
    have pos : 0 ≤ Real.sqrt (n:ℝ) * Real.sqrt (Q:ℝ) := by positivity
    calc ∑ q ∈ Finset.Icc 1 Q, (a q + b q)
        ≤ ∑ q ∈ Finset.Icc 1 Q, 116*(Real.log n)^2*Real.sqrt n*(1/Real.sqrt q) :=
          Finset.sum_le_sum key
      _ = 116*(Real.log n)^2*Real.sqrt n * ∑ q ∈ Finset.Icc 1 Q, 1/Real.sqrt (q:ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ 116*(Real.log n)^2*Real.sqrt n * (2*Real.sqrt (Q:ℝ)) :=
          mul_le_mul_of_nonneg_left (LinnikShiftShadow.hlSumInvSqrt Q) (by positivity)
      _ ≤ 256*Real.sqrt ((n:ℝ)*Q)*(Real.log n)^3 := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _)]
          nlinarith [mul_le_mul_of_nonneg_left hL3 pos, mul_nonneg pos (sq_nonneg (Real.log (n:ℝ)))]
