import Mathlib

namespace Red2WitnessStructureAux

lemma term_le_one (mu : Bool) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (m : ℕ) :
    |(if mu then (ArithmeticFunction.moebius m : ℝ) * t ^ ArithmeticFunction.cardFactors m
      else (-t) ^ ArithmeticFunction.cardFactors m)| ≤ 1 := by
  have hpow : t ^ ArithmeticFunction.cardFactors m ≤ 1 := pow_le_one₀ ht0 ht1
  cases mu with
  | true =>
      simp only [ite_true, abs_mul]
      have hmu : |(ArithmeticFunction.moebius m : ℝ)| ≤ 1 := by
        have h1 : |ArithmeticFunction.moebius m| ≤ 1 := ArithmeticFunction.abs_moebius_le_one (n := m)
        exact_mod_cast h1
      have htabs : |t ^ ArithmeticFunction.cardFactors m| = t ^ ArithmeticFunction.cardFactors m :=
        abs_of_nonneg (pow_nonneg ht0 _)
      rw [htabs]
      have hpow0 : (0 : ℝ) ≤ t ^ ArithmeticFunction.cardFactors m := pow_nonneg ht0 _
      have hmu0 : (0 : ℝ) ≤ |(ArithmeticFunction.moebius m : ℝ)| := abs_nonneg _
      nlinarith [hpow, hpow0, hmu, hmu0]
  | false =>
      simp only [Bool.false_eq_true, ite_false, abs_pow, abs_neg, abs_of_nonneg ht0]
      exact hpow

lemma sum_le_card (S : Finset ℕ) (b : Bool) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (N d : ℕ) :
    |∑ n ∈ S, (let m := (N - n) / d ^ 2
      if b then (ArithmeticFunction.moebius m : ℝ) * t ^ ArithmeticFunction.cardFactors m
      else (-t) ^ ArithmeticFunction.cardFactors m)| ≤ (S.card : ℝ) := by
  calc |∑ n ∈ S, (let m := (N - n) / d ^ 2
        if b then (ArithmeticFunction.moebius m : ℝ) * t ^ ArithmeticFunction.cardFactors m
        else (-t) ^ ArithmeticFunction.cardFactors m)|
      ≤ ∑ n ∈ S, |(let m := (N - n) / d ^ 2
          if b then (ArithmeticFunction.moebius m : ℝ) * t ^ ArithmeticFunction.cardFactors m
          else (-t) ^ ArithmeticFunction.cardFactors m)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ S, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro n _
        exact term_le_one b t ht0 ht1 ((N - n) / d ^ 2)
    _ = (S.card : ℝ) := by simp

lemma log_log_add_sixteen_pos {N : ℕ} (hN : 4 ≤ N) :
    0 < Real.log (Real.log ((N : ℝ) + 16)) := by
  have hN20 : (20 : ℝ) ≤ (N : ℝ) + 16 := by exact_mod_cast (by omega : 20 ≤ N + 16)
  have hexp : Real.exp 1 < (N : ℝ) + 16 := by
    have := Real.exp_one_lt_d9
    linarith
  have h1 : 1 < Real.log ((N : ℝ) + 16) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hexp
  rw [← Real.log_one]
  exact Real.log_lt_log zero_lt_one h1

private noncomputable def dyadicPrime (i : ℕ) : ℕ :=
  Classical.choose (Nat.exists_prime_lt_and_le_two_mul (2 ^ (i + 1)) (by positivity))

private lemma dyadicPrime_spec (i : ℕ) :
    Nat.Prime (dyadicPrime i) ∧ 2 ^ (i + 1) < dyadicPrime i ∧ dyadicPrime i ≤ 2 ^ (i + 2) := by
  have h := Classical.choose_spec (Nat.exists_prime_lt_and_le_two_mul (2 ^ (i + 1)) (by positivity))
  refine ⟨h.1, h.2.1, ?_⟩
  calc dyadicPrime i ≤ 2 * 2 ^ (i + 1) := h.2.2
    _ = 2 ^ (i + 2) := by ring

private lemma dyadicPrime_strictMono : StrictMono dyadicPrime := by
  intro i j hij
  have hi := (dyadicPrime_spec i).2.2
  have hj := (dyadicPrime_spec j).2.1
  have hpow : 2 ^ (i + 2) ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

lemma primeCount_ge_log2 {N : ℕ} (hN : 1024 ≤ N) :
    Nat.log 2 N ≤ ((Finset.range N).filter Nat.Prime).card := by
  set k := Nat.log 2 N
  have hk10 : 10 ≤ k := by
    have : Nat.log 2 1024 ≤ Nat.log 2 N := Nat.log_mono_right hN
    have hlog1024 : Nat.log 2 1024 = 10 := by decide
    omega
  have hk_pow : 2 ^ k ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hsub : insert 2 ((Finset.range (k - 1)).image dyadicPrime) ⊆ (Finset.range N).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_insert] at hp
    rcases hp with rfl | hp
    · rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, Nat.prime_two⟩
    · rw [Finset.mem_image] at hp
      obtain ⟨i, hi, rfl⟩ := hp
      rw [Finset.mem_range] at hi
      have hspec := dyadicPrime_spec i
      have hle_pow : dyadicPrime i ≤ 2 ^ k := by
        calc dyadicPrime i ≤ 2 ^ (i + 2) := hspec.2.2
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hne_pow : dyadicPrime i ≠ 2 ^ k := by
        intro heq
        have hp2k : Nat.Prime (2 ^ k) := heq ▸ hspec.1
        have hdvd : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
        rcases (Nat.dvd_prime hp2k).mp hdvd with h21 | h2eq
        · omega
        · have : 4 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 2 ≤ k))
          omega
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨lt_of_lt_of_le (lt_of_le_of_ne hle_pow hne_pow) hk_pow, hspec.1⟩
  have hnot2 : 2 ∉ (Finset.range (k - 1)).image dyadicPrime := by
    intro h2
    rw [Finset.mem_image] at h2
    obtain ⟨i, -, hi⟩ := h2
    have hgt := (dyadicPrime_spec i).2.1
    have hge2 : 2 ≤ 2 ^ (i + 1) := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ i + 1))
    omega
  have hcard_le := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot2, Finset.card_image_of_injective _ dyadicPrime_strictMono.injective,
    Finset.card_range] at hcard_le
  omega

lemma two_lt_scale_of_twenty_le {N : ℕ} (hN : 20 ≤ N) :
    (2 : ℝ) < (((Finset.range N).filter Nat.Prime).card : ℝ) / Real.log (Real.log ((N : ℝ) + 16)) := by
  have hLpos : 0 < Real.log (Real.log ((N : ℝ) + 16)) := log_log_add_sixteen_pos (by omega)
  rw [lt_div_iff₀ hLpos]
  by_cases h1024 : N < 1024
  · have hsub : ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ) ⊆ (Finset.range N).filter Nat.Prime := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rw [Finset.mem_filter, Finset.mem_range]
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by omega, by decide⟩
    have hcard8 : 8 ≤ ((Finset.range N).filter Nat.Prime).card := by
      have hc := Finset.card_le_card hsub
      have h8 : ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ).card = 8 := by decide
      omega
    have hlog1 : Real.log ((N : ℝ) + 16) < 8 := by
      have hN_lt : (N : ℝ) + 16 < 1040 := by exact_mod_cast (by omega : N + 16 < 1040)
      have hexp8 : (1040 : ℝ) < Real.exp 8 := by
        have hgt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
        have hpow : (2.7182818283 : ℝ) ^ 8 < (Real.exp 1) ^ 8 := by gcongr
        have hnum : (1040 : ℝ) < (2.7182818283 : ℝ) ^ 8 := by norm_num
        rw [← Real.exp_nat_mul] at hpow
        norm_num at hpow
        linarith
      have hpos : 0 < (N : ℝ) + 16 := by positivity
      calc Real.log ((N : ℝ) + 16) < Real.log (Real.exp 8) := Real.log_lt_log hpos (lt_trans hN_lt hexp8)
        _ = 8 := Real.log_exp 8
    have hlog2 : Real.log (Real.log ((N : ℝ) + 16)) < 3 := by
      have h1pos : 0 < Real.log ((N : ℝ) + 16) := by
        have h20 : (20 : ℝ) ≤ (N : ℝ) + 16 := by exact_mod_cast (by omega : 20 ≤ N + 16)
        have : 1 < (N : ℝ) + 16 := by linarith
        exact Real.log_pos this
      have hexp3 : (8 : ℝ) < Real.exp 3 := by
        have hgt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
        have hpow : (2.7182818283 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := by gcongr
        have hnum : (8 : ℝ) < (2.7182818283 : ℝ) ^ 3 := by norm_num
        rw [← Real.exp_nat_mul] at hpow
        norm_num at hpow
        linarith
      calc Real.log (Real.log ((N : ℝ) + 16)) < Real.log (Real.exp 3) :=
            Real.log_lt_log h1pos (lt_trans hlog1 hexp3)
        _ = 3 := Real.log_exp 3
    have hcard8R : (8 : ℝ) ≤ (((Finset.range N).filter Nat.Prime).card : ℝ) := by exact_mod_cast hcard8
    linarith
  · push Not at h1024
    set k := Nat.log 2 N
    have hk10 : 10 ≤ k := by
      have : Nat.log 2 1024 ≤ Nat.log 2 N := Nat.log_mono_right h1024
      have hlog1024 : Nat.log 2 1024 = 10 := by decide
      omega
    have hcard_ge : (k : ℝ) ≤ (((Finset.range N).filter Nat.Prime).card : ℝ) := by
      exact_mod_cast primeCount_ge_log2 h1024
    have hN_lt : N + 16 < 2 ^ (k + 2) := by
      have hlt : N < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
      have h16 : 16 ≤ 2 ^ (k + 1) :=
        le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 4 ≤ k + 1))
      have hpow2 : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
      omega
    have hlog1 : Real.log ((N : ℝ) + 16) < (k : ℝ) + 2 := by
      have hNR : (N : ℝ) + 16 < (2 : ℝ) ^ (k + 2) := by exact_mod_cast hN_lt
      have h2exp : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hpow : (2 : ℝ) ^ (k + 2) < (Real.exp 1) ^ (k + 2) := by gcongr
      rw [← Real.exp_nat_mul] at hpow
      have hpos : 0 < (N : ℝ) + 16 := by positivity
      calc Real.log ((N : ℝ) + 16) < Real.log (Real.exp (((k + 2 : ℕ) : ℝ) * 1)) :=
            Real.log_lt_log hpos (lt_trans hNR hpow)
        _ = (k : ℝ) + 2 := by rw [Real.log_exp]; push_cast; ring
    have hquad : (k : ℝ) + 2 < Real.exp ((k : ℝ) / 2) := by
      have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ (k : ℝ) / 2 by positivity) 3
      have hsum_eval : (∑ i ∈ Finset.range 3, ((k : ℝ) / 2) ^ i / ↑i.factorial) =
          1 + (k : ℝ) / 2 + ((k : ℝ) / 2) ^ 2 / 2 := by
        simp [Finset.sum_range_succ, Nat.factorial]
      rw [hsum_eval] at hsum
      have hkR : (10 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk10
      nlinarith
    have h1pos : 0 < Real.log ((N : ℝ) + 16) := by
      have : 1 < (N : ℝ) + 16 := by
        have : (1024 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1024
        linarith
      exact Real.log_pos this
    have hlog2 : Real.log (Real.log ((N : ℝ) + 16)) < (k : ℝ) / 2 := by
      calc Real.log (Real.log ((N : ℝ) + 16)) < Real.log (Real.exp ((k : ℝ) / 2)) :=
            Real.log_lt_log h1pos (lt_trans hlog1 hquad)
        _ = (k : ℝ) / 2 := Real.log_exp ((k : ℝ) / 2)
    linarith

lemma mod_eq_lcm_of_cong {q d N p p₀ : ℕ}
    (hpN : p < N) (hp₀N : p₀ < N)
    (hq : p % q = p₀ % q)
    (hd : d ^ 2 ∣ N - p) (hd₀ : d ^ 2 ∣ N - p₀) :
    p % Nat.lcm q (d ^ 2) = p₀ % Nat.lcm q (d ^ 2) := by
  have hqZ : (q : ℤ) ∣ (p : ℤ) - (p₀ : ℤ) := by
    have hmod : (p : ℤ) % (q : ℤ) = (p₀ : ℤ) % (q : ℤ) := by exact_mod_cast hq
    exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod)
  have hdZ : ((d ^ 2 : ℕ) : ℤ) ∣ (p : ℤ) - (p₀ : ℤ) := by
    have h1 : ((d ^ 2 : ℕ) : ℤ) ∣ ((N - p : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hd
    have h2 : ((d ^ 2 : ℕ) : ℤ) ∣ ((N - p₀ : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hd₀
    rw [Nat.cast_sub (le_of_lt hpN)] at h1
    rw [Nat.cast_sub (le_of_lt hp₀N)] at h2
    have hsub := dvd_sub h2 h1
    have heq : ((N : ℤ) - (p₀ : ℤ)) - ((N : ℤ) - (p : ℤ)) = (p : ℤ) - (p₀ : ℤ) := by ring
    rwa [heq] at hsub
  have hlcmZ : ((Nat.lcm q (d ^ 2) : ℕ) : ℤ) ∣ (p : ℤ) - (p₀ : ℤ) :=
    Int.natCast_dvd.mpr (Nat.lcm_dvd (Int.natCast_dvd.mp hqZ) (Int.natCast_dvd.mp hdZ))
  have hmodZ : (p : ℤ) % ((Nat.lcm q (d ^ 2) : ℕ) : ℤ) = (p₀ : ℤ) % ((Nat.lcm q (d ^ 2) : ℕ) : ℤ) :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hlcmZ)
  exact_mod_cast hmodZ

end Red2WitnessStructureAux


open Red2WitnessStructureAux in
theorem Conjectures.Goldbach.Red2WitnessStructureFromDensity : (by
  classical
  exact
    let scale := fun X : ℕ => (((Finset.range X).filter Nat.Prime).card : ℝ) / Real.log (Real.log ((X : ℝ) + 16))
    let pass := fun (X : ℕ) (w : ℕ → ℝ) (mu : Bool) (E : ℝ) =>
      ∀ l u : ℕ, l ≤ u → u ≤ X → ∀ q d : ℕ, 0 < q → 0 < d →
        (q : ℝ) ≤ Real.log ((X : ℝ) + 2) → (d : ℝ) ≤ Real.log ((X : ℝ) + 2) →
        ∀ r : ℕ, r < q → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
          let value := fun n : ℕ => X - n
          let S := (Finset.Ioc l u).filter (fun n => n.Prime ∧ n < X ∧ n % q = r ∧ d^2 ∣ value n)
          |∑ n ∈ S, w n * (let m := value n / d^2
            if mu then (ArithmeticFunction.moebius m : ℝ) * t ^ ArithmeticFunction.cardFactors m
            else (-t) ^ ArithmeticFunction.cardFactors m)| ≤ E
    ∀ (N : ℕ) (b : Bool) (C : ℝ), 4 ≤ N → Even N → 0 < C → 1 ≤ scale N →
      (∀ (M a : ℕ), 1 ≤ M → Nat.Coprime a M →
        (((Finset.range N).filter (fun p => p.Prime ∧ p % M = a % M)).card : ℝ) ≤
          C * (((Finset.range N).filter Nat.Prime).card : ℝ) / (M.totient : ℝ)) →
      ¬ pass N (fun _ => 1) b (scale N) →
      ∃ l u q d r : ℕ,
        l ≤ u ∧ u ≤ N ∧ 0 < q ∧ 0 < d ∧ Odd d ∧
        (q : ℝ) ≤ Real.log ((N : ℝ) + 2) ∧ (d : ℝ) ≤ Real.log ((N : ℝ) + 2) ∧
        r < q ∧
        ((Nat.lcm q (d ^ 2)).totient : ℝ) < C * Real.log (Real.log ((N : ℝ) + 16)) ∧
        (C * Real.log (Real.log ((N : ℝ) + 16)) ≤ 6 → d = 1)) := by
  intro scaleDef passDef N b C hN hEven hC hscale hAP hnotPass
  dsimp only [passDef] at hnotPass
  push Not at hnotPass
  obtain ⟨l, u, hlu, huN, q, d, hq, hd, hqlog, hdlog, r, hr, t, ht0, ht1, hsum⟩ := hnotPass
  set S := (Finset.Ioc l u).filter (fun n => n.Prime ∧ n < N ∧ n % q = r ∧ d ^ 2 ∣ N - n)
  have hsum' : scaleDef N < |∑ n ∈ S, (let m := (N - n) / d ^ 2
      if b then (ArithmeticFunction.moebius m : ℝ) * t ^ ArithmeticFunction.cardFactors m
      else (-t) ^ ArithmeticFunction.cardFactors m)| := by
    simpa [S] using hsum
  have hcard : scaleDef N < (S.card : ℝ) := lt_of_lt_of_le hsum' (sum_le_card S b t ht0 ht1 N d)
  have h2card : 2 ≤ S.card := by
    have h1 : (1 : ℝ) < (S.card : ℝ) := lt_of_le_of_lt hscale hcard
    exact_mod_cast h1
  have hOddD : Odd d := by
    by_contra hnotOdd
    have hEvenD : Even d := by
      rcases Nat.even_or_odd d with h | h
      · exact h
      · exact absurd h hnotOdd
    have hsub2 : S ⊆ {2} := by
      intro n hn
      obtain ⟨-, hprime, hlt, -, hdiv⟩ := Finset.mem_filter.mp hn
      have heven_sq : Even (d ^ 2) := by
        obtain ⟨k, hk⟩ := hEvenD
        exact ⟨2 * k ^ 2, by rw [hk]; ring⟩
      obtain ⟨k, hk⟩ := hdiv
      have heven_sub : Even (N - n) := by
        rw [hk]
        exact heven_sq.mul_right k
      have heven_n : Even n := by
        obtain ⟨a, ha⟩ := hEven
        obtain ⟨m, hm⟩ := heven_sub
        have hle : n ≤ N := Nat.le_of_lt hlt
        exact ⟨a - m, by omega⟩
      have hn2 : n = 2 := by
        rcases hprime.eq_two_or_odd with h | h
        · exact h
        · obtain ⟨a, ha⟩ := heven_n
          omega
      simp [hn2]
    have hle1 : S.card ≤ 1 := by simpa using Finset.card_le_card hsub2
    omega
  set M := Nat.lcm q (d ^ 2)
  have hMpos : 0 < M := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by positivity))
  have hMtot_pos : (0 : ℝ) < (M.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hMpos
  have hexists_coprime : ∃ p₀ ∈ S, Nat.Coprime p₀ M := by
    by_contra hno
    push Not at hno
    set Sq := S.filter (fun p => p ∣ q)
    set Sd := S.filter (fun p => p ∣ d)
    have hSq_card : Sq.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro p₁ hp₁ p₂ hp₂
      rw [Finset.mem_filter] at hp₁ hp₂
      obtain ⟨hp₁S, hp₁q⟩ := hp₁
      obtain ⟨hp₂S, hp₂q⟩ := hp₂
      obtain ⟨-, hp₁pr, -, hp₁r, -⟩ := Finset.mem_filter.mp hp₁S
      obtain ⟨-, hp₂pr, -, hp₂r, -⟩ := Finset.mem_filter.mp hp₂S
      have hp₁le : p₁ ≤ q := Nat.le_of_dvd hq hp₁q
      have hp₂le : p₂ ≤ q := Nat.le_of_dvd hq hp₂q
      rcases lt_or_eq_of_le hp₁le with hp₁lt | rfl
      · have hr_eq : r = p₁ := by rw [← hp₁r, Nat.mod_eq_of_lt hp₁lt]
        have hp₂lt : p₂ < q := by
          rcases lt_or_eq_of_le hp₂le with h | rfl
          · exact h
          · rw [Nat.mod_self] at hp₂r
            have : 0 < p₁ := hp₁pr.pos
            omega
        rw [← hp₂r, Nat.mod_eq_of_lt hp₂lt] at hr_eq
        exact hr_eq.symm
      · rw [Nat.mod_self] at hp₁r
        rcases lt_or_eq_of_le hp₂le with hp₂lt | hp₂eq
        · rw [Nat.mod_eq_of_lt hp₂lt] at hp₂r
          have : 0 < p₂ := hp₂pr.pos
          omega
        · exact hp₂eq.symm
    have hSd_card : Sd.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro p₁ hp₁ p₂ hp₂
      rw [Finset.mem_filter] at hp₁ hp₂
      obtain ⟨hp₁S, hp₁d⟩ := hp₁
      obtain ⟨hp₂S, hp₂d⟩ := hp₂
      obtain ⟨-, hp₁pr, hp₁N, -, hp₁div⟩ := Finset.mem_filter.mp hp₁S
      obtain ⟨-, hp₂pr, hp₂N, -, hp₂div⟩ := Finset.mem_filter.mp hp₂S
      have hp₁lt_d2 : p₁ < d ^ 2 := by
        have h1 : p₁ ≤ d := Nat.le_of_dvd hd hp₁d
        have h2 : 2 ≤ p₁ := hp₁pr.two_le
        nlinarith
      have hp₂lt_d2 : p₂ < d ^ 2 := by
        have h1 : p₂ ≤ d := Nat.le_of_dvd hd hp₂d
        have h2 : 2 ≤ p₂ := hp₂pr.two_le
        nlinarith
      have hmod1 : p₁ % d ^ 2 = N % d ^ 2 := by
        have hdZ : ((d ^ 2 : ℕ) : ℤ) ∣ (N : ℤ) - (p₁ : ℤ) := by
          have h := Int.natCast_dvd_natCast.mpr hp₁div
          rwa [Nat.cast_sub (le_of_lt hp₁N)] at h
        have hm := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdZ)
        exact_mod_cast hm.symm
      have hmod2 : p₂ % d ^ 2 = N % d ^ 2 := by
        have hdZ : ((d ^ 2 : ℕ) : ℤ) ∣ (N : ℤ) - (p₂ : ℤ) := by
          have h := Int.natCast_dvd_natCast.mpr hp₂div
          rwa [Nat.cast_sub (le_of_lt hp₂N)] at h
        have hm := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdZ)
        exact_mod_cast hm.symm
      rw [Nat.mod_eq_of_lt hp₁lt_d2] at hmod1
      rw [Nat.mod_eq_of_lt hp₂lt_d2] at hmod2
      omega
    have hS_sub : S ⊆ Sq ∪ Sd := by
      intro p hp
      obtain ⟨-, hpPr, -, -, -⟩ := Finset.mem_filter.mp hp
      have hdvdM : p ∣ M := by
        by_contra hndvd
        exact hno p hp ((hpPr.coprime_iff_not_dvd).mpr hndvd)
      have hdvd_mul : p ∣ q * d ^ 2 := dvd_trans hdvdM (Nat.lcm_dvd_mul q (d ^ 2))
      rw [Finset.mem_union]
      rcases hpPr.dvd_mul.mp hdvd_mul with hpq | hpd2
      · exact Or.inl (Finset.mem_filter.mpr ⟨hp, hpq⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hp, hpPr.dvd_of_dvd_pow hpd2⟩)
    have hS_le2 : S.card ≤ 2 := by
      calc S.card ≤ (Sq ∪ Sd).card := Finset.card_le_card hS_sub
        _ ≤ Sq.card + Sd.card := Finset.card_union_le Sq Sd
        _ ≤ 1 + 1 := Nat.add_le_add hSq_card hSd_card
        _ = 2 := rfl
    by_cases hd1 : d = 1
    · have hSd_empty : Sd = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        rw [Finset.mem_filter] at hp
        obtain ⟨hpS, hpd⟩ := hp
        obtain ⟨-, hpPr, -, -, -⟩ := Finset.mem_filter.mp hpS
        rw [hd1] at hpd
        exact hpPr.ne_one (Nat.dvd_one.mp hpd)
      have hS_le1 : S.card ≤ 1 := by
        calc S.card ≤ (Sq ∪ Sd).card := Finset.card_le_card hS_sub
          _ ≤ Sq.card + Sd.card := Finset.card_union_le Sq Sd
          _ = Sq.card + 0 := by rw [hSd_empty, Finset.card_empty]
          _ ≤ 1 := hSq_card
      omega
    · have hd3 : 3 ≤ d := by
        obtain ⟨k, hk⟩ := hOddD
        omega
      have hN20 : 20 ≤ N := by
        have h3log : (3 : ℝ) ≤ Real.log ((N : ℝ) + 2) := by
          have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
          linarith
        have hexp3 : Real.exp 3 ≤ (N : ℝ) + 2 := by
          calc Real.exp 3 ≤ Real.exp (Real.log ((N : ℝ) + 2)) := Real.exp_le_exp.mpr h3log
            _ = (N : ℝ) + 2 := Real.exp_log (by positivity)
        have h20 : (20 : ℝ) < Real.exp 3 := by
          have hgt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
          have hpow : (2.7182818283 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := by gcongr
          have hnum : (20 : ℝ) < (2.7182818283 : ℝ) ^ 3 := by norm_num
          rw [← Real.exp_nat_mul] at hpow
          norm_num at hpow
          linarith
        have hN18 : (18 : ℝ) < (N : ℝ) := by linarith
        have hN19 : 19 ≤ N := by
          by_contra hlt
          have : (N : ℝ) ≤ 18 := by exact_mod_cast (by omega : N ≤ 18)
          linarith
        obtain ⟨m, hm⟩ := hEven
        omega
      have h2lt : (2 : ℝ) < scaleDef N := two_lt_scale_of_twenty_le hN20
      have h3card : 3 ≤ S.card := by
        have : (2 : ℝ) < (S.card : ℝ) := lt_trans h2lt hcard
        exact_mod_cast this
      omega
  obtain ⟨p₀, hp₀S, hp₀Cop⟩ := hexists_coprime
  have hp₀_mem := Finset.mem_filter.mp hp₀S
  have hS_sub_AP : S ⊆ (Finset.range N).filter (fun p => p.Prime ∧ p % M = p₀ % M) := by
    intro p hpS
    have hp_mem := Finset.mem_filter.mp hpS
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨hp_mem.2.2.1, hp_mem.2.1, ?_⟩
    exact mod_eq_lcm_of_cong hp_mem.2.2.1 hp₀_mem.2.2.1 (hp_mem.2.2.2.1.trans hp₀_mem.2.2.2.1.symm)
      hp_mem.2.2.2.2 hp₀_mem.2.2.2.2
  have hS_le_AP : (S.card : ℝ) ≤ C * (((Finset.range N).filter Nat.Prime).card : ℝ) / (M.totient : ℝ) := by
    have hcard_mono : (S.card : ℝ) ≤ (((Finset.range N).filter (fun p => p.Prime ∧ p % M = p₀ % M)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hS_sub_AP
    exact le_trans hcard_mono (hAP M p₀ hMpos hp₀Cop)
  have hLpos : 0 < Real.log (Real.log ((N : ℝ) + 16)) := log_log_add_sixteen_pos hN
  have hpi_pos : (0 : ℝ) < (((Finset.range N).filter Nat.Prime).card : ℝ) := by
    have h1 : Real.log (Real.log ((N : ℝ) + 16)) ≤ (((Finset.range N).filter Nat.Prime).card : ℝ) := by
      have h := hscale
      dsimp only [scaleDef] at h
      rwa [one_le_div hLpos] at h
    exact lt_of_lt_of_le hLpos h1
  have htot_lt : (M.totient : ℝ) < C * Real.log (Real.log ((N : ℝ) + 16)) := by
    have hchain : (((Finset.range N).filter Nat.Prime).card : ℝ) / Real.log (Real.log ((N : ℝ) + 16)) <
        C * (((Finset.range N).filter Nat.Prime).card : ℝ) / (M.totient : ℝ) :=
      lt_of_lt_of_le hcard hS_le_AP
    rw [div_lt_div_iff₀ hLpos hMtot_pos] at hchain
    have hchain' : (((Finset.range N).filter Nat.Prime).card : ℝ) * (M.totient : ℝ) <
        (((Finset.range N).filter Nat.Prime).card : ℝ) * (C * Real.log (Real.log ((N : ℝ) + 16))) := by
      linarith
    exact lt_of_mul_lt_mul_left hchain' (le_of_lt hpi_pos)
  refine ⟨l, u, q, d, r, hlu, huN, hq, hd, hOddD, hqlog, hdlog, hr, htot_lt, ?_⟩
  intro hCL6
  have htot_lt6 : M.totient < 6 := by
    have : (M.totient : ℝ) < 6 := lt_of_lt_of_le htot_lt hCL6
    exact_mod_cast this
  by_contra hd_ne1
  set p := d.minFac
  have hpPr : p.Prime := Nat.minFac_prime hd_ne1
  have hpd : p ∣ d := Nat.minFac_dvd d
  have hp3 : 3 ≤ p := by
    rcases hpPr.eq_two_or_odd with hp2 | hpOdd
    · exfalso
      have h2d : 2 ∣ d := hp2 ▸ hpd
      obtain ⟨k, hk⟩ := hOddD
      omega
    · have := hpPr.two_le
      omega
  have hp2_dvd_M : p ^ 2 ∣ M := dvd_trans (pow_dvd_pow_of_dvd hpd 2) (Nat.dvd_lcm_right q (d ^ 2))
  have htot_dvd : (p ^ 2).totient ∣ M.totient := Nat.totient_dvd_of_dvd hp2_dvd_M
  have htot_le : (p ^ 2).totient ≤ M.totient := Nat.le_of_dvd (Nat.totient_pos.mpr hMpos) htot_dvd
  have htot_p2 : (p ^ 2).totient = p * (p - 1) := by
    rw [Nat.totient_prime_pow hpPr (by norm_num)]
    simp
  have h6le : 6 ≤ p * (p - 1) := by
    have : 2 ≤ p - 1 := by omega
    exact le_trans (by norm_num) (Nat.mul_le_mul hp3 this)
  omega
