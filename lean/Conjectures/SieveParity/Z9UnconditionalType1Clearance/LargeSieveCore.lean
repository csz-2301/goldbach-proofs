import Mathlib
import Conjectures.Goldbach.SharpMultiplicativeLargeSieve
import Conjectures.SieveParity.Z9UnconditionalType1Clearance.DivisorMoments
import Conjectures.SieveParity.Z9UnconditionalType1Clearance.Stratification

/-!
Large-conductor (`q > Q0`) L2 clearance for `Z9UnconditionalType1Clearance`
via Mobius coprimality expansion, exact `(a, b, d, e, q, w)` reindexing,
dyadic conductor blocks, and two applications of `SharpMultiplicativeLargeSieve`.
-/

namespace Z9LargeSieveCore

open Complex Real Z9DivisorMoments Z9OmittedEulerSW Z9Stratification
open scoped BigOperators

lemma moebius_coprime_indicator (x u : ℕ) (hu : 1 ≤ u) :
    (if Nat.Coprime x u then (1 : ℂ) else 0) =
      ∑ d ∈ u.divisors, if d ∣ x then (ArithmeticFunction.moebius d : ℂ) else 0 := by
  have hu0 : u ≠ 0 := by omega
  have hg0 : Nat.gcd x u ≠ 0 := by
    intro h
    exact hu0 (Nat.eq_zero_of_gcd_eq_zero_right h)
  have hfil : u.divisors.filter (fun d => d ∣ x) = (Nat.gcd x u).divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hdu, _⟩, hdx⟩
      exact ⟨Nat.dvd_gcd hdx hdu, hg0⟩
    · rintro ⟨hdg, _⟩
      exact ⟨⟨dvd_trans hdg (Nat.gcd_dvd_right x u), hu0⟩,
        dvd_trans hdg (Nat.gcd_dvd_left x u)⟩
  rw [← Finset.sum_filter, hfil]
  have hsum_int :
      ∑ d ∈ (Nat.gcd x u).divisors, (ArithmeticFunction.moebius d : ℤ) =
        if Nat.gcd x u = 1 then (1 : ℤ) else 0 := by
    have h := congrArg (fun f : ArithmeticFunction ℤ => f (Nat.gcd x u))
      ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.one_apply, ArithmeticFunction.mul_apply] at h
    rw [← h]
    rw [Nat.sum_divisorsAntidiagonal
      (f := fun d e => ArithmeticFunction.moebius d * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) e)]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_dvd : d ∣ Nat.gcd x u := (Nat.mem_divisors.mp hd).1
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd (Nat.pos_of_ne_zero hg0)
    have hq_ne : Nat.gcd x u / d ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hg0) hd_dvd) hd_pos).ne'
    simp [ArithmeticFunction.zeta_apply, hq_ne]
  have hcast :
      (∑ d ∈ (Nat.gcd x u).divisors, (ArithmeticFunction.moebius d : ℂ)) =
        ((∑ d ∈ (Nat.gcd x u).divisors, (ArithmeticFunction.moebius d : ℤ) : ℤ) : ℂ) := by
    push_cast; rfl
  rw [hcast, hsum_int]
  by_cases hcop : Nat.Coprime x u
  · rw [if_pos hcop, if_pos hcop.gcd_eq_one]; simp
  · have hne : Nat.gcd x u ≠ 1 := fun h => hcop (Nat.coprime_iff_gcd_eq_one.mpr h)
    rw [if_neg hcop, if_neg hne]; simp

lemma coprime_mul_char_eq {q : ℕ} [NeZero q] (u x : ℕ) (χ : DirichletCharacter ℂ q) :
    (if Nat.Coprime x (q * u) then χ (x : ZMod q) else 0) =
      (if Nat.Coprime x u then (1 : ℂ) else 0) * χ (x : ZMod q) := by
  by_cases hq : Nat.Coprime x q
  · by_cases hu : Nat.Coprime x u
    · rw [if_pos (Nat.coprime_mul_iff_right.mpr ⟨hq, hu⟩), if_pos hu, one_mul]
    · rw [if_neg (fun h => hu (Nat.coprime_mul_iff_right.mp h).2), if_neg hu, zero_mul]
  · have hχ0 : χ (x : ZMod q) = 0 :=
      χ.map_nonunit (fun hu => hq ((ZMod.isUnit_iff_coprime x q).mp hu))
    rw [if_neg (fun h => hq (Nat.coprime_mul_iff_right.mp h).1), hχ0, mul_zero]

lemma primSet_eq_classical_filter (q : ℕ) [NeZero q] :
    primSet q =
      (letI := Classical.propDecidable
       (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive)) := by
  ext χ
  rw [mem_primSet]
  simp

lemma sharp_large_sieve_Ioc (A B Q : ℕ) (hAB : A ≤ B) (a : ℕ → ℂ) :
    ∑ q ∈ Finset.Icc 1 Q,
      (if hq0 : q = 0 then (0 : ℝ) else
        letI : NeZero q := ⟨hq0⟩
        ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ χ ∈ primSet q, ‖∑ n ∈ Finset.Ioc A B, a n * χ (n : ZMod q)‖ ^ 2) ≤
      (((B - A : ℕ) : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Ioc A B, ‖a n‖ ^ 2 := by
  have hIoc : Finset.Ioc A B = Finset.Ico (A + 1) ((A + 1) + (B - A)) := by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
  have hls := Conjectures.Goldbach.SharpMultiplicativeLargeSieve (A + 1) (B - A) Q a
  rw [← hIoc] at hls
  refine (le_of_eq ?_).trans hls
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq0 : q ≠ 0 := by have := (Finset.mem_Icc.mp hq).1; omega
  rw [dif_neg hq0]
  let : NeZero q := ⟨hq0⟩
  congr 1

noncomputable def v_sub (I_lo : Finset ℕ) (v : ℕ → ℂ) (b d j : ℕ) : ℂ :=
  if (b * d) * j ∈ I_lo then v ((b * d) * j) else 0

noncomputable def g_sub (a b e k : ℕ) : ℂ :=
  if Nat.Coprime (e * k) b then (ArithmeticFunction.moebius (a * e * k) : ℂ) else 0

noncomputable def S_m_sum (I_lo : Finset ℕ) (M : ℕ) (v : ℕ → ℂ)
    (b d q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ j ∈ Finset.Ioc (M / (b * d)) ((2 * M) / (b * d)),
    v_sub I_lo v b d j * χ (j : ZMod q)

noncomputable def S_n_sum (L a b e q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ k ∈ Finset.Ioc (L / (a * e)) ((2 * L) / (a * e)),
    g_sub a b e k * χ (k : ZMod q)

noncomputable def W_coeff (D N a b d e q : ℕ) [NeZero q] (c : ℕ → ℝ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  let L₀ := Nat.lcm d e
  χ ((N / (a * b) : ℕ) : ZMod q)⁻¹ * χ (d : ZMod q) * χ (e : ZMod q) *
    (ArithmeticFunction.moebius d : ℂ) * (ArithmeticFunction.moebius e : ℂ) *
    ∑ w ∈ Finset.Icc 1 (D / (a * b * L₀ * q)),
      if Nat.Coprime (q * L₀ * w) (N / (a * b)) then
        (c (a * b * q * L₀ * w) : ℂ) / (Nat.totient (q * L₀ * w) : ℂ)
      else 0

lemma sum_m_div_eq_sub {M b d q : ℕ} [NeZero q] (hb : 1 ≤ b) (hd : 1 ≤ d)
    (I_lo : Finset ℕ) (hI_sub : I_lo ⊆ Finset.Ioc M (2 * M)) (v : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) :
    ∑ m ∈ I_lo,
        (if b ∣ m ∧ d ∣ (m / b) then v m * χ ((m / b : ℕ) : ZMod q) else 0) =
      χ (d : ZMod q) * S_m_sum I_lo M v b d q χ := by
  have hbd_pos : 1 ≤ b * d := Nat.mul_pos hb hd
  unfold S_m_sum
  rw [Finset.mul_sum, ← Finset.sum_filter]
  have hsub_eq :
      ∑ j ∈ Finset.Ioc (M / (b * d)) ((2 * M) / (b * d)),
          χ (d : ZMod q) * (v_sub I_lo v b d j * χ (j : ZMod q)) =
        ∑ j ∈ (Finset.Ioc (M / (b * d)) ((2 * M) / (b * d))).filter (fun j => (b * d) * j ∈ I_lo),
          χ (d : ZMod q) * (v ((b * d) * j) * χ (j : ZMod q)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold v_sub
    split_ifs <;> ring
  rw [hsub_eq]
  refine Finset.sum_bij (fun m _ => m / (b * d)) ?_ ?_ ?_ ?_
  · intro m hm
    have hm_f := Finset.mem_filter.mp hm
    have hm_I := Finset.mem_Ioc.mp (hI_sub hm_f.1)
    have hbd_dvd : b * d ∣ m := by
      rcases hm_f.2.1 with ⟨k, rfl⟩
      rw [Nat.mul_div_cancel_left k hb] at hm_f
      rcases hm_f.2.2 with ⟨j, rfl⟩
      exact ⟨j, by ring⟩
    rw [Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · by_contra hle
      push Not at hle
      have h1 : (M / (b * d)) * (b * d) ≤ M := Nat.div_mul_le_self M (b * d)
      have h2 : (m / (b * d)) * (b * d) = m := Nat.div_mul_cancel hbd_dvd
      have h3 : (m / (b * d)) * (b * d) ≤ (M / (b * d)) * (b * d) := Nat.mul_le_mul_right _ hle
      omega
    · exact Nat.div_le_div_right hm_I.2
    · rw [Nat.mul_div_cancel' hbd_dvd]; exact hm_f.1
  · intro m₁ hm₁ m₂ hm₂ heq
    have hm₁_f := Finset.mem_filter.mp hm₁
    have hm₂_f := Finset.mem_filter.mp hm₂
    have h1 : b * d ∣ m₁ := by
      rcases hm₁_f.2.1 with ⟨k, rfl⟩; rw [Nat.mul_div_cancel_left k hb] at hm₁_f
      rcases hm₁_f.2.2 with ⟨j, rfl⟩; exact ⟨j, by ring⟩
    have h2 : b * d ∣ m₂ := by
      rcases hm₂_f.2.1 with ⟨k, rfl⟩; rw [Nat.mul_div_cancel_left k hb] at hm₂_f
      rcases hm₂_f.2.2 with ⟨j, rfl⟩; exact ⟨j, by ring⟩
    rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
  · intro j hj
    have hj_f := Finset.mem_filter.mp hj
    refine ⟨(b * d) * j, ?_, Nat.mul_div_cancel_left j hbd_pos⟩
    rw [Finset.mem_filter]
    refine ⟨hj_f.2, ⟨d * j, by ring⟩, ?_⟩
    rw [show (b * d) * j = b * (d * j) by ring, Nat.mul_div_cancel_left (d * j) hb]
    exact dvd_mul_right d j
  · intro m hm
    have hm_f := Finset.mem_filter.mp hm
    have hbd_dvd : b * d ∣ m := by
      rcases hm_f.2.1 with ⟨k, rfl⟩; rw [Nat.mul_div_cancel_left k hb] at hm_f
      rcases hm_f.2.2 with ⟨j, rfl⟩; exact ⟨j, by ring⟩
    have hmb : m / b = d * (m / (b * d)) := by
      rw [← Nat.div_div_eq_div_mul]
      exact (Nat.mul_div_cancel' hm_f.2.2).symm
    rw [Nat.mul_div_cancel' hbd_dvd, hmb, Nat.cast_mul, map_mul]
    ring

lemma sum_n_div_eq_sub {L a b e q : ℕ} [NeZero q] (ha : 1 ≤ a) (he : 1 ≤ e)
    (χ : DirichletCharacter ℂ q) :
    ∑ n ∈ Finset.Ioc L (2 * L),
        (if a ∣ n ∧ Nat.Coprime (n / a) b ∧ e ∣ (n / a) then
          (ArithmeticFunction.moebius n : ℂ) * χ ((n / a : ℕ) : ZMod q)
         else 0) =
      χ (e : ZMod q) * S_n_sum L a b e q χ := by
  have hae_pos : 1 ≤ a * e := Nat.mul_pos ha he
  unfold S_n_sum
  rw [Finset.mul_sum, ← Finset.sum_filter]
  have hsub_eq :
      ∑ k ∈ Finset.Ioc (L / (a * e)) ((2 * L) / (a * e)),
          χ (e : ZMod q) * (g_sub a b e k * χ (k : ZMod q)) =
        ∑ k ∈ (Finset.Ioc (L / (a * e)) ((2 * L) / (a * e))).filter (fun k => Nat.Coprime (e * k) b),
          χ (e : ZMod q) * ((ArithmeticFunction.moebius (a * e * k) : ℂ) * χ (k : ZMod q)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold g_sub
    split_ifs <;> ring
  rw [hsub_eq]
  refine Finset.sum_bij (fun n _ => n / (a * e)) ?_ ?_ ?_ ?_
  · intro n hn
    have hn_f := Finset.mem_filter.mp hn
    have hn_I := Finset.mem_Ioc.mp hn_f.1
    have hae_dvd : a * e ∣ n := by
      rcases hn_f.2.1 with ⟨k, rfl⟩
      rw [Nat.mul_div_cancel_left k ha] at hn_f
      rcases hn_f.2.2.2 with ⟨j, rfl⟩
      exact ⟨j, by ring⟩
    have hna : n / a = e * (n / (a * e)) := by
      rw [← Nat.div_div_eq_div_mul]
      exact (Nat.mul_div_cancel' hn_f.2.2.2).symm
    rw [Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨?_, Nat.div_le_div_right hn_I.2⟩, ?_⟩
    · by_contra hle
      push Not at hle
      have h1 : (L / (a * e)) * (a * e) ≤ L := Nat.div_mul_le_self L (a * e)
      have h2 : (n / (a * e)) * (a * e) = n := Nat.div_mul_cancel hae_dvd
      have h3 : (n / (a * e)) * (a * e) ≤ (L / (a * e)) * (a * e) := Nat.mul_le_mul_right _ hle
      omega
    · rw [← hna]; exact hn_f.2.2.1
  · intro n₁ hn₁ n₂ hn₂ heq
    have hn₁_f := Finset.mem_filter.mp hn₁
    have hn₂_f := Finset.mem_filter.mp hn₂
    have h1 : a * e ∣ n₁ := by
      rcases hn₁_f.2.1 with ⟨k, rfl⟩; rw [Nat.mul_div_cancel_left k ha] at hn₁_f
      rcases hn₁_f.2.2.2 with ⟨j, rfl⟩; exact ⟨j, by ring⟩
    have h2 : a * e ∣ n₂ := by
      rcases hn₂_f.2.1 with ⟨k, rfl⟩; rw [Nat.mul_div_cancel_left k ha] at hn₂_f
      rcases hn₂_f.2.2.2 with ⟨j, rfl⟩; exact ⟨j, by ring⟩
    rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
  · intro k hk
    have hk_f := Finset.mem_filter.mp hk
    have hk_I := Finset.mem_Ioc.mp hk_f.1
    refine ⟨a * e * k, ?_, Nat.mul_div_cancel_left k hae_pos⟩
    rw [Finset.mem_filter, Finset.mem_Ioc]
    have hlo : L < a * e * k := by
      have hlt : L / (a * e) + 1 ≤ k := hk_I.1
      have h1 : L < (L / (a * e) + 1) * (a * e) := by
        have := Nat.lt_div_mul_add hae_pos (a := L)
        nlinarith
      have h2 : (L / (a * e) + 1) * (a * e) ≤ k * (a * e) := Nat.mul_le_mul_right _ hlt
      linarith [show a * e * k = k * (a * e) by ring]
    have hhi : a * e * k ≤ 2 * L := by
      have h1 : k * (a * e) ≤ ((2 * L) / (a * e)) * (a * e) := Nat.mul_le_mul_right _ hk_I.2
      have h2 : ((2 * L) / (a * e)) * (a * e) ≤ 2 * L := Nat.div_mul_le_self (2 * L) (a * e)
      linarith [show a * e * k = k * (a * e) by ring]
    refine ⟨⟨hlo, hhi⟩, ⟨e * k, by ring⟩, ?_, ?_⟩
    · rw [show a * e * k = a * (e * k) by ring, Nat.mul_div_cancel_left (e * k) ha]
      exact hk_f.2
    · rw [show a * e * k = a * (e * k) by ring, Nat.mul_div_cancel_left (e * k) ha]
      exact dvd_mul_right e k
  · intro n hn
    have hn_f := Finset.mem_filter.mp hn
    have hae_dvd : a * e ∣ n := by
      rcases hn_f.2.1 with ⟨k, rfl⟩; rw [Nat.mul_div_cancel_left k ha] at hn_f
      rcases hn_f.2.2.2 with ⟨j, rfl⟩; exact ⟨j, by ring⟩
    have hna : n / a = e * (n / (a * e)) := by
      rw [← Nat.div_div_eq_div_mul]
      exact (Nat.mul_div_cancel' hn_f.2.2.2).symm
    rw [Nat.mul_div_cancel' hae_dvd, hna, Nat.cast_mul, map_mul]
    ring

/-- Pure `ℕ`-arithmetic reindexing bijection from `(r, a, q, d, e)` to `(a, b, d, e, q, w)`. -/
lemma sum_raqde_eq_abdeqw (D N Q₀ : ℕ) (hN1 : 1 ≤ N)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) :
    (∑ r ∈ Finset.Icc 1 D, ∑ a ∈ (Nat.gcd r N).divisors,
      ∑ q ∈ (r / Nat.gcd r N).divisors.filter (fun q => ¬ q ≤ Q₀),
        ∑ d ∈ ((r / Nat.gcd r N) / q).divisors,
          ∑ e ∈ ((r / Nat.gcd r N) / q).divisors,
            F a (Nat.gcd r N / a) d e q r) =
    ∑ a ∈ N.divisors.filter (· ≤ D),
      ∑ b ∈ (N / a).divisors.filter (· ≤ D),
        ∑ d ∈ Finset.Icc 1 D,
          ∑ e ∈ Finset.Icc 1 D,
            ∑ q ∈ Finset.Ioc Q₀ (D / (a * b * Nat.lcm d e)),
              ∑ w ∈ Finset.Icc 1 (D / (a * b * Nat.lcm d e * q)),
                if Nat.Coprime (q * Nat.lcm d e * w) (N / (a * b)) then
                  F a b d e q (a * b * q * Nat.lcm d e * w)
                else 0 := by
  let Dom := (Finset.Icc 1 D).sigma (fun r =>
    (Nat.gcd r N).divisors.sigma (fun _ =>
      ((r / Nat.gcd r N).divisors.filter (fun q => ¬ q ≤ Q₀)).sigma (fun q =>
        ((r / Nat.gcd r N) / q).divisors.sigma (fun _ =>
          ((r / Nat.gcd r N) / q).divisors))))
  let Cod := (N.divisors.filter (· ≤ D)).sigma (fun a =>
    ((N / a).divisors.filter (· ≤ D)).sigma (fun b =>
      (Finset.Icc 1 D).sigma (fun d =>
        (Finset.Icc 1 D).sigma (fun e =>
          (Finset.Ioc Q₀ (D / (a * b * Nat.lcm d e))).sigma (fun q =>
            (Finset.Icc 1 (D / (a * b * Nat.lcm d e * q))).filter
              (fun w => Nat.Coprime (q * Nat.lcm d e * w) (N / (a * b))))))))
  have hDom :
      (∑ r ∈ Finset.Icc 1 D, ∑ a ∈ (Nat.gcd r N).divisors,
        ∑ q ∈ (r / Nat.gcd r N).divisors.filter (fun q => ¬ q ≤ Q₀),
          ∑ d ∈ ((r / Nat.gcd r N) / q).divisors,
            ∑ e ∈ ((r / Nat.gcd r N) / q).divisors,
              F a (Nat.gcd r N / a) d e q r) =
      ∑ x ∈ Dom, F x.2.1 (Nat.gcd x.1 N / x.2.1) x.2.2.2.1 x.2.2.2.2 x.2.2.1 x.1 := by
    symm; dsimp [Dom]
    rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_sigma]
  have hCod :
      (∑ a ∈ N.divisors.filter (· ≤ D),
        ∑ b ∈ (N / a).divisors.filter (· ≤ D),
          ∑ d ∈ Finset.Icc 1 D,
            ∑ e ∈ Finset.Icc 1 D,
              ∑ q ∈ Finset.Ioc Q₀ (D / (a * b * Nat.lcm d e)),
                ∑ w ∈ Finset.Icc 1 (D / (a * b * Nat.lcm d e * q)),
                  if Nat.Coprime (q * Nat.lcm d e * w) (N / (a * b)) then
                    F a b d e q (a * b * q * Nat.lcm d e * w)
                  else 0) =
      ∑ y ∈ Cod, F y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1
        (y.1 * y.2.1 * y.2.2.2.2.1 * Nat.lcm y.2.2.1 y.2.2.2.1 * y.2.2.2.2.2) := by
    symm; dsimp [Cod]
    rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_filter]
  rw [hDom, hCod]
  let fwd : (Σ _r : ℕ, Σ _a : ℕ, Σ _q : ℕ, Σ _d : ℕ, ℕ) →
      (Σ _a : ℕ, Σ _b : ℕ, Σ _d : ℕ, Σ _e : ℕ, Σ _q : ℕ, ℕ) :=
    fun x => ⟨x.2.1, Nat.gcd x.1 N / x.2.1, x.2.2.2.1, x.2.2.2.2, x.2.2.1,
      ((x.1 / Nat.gcd x.1 N) / x.2.2.1) / Nat.lcm x.2.2.2.1 x.2.2.2.2⟩
  let bwd : (Σ _a : ℕ, Σ _b : ℕ, Σ _d : ℕ, Σ _e : ℕ, Σ _q : ℕ, ℕ) →
      (Σ _r : ℕ, Σ _a : ℕ, Σ _q : ℕ, Σ _d : ℕ, ℕ) :=
    fun y => ⟨y.1 * y.2.1 * y.2.2.2.2.1 * Nat.lcm y.2.2.1 y.2.2.2.1 * y.2.2.2.2.2,
      y.1, y.2.2.2.2.1, y.2.2.1, y.2.2.2.1⟩
  refine Finset.sum_nbij' (fun x => fwd x) (fun y => bwd y) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rcases x with ⟨r, a, q, d, e⟩
    dsimp [Dom] at hx
    rcases Finset.mem_sigma.mp hx with ⟨hr, hx1⟩
    rcases Finset.mem_sigma.mp hx1 with ⟨ha, hx2⟩
    rcases Finset.mem_sigma.mp hx2 with ⟨hq, hx3⟩
    rcases Finset.mem_sigma.mp hx3 with ⟨hd, he⟩
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hrD : r ≤ D := (Finset.mem_Icc.mp hr).2
    set t := Nat.gcd r N
    set r' := r / t
    have ht_pos : 1 ≤ t := Nat.gcd_pos_of_pos_left N hr1
    have hr'_pos : 1 ≤ r' := Nat.div_pos (Nat.le_of_dvd hr1 (Nat.gcd_dvd_left r N)) ht_pos
    have ha_dvd : a ∣ t := (Nat.mem_divisors.mp ha).1
    have ha_pos : 1 ≤ a := Nat.pos_of_dvd_of_pos ha_dvd ht_pos
    have hq_f := Finset.mem_filter.mp hq
    have hq_dvd : q ∣ r' := (Nat.mem_divisors.mp hq_f.1).1
    have hq_pos : 1 ≤ q := Nat.pos_of_dvd_of_pos hq_dvd hr'_pos
    have hu_pos : 1 ≤ r' / q := Nat.div_pos (Nat.le_of_dvd hr'_pos hq_dvd) hq_pos
    have hd_dvd : d ∣ r' / q := (Nat.mem_divisors.mp hd).1
    have he_dvd : e ∣ r' / q := (Nat.mem_divisors.mp he).1
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd hu_pos
    have he_pos : 1 ≤ e := Nat.pos_of_dvd_of_pos he_dvd hu_pos
    have hL_dvd : Nat.lcm d e ∣ r' / q := Nat.lcm_dvd hd_dvd he_dvd
    have hL_pos : 1 ≤ Nat.lcm d e := Nat.pos_of_dvd_of_pos hL_dvd hu_pos
    set b := t / a
    set w := (r' / q) / Nat.lcm d e
    have hb_pos : 1 ≤ b := Nat.div_pos (Nat.le_of_dvd ht_pos ha_dvd) ha_pos
    have hw_pos : 1 ≤ w := Nat.div_pos (Nat.le_of_dvd hu_pos hL_dvd) hL_pos
    have hab_eq : a * b = t := Nat.mul_div_cancel' ha_dvd
    have hqLw_eq : q * Nat.lcm d e * w = r' := by
      rw [mul_assoc, Nat.mul_div_cancel' hL_dvd, Nat.mul_div_cancel' hq_dvd]
    have hprod_eq : a * b * Nat.lcm d e * q * w = r := by
      calc a * b * Nat.lcm d e * q * w
          = (a * b) * (q * Nat.lcm d e * w) := by ring
        _ = t * r' := by rw [hab_eq, hqLw_eq]
        _ = r := Nat.mul_div_cancel' (Nat.gcd_dvd_left r N)
    have ha_le_D : a ≤ D := (Nat.le_of_dvd hr1 (dvd_trans ha_dvd (Nat.gcd_dvd_left r N))).trans hrD
    have hb_le_D : b ≤ D := (Nat.le_of_dvd hr1 (dvd_trans (Nat.div_dvd_of_dvd ha_dvd) (Nat.gcd_dvd_left r N))).trans hrD
    have hd_le_D : d ≤ D := (Nat.le_of_dvd hu_pos hd_dvd).trans ((Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans hrD))
    have he_le_D : e ≤ D := (Nat.le_of_dvd hu_pos he_dvd).trans ((Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans hrD))
    have hq_le : q ≤ D / (a * b * Nat.lcm d e) := by
      rw [Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.mul_pos ha_pos hb_pos) hL_pos)]
      have h1 : q * (a * b * Nat.lcm d e) ≤ (a * b * Nat.lcm d e * q) * w := by
        rw [show q * (a * b * Nat.lcm d e) = a * b * Nat.lcm d e * q by ring]
        exact Nat.le_mul_of_pos_right _ hw_pos
      linarith [hprod_eq, hrD]
    have hw_le : w ≤ D / (a * b * Nat.lcm d e * q) := by
      rw [Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha_pos hb_pos) hL_pos) hq_pos)]
      linarith [hprod_eq, hrD, show w * (a * b * Nat.lcm d e * q) = a * b * Nat.lcm d e * q * w by ring]
    have ha_dvd_N : a ∣ N := dvd_trans ha_dvd (Nat.gcd_dvd_right r N)
    have hb_dvd_Na : b ∣ N / a := by
      have htN : a * b ∣ N := by rw [hab_eq]; exact Nat.gcd_dvd_right r N
      rcases htN with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have : N = a * (b * k) := by rw [hk]; ring
      rw [this, Nat.mul_div_cancel_left (b * k) ha_pos]
    have hNa_ne : N / a ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hN1 ha_dvd_N) ha_pos).ne'
    have hcop_w : Nat.Coprime (q * Nat.lcm d e * w) (N / (a * b)) := by
      rw [hqLw_eq, hab_eq]
      exact Nat.coprime_div_gcd_div_gcd ht_pos
    dsimp [Cod, fwd]
    refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨ha_dvd_N, by omega⟩, ha_le_D⟩, ?_⟩
    refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hb_dvd_Na, hNa_ne⟩, hb_le_D⟩, ?_⟩
    refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le_D⟩, ?_⟩
    refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨he_pos, he_le_D⟩, ?_⟩
    refine Finset.mem_sigma.mpr ⟨Finset.mem_Ioc.mpr ⟨lt_of_not_ge hq_f.2, hq_le⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hw_pos, hw_le⟩, hcop_w⟩
  · intro y hy
    rcases y with ⟨a, b, d, e, q, w⟩
    dsimp [Cod] at hy
    rcases Finset.mem_sigma.mp hy with ⟨ha, hy1⟩
    rcases Finset.mem_sigma.mp hy1 with ⟨hb, hy2⟩
    rcases Finset.mem_sigma.mp hy2 with ⟨hd, hy3⟩
    rcases Finset.mem_sigma.mp hy3 with ⟨he, hy4⟩
    rcases Finset.mem_sigma.mp hy4 with ⟨hq, hw⟩
    have ha_dvd_N : a ∣ N := (Nat.mem_divisors.mp (Finset.mem_filter.mp ha).1).1
    have ha_pos : 1 ≤ a := Nat.pos_of_dvd_of_pos ha_dvd_N hN1
    have hb_dvd_Na : b ∣ N / a := (Nat.mem_divisors.mp (Finset.mem_filter.mp hb).1).1
    have hNa_pos : 1 ≤ N / a := Nat.div_pos (Nat.le_of_dvd hN1 ha_dvd_N) ha_pos
    have hb_pos : 1 ≤ b := Nat.pos_of_dvd_of_pos hb_dvd_Na hNa_pos
    have hd_pos : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have he_pos : 1 ≤ e := (Finset.mem_Icc.mp he).1
    have hL_pos : 1 ≤ Nat.lcm d e := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
    have hq_gt : Q₀ < q := (Finset.mem_Ioc.mp hq).1
    have hq_pos : 1 ≤ q := by omega
    have hw_f := Finset.mem_filter.mp hw
    have hw_I := Finset.mem_Icc.mp hw_f.1
    have hw_pos : 1 ≤ w := hw_I.1
    have hab_dvd_N : a * b ∣ N := by
      rcases hb_dvd_Na with ⟨k, hk⟩
      exact ⟨k, by rw [← Nat.mul_div_cancel' ha_dvd_N, hk]; ring⟩
    set r := a * b * q * Nat.lcm d e * w
    have hr_pos : 1 ≤ r := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha_pos hb_pos) hq_pos) hL_pos) hw_pos
    have hr_le_D : r ≤ D := by
      have h1 := (Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha_pos hb_pos) hL_pos) hq_pos)).mp hw_I.2
      linarith [show r = w * (a * b * Nat.lcm d e * q) by dsimp [r]; ring]
    have hgcd_eq : Nat.gcd r N = a * b := by
      have hN_eq : N = (a * b) * (N / (a * b)) := (Nat.mul_div_cancel' hab_dvd_N).symm
      have hr_eq : r = (a * b) * (q * Nat.lcm d e * w) := by dsimp [r]; ring
      rw [hr_eq, hN_eq, Nat.gcd_mul_left, hw_f.2.gcd_eq_one, mul_one]
    have hr'_eq : r / Nat.gcd r N = q * Nat.lcm d e * w := by
      rw [hgcd_eq, show r = (a * b) * (q * Nat.lcm d e * w) by dsimp [r]; ring,
        Nat.mul_div_cancel_left _ (Nat.mul_pos ha_pos hb_pos)]
    have hu_eq : (r / Nat.gcd r N) / q = Nat.lcm d e * w := by
      rw [hr'_eq, mul_assoc, Nat.mul_div_cancel_left _ hq_pos]
    dsimp [Dom, bwd]
    refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hr_pos, hr_le_D⟩, ?_⟩
    refine Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨by rw [hgcd_eq]; exact dvd_mul_right a b, by rw [hgcd_eq]; positivity⟩, ?_⟩
    refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨by rw [hr'_eq]; exact ⟨Nat.lcm d e * w, by ring⟩, by rw [hr'_eq]; positivity⟩, not_le.mpr hq_gt⟩, ?_⟩
    refine Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr
      ⟨by rw [hu_eq]; exact dvd_trans (Nat.dvd_lcm_left d e) (dvd_mul_right _ _), by rw [hu_eq]; positivity⟩, ?_⟩
    exact Nat.mem_divisors.mpr
      ⟨by rw [hu_eq]; exact dvd_trans (Nat.dvd_lcm_right d e) (dvd_mul_right _ _), by rw [hu_eq]; positivity⟩
  · intro x hx
    rcases x with ⟨r, a, q, d, e⟩
    dsimp [Dom] at hx
    rcases Finset.mem_sigma.mp hx with ⟨hr, hx1⟩
    rcases Finset.mem_sigma.mp hx1 with ⟨ha, hx2⟩
    rcases Finset.mem_sigma.mp hx2 with ⟨hq, hx3⟩
    rcases Finset.mem_sigma.mp hx3 with ⟨hd, he⟩
    have ha_dvd : a ∣ Nat.gcd r N := (Nat.mem_divisors.mp ha).1
    have hq_dvd : q ∣ r / Nat.gcd r N := (Nat.mem_divisors.mp (Finset.mem_filter.mp hq).1).1
    have hL_dvd : Nat.lcm d e ∣ (r / Nat.gcd r N) / q :=
      Nat.lcm_dvd (Nat.mem_divisors.mp hd).1 (Nat.mem_divisors.mp he).1
    dsimp [fwd, bwd]
    have hr_eq : a * (Nat.gcd r N / a) * q * Nat.lcm d e * (((r / Nat.gcd r N) / q) / Nat.lcm d e) = r := by
      rw [Nat.mul_div_cancel' ha_dvd, mul_assoc (Nat.gcd r N * q),
        Nat.mul_div_cancel' hL_dvd, mul_assoc (Nat.gcd r N),
        Nat.mul_div_cancel' hq_dvd, Nat.mul_div_cancel' (Nat.gcd_dvd_left r N)]
    simp [hr_eq]
  · intro y hy
    rcases y with ⟨a, b, d, e, q, w⟩
    dsimp [Cod] at hy
    rcases Finset.mem_sigma.mp hy with ⟨ha, hy1⟩
    rcases Finset.mem_sigma.mp hy1 with ⟨hb, hy2⟩
    rcases Finset.mem_sigma.mp hy2 with ⟨hd, hy3⟩
    rcases Finset.mem_sigma.mp hy3 with ⟨he, hy4⟩
    rcases Finset.mem_sigma.mp hy4 with ⟨hq, hw⟩
    have ha_dvd_N : a ∣ N := (Nat.mem_divisors.mp (Finset.mem_filter.mp ha).1).1
    have ha_pos : 1 ≤ a := Nat.pos_of_dvd_of_pos ha_dvd_N hN1
    have hb_dvd_Na : b ∣ N / a := (Nat.mem_divisors.mp (Finset.mem_filter.mp hb).1).1
    have hNa_pos : 1 ≤ N / a := Nat.div_pos (Nat.le_of_dvd hN1 ha_dvd_N) ha_pos
    have hb_pos : 1 ≤ b := Nat.pos_of_dvd_of_pos hb_dvd_Na hNa_pos
    have hd_pos : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have he_pos : 1 ≤ e := (Finset.mem_Icc.mp he).1
    have hL_pos : 1 ≤ Nat.lcm d e := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
    have hq_gt : Q₀ < q := (Finset.mem_Ioc.mp hq).1
    have hq_pos : 1 ≤ q := by omega
    have hw_f := Finset.mem_filter.mp hw
    have hab_dvd_N : a * b ∣ N := by
      rcases hb_dvd_Na with ⟨k, hk⟩
      exact ⟨k, by rw [← Nat.mul_div_cancel' ha_dvd_N, hk]; ring⟩
    set r := a * b * q * Nat.lcm d e * w
    have hgcd_eq : Nat.gcd r N = a * b := by
      have hN_eq : N = (a * b) * (N / (a * b)) := (Nat.mul_div_cancel' hab_dvd_N).symm
      have hr_eq : r = (a * b) * (q * Nat.lcm d e * w) := by dsimp [r]; ring
      rw [hr_eq, hN_eq, Nat.gcd_mul_left, hw_f.2.gcd_eq_one, mul_one]
    have hr'_eq : r / Nat.gcd r N = q * Nat.lcm d e * w := by
      rw [hgcd_eq, show r = (a * b) * (q * Nat.lcm d e * w) by dsimp [r]; ring,
        Nat.mul_div_cancel_left _ (Nat.mul_pos ha_pos hb_pos)]
    have hu_eq : (r / Nat.gcd r N) / q = Nat.lcm d e * w := by
      rw [hr'_eq, mul_assoc, Nat.mul_div_cancel_left _ hq_pos]
    dsimp [fwd, bwd]
    have h1 : Nat.gcd r N / a = b := by rw [hgcd_eq, Nat.mul_div_cancel_left b ha_pos]
    have h2 : ((r / Nat.gcd r N) / q) / Nat.lcm d e = w := by
      rw [hu_eq, Nat.mul_div_cancel_left w hL_pos]
    simp [r, h1, h2]
  · intro x hx
    rcases x with ⟨r, a, q, d, e⟩
    dsimp [Dom] at hx
    rcases Finset.mem_sigma.mp hx with ⟨_, hx1⟩
    rcases Finset.mem_sigma.mp hx1 with ⟨ha, hx2⟩
    rcases Finset.mem_sigma.mp hx2 with ⟨hq, hx3⟩
    rcases Finset.mem_sigma.mp hx3 with ⟨hd, he⟩
    have ha_dvd : a ∣ Nat.gcd r N := (Nat.mem_divisors.mp ha).1
    have hq_dvd : q ∣ r / Nat.gcd r N := (Nat.mem_divisors.mp (Finset.mem_filter.mp hq).1).1
    have hL_dvd : Nat.lcm d e ∣ (r / Nat.gcd r N) / q :=
      Nat.lcm_dvd (Nat.mem_divisors.mp hd).1 (Nat.mem_divisors.mp he).1
    dsimp [fwd]
    have hr_eq : a * (Nat.gcd r N / a) * q * Nat.lcm d e * (((r / Nat.gcd r N) / q) / Nat.lcm d e) = r := by
      rw [Nat.mul_div_cancel' ha_dvd, mul_assoc (Nat.gcd r N * q),
        Nat.mul_div_cancel' hL_dvd, mul_assoc (Nat.gcd r N),
        Nat.mul_div_cancel' hq_dvd, Nat.mul_div_cancel' (Nat.gcd_dvd_left r N)]
    rw [hr_eq]

/-- Exact bilinear form expansion of `∑ m ∈ I_lo, v m * H_band (q > Q₀)` into character sums. -/
lemma H_large_bilinear_identity
    (D N M L Q₀ : ℕ) (hN1 : 1 ≤ N) (c : ℕ → ℝ)
    (I_lo : Finset ℕ) (hI_sub : I_lo ⊆ Finset.Ioc M (2 * M)) (v : ℕ → ℂ) :
    ∑ m ∈ I_lo, v m * H_band D N L (fun q => ¬ q ≤ Q₀) c m =
      ∑ a ∈ N.divisors.filter (· ≤ D),
        ∑ b ∈ (N / a).divisors.filter (· ≤ D),
          ∑ d ∈ Finset.Icc 1 D,
            ∑ e ∈ Finset.Icc 1 D,
              ∑ q ∈ Finset.Ioc Q₀ (D / (a * b * Nat.lcm d e)),
                if hq0 : q = 0 then (0 : ℂ) else
                  letI : NeZero q := ⟨hq0⟩
                  ∑ χ ∈ primSet q,
                    W_coeff D N a b d e q c χ *
                      S_m_sum I_lo M v b d q χ *
                      S_n_sum L a b e q χ := by
  let F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ := fun a b d e q r =>
    if hq0 : q = 0 then (0 : ℂ) else
      letI : NeZero q := ⟨hq0⟩
      ((c r : ℂ) / (Nat.totient (r / (a * b)) : ℂ)) *
        ∑ χ ∈ primSet q,
          χ ((N / (a * b) : ℕ) : ZMod q)⁻¹ * χ (d : ZMod q) * χ (e : ZMod q) *
            (ArithmeticFunction.moebius d : ℂ) * (ArithmeticFunction.moebius e : ℂ) *
            S_m_sum I_lo M v b d q χ * S_n_sum L a b e q χ
  -- Step 1: Rewrite LHS into ∑ r, ∑ a, ∑ q, ∑ d, ∑ e, F a (t/a) d e q r
  have hlhs :
      ∑ m ∈ I_lo, v m * H_band D N L (fun q => ¬ q ≤ Q₀) c m =
        ∑ r ∈ Finset.Icc 1 D, ∑ a ∈ (Nat.gcd r N).divisors,
          ∑ q ∈ (r / Nat.gcd r N).divisors.filter (fun q => ¬ q ≤ Q₀),
            ∑ d ∈ ((r / Nat.gcd r N) / q).divisors,
              ∑ e ∈ ((r / Nat.gcd r N) / q).divisors,
                F a (Nat.gcd r N / a) d e q r := by
    unfold H_band
    simp only []
    conv_lhs => arg 2; ext m; rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    set t := Nat.gcd r N
    set r' := r / t
    have ht_pos : 1 ≤ t := Nat.gcd_pos_of_pos_left N hr1
    have hr'_pos : 1 ≤ r' := Nat.div_pos (Nat.le_of_dvd hr1 (Nat.gcd_dvd_left r N)) ht_pos
    have hpull_c :
        ∑ m ∈ I_lo, v m * (((c r : ℂ) / (Nat.totient r' : ℂ)) *
          ∑ a ∈ t.divisors,
            if (t / a) ∣ m then
              ∑ q ∈ r'.divisors.filter (fun q => ¬ q ≤ Q₀),
                if hq0 : q = 0 then 0 else
                  letI : NeZero q := ⟨hq0⟩
                  ∑ χ ∈ primSet q,
                    χ ((N / t : ℕ) : ZMod q)⁻¹ *
                    (if Nat.Coprime (m / (t / a)) r' then χ ((m / (t / a) : ℕ) : ZMod q) else 0) *
                    ∑ n ∈ Finset.Ioc L (2 * L),
                      if a ∣ n ∧ Nat.Coprime (n / a) (t / a) ∧ Nat.Coprime (n / a) r' then
                        (ArithmeticFunction.moebius n : ℂ) * χ ((n / a : ℕ) : ZMod q)
                      else 0
            else 0) =
        ∑ a ∈ t.divisors,
          ((c r : ℂ) / (Nat.totient r' : ℂ)) *
            ∑ q ∈ r'.divisors.filter (fun q => ¬ q ≤ Q₀),
              if hq0 : q = 0 then 0 else
                letI : NeZero q := ⟨hq0⟩
                ∑ χ ∈ primSet q,
                  χ ((N / t : ℕ) : ZMod q)⁻¹ *
                  (∑ m ∈ I_lo, if (t / a) ∣ m ∧ Nat.Coprime (m / (t / a)) r' then
                      v m * χ ((m / (t / a) : ℕ) : ZMod q) else 0) *
                  (∑ n ∈ Finset.Ioc L (2 * L),
                    if a ∣ n ∧ Nat.Coprime (n / a) (t / a) ∧ Nat.Coprime (n / a) r' then
                      (ArithmeticFunction.moebius n : ℂ) * χ ((n / a : ℕ) : ZMod q)
                    else 0) := by
      calc
        _ = ((c r : ℂ) / (Nat.totient r' : ℂ)) *
              ∑ m ∈ I_lo, ∑ a ∈ t.divisors,
                if (t / a) ∣ m then
                  ∑ q ∈ r'.divisors.filter (fun q => ¬ q ≤ Q₀),
                    if hq0 : q = 0 then 0 else
                      letI : NeZero q := ⟨hq0⟩
                      ∑ χ ∈ primSet q,
                        v m * (χ ((N / t : ℕ) : ZMod q)⁻¹ *
                        (if Nat.Coprime (m / (t / a)) r' then χ ((m / (t / a) : ℕ) : ZMod q) else 0) *
                        ∑ n ∈ Finset.Ioc L (2 * L),
                          if a ∣ n ∧ Nat.Coprime (n / a) (t / a) ∧ Nat.Coprime (n / a) r' then
                            (ArithmeticFunction.moebius n : ℂ) * χ ((n / a : ℕ) : ZMod q)
                          else 0)
                else 0 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [← mul_assoc, mul_comm (v m), mul_assoc, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun a _ => ?_
              by_cases hb : (t / a) ∣ m
              · rw [if_pos hb, if_pos hb, Finset.mul_sum]
                refine Finset.sum_congr rfl fun q _ => ?_
                by_cases hq0 : q = 0
                · rw [dif_pos hq0, dif_pos hq0, mul_zero]
                · rw [dif_neg hq0, dif_neg hq0, Finset.mul_sum]
              · rw [if_neg hb, if_neg hb, mul_zero]
        _ = ∑ a ∈ t.divisors, ((c r : ℂ) / (Nat.totient r' : ℂ)) *
              ∑ m ∈ I_lo,
                if (t / a) ∣ m then
                  ∑ q ∈ r'.divisors.filter (fun q => ¬ q ≤ Q₀),
                    if hq0 : q = 0 then 0 else
                      letI : NeZero q := ⟨hq0⟩
                      ∑ χ ∈ primSet q,
                        v m * (χ ((N / t : ℕ) : ZMod q)⁻¹ *
                        (if Nat.Coprime (m / (t / a)) r' then χ ((m / (t / a) : ℕ) : ZMod q) else 0) *
                        ∑ n ∈ Finset.Ioc L (2 * L),
                          if a ∣ n ∧ Nat.Coprime (n / a) (t / a) ∧ Nat.Coprime (n / a) r' then
                            (ArithmeticFunction.moebius n : ℂ) * χ ((n / a : ℕ) : ZMod q)
                          else 0)
                else 0 := by
              rw [Finset.sum_comm, Finset.mul_sum]
        _ = _ := by
              refine Finset.sum_congr rfl fun a _ => ?_
              congr 1
              have hmove_if :
                  ∑ m ∈ I_lo,
                    (if (t / a) ∣ m then
                      ∑ q ∈ r'.divisors.filter (fun q => ¬ q ≤ Q₀),
                        if hq0 : q = 0 then 0 else
                          letI : NeZero q := ⟨hq0⟩
                          ∑ χ ∈ primSet q,
                            v m * (χ ((N / t : ℕ) : ZMod q)⁻¹ *
                            (if Nat.Coprime (m / (t / a)) r' then χ ((m / (t / a) : ℕ) : ZMod q) else 0) *
                            ∑ n ∈ Finset.Ioc L (2 * L),
                              if a ∣ n ∧ Nat.Coprime (n / a) (t / a) ∧ Nat.Coprime (n / a) r' then
                                (ArithmeticFunction.moebius n : ℂ) * χ ((n / a : ℕ) : ZMod q)
                              else 0)
                     else 0) =
                  ∑ m ∈ I_lo, ∑ q ∈ r'.divisors.filter (fun q => ¬ q ≤ Q₀),
                    if hq0 : q = 0 then 0 else
                      letI : NeZero q := ⟨hq0⟩
                      ∑ χ ∈ primSet q,
                        χ ((N / t : ℕ) : ZMod q)⁻¹ *
                        (if (t / a) ∣ m ∧ Nat.Coprime (m / (t / a)) r' then
                          v m * χ ((m / (t / a) : ℕ) : ZMod q) else 0) *
                        (∑ n ∈ Finset.Ioc L (2 * L),
                          if a ∣ n ∧ Nat.Coprime (n / a) (t / a) ∧ Nat.Coprime (n / a) r' then
                            (ArithmeticFunction.moebius n : ℂ) * χ ((n / a : ℕ) : ZMod q)
                          else 0) := by
                refine Finset.sum_congr rfl fun m _ => ?_
                by_cases hb : (t / a) ∣ m
                · rw [if_pos hb]
                  refine Finset.sum_congr rfl fun q _ => ?_
                  by_cases hq0 : q = 0
                  · rw [dif_pos hq0, dif_pos hq0]
                  · rw [dif_neg hq0, dif_neg hq0]
                    refine Finset.sum_congr rfl fun χ _ => ?_
                    by_cases hcm : Nat.Coprime (m / (t / a)) r'
                    · have hboth : (t / a) ∣ m ∧ Nat.Coprime (m / (t / a)) r' := ⟨hb, hcm⟩
                      rw [if_pos hcm, if_pos hboth]; ring
                    · have hnb : ¬ ((t / a) ∣ m ∧ Nat.Coprime (m / (t / a)) r') := fun h => hcm h.2
                      rw [if_neg hcm, if_neg hnb]; ring
                · rw [if_neg hb]
                  symm; apply Finset.sum_eq_zero; intro q _
                  by_cases hq0 : q = 0
                  · rw [dif_pos hq0]
                  · rw [dif_neg hq0]; apply Finset.sum_eq_zero; intro χ _
                    have hnb : ¬ ((t / a) ∣ m ∧ Nat.Coprime (m / (t / a)) r') := fun h => hb h.1
                    rw [if_neg hnb]; ring
              rw [hmove_if, Finset.sum_comm]
              refine Finset.sum_congr rfl fun q _ => ?_
              by_cases hq0 : q = 0
              · simp_rw [dif_pos hq0]; simp
              · simp_rw [dif_neg hq0]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun χ _ => ?_
                rw [← Finset.sum_mul, ← Finset.mul_sum]
    dsimp only [t, r'] at hpull_c ⊢
    rw [hpull_c]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha_dvd : a ∣ t := (Nat.mem_divisors.mp ha).1
    have ha_pos : 1 ≤ a := Nat.pos_of_dvd_of_pos ha_dvd ht_pos
    set b := t / a
    have hb_pos : 1 ≤ b := Nat.div_pos (Nat.le_of_dvd ht_pos ha_dvd) ha_pos
    have hab_eq : a * b = t := Nat.mul_div_cancel' ha_dvd
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq_dvd : q ∣ r' := (Nat.mem_divisors.mp (Finset.mem_filter.mp hq).1).1
    have hq_pos : 1 ≤ q := Nat.pos_of_dvd_of_pos hq_dvd hr'_pos
    have hq0 : q ≠ 0 := by omega
    rw [dif_neg hq0]
    let : NeZero q := ⟨hq0⟩
    set u := r' / q
    have hu_pos : 1 ≤ u := Nat.div_pos (Nat.le_of_dvd hr'_pos hq_dvd) hq_pos
    have hqu : r' = q * u := (Nat.mul_div_cancel' hq_dvd).symm
    -- Expand m-sum and n-sum via coprime_mul_char_eq + moebius_coprime_indicator!
    have hm_exp : ∀ χ : DirichletCharacter ℂ q,
        (∑ m ∈ I_lo, if b ∣ m ∧ Nat.Coprime (m / b) r' then
            v m * χ ((m / b : ℕ) : ZMod q) else 0) =
          ∑ d ∈ u.divisors, (ArithmeticFunction.moebius d : ℂ) * χ (d : ZMod q) *
            S_m_sum I_lo M v b d q χ := by
      intro χ
      calc
        (∑ m ∈ I_lo, if b ∣ m ∧ Nat.Coprime (m / b) r' then
            v m * χ ((m / b : ℕ) : ZMod q) else 0)
          = ∑ m ∈ I_lo, ∑ d ∈ u.divisors,
              (ArithmeticFunction.moebius d : ℂ) *
                (if b ∣ m ∧ d ∣ (m / b) then v m * χ ((m / b : ℕ) : ZMod q) else 0) := by
              refine Finset.sum_congr rfl fun m _ => ?_
              by_cases hbm : b ∣ m
              · have h1 : (if b ∣ m ∧ Nat.Coprime (m / b) r' then
                    v m * χ ((m / b : ℕ) : ZMod q) else 0) =
                    v m * (if Nat.Coprime (m / b) (q * u) then χ ((m / b : ℕ) : ZMod q) else 0) := by
                  rw [← hqu]
                  by_cases hcm : Nat.Coprime (m / b) r'
                  · have hboth : b ∣ m ∧ Nat.Coprime (m / b) r' := ⟨hbm, hcm⟩
                    rw [if_pos hboth, if_pos hcm]
                  · have hnb : ¬ (b ∣ m ∧ Nat.Coprime (m / b) r') := fun h => hcm h.2
                    rw [if_neg hnb, if_neg hcm, mul_zero]
                rw [h1, coprime_mul_char_eq u (m / b) χ, moebius_coprime_indicator (m / b) u hu_pos,
                  Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun d _ => ?_
                by_cases hdm : d ∣ (m / b)
                · have hboth : b ∣ m ∧ d ∣ (m / b) := ⟨hbm, hdm⟩
                  rw [if_pos hdm, if_pos hboth]; ring
                · have hnb : ¬ (b ∣ m ∧ d ∣ (m / b)) := fun h => hdm h.2
                  rw [if_neg hdm, if_neg hnb]; ring
              · have hnb1 : ¬ (b ∣ m ∧ Nat.Coprime (m / b) r') := fun h => hbm h.1
                rw [if_neg hnb1]; symm; apply Finset.sum_eq_zero; intro d _
                have hnb2 : ¬ (b ∣ m ∧ d ∣ (m / b)) := fun h => hbm h.1
                rw [if_neg hnb2, mul_zero]
        _ = ∑ d ∈ u.divisors, (ArithmeticFunction.moebius d : ℂ) *
              ∑ m ∈ I_lo, if b ∣ m ∧ d ∣ (m / b) then v m * χ ((m / b : ℕ) : ZMod q) else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun d _ => (Finset.mul_sum _ _ _).symm
        _ = _ := by
              refine Finset.sum_congr rfl fun d hd => ?_
              have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hu_pos
              rw [sum_m_div_eq_sub hb_pos hd_pos I_lo hI_sub v χ]; ring
    have hn_exp : ∀ χ : DirichletCharacter ℂ q,
        (∑ n ∈ Finset.Ioc L (2 * L),
          if a ∣ n ∧ Nat.Coprime (n / a) b ∧ Nat.Coprime (n / a) r' then
            (ArithmeticFunction.moebius n : ℂ) * χ ((n / a : ℕ) : ZMod q)
          else 0) =
          ∑ e ∈ u.divisors, (ArithmeticFunction.moebius e : ℂ) * χ (e : ZMod q) *
            S_n_sum L a b e q χ := by
      intro χ
      calc
        _ = ∑ n ∈ Finset.Ioc L (2 * L), ∑ e ∈ u.divisors,
              (ArithmeticFunction.moebius e : ℂ) *
                (if a ∣ n ∧ Nat.Coprime (n / a) b ∧ e ∣ (n / a) then
                  (ArithmeticFunction.moebius n : ℂ) * χ ((n / a : ℕ) : ZMod q) else 0) := by
              refine Finset.sum_congr rfl fun n _ => ?_
              by_cases habn : a ∣ n ∧ Nat.Coprime (n / a) b
              · have h1 : (if a ∣ n ∧ Nat.Coprime (n / a) b ∧ Nat.Coprime (n / a) r' then
                    (ArithmeticFunction.moebius n : ℂ) * χ ((n / a : ℕ) : ZMod q) else 0) =
                    (ArithmeticFunction.moebius n : ℂ) *
                      (if Nat.Coprime (n / a) (q * u) then χ ((n / a : ℕ) : ZMod q) else 0) := by
                  rw [← hqu]
                  by_cases hcn : Nat.Coprime (n / a) r'
                  · have h3 : a ∣ n ∧ Nat.Coprime (n / a) b ∧ Nat.Coprime (n / a) r' := ⟨habn.1, habn.2, hcn⟩
                    rw [if_pos h3, if_pos hcn]
                  · have h3 : ¬ (a ∣ n ∧ Nat.Coprime (n / a) b ∧ Nat.Coprime (n / a) r') := fun h => hcn h.2.2
                    rw [if_neg h3, if_neg hcn, mul_zero]
                rw [h1, coprime_mul_char_eq u (n / a) χ, moebius_coprime_indicator (n / a) u hu_pos,
                  Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun e _ => ?_
                by_cases hen : e ∣ (n / a)
                · have h3 : a ∣ n ∧ Nat.Coprime (n / a) b ∧ e ∣ (n / a) := ⟨habn.1, habn.2, hen⟩
                  rw [if_pos hen, if_pos h3]; ring
                · have h3 : ¬ (a ∣ n ∧ Nat.Coprime (n / a) b ∧ e ∣ (n / a)) := fun h => hen h.2.2
                  rw [if_neg hen, if_neg h3]; ring
              · have h3 : ¬ (a ∣ n ∧ Nat.Coprime (n / a) b ∧ Nat.Coprime (n / a) r') :=
                  fun h => habn ⟨h.1, h.2.1⟩
                rw [if_neg h3]; symm; apply Finset.sum_eq_zero; intro e _
                have h4 : ¬ (a ∣ n ∧ Nat.Coprime (n / a) b ∧ e ∣ (n / a)) :=
                  fun h => habn ⟨h.1, h.2.1⟩
                rw [if_neg h4, mul_zero]
        _ = ∑ e ∈ u.divisors, (ArithmeticFunction.moebius e : ℂ) *
              ∑ n ∈ Finset.Ioc L (2 * L),
                if a ∣ n ∧ Nat.Coprime (n / a) b ∧ e ∣ (n / a) then
                  (ArithmeticFunction.moebius n : ℂ) * χ ((n / a : ℕ) : ZMod q) else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun e _ => (Finset.mul_sum _ _ _).symm
        _ = _ := by
              refine Finset.sum_congr rfl fun e he => ?_
              have he_pos : 1 ≤ e := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp he).1 hu_pos
              rw [sum_n_div_eq_sub ha_pos he_pos χ]; ring
    have hstep_sub :
        ((c r : ℂ) / (Nat.totient r' : ℂ)) *
          ∑ χ ∈ primSet q,
            χ ((N / t : ℕ) : ZMod q)⁻¹ *
            (∑ m ∈ I_lo, if b ∣ m ∧ Nat.Coprime (m / b) r' then
                v m * χ ((m / b : ℕ) : ZMod q) else 0) *
            (∑ n ∈ Finset.Ioc L (2 * L),
              if a ∣ n ∧ Nat.Coprime (n / a) b ∧ Nat.Coprime (n / a) r' then
                (ArithmeticFunction.moebius n : ℂ) * χ ((n / a : ℕ) : ZMod q)
              else 0) =
        ((c r : ℂ) / (Nat.totient r' : ℂ)) *
          ∑ χ ∈ primSet q,
            χ ((N / t : ℕ) : ZMod q)⁻¹ *
            (∑ d ∈ u.divisors, (ArithmeticFunction.moebius d : ℂ) * χ (d : ZMod q) * S_m_sum I_lo M v b d q χ) *
            (∑ e ∈ u.divisors, (ArithmeticFunction.moebius e : ℂ) * χ (e : ZMod q) * S_n_sum L a b e q χ) := by
      congr 1; refine Finset.sum_congr rfl fun χ _ => ?_
      rw [hm_exp χ, hn_exp χ]
    -- Now pull ∑ d, ∑ e outside ∑ χ and match F!
    have hreord :
        ((c r : ℂ) / (Nat.totient r' : ℂ)) *
          ∑ χ ∈ primSet q,
            χ ((N / t : ℕ) : ZMod q)⁻¹ *
            (∑ d ∈ u.divisors, (ArithmeticFunction.moebius d : ℂ) * χ (d : ZMod q) * S_m_sum I_lo M v b d q χ) *
            (∑ e ∈ u.divisors, (ArithmeticFunction.moebius e : ℂ) * χ (e : ZMod q) * S_n_sum L a b e q χ) =
        ∑ d ∈ u.divisors, ∑ e ∈ u.divisors,
          ((c r : ℂ) / (Nat.totient r' : ℂ)) *
            ∑ χ ∈ primSet q,
              χ ((N / t : ℕ) : ZMod q)⁻¹ * χ (d : ZMod q) * χ (e : ZMod q) *
                (ArithmeticFunction.moebius d : ℂ) * (ArithmeticFunction.moebius e : ℂ) *
                S_m_sum I_lo M v b d q χ * S_n_sum L a b e q χ := by
      have h1 : ∀ χ ∈ primSet q,
          χ ((N / t : ℕ) : ZMod q)⁻¹ *
          (∑ d ∈ u.divisors, (ArithmeticFunction.moebius d : ℂ) * χ (d : ZMod q) * S_m_sum I_lo M v b d q χ) *
          (∑ e ∈ u.divisors, (ArithmeticFunction.moebius e : ℂ) * χ (e : ZMod q) * S_n_sum L a b e q χ) =
          ∑ d ∈ u.divisors, ∑ e ∈ u.divisors,
            χ ((N / t : ℕ) : ZMod q)⁻¹ * χ (d : ZMod q) * χ (e : ZMod q) *
              (ArithmeticFunction.moebius d : ℂ) * (ArithmeticFunction.moebius e : ℂ) *
              S_m_sum I_lo M v b d q χ * S_n_sum L a b e q χ := by
        intro χ _
        conv_lhs => enter [1]; rw [Finset.mul_sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
    refine hstep_sub.trans (hreord.trans ?_)
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
    dsimp [F]
    rw [dif_neg hq0, hab_eq]
  -- Step 2: Apply pure ℕ bijection sum_raqde_eq_abdeqw and pull ∑ w into W_coeff!
  rw [hlhs, sum_raqde_eq_abdeqw D N Q₀ hN1 F]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb =>
    Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he =>
      Finset.sum_congr rfl fun q hq => ?_
  have ha_pos : 1 ≤ a := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (Finset.mem_filter.mp ha).1).1 hN1
  have hb_pos : 1 ≤ b := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (Finset.mem_filter.mp hb).1).1
    (Nat.div_pos (Nat.le_of_dvd hN1 (Nat.mem_divisors.mp (Finset.mem_filter.mp ha).1).1) ha_pos)
  by_cases hq0 : q = 0
  · rw [dif_pos hq0]
    apply Finset.sum_eq_zero; intro w _
    split_ifs
    · dsimp [F]; rw [dif_pos hq0]
    · rfl
  · rw [dif_neg hq0]
    let : NeZero q := ⟨hq0⟩
    have hpull_w :
        (∑ w ∈ Finset.Icc 1 (D / (a * b * Nat.lcm d e * q)),
          if Nat.Coprime (q * Nat.lcm d e * w) (N / (a * b)) then
            F a b d e q (a * b * q * Nat.lcm d e * w)
          else 0) =
        ∑ w ∈ Finset.Icc 1 (D / (a * b * Nat.lcm d e * q)),
          ∑ χ ∈ primSet q,
            (if Nat.Coprime (q * Nat.lcm d e * w) (N / (a * b)) then
              (c (a * b * q * Nat.lcm d e * w) : ℂ) / (Nat.totient (q * Nat.lcm d e * w) : ℂ)
             else 0) *
            (χ ((N / (a * b) : ℕ) : ZMod q)⁻¹ * χ (d : ZMod q) * χ (e : ZMod q) *
              (ArithmeticFunction.moebius d : ℂ) * (ArithmeticFunction.moebius e : ℂ) *
              S_m_sum I_lo M v b d q χ * S_n_sum L a b e q χ) := by
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hcw : Nat.Coprime (q * Nat.lcm d e * w) (N / (a * b))
      · rw [if_pos hcw, if_pos hcw]
        dsimp [F]; rw [dif_neg hq0, Finset.mul_sum]
        have hdiv_eq : a * b * q * Nat.lcm d e * w / (a * b) = q * Nat.lcm d e * w := by
          rw [show a * b * q * Nat.lcm d e * w = (a * b) * (q * Nat.lcm d e * w) by ring,
            Nat.mul_div_cancel_left _ (Nat.mul_pos ha_pos hb_pos)]
        rw [hdiv_eq]
      · rw [if_neg hcw, if_neg hcw]
        symm; apply Finset.sum_eq_zero; intro χ _; rw [zero_mul]
    rw [hpull_w, Finset.sum_comm]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [← Finset.sum_mul]
    unfold W_coeff
    ring

lemma W_coeff_norm_le {D N a b d e q : ℕ} [NeZero q] {C_star : ℝ} {c : ℕ → ℝ}
    (hN_ge2 : 2 ≤ N) (hlogN_ge2 : 2 ≤ Real.log (N : ℝ)) (hDN : D ≤ N)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : 1 ≤ d) (he : 1 ≤ e) (hq : 1 ≤ q)
    (hc : ∀ r : ℕ, 1 ≤ r → |c r| ≤ (Real.log (N : ℝ)) ^ C_star)
    (χ : DirichletCharacter ℂ q) :
    ‖W_coeff D N a b d e q c χ‖ ≤
      6 * (Real.log (N : ℝ)) ^ (C_star + 2) /
        ((Nat.totient q : ℝ) * (Nat.totient (Nat.lcm d e) : ℝ)) := by
  set L₀ := Nat.lcm d e
  have hL_pos : 1 ≤ L₀ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith only [hlogN_ge2]
  unfold W_coeff
  simp only []
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul]
  have h1 : ‖χ ((N / (a * b) : ℕ) : ZMod q)⁻¹‖ ≤ 1 := χ.norm_le_one _
  have h2 : ‖χ (d : ZMod q)‖ ≤ 1 := χ.norm_le_one _
  have h3 : ‖χ (e : ZMod q)‖ ≤ 1 := χ.norm_le_one _
  have h4 : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := moebius_norm_le_one d
  have h5 : ‖(ArithmeticFunction.moebius e : ℂ)‖ ≤ 1 := moebius_norm_le_one e
  have hpre :
      ‖χ ((N / (a * b) : ℕ) : ZMod q)⁻¹‖ * ‖χ (d : ZMod q)‖ * ‖χ (e : ZMod q)‖ *
        ‖(ArithmeticFunction.moebius d : ℂ)‖ * ‖(ArithmeticFunction.moebius e : ℂ)‖ ≤ 1 := by
    have p1 : ‖χ ((N / (a * b) : ℕ) : ZMod q)⁻¹‖ * ‖χ (d : ZMod q)‖ ≤ 1 :=
      (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans (by norm_num)
    have p2 : _ * ‖χ (e : ZMod q)‖ ≤ 1 :=
      (mul_le_mul p1 h3 (norm_nonneg _) zero_le_one).trans (by norm_num)
    have p3 : _ * ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 :=
      (mul_le_mul p2 h4 (norm_nonneg _) zero_le_one).trans (by norm_num)
    exact (mul_le_mul p3 h5 (norm_nonneg _) zero_le_one).trans (by norm_num)
  have hsum_w :
      ‖∑ w ∈ Finset.Icc 1 (D / (a * b * L₀ * q)),
        if Nat.Coprime (q * L₀ * w) (N / (a * b)) then
          (c (a * b * q * L₀ * w) : ℂ) / (Nat.totient (q * L₀ * w) : ℂ)
        else 0‖ ≤
      6 * (Real.log (N : ℝ)) ^ (C_star + 2) /
        ((Nat.totient q : ℝ) * (Nat.totient L₀ : ℝ)) := by
    have hqL_pos : (0 : ℝ) < (Nat.totient q : ℝ) * (Nat.totient L₀ : ℝ) :=
      mul_pos (by exact_mod_cast Nat.totient_pos.mpr hq) (by exact_mod_cast Nat.totient_pos.mpr hL_pos)
    have htri :
        ‖∑ w ∈ Finset.Icc 1 (D / (a * b * L₀ * q)),
          if Nat.Coprime (q * L₀ * w) (N / (a * b)) then
            (c (a * b * q * L₀ * w) : ℂ) / (Nat.totient (q * L₀ * w) : ℂ)
          else 0‖ ≤
        ((Real.log (N : ℝ)) ^ C_star / ((Nat.totient q : ℝ) * (Nat.totient L₀ : ℝ))) *
          ∑ w ∈ Finset.Icc 1 D, (1 : ℝ) / (Nat.totient w : ℝ) := by
      have hsub : Finset.Icc 1 (D / (a * b * L₀ * q)) ⊆ Finset.Icc 1 D :=
        Finset.Icc_subset_Icc_right (Nat.div_le_self D _)
      calc
        _ ≤ ∑ w ∈ Finset.Icc 1 (D / (a * b * L₀ * q)),
              ‖if Nat.Coprime (q * L₀ * w) (N / (a * b)) then
                (c (a * b * q * L₀ * w) : ℂ) / (Nat.totient (q * L₀ * w) : ℂ)
               else 0‖ := norm_sum_le _ _
        _ ≤ ∑ w ∈ Finset.Icc 1 (D / (a * b * L₀ * q)),
              ((Real.log (N : ℝ)) ^ C_star / ((Nat.totient q : ℝ) * (Nat.totient L₀ : ℝ))) *
                ((1 : ℝ) / (Nat.totient w : ℝ)) := by
            refine Finset.sum_le_sum fun w hw => ?_
            have hw1 : 1 ≤ w := (Finset.mem_Icc.mp hw).1
            by_cases hcw : Nat.Coprime (q * L₀ * w) (N / (a * b))
            · rw [if_pos hcw, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
              have hr1 : 1 ≤ a * b * q * L₀ * w :=
                Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha hb) hq) hL_pos) hw1
              have hcr := hc (a * b * q * L₀ * w) hr1
              have htot_w_pos : (0 : ℝ) < (Nat.totient w : ℝ) := by
                exact_mod_cast Nat.totient_pos.mpr hw1
              have htot_ge :
                  (Nat.totient q : ℝ) * (Nat.totient L₀ : ℝ) * (Nat.totient w : ℝ) ≤
                    (Nat.totient (q * L₀ * w) : ℝ) := by
                have h1 := totient_mul_ge (q * L₀) w
                have h2 := totient_mul_ge q L₀
                have h3 : Nat.totient q * Nat.totient L₀ * Nat.totient w ≤ Nat.totient (q * L₀ * w) :=
                  (Nat.mul_le_mul_right _ h2).trans h1
                exact_mod_cast h3
              have hdiv_le :
                  |c (a * b * q * L₀ * w)| / (Nat.totient (q * L₀ * w) : ℝ) ≤
                    (Real.log (N : ℝ)) ^ C_star /
                      ((Nat.totient q : ℝ) * (Nat.totient L₀ : ℝ) * (Nat.totient w : ℝ)) := by
                exact (div_le_div_of_nonneg_right hcr (by positivity)).trans
                  (div_le_div_of_nonneg_left (by positivity) (mul_pos hqL_pos htot_w_pos) htot_ge)
              exact hdiv_le.trans_eq (by ring)
            · rw [if_neg hcw, norm_zero]; positivity
        _ ≤ ∑ w ∈ Finset.Icc 1 D,
              ((Real.log (N : ℝ)) ^ C_star / ((Nat.totient q : ℝ) * (Nat.totient L₀ : ℝ))) *
                ((1 : ℝ) / (Nat.totient w : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = _ := (Finset.mul_sum _ _ _).symm
    have hsum_inv_tot : ∑ w ∈ Finset.Icc 1 D, (1 : ℝ) / (Nat.totient w : ℝ) ≤ 6 * (Real.log (N : ℝ)) ^ 2 := by
      by_cases hD0 : D = 0
      · subst hD0; simp; positivity
      · have hD1 : 1 ≤ D := Nat.one_le_iff_ne_zero.mpr hD0
        have h1 := sum_inv_totient_le D hD1
        have hlogD_nn : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD1)
        have hlogD : Real.log (D : ℝ) ≤ Real.log (N : ℝ) :=
          Real.log_le_log (by exact_mod_cast hD1) (by exact_mod_cast hDN)
        nlinarith only [h1, hlogD_nn, hlogD, hlogN_ge2]
    calc
      _ ≤ ((Real.log (N : ℝ)) ^ C_star / ((Nat.totient q : ℝ) * (Nat.totient L₀ : ℝ))) *
            (6 * (Real.log (N : ℝ)) ^ 2) :=
          htri.trans (mul_le_mul_of_nonneg_left hsum_inv_tot (by positivity))
      _ = 6 * ((Real.log (N : ℝ)) ^ C_star * (Real.log (N : ℝ)) ^ (2 : ℕ)) /
            ((Nat.totient q : ℝ) * (Nat.totient L₀ : ℝ)) := by ring
      _ = 6 * (Real.log (N : ℝ)) ^ (C_star + 2) /
            ((Nat.totient q : ℝ) * (Nat.totient L₀ : ℝ)) := by
          rw [← Real.rpow_natCast (Real.log (N : ℝ)) 2, ← Real.rpow_add hlogN_pos]
          norm_num
  exact (mul_le_mul hpre hsum_w (norm_nonneg _) zero_le_one).trans (by rw [one_mul])

noncomputable def v_L2 (I_lo : Finset ℕ) (M : ℕ) (v : ℕ → ℂ) (b d : ℕ) : ℝ :=
  Real.sqrt (∑ j ∈ Finset.Ioc (M / (b * d)) ((2 * M) / (b * d)), ‖v_sub I_lo v b d j‖ ^ 2)

/-- Dyadic conductor block bound via Cauchy-Schwarz and `SharpMultiplicativeLargeSieve`. -/
lemma dyadic_q_block_bound
    (D M L Q₀ a b d e : ℕ) (hD1 : 1 ≤ D) (hQ₀ : 1 ≤ Q₀)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : 1 ≤ d) (he : 1 ≤ e)
    (I_lo : Finset ℕ) (v : ℕ → ℂ) :
    let L₀ := Nat.lcm d e
    ∑ q ∈ Finset.Ioc Q₀ (D / (a * b * L₀)),
      (if hq0 : q = 0 then (0 : ℝ) else
        letI : NeZero q := ⟨hq0⟩
        ((1 : ℝ) / (Nat.totient q : ℝ)) *
          ∑ χ ∈ primSet q, ‖S_m_sum I_lo M v b d q χ‖ * ‖S_n_sum L a b e q χ‖) ≤
      ((Nat.log 2 D + 1 : ℕ) : ℝ) * v_L2 I_lo M v b d *
        ( (4 * Real.sqrt 2 * Real.sqrt (M : ℝ) * (L : ℝ)) /
            ((Q₀ : ℝ) * Real.sqrt ((b * d : ℕ) : ℝ) * (a : ℝ) * (e : ℝ))
        + (4 * (L : ℝ)) / ((a : ℝ) * (e : ℝ))
        + (4 * Real.sqrt (M : ℝ) * Real.sqrt (L : ℝ)) /
            Real.sqrt (((a * b * d * e : ℕ) : ℝ))
        + (4 * Real.sqrt 2 * (D : ℝ) * Real.sqrt (L : ℝ)) /
            ((a : ℝ) * (b : ℝ) * (L₀ : ℝ) * Real.sqrt ((a * e : ℕ) : ℝ)) ) := by
  intro L₀
  set Q_max := D / (a * b * L₀)
  set K_dy := Nat.log 2 D + 1
  set RHS_term : ℝ :=
    v_L2 I_lo M v b d *
      ( (4 * Real.sqrt 2 * Real.sqrt (M : ℝ) * (L : ℝ)) /
          ((Q₀ : ℝ) * Real.sqrt ((b * d : ℕ) : ℝ) * (a : ℝ) * (e : ℝ))
      + (4 * (L : ℝ)) / ((a : ℝ) * (e : ℝ))
      + (4 * Real.sqrt (M : ℝ) * Real.sqrt (L : ℝ)) /
          Real.sqrt (((a * b * d * e : ℕ) : ℝ))
      + (4 * Real.sqrt 2 * (D : ℝ) * Real.sqrt (L : ℝ)) /
          ((a : ℝ) * (b : ℝ) * (L₀ : ℝ) * Real.sqrt ((a * e : ℕ) : ℝ)) )
  have hRHS_nn : 0 ≤ RHS_term := by dsimp [RHS_term, v_L2]; positivity
  have hmaps : ∀ q ∈ Finset.Ioc Q₀ Q_max, Nat.log 2 q ∈ Finset.range K_dy := by
    intro q hq
    rw [Finset.mem_range]
    have hqD : q ≤ D := (Finset.mem_Ioc.mp hq).2.trans (Nat.div_le_self D _)
    exact Nat.lt_succ_of_le (Nat.log_mono_right hqD)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ s ∈ Finset.range K_dy,
      ∑ q ∈ (Finset.Ioc Q₀ Q_max).filter (fun q => Nat.log 2 q = s),
        (if hq0 : q = 0 then (0 : ℝ) else
          letI : NeZero q := ⟨hq0⟩
          ((1 : ℝ) / (Nat.totient q : ℝ)) *
            ∑ χ ∈ primSet q, ‖S_m_sum I_lo M v b d q χ‖ * ‖S_n_sum L a b e q χ‖) ≤
        RHS_term := by
    intro s _
    set F_s := (Finset.Ioc Q₀ Q_max).filter (fun q => Nat.log 2 q = s)
    by_cases hemp : F_s = ∅
    · rw [hemp, Finset.sum_empty]; exact hRHS_nn
    obtain ⟨q₀, hq₀_mem⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    have hq₀_f := Finset.mem_filter.mp hq₀_mem
    have hq₀_I := Finset.mem_Ioc.mp hq₀_f.1
    have hq₀_ne : q₀ ≠ 0 := by omega
    set P : ℝ := ((2 ^ s : ℕ) : ℝ)
    have hP_pos : 0 < P := by dsimp [P]; positivity
    have hQ₀_le_2P : (Q₀ : ℝ) ≤ 2 * P := by
      have h1 : q₀ < 2 ^ (s + 1) := by
        rw [← hq₀_f.2]; exact Nat.lt_pow_succ_log_self (by norm_num) q₀
      have h2 : Q₀ ≤ 2 * 2 ^ s := by rw [pow_succ'] at h1; omega
      dsimp [P]; exact_mod_cast h2
    have hinvP_le : 1 / P ≤ 2 / (Q₀ : ℝ) := by
      rw [div_le_div_iff₀ hP_pos (by exact_mod_cast hQ₀ : (0 : ℝ) < (Q₀ : ℝ))]
      linarith only [hQ₀_le_2P]
    have hP_le_D : P ≤ (D : ℝ) / ((a : ℝ) * (b : ℝ) * (L₀ : ℝ)) := by
      have h1 : 2 ^ s ≤ q₀ := by
        rw [← hq₀_f.2]; exact Nat.pow_log_le_self 2 hq₀_ne
      have h2 : 2 ^ s ≤ D / (a * b * L₀) := h1.trans hq₀_I.2
      have hL_pos : 1 ≤ L₀ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
      have h3 : (2 ^ s) * (a * b * L₀) ≤ D :=
        (Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.mul_pos ha hb) hL_pos)).mp h2
      rw [le_div_iff₀ (by positivity)]
      dsimp [P]; exact_mod_cast h3
    set Q_s : ℕ := 2 ^ (s + 1)
    have hFs_sub : F_s ⊆ Finset.Icc 1 Q_s := by
      intro q hq
      have hqf := Finset.mem_filter.mp hq
      have hqI := Finset.mem_Ioc.mp hqf.1
      rw [Finset.mem_Icc]
      refine ⟨by omega, ?_⟩
      have hlt : q < 2 ^ (s + 1) := by
        rw [← hqf.2]; exact Nat.lt_pow_succ_log_self (by norm_num) q
      omega
    -- Step 1: Pull out 1/P and bound 1/φ(q) ≤ (1/P) * (q/φ(q))
    have hpull_P :
        ∑ q ∈ F_s,
          (if hq0 : q = 0 then (0 : ℝ) else
            letI : NeZero q := ⟨hq0⟩
            ((1 : ℝ) / (Nat.totient q : ℝ)) *
              ∑ χ ∈ primSet q, ‖S_m_sum I_lo M v b d q χ‖ * ‖S_n_sum L a b e q χ‖) ≤
        (1 / P) * ∑ q ∈ F_s,
          (if hq0 : q = 0 then (0 : ℝ) else
            letI : NeZero q := ⟨hq0⟩
            ((q : ℝ) / (Nat.totient q : ℝ)) *
              ∑ χ ∈ primSet q, ‖S_m_sum I_lo M v b d q χ‖ * ‖S_n_sum L a b e q χ‖) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq => ?_
      have hqf := Finset.mem_filter.mp hq
      have hqI := Finset.mem_Ioc.mp hqf.1
      have hq0 : q ≠ 0 := by omega
      rw [dif_neg hq0, dif_neg hq0, ← mul_assoc]
      let : NeZero q := ⟨hq0⟩
      refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg (fun _ _ => by positivity))
      have hP_le_q : P ≤ (q : ℝ) := by
        have h1 : 2 ^ s ≤ q := by rw [← hqf.2]; exact Nat.pow_log_le_self 2 hq0
        dsimp [P]; exact_mod_cast h1
      have htot_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (by omega)
      rw [div_mul_div_comm, one_mul, div_le_div_iff₀ htot_pos (mul_pos hP_pos htot_pos)]
      nlinarith only [hP_le_q, htot_pos]
    -- Step 2: Weighted Cauchy-Schwarz on (q, χ)
    let Em : ℝ := ∑ q ∈ Finset.Icc 1 Q_s,
      if hq0 : q = 0 then (0 : ℝ) else
        letI : NeZero q := ⟨hq0⟩
        ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ χ ∈ primSet q, ‖S_m_sum I_lo M v b d q χ‖ ^ 2
    let En : ℝ := ∑ q ∈ Finset.Icc 1 Q_s,
      if hq0 : q = 0 then (0 : ℝ) else
        letI : NeZero q := ⟨hq0⟩
        ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ χ ∈ primSet q, ‖S_n_sum L a b e q χ‖ ^ 2
    have hEm_nn : 0 ≤ Em := Finset.sum_nonneg fun q _ => by
      by_cases hq0 : q = 0
      · rw [dif_pos hq0]
      · rw [dif_neg hq0]; exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have hEn_nn : 0 ≤ En := Finset.sum_nonneg fun q _ => by
      by_cases hq0 : q = 0
      · rw [dif_pos hq0]
      · rw [dif_neg hq0]; exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have hCS :
        (∑ q ∈ F_s,
          if hq0 : q = 0 then (0 : ℝ) else
            letI : NeZero q := ⟨hq0⟩
            ((q : ℝ) / (Nat.totient q : ℝ)) *
              ∑ χ ∈ primSet q, ‖S_m_sum I_lo M v b d q χ‖ * ‖S_n_sum L a b e q χ‖) ≤
        Real.sqrt Em * Real.sqrt En := by
      -- First inner CS per q, then outer CS over q ∈ F_s!
      let Am (q : ℕ) : ℝ := if hq0 : q = 0 then (0 : ℝ) else
        letI : NeZero q := ⟨hq0⟩
        ((q : ℝ) / (Nat.totient q : ℝ)) * ∑ χ ∈ primSet q, ‖S_m_sum I_lo M v b d q χ‖ ^ 2
      let An (q : ℕ) : ℝ := if hq0 : q = 0 then (0 : ℝ) else
        letI : NeZero q := ⟨hq0⟩
        ((q : ℝ) / (Nat.totient q : ℝ)) * ∑ χ ∈ primSet q, ‖S_n_sum L a b e q χ‖ ^ 2
      have hinner_cs : ∀ q ∈ F_s,
          (if hq0 : q = 0 then (0 : ℝ) else
            letI : NeZero q := ⟨hq0⟩
            ((q : ℝ) / (Nat.totient q : ℝ)) *
              ∑ χ ∈ primSet q, ‖S_m_sum I_lo M v b d q χ‖ * ‖S_n_sum L a b e q χ‖) ≤
          Real.sqrt (Am q) * Real.sqrt (An q) := by
        intro q hq
        have hq0 : q ≠ 0 := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1; omega
        rw [dif_neg hq0]
        dsimp [Am, An]
        rw [dif_neg hq0, dif_neg hq0]
        let : NeZero q := ⟨hq0⟩
        have hcs_χ := Finset.sum_mul_sq_le_sq_mul_sq (primSet q)
          (fun χ => ‖S_m_sum I_lo M v b d q χ‖) (fun χ => ‖S_n_sum L a b e q χ‖)
        have hsqrt_χ := Real.sqrt_le_sqrt hcs_χ
        rw [Real.sqrt_sq (Finset.sum_nonneg (fun _ _ => by positivity)),
          Real.sqrt_mul (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at hsqrt_χ
        have hw_nn : (0 : ℝ) ≤ (q : ℝ) / (Nat.totient q : ℝ) := by positivity
        rw [Real.sqrt_mul hw_nn, Real.sqrt_mul hw_nn]
        have hsq_w : Real.sqrt ((q : ℝ) / (Nat.totient q : ℝ)) *
            Real.sqrt ((q : ℝ) / (Nat.totient q : ℝ)) = (q : ℝ) / (Nat.totient q : ℝ) :=
          Real.mul_self_sqrt hw_nn
        calc
          ((q : ℝ) / (Nat.totient q : ℝ)) *
              ∑ χ ∈ primSet q, ‖S_m_sum I_lo M v b d q χ‖ * ‖S_n_sum L a b e q χ‖
            ≤ ((q : ℝ) / (Nat.totient q : ℝ)) *
                (Real.sqrt (∑ χ ∈ primSet q, ‖S_m_sum I_lo M v b d q χ‖ ^ 2) *
                  Real.sqrt (∑ χ ∈ primSet q, ‖S_n_sum L a b e q χ‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left hsqrt_χ hw_nn
          _ = (Real.sqrt ((q : ℝ) / (Nat.totient q : ℝ)) *
                Real.sqrt (∑ χ ∈ primSet q, ‖S_m_sum I_lo M v b d q χ‖ ^ 2)) *
              (Real.sqrt ((q : ℝ) / (Nat.totient q : ℝ)) *
                Real.sqrt (∑ χ ∈ primSet q, ‖S_n_sum L a b e q χ‖ ^ 2)) := by
              conv_lhs => rw [← hsq_w]
              ring
      have houter_cs := Finset.sum_mul_sq_le_sq_mul_sq F_s
        (fun q => Real.sqrt (Am q)) (fun q => Real.sqrt (An q))
      have hAm_nn : ∀ q, 0 ≤ Am q := fun q => by
        dsimp [Am]; by_cases hq0 : q = 0
        · rw [dif_pos hq0]
        · rw [dif_neg hq0]; exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      have hAn_nn : ∀ q, 0 ≤ An q := fun q => by
        dsimp [An]; by_cases hq0 : q = 0
        · rw [dif_pos hq0]
        · rw [dif_neg hq0]; exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      have hsq_outer :
          (∑ q ∈ F_s, Real.sqrt (Am q) * Real.sqrt (An q)) ^ 2 ≤ Em * En := by
        have h1 : (∑ q ∈ F_s, (Real.sqrt (Am q)) ^ 2) ≤ Em := by
          calc
            _ = ∑ q ∈ F_s, Am q := Finset.sum_congr rfl fun q _ => Real.sq_sqrt (hAm_nn q)
            _ ≤ ∑ q ∈ Finset.Icc 1 Q_s, Am q :=
                Finset.sum_le_sum_of_subset_of_nonneg hFs_sub (fun q _ _ => hAm_nn q)
        have h2 : (∑ q ∈ F_s, (Real.sqrt (An q)) ^ 2) ≤ En := by
          calc
            _ = ∑ q ∈ F_s, An q := Finset.sum_congr rfl fun q _ => Real.sq_sqrt (hAn_nn q)
            _ ≤ ∑ q ∈ Finset.Icc 1 Q_s, An q :=
                Finset.sum_le_sum_of_subset_of_nonneg hFs_sub (fun q _ _ => hAn_nn q)
        exact houter_cs.trans (mul_le_mul h1 h2 (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hEm_nn)
      have hsqrt_outer := Real.sqrt_le_sqrt hsq_outer
      rw [Real.sqrt_sq (Finset.sum_nonneg (fun _ _ => by positivity)), Real.sqrt_mul hEm_nn] at hsqrt_outer
      exact (Finset.sum_le_sum hinner_cs).trans hsqrt_outer
    -- Step 3: Apply SharpMultiplicativeLargeSieve to Em and En!
    have hEm_bd : Real.sqrt Em ≤ (Real.sqrt (2 * (M : ℝ) / ((b * d : ℕ) : ℝ)) + 2 * P) * v_L2 I_lo M v b d := by
      have hls := sharp_large_sieve_Ioc (M / (b * d)) ((2 * M) / (b * d)) Q_s
        (Nat.div_le_div_right (by omega)) (v_sub I_lo v b d)
      have hLm : (((2 * M) / (b * d) - M / (b * d) : ℕ) : ℝ) ≤ 2 * (M : ℝ) / ((b * d : ℕ) : ℝ) := by
        have h1 : (2 * M) / (b * d) - M / (b * d) ≤ (2 * M) / (b * d) := Nat.sub_le _ _
        have h2 : (((2 * M) / (b * d) : ℕ) : ℝ) ≤ ((2 * M : ℕ) : ℝ) / ((b * d : ℕ) : ℝ) := Nat.cast_div_le
        have h3 : (((2 * M) / (b * d) - M / (b * d) : ℕ) : ℝ) ≤ (((2 * M) / (b * d) : ℕ) : ℝ) := by
          exact_mod_cast h1
        rw [Nat.cast_mul, Nat.cast_ofNat] at h2; linarith only [h2, h3]
      have hQs_eq : (Q_s : ℝ) = 2 * P := by dsimp [Q_s, P]; rw [pow_succ']; push_cast; ring
      have hEm1 : Em ≤ (2 * (M : ℝ) / ((b * d : ℕ) : ℝ) + (2 * P) ^ 2) * (v_L2 I_lo M v b d) ^ 2 := by
        have hsq_v : (v_L2 I_lo M v b d) ^ 2 =
            ∑ j ∈ Finset.Ioc (M / (b * d)) ((2 * M) / (b * d)), ‖v_sub I_lo v b d j‖ ^ 2 :=
          Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
        rw [hsq_v]
        exact hls.trans (mul_le_mul_of_nonneg_right (by rw [hQs_eq]; linarith only [hLm])
          (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
      have hsqrt_add : Real.sqrt (2 * (M : ℝ) / ((b * d : ℕ) : ℝ) + (2 * P) ^ 2) ≤
          Real.sqrt (2 * (M : ℝ) / ((b * d : ℕ) : ℝ)) + 2 * P := by
        have hsq_le : 2 * (M : ℝ) / ((b * d : ℕ) : ℝ) + (2 * P) ^ 2 ≤
            (Real.sqrt (2 * (M : ℝ) / ((b * d : ℕ) : ℝ)) + 2 * P) ^ 2 := by
          rw [add_sq, Real.sq_sqrt (by positivity)]
          have : 0 ≤ 2 * Real.sqrt (2 * (M : ℝ) / ((b * d : ℕ) : ℝ)) * (2 * P) := by positivity
          linarith only [this]
        exact (Real.sqrt_le_sqrt hsq_le).trans (by rw [Real.sqrt_sq (by positivity)])
      have hv_nn : 0 ≤ v_L2 I_lo M v b d := Real.sqrt_nonneg _
      exact (Real.sqrt_le_sqrt hEm1).trans (by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hv_nn]
        exact mul_le_mul_of_nonneg_right hsqrt_add hv_nn)
    have hEn_bd : Real.sqrt En ≤
        (Real.sqrt (2 * (L : ℝ) / ((a * e : ℕ) : ℝ)) + 2 * P) *
          Real.sqrt (2 * (L : ℝ) / ((a * e : ℕ) : ℝ)) := by
      have hls := sharp_large_sieve_Ioc (L / (a * e)) ((2 * L) / (a * e)) Q_s
        (Nat.div_le_div_right (by omega)) (g_sub a b e)
      have hLn : (((2 * L) / (a * e) - L / (a * e) : ℕ) : ℝ) ≤ 2 * (L : ℝ) / ((a * e : ℕ) : ℝ) := by
        have h1 : (2 * L) / (a * e) - L / (a * e) ≤ (2 * L) / (a * e) := Nat.sub_le _ _
        have h2 : (((2 * L) / (a * e) : ℕ) : ℝ) ≤ ((2 * L : ℕ) : ℝ) / ((a * e : ℕ) : ℝ) := Nat.cast_div_le
        have h3 : (((2 * L) / (a * e) - L / (a * e) : ℕ) : ℝ) ≤ (((2 * L) / (a * e) : ℕ) : ℝ) := by
          exact_mod_cast h1
        rw [Nat.cast_mul, Nat.cast_ofNat] at h2; linarith only [h2, h3]
      have hg_L2 : ∑ k ∈ Finset.Ioc (L / (a * e)) ((2 * L) / (a * e)), ‖g_sub a b e k‖ ^ 2 ≤
          2 * (L : ℝ) / ((a * e : ℕ) : ℝ) := by
        have h1 : ∑ k ∈ Finset.Ioc (L / (a * e)) ((2 * L) / (a * e)), ‖g_sub a b e k‖ ^ 2 ≤
            (((Finset.Ioc (L / (a * e)) ((2 * L) / (a * e))).card : ℕ) : ℝ) := by
          calc
            _ ≤ ∑ _k ∈ Finset.Ioc (L / (a * e)) ((2 * L) / (a * e)), (1 : ℝ) := by
                refine Finset.sum_le_sum fun k _ => ?_
                unfold g_sub
                split_ifs
                · have hm1 := moebius_norm_le_one (a * e * k)
                  nlinarith only [hm1, norm_nonneg (ArithmeticFunction.moebius (a * e * k) : ℂ)]
                · rw [norm_zero]; norm_num
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [Nat.card_Ioc] at h1
        exact h1.trans hLn
      have hQs_eq : (Q_s : ℝ) = 2 * P := by dsimp [Q_s, P]; rw [pow_succ']; push_cast; ring
      have hEn1 : En ≤ (2 * (L : ℝ) / ((a * e : ℕ) : ℝ) + (2 * P) ^ 2) *
          (2 * (L : ℝ) / ((a * e : ℕ) : ℝ)) :=
        hls.trans (mul_le_mul (by rw [hQs_eq]; linarith only [hLn]) hg_L2
          (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity))
      have hsqrt_add : Real.sqrt (2 * (L : ℝ) / ((a * e : ℕ) : ℝ) + (2 * P) ^ 2) ≤
          Real.sqrt (2 * (L : ℝ) / ((a * e : ℕ) : ℝ)) + 2 * P := by
        have hsq_le : 2 * (L : ℝ) / ((a * e : ℕ) : ℝ) + (2 * P) ^ 2 ≤
            (Real.sqrt (2 * (L : ℝ) / ((a * e : ℕ) : ℝ)) + 2 * P) ^ 2 := by
          rw [add_sq, Real.sq_sqrt (by positivity)]
          have : 0 ≤ 2 * Real.sqrt (2 * (L : ℝ) / ((a * e : ℕ) : ℝ)) * (2 * P) := by positivity
          linarith only [this]
        exact (Real.sqrt_le_sqrt hsq_le).trans (by rw [Real.sqrt_sq (by positivity)])
      exact (Real.sqrt_le_sqrt hEn1).trans (by
        rw [Real.sqrt_mul (by positivity)]
        exact mul_le_mul_of_nonneg_right hsqrt_add (Real.sqrt_nonneg _))
    -- Step 4: Expand (1/P) * (√(2M/bd) + 2P) * (√(2L/ae) + 2P) * √(2L/ae) into 4 terms!
    have hexpand :
        (1 / P) * ((Real.sqrt (2 * (M : ℝ) / ((b * d : ℕ) : ℝ)) + 2 * P) * v_L2 I_lo M v b d *
            ((Real.sqrt (2 * (L : ℝ) / ((a * e : ℕ) : ℝ)) + 2 * P) *
              Real.sqrt (2 * (L : ℝ) / ((a * e : ℕ) : ℝ)))) ≤ RHS_term := by
      set α := Real.sqrt (2 * (M : ℝ) / ((b * d : ℕ) : ℝ))
      set β := Real.sqrt (2 * (L : ℝ) / ((a * e : ℕ) : ℝ))
      have hβ_sq : β * β = 2 * (L : ℝ) / ((a * e : ℕ) : ℝ) := Real.mul_self_sqrt (by positivity)
      have ht1 : (1 / P) * α * (β * β) ≤
          (4 * Real.sqrt 2 * Real.sqrt (M : ℝ) * (L : ℝ)) /
            ((Q₀ : ℝ) * Real.sqrt ((b * d : ℕ) : ℝ) * (a : ℝ) * (e : ℝ)) := by
        have hα_eq : α = Real.sqrt 2 * Real.sqrt (M : ℝ) / Real.sqrt ((b * d : ℕ) : ℝ) := by
          dsimp [α]
          rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num)]
        rw [hβ_sq, hα_eq]
        calc
          (1 / P) * (Real.sqrt 2 * Real.sqrt (M : ℝ) / Real.sqrt ((b * d : ℕ) : ℝ)) *
              (2 * (L : ℝ) / ((a * e : ℕ) : ℝ))
            ≤ (2 / (Q₀ : ℝ)) * (Real.sqrt 2 * Real.sqrt (M : ℝ) / Real.sqrt ((b * d : ℕ) : ℝ)) *
                (2 * (L : ℝ) / ((a * e : ℕ) : ℝ)) := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hinvP_le (by positivity)) (by positivity)
          _ = (4 * Real.sqrt 2 * Real.sqrt (M : ℝ) * (L : ℝ)) /
                ((Q₀ : ℝ) * Real.sqrt ((b * d : ℕ) : ℝ) * (a : ℝ) * (e : ℝ)) := by
              push_cast; ring
      have ht2 : 2 * (β * β) = (4 * (L : ℝ)) / ((a : ℝ) * (e : ℝ)) := by
        rw [hβ_sq]; push_cast; ring
      have ht3 : 2 * α * β =
          (4 * Real.sqrt (M : ℝ) * Real.sqrt (L : ℝ)) /
            Real.sqrt (((a * b * d * e : ℕ) : ℝ)) := by
        have hα_eq : α = Real.sqrt 2 * Real.sqrt (M : ℝ) / Real.sqrt ((b * d : ℕ) : ℝ) := by
          dsimp [α]; rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num)]
        have hβ_eq : β = Real.sqrt 2 * Real.sqrt (L : ℝ) / Real.sqrt ((a * e : ℕ) : ℝ) := by
          dsimp [β]; rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num)]
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have hden : Real.sqrt ((b * d : ℕ) : ℝ) * Real.sqrt ((a * e : ℕ) : ℝ) =
            Real.sqrt (((a * b * d * e : ℕ) : ℝ)) := by
          rw [← Real.sqrt_mul (by positivity)]
          congr 1; push_cast; ring
        rw [hα_eq, hβ_eq]
        calc
          2 * (Real.sqrt 2 * Real.sqrt (M : ℝ) / Real.sqrt ((b * d : ℕ) : ℝ)) *
              (Real.sqrt 2 * Real.sqrt (L : ℝ) / Real.sqrt ((a * e : ℕ) : ℝ))
            = 2 * (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt (M : ℝ) * Real.sqrt (L : ℝ) /
                (Real.sqrt ((b * d : ℕ) : ℝ) * Real.sqrt ((a * e : ℕ) : ℝ)) := by ring
          _ = (4 * Real.sqrt (M : ℝ) * Real.sqrt (L : ℝ)) /
                Real.sqrt (((a * b * d * e : ℕ) : ℝ)) := by rw [hsq2, hden]; ring
      have ht4 : 4 * P * β ≤
          (4 * Real.sqrt 2 * (D : ℝ) * Real.sqrt (L : ℝ)) /
            ((a : ℝ) * (b : ℝ) * (L₀ : ℝ) * Real.sqrt ((a * e : ℕ) : ℝ)) := by
        have hβ_eq : β = Real.sqrt 2 * Real.sqrt (L : ℝ) / Real.sqrt ((a * e : ℕ) : ℝ) := by
          dsimp [β]; rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num)]
        rw [hβ_eq]
        calc
          4 * P * (Real.sqrt 2 * Real.sqrt (L : ℝ) / Real.sqrt ((a * e : ℕ) : ℝ))
            ≤ 4 * ((D : ℝ) / ((a : ℝ) * (b : ℝ) * (L₀ : ℝ))) *
                (Real.sqrt 2 * Real.sqrt (L : ℝ) / Real.sqrt ((a * e : ℕ) : ℝ)) := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hP_le_D (by norm_num)) (by positivity)
          _ = (4 * Real.sqrt 2 * (D : ℝ) * Real.sqrt (L : ℝ)) /
                ((a : ℝ) * (b : ℝ) * (L₀ : ℝ) * Real.sqrt ((a * e : ℕ) : ℝ)) := by ring
      have hid :
          (1 / P) * ((α + 2 * P) * v_L2 I_lo M v b d * ((β + 2 * P) * β)) =
            v_L2 I_lo M v b d * ((1 / P) * α * (β * β) + 2 * (β * β) + 2 * α * β + 4 * P * β) := by
        field_simp [hP_pos.ne']; ring
      rw [hid]
      dsimp [RHS_term]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      linarith only [ht1, ht2, ht3, ht4]
    have hEm_rhs_nn : 0 ≤ (Real.sqrt (2 * (M : ℝ) / ((b * d : ℕ) : ℝ)) + 2 * P) * v_L2 I_lo M v b d :=
      mul_nonneg (by positivity) (Real.sqrt_nonneg _)
    exact hpull_P.trans ((mul_le_mul_of_nonneg_left
      (hCS.trans (mul_le_mul hEm_bd hEn_bd (Real.sqrt_nonneg _) hEm_rhs_nn)) (by positivity)).trans hexpand)
  calc
    _ ≤ ∑ _s ∈ Finset.range K_dy, RHS_term := Finset.sum_le_sum hfiber
    _ = (K_dy : ℝ) * RHS_term := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = _ := by dsimp [RHS_term]; ring

/-- `∑_{e ≤ D} 1 / (e * lcm(d, e)) ≤ 2 * (1 + log d) / d`. -/
lemma sum_inv_mul_lcm_le (d D : ℕ) (hd : 1 ≤ d) (hD : 1 ≤ D) :
    ∑ e ∈ Finset.Icc 1 D, (1 : ℝ) / ((e : ℝ) * (Nat.lcm d e : ℝ)) ≤
      2 * (1 + Real.log (d : ℝ)) / (d : ℝ) := by
  let φ : ℕ → ℕ × ℕ := fun e => (Nat.gcd d e, e / Nat.gcd d e)
  let G : ℕ × ℕ → ℝ := fun p => (1 : ℝ) / ((d : ℝ) * (p.1 : ℝ) * ((p.2 : ℝ) ^ 2))
  have heq : ∀ e ∈ Finset.Icc 1 D,
      (1 : ℝ) / ((e : ℝ) * (Nat.lcm d e : ℝ)) = G (φ e) := by
    intro e he
    have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
    have hg_pos : 1 ≤ Nat.gcd d e := Nat.gcd_pos_of_pos_left e hd
    have hmul : e * Nat.lcm d e = d * Nat.gcd d e * (e / Nat.gcd d e) ^ 2 := by
      have hgl : Nat.gcd d e * Nat.lcm d e = d * e := Nat.gcd_mul_lcm d e
      have hge : Nat.gcd d e * (e / Nat.gcd d e) = e := Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)
      have hlcm : Nat.lcm d e = d * (e / Nat.gcd d e) := by
        apply Nat.eq_of_mul_eq_mul_left hg_pos
        calc Nat.gcd d e * Nat.lcm d e = d * e := hgl
          _ = d * (Nat.gcd d e * (e / Nat.gcd d e)) := by rw [hge]
          _ = Nat.gcd d e * (d * (e / Nat.gcd d e)) := by ring
      calc e * Nat.lcm d e
          = (Nat.gcd d e * (e / Nat.gcd d e)) * (d * (e / Nat.gcd d e)) := by rw [hge, hlcm]
        _ = d * Nat.gcd d e * (e / Nat.gcd d e) ^ 2 := by ring
    dsimp [G, φ]
    congr 1
    exact_mod_cast hmul
  have hinj : Set.InjOn φ (Finset.Icc 1 D : Set ℕ) := by
    intro e₁ _ e₂ _ h
    have h1 : Nat.gcd d e₁ = Nat.gcd d e₂ := congrArg Prod.fst h
    have h2 : e₁ / Nat.gcd d e₁ = e₂ / Nat.gcd d e₂ := congrArg Prod.snd h
    rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_right d e₁), ← Nat.mul_div_cancel' (Nat.gcd_dvd_right d e₂), h2, h1]
  have hmaps : ∀ e ∈ Finset.Icc 1 D, φ e ∈ d.divisors ×ˢ Finset.Icc 1 D := by
    intro e he
    have heI := Finset.mem_Icc.mp he
    have hg_pos : 1 ≤ Nat.gcd d e := Nat.gcd_pos_of_pos_left e hd
    dsimp [φ]
    rw [Finset.mem_product, Nat.mem_divisors, Finset.mem_Icc]
    exact ⟨⟨Nat.gcd_dvd_left d e, by omega⟩,
      ⟨Nat.div_pos (Nat.le_of_dvd heI.1 (Nat.gcd_dvd_right d e)) hg_pos,
       (Nat.div_le_self e _).trans heI.2⟩⟩
  have h1 : ∑ e ∈ Finset.Icc 1 D, (1 : ℝ) / ((e : ℝ) * (Nat.lcm d e : ℝ)) ≤
      ((1 : ℝ) / (d : ℝ)) * (∑ g ∈ d.divisors, (1 : ℝ) / (g : ℝ)) *
        (∑ e' ∈ Finset.Icc 1 D, (1 : ℝ) / ((e' : ℝ) ^ 2)) := by
    calc
      _ = ∑ e ∈ Finset.Icc 1 D, G (φ e) := Finset.sum_congr rfl heq
      _ = ∑ p ∈ (Finset.Icc 1 D).image φ, G p := (Finset.sum_image (g := φ) hinj).symm
      _ ≤ ∑ p ∈ d.divisors ×ˢ Finset.Icc 1 D, G p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
            (fun _ _ _ => by dsimp [G]; positivity)
      _ = ∑ g ∈ d.divisors, ∑ e' ∈ Finset.Icc 1 D, G (g, e') := Finset.sum_product _ _ _
      _ = _ := by
          symm
          rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e' _ => ?_
          dsimp [G]; ring
  have hg_sum : ∑ g ∈ d.divisors, (1 : ℝ) / (g : ℝ) ≤ 1 + Real.log (d : ℝ) := by
    have hsub : d.divisors ⊆ Finset.Icc 1 d := by
      intro g hg
      have hgd := (Nat.mem_divisors.mp hg).1
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hgd hd, Nat.le_of_dvd hd hgd⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
      (sum_inv_le_one_add_log d hd)
  have he'_sum : ∑ e' ∈ Finset.Icc 1 D, (1 : ℝ) / ((e' : ℝ) ^ 2) ≤ 2 := sum_inv_sq_le D
  have hnn_g : 0 ≤ ∑ g ∈ d.divisors, (1 : ℝ) / (g : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
  have hnn_e' : 0 ≤ ∑ e' ∈ Finset.Icc 1 D, (1 : ℝ) / ((e' : ℝ) ^ 2) := Finset.sum_nonneg (fun _ _ => by positivity)
  calc
    _ ≤ ((1 : ℝ) / (d : ℝ)) * (1 + Real.log (d : ℝ)) * 2 :=
        h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hg_sum (by positivity)) he'_sum hnn_e'
          (mul_nonneg (by positivity) (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ d by exact_mod_cast hd)])))
    _ = 2 * (1 + Real.log (d : ℝ)) / (d : ℝ) := by ring

/-- `∑_{e ≤ D} 1 / (√e * lcm(d, e)) ≤ 3 * τ(d) / d`. -/
lemma sum_inv_sqrt_mul_lcm_le (d D : ℕ) (hd : 1 ≤ d) (hD : 1 ≤ D) :
    ∑ e ∈ Finset.Icc 1 D, (1 : ℝ) / (Real.sqrt (e : ℝ) * (Nat.lcm d e : ℝ)) ≤
      3 * (tau d : ℝ) / (d : ℝ) := by
  let φ : ℕ → ℕ × ℕ := fun e => (Nat.gcd d e, e / Nat.gcd d e)
  let G : ℕ × ℕ → ℝ := fun p => (1 : ℝ) / ((d : ℝ) * ((p.2 : ℝ) ^ ((3 : ℝ) / 2)))
  have hle : ∀ e ∈ Finset.Icc 1 D,
      (1 : ℝ) / (Real.sqrt (e : ℝ) * (Nat.lcm d e : ℝ)) ≤ G (φ e) := by
    intro e he
    have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
    have hg_pos : 1 ≤ Nat.gcd d e := Nat.gcd_pos_of_pos_left e hd
    have he'_pos : 1 ≤ e / Nat.gcd d e := Nat.div_pos (Nat.le_of_dvd he1 (Nat.gcd_dvd_right d e)) hg_pos
    have hge : Nat.gcd d e * (e / Nat.gcd d e) = e := Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)
    have hlcm : Nat.lcm d e = d * (e / Nat.gcd d e) := by
      apply Nat.eq_of_mul_eq_mul_left hg_pos
      calc Nat.gcd d e * Nat.lcm d e = d * e := Nat.gcd_mul_lcm d e
        _ = d * (Nat.gcd d e * (e / Nat.gcd d e)) := by rw [hge]
        _ = Nat.gcd d e * (d * (e / Nat.gcd d e)) := by ring
    have he'_rpos : (0 : ℝ) < ((e / Nat.gcd d e : ℕ) : ℝ) := by exact_mod_cast he'_pos
    have hden_le : (d : ℝ) * (((e / Nat.gcd d e : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) ≤
        Real.sqrt (e : ℝ) * (Nat.lcm d e : ℝ) := by
      have hsq_e : Real.sqrt ((e / Nat.gcd d e : ℕ) : ℝ) ≤ Real.sqrt (e : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.div_le_self e _)
      have hpow32 : ((e / Nat.gcd d e : ℕ) : ℝ) ^ ((3 : ℝ) / 2) =
          Real.sqrt ((e / Nat.gcd d e : ℕ) : ℝ) * ((e / Nat.gcd d e : ℕ) : ℝ) := by
        rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num,
          Real.rpow_add he'_rpos, Real.rpow_one]
      rw [hlcm, Nat.cast_mul, hpow32]
      calc (d : ℝ) * (Real.sqrt ((e / Nat.gcd d e : ℕ) : ℝ) * ((e / Nat.gcd d e : ℕ) : ℝ))
          = Real.sqrt ((e / Nat.gcd d e : ℕ) : ℝ) * ((d : ℝ) * ((e / Nat.gcd d e : ℕ) : ℝ)) := by ring
        _ ≤ Real.sqrt (e : ℝ) * ((d : ℝ) * ((e / Nat.gcd d e : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hsq_e (by positivity)
    dsimp [G, φ]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) hden_le
  have hinj : Set.InjOn φ (Finset.Icc 1 D : Set ℕ) := by
    intro e₁ _ e₂ _ h
    have h1 : Nat.gcd d e₁ = Nat.gcd d e₂ := congrArg Prod.fst h
    have h2 : e₁ / Nat.gcd d e₁ = e₂ / Nat.gcd d e₂ := congrArg Prod.snd h
    rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_right d e₁), ← Nat.mul_div_cancel' (Nat.gcd_dvd_right d e₂), h2, h1]
  have hmaps : ∀ e ∈ Finset.Icc 1 D, φ e ∈ d.divisors ×ˢ Finset.Icc 1 D := by
    intro e he
    have heI := Finset.mem_Icc.mp he
    have hg_pos : 1 ≤ Nat.gcd d e := Nat.gcd_pos_of_pos_left e hd
    dsimp [φ]
    rw [Finset.mem_product, Nat.mem_divisors, Finset.mem_Icc]
    exact ⟨⟨Nat.gcd_dvd_left d e, by omega⟩,
      ⟨Nat.div_pos (Nat.le_of_dvd heI.1 (Nat.gcd_dvd_right d e)) hg_pos,
       (Nat.div_le_self e _).trans heI.2⟩⟩
  have h1 : ∑ e ∈ Finset.Icc 1 D, (1 : ℝ) / (Real.sqrt (e : ℝ) * (Nat.lcm d e : ℝ)) ≤
      ((tau d : ℝ) / (d : ℝ)) * ∑ e' ∈ Finset.Icc 1 D, (1 : ℝ) / ((e' : ℝ) ^ ((3 : ℝ) / 2)) := by
    calc
      _ ≤ ∑ e ∈ Finset.Icc 1 D, G (φ e) := Finset.sum_le_sum hle
      _ = ∑ p ∈ (Finset.Icc 1 D).image φ, G p := (Finset.sum_image (g := φ) hinj).symm
      _ ≤ ∑ p ∈ d.divisors ×ˢ Finset.Icc 1 D, G p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
            (fun _ _ _ => by dsimp [G]; positivity)
      _ = ∑ _g ∈ d.divisors, ∑ e' ∈ Finset.Icc 1 D, (1 : ℝ) / ((d : ℝ) * ((e' : ℝ) ^ ((3 : ℝ) / 2))) :=
          Finset.sum_product _ _ _
      _ = (tau d : ℝ) * ∑ e' ∈ Finset.Icc 1 D, (1 : ℝ) / ((d : ℝ) * ((e' : ℝ) ^ ((3 : ℝ) / 2))) := by
          rw [Finset.sum_const, nsmul_eq_mul]; rfl
      _ = ((tau d : ℝ) / (d : ℝ)) * ∑ e' ∈ Finset.Icc 1 D, (1 : ℝ) / ((e' : ℝ) ^ ((3 : ℝ) / 2)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e' _ => ?_; ring
  calc
    _ ≤ ((tau d : ℝ) / (d : ℝ)) * 3 :=
        h1.trans (mul_le_mul_of_nonneg_left (sum_inv_rpow_three_halves_le D) (by positivity))
    _ = 3 * (tau d : ℝ) / (d : ℝ) := by ring

/-- `∑_{b ≤ D, d ≤ D} ‖v_{b,d}‖_2^2 ≤ (log N)^(2 B_m) * ∑_{m ∈ I_lo} ‖v m‖^2`. -/
lemma sum_v_L2_sq_le (D N M : ℕ) (B_m : ℝ)
    (I_lo : Finset ℕ) (hI_sub : I_lo ⊆ Finset.Ioc M (2 * M))
    (hI_tau : ∀ m ∈ I_lo, (tau m : ℝ) ≤ (Real.log (N : ℝ)) ^ B_m)
    (hlogN_nn : 0 ≤ Real.log (N : ℝ))
    (v : ℕ → ℂ) :
    ∑ b ∈ Finset.Icc 1 D, ∑ d ∈ Finset.Icc 1 D, (v_L2 I_lo M v b d) ^ 2 ≤
      (Real.log (N : ℝ)) ^ (2 * B_m) * ∑ m ∈ I_lo, ‖v m‖ ^ 2 := by
  have hsingle : ∀ b ∈ Finset.Icc 1 D, ∀ d ∈ Finset.Icc 1 D,
      (v_L2 I_lo M v b d) ^ 2 =
        ∑ m ∈ I_lo, if (b * d) ∣ m then ‖v m‖ ^ 2 else 0 := by
    intro b hb d hd
    have hbd_pos : 1 ≤ b * d := Nat.mul_pos (Finset.mem_Icc.mp hb).1 (Finset.mem_Icc.mp hd).1
    unfold v_L2
    rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)), ← Finset.sum_filter]
    have hsub_eq :
        ∑ j ∈ Finset.Ioc (M / (b * d)) ((2 * M) / (b * d)), ‖v_sub I_lo v b d j‖ ^ 2 =
          ∑ j ∈ (Finset.Ioc (M / (b * d)) ((2 * M) / (b * d))).filter (fun j => (b * d) * j ∈ I_lo),
            ‖v ((b * d) * j)‖ ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold v_sub; split_ifs <;> simp
    rw [hsub_eq]
    refine Finset.sum_bij (fun j _ => (b * d) * j) ?_ ?_ ?_ ?_
    · intro j hj
      have hjf := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨hjf.2, dvd_mul_right (b * d) j⟩
    · intro j₁ _ j₂ _ heq
      exact Nat.eq_of_mul_eq_mul_left hbd_pos heq
    · intro m hm
      have hmf := Finset.mem_filter.mp hm
      have hmI := Finset.mem_Ioc.mp (hI_sub hmf.1)
      refine ⟨m / (b * d), ?_, Nat.mul_div_cancel' hmf.2⟩
      rw [Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨?_, Nat.div_le_div_right hmI.2⟩, by rw [Nat.mul_div_cancel' hmf.2]; exact hmf.1⟩
      by_contra hle
      push Not at hle
      have h1 : (M / (b * d)) * (b * d) ≤ M := Nat.div_mul_le_self M (b * d)
      have h2 : (m / (b * d)) * (b * d) = m := Nat.div_mul_cancel hmf.2
      have h3 : (m / (b * d)) * (b * d) ≤ (M / (b * d)) * (b * d) := Nat.mul_le_mul_right _ hle
      omega
    · intro _ _; rfl
  have h1 :
      ∑ b ∈ Finset.Icc 1 D, ∑ d ∈ Finset.Icc 1 D, (v_L2 I_lo M v b d) ^ 2 =
        ∑ m ∈ I_lo, ‖v m‖ ^ 2 *
          (((Finset.Icc 1 D ×ˢ Finset.Icc 1 D).filter (fun p => p.1 * p.2 ∣ m)).card : ℝ) := by
    calc
      _ = ∑ b ∈ Finset.Icc 1 D, ∑ d ∈ Finset.Icc 1 D,
            ∑ m ∈ I_lo, if (b * d) ∣ m then ‖v m‖ ^ 2 else 0 :=
          Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun d hd => hsingle b hb d hd
      _ = ∑ p ∈ Finset.Icc 1 D ×ˢ Finset.Icc 1 D,
            ∑ m ∈ I_lo, if (p.1 * p.2) ∣ m then ‖v m‖ ^ 2 else 0 := by
          rw [Finset.sum_product]
      _ = ∑ m ∈ I_lo, ∑ p ∈ Finset.Icc 1 D ×ˢ Finset.Icc 1 D,
            if (p.1 * p.2) ∣ m then ‖v m‖ ^ 2 else 0 := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [h1, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  have hm_pos : 1 ≤ m := by have := (Finset.mem_Ioc.mp (hI_sub hm)).1; omega
  have hsub_div :
      (Finset.Icc 1 D ×ˢ Finset.Icc 1 D).filter (fun p => p.1 * p.2 ∣ m) ⊆
        m.divisors ×ˢ m.divisors := by
    intro p hp
    have hpf := Finset.mem_filter.mp hp
    rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors]
    exact ⟨⟨dvd_trans (dvd_mul_right p.1 p.2) hpf.2, by omega⟩,
      ⟨dvd_trans (dvd_mul_left p.2 p.1) hpf.2, by omega⟩⟩
  have hcard_le :
      (((Finset.Icc 1 D ×ˢ Finset.Icc 1 D).filter (fun p => p.1 * p.2 ∣ m)).card : ℝ) ≤
        (Real.log (N : ℝ)) ^ (2 * B_m) := by
    have hc1 : (((Finset.Icc 1 D ×ˢ Finset.Icc 1 D).filter (fun p => p.1 * p.2 ∣ m)).card : ℝ) ≤
        (tau m : ℝ) ^ 2 := by
      have h := Finset.card_le_card hsub_div
      rw [Finset.card_product, ← sq] at h
      exact_mod_cast h
    have hc2 : (tau m : ℝ) ^ 2 ≤ (Real.log (N : ℝ)) ^ (2 * B_m) := by
      calc (tau m : ℝ) ^ 2 ≤ ((Real.log (N : ℝ)) ^ B_m) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (hI_tau m hm) 2
        _ = (Real.log (N : ℝ)) ^ (2 * B_m) := by
            rw [← Real.rpow_natCast ((Real.log (N : ℝ)) ^ B_m) 2,
              ← Real.rpow_mul hlogN_nn, mul_comm B_m]; norm_num
    exact hc1.trans hc2
  rw [mul_comm (‖v m‖ ^ 2)]
  exact mul_le_mul_of_nonneg_right hcard_le (sq_nonneg _)

/-- Cauchy-Schwarz helper: `∑_{b,d ≤ D} V b d / (√b * d * √d) ≤ 2 * E_v * log N`. -/
lemma cs_bd_sqrt_b_d_three_halves (D N : ℕ) (hD1 : 1 ≤ D) (hDN : D ≤ N) (hlogN_ge2 : 2 ≤ Real.log (N : ℝ))
    (V : ℕ → ℕ → ℝ) (hV_nn : ∀ b d, 0 ≤ V b d) :
    ∑ b ∈ Finset.Icc 1 D, ∑ d ∈ Finset.Icc 1 D,
        V b d / (Real.sqrt ((b * d : ℕ) : ℝ) * (d : ℝ)) ≤
      2 * Real.sqrt (∑ b ∈ Finset.Icc 1 D, ∑ d ∈ Finset.Icc 1 D, (V b d) ^ 2) * Real.log (N : ℝ) := by
  let S := Finset.Icc 1 D ×ˢ Finset.Icc 1 D
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun p => V p.1 p.2) (fun p => (1 : ℝ) / (Real.sqrt ((p.1 * p.2 : ℕ) : ℝ) * (p.2 : ℝ)))
  have hsqrt := Real.sqrt_le_sqrt hcs
  have hlhs_eq : ∑ p ∈ S, V p.1 p.2 * ((1 : ℝ) / (Real.sqrt ((p.1 * p.2 : ℕ) : ℝ) * (p.2 : ℝ))) =
      ∑ b ∈ Finset.Icc 1 D, ∑ d ∈ Finset.Icc 1 D, V b d / (Real.sqrt ((b * d : ℕ) : ℝ) * (d : ℝ)) := by
    dsimp [S]; rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => by ring
  rw [hlhs_eq, Real.sqrt_sq (Finset.sum_nonneg (fun b _ => Finset.sum_nonneg (fun d _ =>
      div_nonneg (hV_nn b d) (by positivity)))),
    Real.sqrt_mul (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at hsqrt
  have hE_eq : ∑ p ∈ S, (V p.1 p.2) ^ 2 = ∑ b ∈ Finset.Icc 1 D, ∑ d ∈ Finset.Icc 1 D, (V b d) ^ 2 := by
    dsimp [S]; rw [Finset.sum_product]
  rw [hE_eq] at hsqrt
  have hw_le : ∑ p ∈ S, ((1 : ℝ) / (Real.sqrt ((p.1 * p.2 : ℕ) : ℝ) * (p.2 : ℝ))) ^ 2 ≤
      4 * (Real.log (N : ℝ)) ^ 2 := by
    dsimp [S]; rw [Finset.sum_product]
    have hpt : ∀ b ∈ Finset.Icc 1 D, ∀ d ∈ Finset.Icc 1 D,
        ((1 : ℝ) / (Real.sqrt ((b * d : ℕ) : ℝ) * (d : ℝ))) ^ 2 ≤
          ((1 : ℝ) / (b : ℝ)) * ((1 : ℝ) / ((d : ℝ) ^ 2)) := by
      intro b hb d hd
      have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity), Nat.cast_mul]
      rw [div_mul_div_comm, one_mul]
      apply div_le_div_of_nonneg_left zero_le_one (by positivity)
      nlinarith only [hd_ge1, show (0 : ℝ) < (b : ℝ) * ((d : ℝ) ^ 2) by positivity]
    have hsum_le : ∑ b ∈ Finset.Icc 1 D, ∑ d ∈ Finset.Icc 1 D,
        ((1 : ℝ) / (Real.sqrt ((b * d : ℕ) : ℝ) * (d : ℝ))) ^ 2 ≤
        (∑ b ∈ Finset.Icc 1 D, (1 : ℝ) / (b : ℝ)) * (∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / ((d : ℝ) ^ 2)) := by
      calc
        _ ≤ ∑ b ∈ Finset.Icc 1 D, ∑ d ∈ Finset.Icc 1 D, ((1 : ℝ) / (b : ℝ)) * ((1 : ℝ) / ((d : ℝ) ^ 2)) :=
            Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun d hd => hpt b hb d hd
        _ = _ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
    have hlogD : Real.log (D : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by exact_mod_cast hD1) (by exact_mod_cast hDN)
    have hb_sum : ∑ b ∈ Finset.Icc 1 D, (1 : ℝ) / (b : ℝ) ≤ 2 * Real.log (N : ℝ) := by
      have := sum_inv_le_one_add_log D hD1; linarith only [this, hlogD, hlogN_ge2]
    have hd_sum : ∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / ((d : ℝ) ^ 2) ≤ 2 := sum_inv_sq_le D
    have h1 := hsum_le.trans (mul_le_mul hb_sum hd_sum
      (Finset.sum_nonneg (fun _ _ => by positivity)) (by linarith only [hlogN_ge2]))
    nlinarith only [h1, hlogN_ge2]
  have hsqrt_w : Real.sqrt (∑ p ∈ S, ((1 : ℝ) / (Real.sqrt ((p.1 * p.2 : ℕ) : ℝ) * (p.2 : ℝ))) ^ 2) ≤
      2 * Real.log (N : ℝ) := by
    have h1 := Real.sqrt_le_sqrt hw_le
    rw [show (4 : ℝ) * (Real.log (N : ℝ)) ^ 2 = (2 * Real.log (N : ℝ)) ^ 2 by ring,
      Real.sqrt_sq (by linarith only [hlogN_ge2])] at h1
    exact h1
  calc
    _ ≤ Real.sqrt (∑ b ∈ Finset.Icc 1 D, ∑ d ∈ Finset.Icc 1 D, (V b d) ^ 2) * (2 * Real.log (N : ℝ)) :=
        hsqrt.trans (mul_le_mul_of_nonneg_left hsqrt_w (Real.sqrt_nonneg _))
    _ = 2 * Real.sqrt (∑ b ∈ Finset.Icc 1 D, ∑ d ∈ Finset.Icc 1 D, (V b d) ^ 2) * Real.log (N : ℝ) := by ring

/-- Cauchy-Schwarz helper: `∑_{b,d ≤ D} V b d / (b * d) ≤ 2 * E_v`. -/
lemma cs_bd_inv_bd (D : ℕ) (V : ℕ → ℕ → ℝ) (hV_nn : ∀ b d, 0 ≤ V b d) :
    ∑ b ∈ Finset.Icc 1 D, ∑ d ∈ Finset.Icc 1 D, V b d / ((b : ℝ) * (d : ℝ)) ≤
      2 * Real.sqrt (∑ b ∈ Finset.Icc 1 D, ∑ d ∈ Finset.Icc 1 D, (V b d) ^ 2) := by
  let S := Finset.Icc 1 D ×ˢ Finset.Icc 1 D
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun p => V p.1 p.2) (fun p => (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)))
  have hsqrt := Real.sqrt_le_sqrt hcs
  have hlhs_eq : ∑ p ∈ S, V p.1 p.2 * ((1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ))) =
      ∑ b ∈ Finset.Icc 1 D, ∑ d ∈ Finset.Icc 1 D, V b d / ((b : ℝ) * (d : ℝ)) := by
    dsimp [S]; rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => by ring
  rw [hlhs_eq, Real.sqrt_sq (Finset.sum_nonneg (fun b _ => Finset.sum_nonneg (fun d _ =>
      div_nonneg (hV_nn b d) (by positivity)))),
    Real.sqrt_mul (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at hsqrt
  have hE_eq : ∑ p ∈ S, (V p.1 p.2) ^ 2 = ∑ b ∈ Finset.Icc 1 D, ∑ d ∈ Finset.Icc 1 D, (V b d) ^ 2 := by
    dsimp [S]; rw [Finset.sum_product]
  rw [hE_eq] at hsqrt
  have hw_le : ∑ p ∈ S, ((1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ))) ^ 2 ≤ 4 := by
    dsimp [S]; rw [Finset.sum_product]
    have hfac : ∑ b ∈ Finset.Icc 1 D, ∑ d ∈ Finset.Icc 1 D, ((1 : ℝ) / ((b : ℝ) * (d : ℝ))) ^ 2 =
        (∑ b ∈ Finset.Icc 1 D, (1 : ℝ) / ((b : ℝ) ^ 2)) * (∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / ((d : ℝ) ^ 2)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [hfac]
    have h2 := sum_inv_sq_le D
    have hnn : 0 ≤ ∑ b ∈ Finset.Icc 1 D, (1 : ℝ) / ((b : ℝ) ^ 2) := Finset.sum_nonneg (fun _ _ => by positivity)
    nlinarith only [h2, hnn]
  have hsqrt_w : Real.sqrt (∑ p ∈ S, ((1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ))) ^ 2) ≤ 2 := by
    have h1 := Real.sqrt_le_sqrt hw_le
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h1
    exact h1
  calc
    _ ≤ Real.sqrt (∑ b ∈ Finset.Icc 1 D, ∑ d ∈ Finset.Icc 1 D, (V b d) ^ 2) * 2 :=
        hsqrt.trans (mul_le_mul_of_nonneg_left hsqrt_w (Real.sqrt_nonneg _))
    _ = 2 * Real.sqrt (∑ b ∈ Finset.Icc 1 D, ∑ d ∈ Finset.Icc 1 D, (V b d) ^ 2) := by ring

/-- Cauchy-Schwarz helper for Term 2: `∑_{b ∈ N.divisors ∩ [1,D], d ≤ D} V b d / d ≤ √(2 * τ(N)) * E_v`. -/
lemma cs_bd_div_N_inv_d (D N : ℕ) (hN1 : 1 ≤ N) (V : ℕ → ℕ → ℝ) (hV_nn : ∀ b d, 0 ≤ V b d) :
    ∑ b ∈ N.divisors.filter (· ≤ D), ∑ d ∈ Finset.Icc 1 D, V b d / (d : ℝ) ≤
      Real.sqrt (2 * (tau N : ℝ)) *
        Real.sqrt (∑ b ∈ Finset.Icc 1 D, ∑ d ∈ Finset.Icc 1 D, (V b d) ^ 2) := by
  let S := (N.divisors.filter (· ≤ D)) ×ˢ Finset.Icc 1 D
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun p => V p.1 p.2) (fun p => (1 : ℝ) / (p.2 : ℝ))
  have hsqrt := Real.sqrt_le_sqrt hcs
  have hlhs_eq : ∑ p ∈ S, V p.1 p.2 * ((1 : ℝ) / (p.2 : ℝ)) =
      ∑ b ∈ N.divisors.filter (· ≤ D), ∑ d ∈ Finset.Icc 1 D, V b d / (d : ℝ) := by
    dsimp [S]; rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => by ring
  rw [hlhs_eq, Real.sqrt_sq (Finset.sum_nonneg (fun b _ => Finset.sum_nonneg (fun d _ =>
      div_nonneg (hV_nn b d) (by positivity)))),
    Real.sqrt_mul (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at hsqrt
  have hsub_b : N.divisors.filter (· ≤ D) ⊆ Finset.Icc 1 D := by
    intro b hb
    have hbf := Finset.mem_filter.mp hb
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hbf.1).1 hN1, hbf.2⟩
  have hE_le : ∑ p ∈ S, (V p.1 p.2) ^ 2 ≤ ∑ b ∈ Finset.Icc 1 D, ∑ d ∈ Finset.Icc 1 D, (V b d) ^ 2 := by
    dsimp [S]; rw [Finset.sum_product]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub_b (fun _ _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hw_le : ∑ p ∈ S, ((1 : ℝ) / (p.2 : ℝ)) ^ 2 ≤ 2 * (tau N : ℝ) := by
    dsimp [S]; rw [Finset.sum_product]
    have h1 : ∑ _b ∈ N.divisors.filter (· ≤ D), ∑ d ∈ Finset.Icc 1 D, ((1 : ℝ) / (d : ℝ)) ^ 2 =
        ((N.divisors.filter (· ≤ D)).card : ℝ) * ∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / ((d : ℝ) ^ 2) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      congr 1; refine Finset.sum_congr rfl fun d _ => by ring
    rw [h1]
    have hcard : ((N.divisors.filter (· ≤ D)).card : ℝ) ≤ (tau N : ℝ) := by
      unfold tau; exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have hd_sum := sum_inv_sq_le D
    calc
      ((N.divisors.filter (· ≤ D)).card : ℝ) * ∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / ((d : ℝ) ^ 2)
        ≤ (tau N : ℝ) * 2 := mul_le_mul hcard hd_sum (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
      _ = 2 * (tau N : ℝ) := by ring
  calc
    _ ≤ Real.sqrt (∑ b ∈ Finset.Icc 1 D, ∑ d ∈ Finset.Icc 1 D, (V b d) ^ 2) * Real.sqrt (2 * (tau N : ℝ)) :=
        hsqrt.trans (mul_le_mul (Real.sqrt_le_sqrt hE_le) (Real.sqrt_le_sqrt hw_le) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ = _ := mul_comm _ _

/-- Main large-conductor (`q > Q0`) L2 clearance theorem. -/
theorem H_large_L2_bound (δ A B_m C_star : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hA : 0 < A) (hBm : 0 ≤ B_m) (hCs : 0 ≤ C_star) :
    ∃ (B₀ B_D K N₀ : ℝ), 0 < B₀ ∧ 0 < B_D ∧ 0 < K ∧ Real.exp 2 ≤ N₀ ∧
      ∀ (N M L D : ℕ) (c : ℕ → ℝ),
        N₀ ≤ (N : ℝ) → (N : ℝ) ^ δ ≤ (M : ℝ) → (N : ℝ) ^ δ ≤ (L : ℝ) →
        (M : ℝ) * (L : ℝ) ≤ (N : ℝ) / 4 →
        (D : ℝ) ≤ Real.sqrt ((M * L : ℕ) : ℝ) / (Real.log (N : ℝ)) ^ B_D →
        (∀ r : ℕ, 1 ≤ r → |c r| ≤ (Real.log (N : ℝ)) ^ C_star) →
        let Q₀ : ℕ := ⌊(Real.log (N : ℝ)) ^ B₀⌋₊
        let I_lo := (Finset.Ioc M (2 * M)).filter (fun m => (tau m : ℝ) ≤ (Real.log (N : ℝ)) ^ B_m)
        (∑ m ∈ I_lo, ‖H_band D N L (fun q => ¬ q ≤ Q₀) c m‖ ^ 2) / (M : ℝ) ≤
          K * ((L : ℝ) ^ 2) / (Real.log (N : ℝ)) ^ A := by
  let B₀ : ℝ := B_m + C_star + A / 2 + 10
  let B_D : ℝ := B_m + C_star + A / 2 + 10
  obtain ⟨Cdiv, hCdiv, hdiv⟩ := tau_le_rpow (δ / 8) (by positivity)
  let E_pow : ℝ := B_m + C_star + A / 2 + 10
  have hlim : Filter.Tendsto (fun x : ℝ => (Real.log x) ^ E_pow / x ^ (δ / 4))
      Filter.atTop (nhds 0) :=
    isLittleO_log_rpow_rpow_atTop E_pow (by positivity : (0 : ℝ) < δ / 4) |>.tendsto_div_nhds_zero
  obtain ⟨Npow, hNpow⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds zero_lt_one))
  let N₀ : ℝ := max Npow (Real.exp 2)
  let K_half : ℝ := 60 * (128 * Real.sqrt 2 + 32 * Real.sqrt 2 * Real.sqrt Cdiv +
      24 * Cdiv ^ 2 + 72 * Real.sqrt 2)
  refine ⟨B₀, B_D, K_half ^ 2, N₀, by dsimp [B₀]; positivity, by dsimp [B_D]; positivity,
    by dsimp [K_half]; positivity, le_max_right _ _, ?_⟩
  intro N M L D c hN hM hL hML hD hc Q₀ I_lo
  have hN_pow : Npow ≤ (N : ℝ) := (le_max_left _ _).trans hN
  have hN_e2 : Real.exp 2 ≤ (N : ℝ) := (le_max_right _ _).trans hN
  have hlogN_ge2 : 2 ≤ Real.log (N : ℝ) := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hN_e2
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith only [hlogN_ge2]
  have hN_ge2 : 2 ≤ N := by
    have : (2 : ℝ) ≤ (N : ℝ) := by
      have := Real.exp_one_gt_d9
      have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    exact_mod_cast this
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hM_pos : 1 ≤ M := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ δ := Real.one_le_rpow (by exact_mod_cast le_trans (by norm_num : 1 ≤ 2) hN_ge2) hδ0.le
    exact_mod_cast h1.trans hM
  have hL_pos : 1 ≤ L := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ δ := Real.one_le_rpow (by exact_mod_cast le_trans (by norm_num : 1 ≤ 2) hN_ge2) hδ0.le
    exact_mod_cast h1.trans hL
  have hM_rpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hL_rpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hDN : D ≤ N := by
    have hden : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ B_D :=
      Real.one_le_rpow (by linarith only [hlogN_ge2]) (by dsimp [B_D]; positivity)
    have h1 : (D : ℝ) ≤ Real.sqrt ((M * L : ℕ) : ℝ) := hD.trans (div_le_self (Real.sqrt_nonneg _) hden)
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (by norm_num : 1 ≤ 2) hN_ge2
    have hsq : ((M * L : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by push_cast; nlinarith only [hML, hN1]
    have h2 : Real.sqrt ((M * L : ℕ) : ℝ) ≤ (N : ℝ) :=
      (Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_sq hN_pos.le])
    exact_mod_cast h1.trans h2
  set S₂ : ℝ := ∑ m ∈ I_lo, ‖H_band D N L (fun q => ¬ q ≤ Q₀) c m‖ ^ 2
  have hS₂_nn : 0 ≤ S₂ := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  by_cases hD0 : D = 0
  · have hH0 : ∀ m, H_band D N L (fun q => ¬ q ≤ Q₀) c m = 0 := by
      intro m; unfold H_band; rw [hD0]; simp
    have hS0 : S₂ = 0 := Finset.sum_eq_zero (fun m _ => by rw [hH0 m, norm_zero]; norm_num)
    rw [hS0, zero_div]; positivity
  have hD1 : 1 ≤ D := Nat.one_le_iff_ne_zero.mpr hD0
  by_cases hS₂_zero : S₂ = 0
  · rw [hS₂_zero, zero_div]; positivity
  have hS₂_pos : 0 < S₂ := lt_of_le_of_ne hS₂_nn (Ne.symm hS₂_zero)
  have hlogB₀_ge2 : 2 ≤ (Real.log (N : ℝ)) ^ B₀ := by
    calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (Real.log (N : ℝ)) ^ (1 : ℝ) := by rw [Real.rpow_one, Real.rpow_one]; exact hlogN_ge2
      _ ≤ (Real.log (N : ℝ)) ^ B₀ :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogN_ge2]) (by dsimp [B₀]; linarith only [hBm, hCs, hA])
  have hQ₀_pos : 1 ≤ Q₀ := by dsimp [Q₀]; exact Nat.le_floor (by norm_num; linarith only [hlogB₀_ge2])
  have hQ₀_ge_half : (Real.log (N : ℝ)) ^ B₀ / 2 ≤ (Q₀ : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((Real.log (N : ℝ)) ^ B₀)
    dsimp [Q₀]; linarith only [hlt, hlogB₀_ge2]
  have hinv_Q₀ : 1 / (Q₀ : ℝ) ≤ 2 / (Real.log (N : ℝ)) ^ B₀ := by
    rw [div_le_div_iff₀ (by exact_mod_cast hQ₀_pos : (0 : ℝ) < (Q₀ : ℝ)) (by positivity)]
    linarith only [hQ₀_ge_half]
  have hlog_crush : (Real.log (N : ℝ)) ^ E_pow ≤ (N : ℝ) ^ (δ / 4) := by
    have h := hNpow (N : ℝ) hN_pow
    rw [div_lt_one (by positivity)] at h
    exact h.le
  -- Duality vector v(m) = star(H(m)) / √S₂
  let v : ℕ → ℂ := fun m => star (H_band D N L (fun q => ¬ q ≤ Q₀) c m) / (Real.sqrt S₂ : ℂ)
  have hv_norm_sq : ∑ m ∈ I_lo, ‖v m‖ ^ 2 = 1 := by
    have h1 : ∀ m, ‖v m‖ ^ 2 = ‖H_band D N L (fun q => ¬ q ≤ Q₀) c m‖ ^ 2 / S₂ := by
      intro m; dsimp [v]
      rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        div_pow, Real.sq_sqrt hS₂_nn]
    simp_rw [h1, ← Finset.sum_div]
    exact div_self hS₂_pos.ne'
  have hsqrt_S₂_eq : Real.sqrt S₂ = ‖∑ m ∈ I_lo, v m * H_band D N L (fun q => ¬ q ≤ Q₀) c m‖ := by
    have hval : ∑ m ∈ I_lo, v m * H_band D N L (fun q => ¬ q ≤ Q₀) c m = (Real.sqrt S₂ : ℂ) := by
      have hterm : ∀ m, v m * H_band D N L (fun q => ¬ q ≤ Q₀) c m =
          ((‖H_band D N L (fun q => ¬ q ≤ Q₀) c m‖ ^ 2 : ℝ) : ℂ) / (Real.sqrt S₂ : ℂ) := by
        intro m; dsimp [v]; rw [div_mul_eq_mul_div]; congr 1
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp_rw [hterm, ← Finset.sum_div]
      have hsum_cast : (∑ m ∈ I_lo, ((‖H_band D N L (fun q => ¬ q ≤ Q₀) c m‖ ^ 2 : ℝ) : ℂ)) = (S₂ : ℂ) := by
        dsimp [S₂]; push_cast; rfl
      rw [hsum_cast]
      have hsq : (S₂ : ℂ) = (Real.sqrt S₂ : ℂ) * (Real.sqrt S₂ : ℂ) := by
        exact_mod_cast (Real.mul_self_sqrt hS₂_nn).symm
      have hne : (Real.sqrt S₂ : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hS₂_pos).ne'
      rw [hsq, mul_div_cancel_right₀ _ hne]
    rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  let V : ℕ → ℕ → ℝ := fun b d => v_L2 I_lo M v b d
  have hV_nn : ∀ b d, 0 ≤ V b d := fun b d => Real.sqrt_nonneg _
  have hv_energy : ∑ b ∈ Finset.Icc 1 D, ∑ d ∈ Finset.Icc 1 D, (V b d) ^ 2 ≤ (Real.log (N : ℝ)) ^ (2 * B_m) := by
    have h := sum_v_L2_sq_le D N M B_m I_lo (Finset.filter_subset _ _)
      (fun m hm => (Finset.mem_filter.mp hm).2) hlogN_pos.le v
    rw [hv_norm_sq, mul_one] at h; exact h
  have hsqrt_energy : Real.sqrt (∑ b ∈ Finset.Icc 1 D, ∑ d ∈ Finset.Icc 1 D, (V b d) ^ 2) ≤
      (Real.log (N : ℝ)) ^ B_m := by
    have h1 := Real.sqrt_le_sqrt hv_energy
    have h2 : Real.sqrt ((Real.log (N : ℝ)) ^ (2 * B_m)) = (Real.log (N : ℝ)) ^ B_m := by
      rw [show (2 * B_m : ℝ) = B_m * (2 : ℕ) by push_cast; ring,
        Real.rpow_mul hlogN_pos.le, Real.rpow_natCast, Real.sqrt_sq (by positivity)]
    rwa [h2] at h1
  have hKdy_le : ((Nat.log 2 D + 1 : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have hpow : ((2 ^ Nat.log 2 D : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Nat.pow_log_le_self 2 hD0).trans hDN
    have hlog2 : (Nat.log 2 D : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
      have h1 := Real.log_le_log (by positivity : (0 : ℝ) < ((2 ^ Nat.log 2 D : ℕ) : ℝ)) hpow
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1; exact h1
    have hlog2_gt := Real.log_two_gt_d9
    have hNatLog : (Nat.log 2 D : ℝ) ≤ 2 * Real.log (N : ℝ) - 1 := by
      nlinarith only [hlog2, hlogN_ge2, hlog2_gt]
    push_cast; linarith only [hNatLog]
  have htot_L₀ : ∀ d ∈ Finset.Icc 1 D, ∀ e ∈ Finset.Icc 1 D,
      (1 : ℝ) / (Nat.totient (Nat.lcm d e) : ℝ) ≤ 5 * Real.log (N : ℝ) / (Nat.lcm d e : ℝ) := by
    intro d hd e he
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
    have hL1 : 1 ≤ Nat.lcm d e := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
    have hLD2 : Nat.lcm d e ≤ N ^ 2 := by
      have h1 : Nat.lcm d e ≤ d * e := Nat.lcm_le_mul (by omega) (by omega)
      have h2 : d * e ≤ D * D := Nat.mul_le_mul (Finset.mem_Icc.mp hd).2 (Finset.mem_Icc.mp he).2
      have h3 : D * D ≤ N * N := Nat.mul_le_mul hDN hDN
      simpa [sq] using h1.trans (h2.trans h3)
    have hdt := div_totient_le_log hL1
    have hlogL : Real.log ((Nat.lcm d e : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
      have h1 := Real.log_le_log (by exact_mod_cast hL1 : (0 : ℝ) < (Nat.lcm d e : ℝ))
        (by exact_mod_cast hLD2 : ((Nat.lcm d e : ℕ) : ℝ) ≤ ((N ^ 2 : ℕ) : ℝ))
      rw [Nat.cast_pow, Real.log_pow] at h1; push_cast at h1; exact h1
    have hnum : 1 + 2 * Real.log ((Nat.lcm d e : ℕ) : ℝ) ≤ 5 * Real.log (N : ℝ) := by
      linarith only [hlogL, hlogN_ge2]
    have h1 : (1 : ℝ) / (Nat.totient (Nat.lcm d e) : ℝ) =
        ((Nat.lcm d e : ℝ) / (Nat.totient (Nat.lcm d e) : ℝ)) / (Nat.lcm d e : ℝ) := by
      field_simp [(by exact_mod_cast hL1 : (0 : ℝ) < (Nat.lcm d e : ℝ)).ne']
    rw [h1]
    exact div_le_div_of_nonneg_right (hdt.trans hnum) (by positivity)
  -- Define the 4 non-negative summands over (a, b, d, e)
  let T1 (a b d e : ℕ) : ℝ :=
    (V b d / (Nat.lcm d e : ℝ)) *
      ((4 * Real.sqrt 2 * Real.sqrt (M : ℝ) * (L : ℝ)) /
        ((Q₀ : ℝ) * Real.sqrt ((b * d : ℕ) : ℝ) * (a : ℝ) * (e : ℝ)))
  let T2 (a b d e : ℕ) : ℝ :=
    (V b d / (Nat.lcm d e : ℝ)) * ((4 * (L : ℝ)) / ((a : ℝ) * (e : ℝ)))
  let T3 (a b d e : ℕ) : ℝ :=
    (V b d / (Nat.lcm d e : ℝ)) *
      ((4 * Real.sqrt (M : ℝ) * Real.sqrt (L : ℝ)) / Real.sqrt (((a * b * d * e : ℕ) : ℝ)))
  let T4 (a b d e : ℕ) : ℝ :=
    (V b d / (Nat.lcm d e : ℝ)) *
      ((4 * Real.sqrt 2 * (D : ℝ) * Real.sqrt (L : ℝ)) /
        ((a : ℝ) * (b : ℝ) * (Nat.lcm d e : ℝ) * Real.sqrt ((a * e : ℕ) : ℝ)))
  have hT_nn : ∀ a b d e, 0 ≤ T1 a b d e ∧ 0 ≤ T2 a b d e ∧ 0 ≤ T3 a b d e ∧ 0 ≤ T4 a b d e := by
    intro a b d e; refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [T1, T2, T3, T4, V, v_L2] <;> positivity
  -- Triangle inequality + W_coeff_norm_le + dyadic_q_block_bound!
  have hbilin_le :
      Real.sqrt S₂ ≤
        60 * (Real.log (N : ℝ)) ^ (C_star + 4) *
          ( (∑ a ∈ N.divisors.filter (· ≤ D), ∑ b ∈ (N / a).divisors.filter (· ≤ D),
              ∑ d ∈ Finset.Icc 1 D, ∑ e ∈ Finset.Icc 1 D, T1 a b d e)
          + (∑ a ∈ N.divisors.filter (· ≤ D), ∑ b ∈ (N / a).divisors.filter (· ≤ D),
              ∑ d ∈ Finset.Icc 1 D, ∑ e ∈ Finset.Icc 1 D, T2 a b d e)
          + (∑ a ∈ N.divisors.filter (· ≤ D), ∑ b ∈ (N / a).divisors.filter (· ≤ D),
              ∑ d ∈ Finset.Icc 1 D, ∑ e ∈ Finset.Icc 1 D, T3 a b d e)
          + (∑ a ∈ N.divisors.filter (· ≤ D), ∑ b ∈ (N / a).divisors.filter (· ≤ D),
              ∑ d ∈ Finset.Icc 1 D, ∑ e ∈ Finset.Icc 1 D, T4 a b d e) ) := by
    rw [hsqrt_S₂_eq, H_large_bilinear_identity D N M L Q₀ (by omega) c I_lo (Finset.filter_subset _ _) v]
    have h4sum :
        (∑ a ∈ N.divisors.filter (· ≤ D), ∑ b ∈ (N / a).divisors.filter (· ≤ D),
          ∑ d ∈ Finset.Icc 1 D, ∑ e ∈ Finset.Icc 1 D,
            (T1 a b d e + T2 a b d e + T3 a b d e + T4 a b d e)) =
        (∑ a ∈ N.divisors.filter (· ≤ D), ∑ b ∈ (N / a).divisors.filter (· ≤ D),
          ∑ d ∈ Finset.Icc 1 D, ∑ e ∈ Finset.Icc 1 D, T1 a b d e)
        + (∑ a ∈ N.divisors.filter (· ≤ D), ∑ b ∈ (N / a).divisors.filter (· ≤ D),
          ∑ d ∈ Finset.Icc 1 D, ∑ e ∈ Finset.Icc 1 D, T2 a b d e)
        + (∑ a ∈ N.divisors.filter (· ≤ D), ∑ b ∈ (N / a).divisors.filter (· ≤ D),
          ∑ d ∈ Finset.Icc 1 D, ∑ e ∈ Finset.Icc 1 D, T3 a b d e)
        + (∑ a ∈ N.divisors.filter (· ≤ D), ∑ b ∈ (N / a).divisors.filter (· ≤ D),
          ∑ d ∈ Finset.Icc 1 D, ∑ e ∈ Finset.Icc 1 D, T4 a b d e) := by
      simp_rw [Finset.sum_add_distrib]
    rw [← h4sum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb => ?_)
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e he => ?_)
    have ha1 : 1 ≤ a := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (Finset.mem_filter.mp ha).1).1 (by omega)
    have hb1 : 1 ≤ b := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (Finset.mem_filter.mp hb).1).1
      (Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp (Finset.mem_filter.mp ha).1).1) ha1)
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
    have hL1 : 1 ≤ Nat.lcm d e := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
    have hq_step :
        ‖∑ q ∈ Finset.Ioc Q₀ (D / (a * b * Nat.lcm d e)),
          if hq0 : q = 0 then (0 : ℂ) else
            letI : NeZero q := ⟨hq0⟩
            ∑ χ ∈ primSet q, W_coeff D N a b d e q c χ * S_m_sum I_lo M v b d q χ * S_n_sum L a b e q χ‖ ≤
        (6 * (Real.log (N : ℝ)) ^ (C_star + 2) / (Nat.totient (Nat.lcm d e) : ℝ)) *
          ∑ q ∈ Finset.Ioc Q₀ (D / (a * b * Nat.lcm d e)),
            if hq0 : q = 0 then (0 : ℝ) else
              letI : NeZero q := ⟨hq0⟩
              ((1 : ℝ) / (Nat.totient q : ℝ)) *
                ∑ χ ∈ primSet q, ‖S_m_sum I_lo M v b d q χ‖ * ‖S_n_sum L a b e q χ‖ := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq => ?_)
      by_cases hq0 : q = 0
      · rw [dif_pos hq0, dif_pos hq0, norm_zero, mul_zero]
      · rw [dif_neg hq0, dif_neg hq0]
        let : NeZero q := ⟨hq0⟩
        have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun χ _ => ?_
        rw [norm_mul, norm_mul]
        have hW := W_coeff_norm_le hN_ge2 hlogN_ge2 hDN ha1 hb1 hd1 he1 hq1 hc χ
        calc
          ‖W_coeff D N a b d e q c χ‖ * ‖S_m_sum I_lo M v b d q χ‖ * ‖S_n_sum L a b e q χ‖
            ≤ (6 * (Real.log (N : ℝ)) ^ (C_star + 2) / ((Nat.totient q : ℝ) * (Nat.totient (Nat.lcm d e) : ℝ))) *
                (‖S_m_sum I_lo M v b d q χ‖ * ‖S_n_sum L a b e q χ‖) := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hW (by positivity)
          _ = 6 * (Real.log (N : ℝ)) ^ (C_star + 2) / (Nat.totient (Nat.lcm d e) : ℝ) *
                (1 / (Nat.totient q : ℝ) * (‖S_m_sum I_lo M v b d q χ‖ * ‖S_n_sum L a b e q χ‖)) := by ring
    have hdy := dyadic_q_block_bound D M L Q₀ a b d e hD1 hQ₀_pos ha1 hb1 hd1 he1 I_lo v
    have hpref_bd :
        (6 * (Real.log (N : ℝ)) ^ (C_star + 2) / (Nat.totient (Nat.lcm d e) : ℝ)) *
            ((Nat.log 2 D + 1 : ℕ) : ℝ) ≤
          60 * (Real.log (N : ℝ)) ^ (C_star + 4) / (Nat.lcm d e : ℝ) := by
      have htot := htot_L₀ d hd e he
      have hlog4 : (Real.log (N : ℝ)) ^ (C_star + 2) * Real.log (N : ℝ) * Real.log (N : ℝ) =
          (Real.log (N : ℝ)) ^ (C_star + 4) := by
        calc (Real.log (N : ℝ)) ^ (C_star + 2) * Real.log (N : ℝ) * Real.log (N : ℝ)
            = (Real.log (N : ℝ)) ^ (C_star + 2) * (Real.log (N : ℝ)) ^ (1 : ℝ) * (Real.log (N : ℝ)) ^ (1 : ℝ) := by
              rw [Real.rpow_one]
          _ = (Real.log (N : ℝ)) ^ (C_star + 2 + 1 + 1) := by
              rw [← Real.rpow_add hlogN_pos, ← Real.rpow_add hlogN_pos]
          _ = (Real.log (N : ℝ)) ^ (C_star + 4) := by ring_nf
      calc
        (6 * (Real.log (N : ℝ)) ^ (C_star + 2) / (Nat.totient (Nat.lcm d e) : ℝ)) * ((Nat.log 2 D + 1 : ℕ) : ℝ)
          = 6 * (Real.log (N : ℝ)) ^ (C_star + 2) * ((1 : ℝ) / (Nat.totient (Nat.lcm d e) : ℝ)) *
              ((Nat.log 2 D + 1 : ℕ) : ℝ) := by ring
        _ ≤ 6 * (Real.log (N : ℝ)) ^ (C_star + 2) * (5 * Real.log (N : ℝ) / (Nat.lcm d e : ℝ)) *
              (2 * Real.log (N : ℝ)) := by
            exact mul_le_mul (mul_le_mul_of_nonneg_left htot (by positivity)) hKdy_le (by positivity) (by positivity)
        _ = 60 * ((Real.log (N : ℝ)) ^ (C_star + 2) * Real.log (N : ℝ) * Real.log (N : ℝ)) / (Nat.lcm d e : ℝ) := by ring
        _ = 60 * (Real.log (N : ℝ)) ^ (C_star + 4) / (Nat.lcm d e : ℝ) := by rw [hlog4]
    refine hq_step.trans ((mul_le_mul_of_nonneg_left hdy (by positivity)).trans ?_)
    have hmul_reord :
        (6 * (Real.log (N : ℝ)) ^ (C_star + 2) / (Nat.totient (Nat.lcm d e) : ℝ)) *
            (((Nat.log 2 D + 1 : ℕ) : ℝ) * V b d *
              ( (4 * Real.sqrt 2 * Real.sqrt (M : ℝ) * (L : ℝ)) /
                  ((Q₀ : ℝ) * Real.sqrt ((b * d : ℕ) : ℝ) * (a : ℝ) * (e : ℝ))
              + (4 * (L : ℝ)) / ((a : ℝ) * (e : ℝ))
              + (4 * Real.sqrt (M : ℝ) * Real.sqrt (L : ℝ)) / Real.sqrt (((a * b * d * e : ℕ) : ℝ))
              + (4 * Real.sqrt 2 * (D : ℝ) * Real.sqrt (L : ℝ)) /
                  ((a : ℝ) * (b : ℝ) * (Nat.lcm d e : ℝ) * Real.sqrt ((a * e : ℕ) : ℝ)) )) ≤
        (60 * (Real.log (N : ℝ)) ^ (C_star + 4) / (Nat.lcm d e : ℝ)) *
            (V b d *
              ( (4 * Real.sqrt 2 * Real.sqrt (M : ℝ) * (L : ℝ)) /
                  ((Q₀ : ℝ) * Real.sqrt ((b * d : ℕ) : ℝ) * (a : ℝ) * (e : ℝ))
              + (4 * (L : ℝ)) / ((a : ℝ) * (e : ℝ))
              + (4 * Real.sqrt (M : ℝ) * Real.sqrt (L : ℝ)) / Real.sqrt (((a * b * d * e : ℕ) : ℝ))
              + (4 * Real.sqrt 2 * (D : ℝ) * Real.sqrt (L : ℝ)) /
                  ((a : ℝ) * (b : ℝ) * (Nat.lcm d e : ℝ) * Real.sqrt ((a * e : ℕ) : ℝ)) )) := by
      have heq1 : ∀ x y z : ℝ, x * (y * z) = (x * y) * z := fun x y z => (mul_assoc x y z).symm
      rw [mul_assoc ((Nat.log 2 D + 1 : ℕ) : ℝ), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hpref_bd (by dsimp [V, v_L2]; positivity)
    exact hmul_reord.trans_eq (by dsimp [T1, T2, T3, T4]; ring)
  -- Helper subsets for enlarging divisor sums cleanly
  have hsub_a_D : N.divisors.filter (· ≤ D) ⊆ Finset.Icc 1 D := by
    intro a ha; have haf := Finset.mem_filter.mp ha
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp haf.1).1 (by omega), haf.2⟩
  have hsub_b_N : ∀ a ∈ N.divisors.filter (· ≤ D), (N / a).divisors.filter (· ≤ D) ⊆ N.divisors.filter (· ≤ D) := by
    intro a ha b hb
    have ha_dvd := (Nat.mem_divisors.mp (Finset.mem_filter.mp ha).1).1
    have hbf := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp hbf.1).1 (Nat.div_dvd_of_dvd ha_dvd), by omega⟩, hbf.2⟩
  have hsub_b_D : ∀ a ∈ N.divisors.filter (· ≤ D), (N / a).divisors.filter (· ≤ D) ⊆ Finset.Icc 1 D :=
    fun a ha => (hsub_b_N a ha).trans hsub_a_D
  have hlogD : Real.log (D : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by exact_mod_cast hD1) (by exact_mod_cast hDN)
  have hinv_a_sum : ∑ a ∈ Finset.Icc 1 D, (1 : ℝ) / (a : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have := sum_inv_le_one_add_log D hD1; linarith only [this, hlogD, hlogN_ge2]
  -- Bound Sum 1 (via 1 / Q₀)
  have hSum1 :
      (∑ a ∈ N.divisors.filter (· ≤ D), ∑ b ∈ (N / a).divisors.filter (· ≤ D),
        ∑ d ∈ Finset.Icc 1 D, ∑ e ∈ Finset.Icc 1 D, T1 a b d e) ≤
      128 * Real.sqrt 2 * Real.sqrt (M : ℝ) * (L : ℝ) *
        (Real.log (N : ℝ)) ^ (B_m + 3) / (Real.log (N : ℝ)) ^ B₀ := by
    have h1 :
        (∑ a ∈ N.divisors.filter (· ≤ D), ∑ b ∈ (N / a).divisors.filter (· ≤ D),
          ∑ d ∈ Finset.Icc 1 D, ∑ e ∈ Finset.Icc 1 D, T1 a b d e) ≤
        (4 * Real.sqrt 2 * Real.sqrt (M : ℝ) * (L : ℝ) / (Q₀ : ℝ)) *
          (∑ a ∈ Finset.Icc 1 D, (1 : ℝ) / (a : ℝ)) *
          ∑ b ∈ Finset.Icc 1 D, ∑ d ∈ Finset.Icc 1 D,
            (V b d / Real.sqrt ((b * d : ℕ) : ℝ)) *
              ∑ e ∈ Finset.Icc 1 D, (1 : ℝ) / ((e : ℝ) * (Nat.lcm d e : ℝ)) := by
      have henlarge :
          (∑ a ∈ N.divisors.filter (· ≤ D), ∑ b ∈ (N / a).divisors.filter (· ≤ D),
            ∑ d ∈ Finset.Icc 1 D, ∑ e ∈ Finset.Icc 1 D, T1 a b d e) ≤
          ∑ a ∈ Finset.Icc 1 D, ∑ b ∈ Finset.Icc 1 D,
            ∑ d ∈ Finset.Icc 1 D, ∑ e ∈ Finset.Icc 1 D, T1 a b d e := by
        refine (Finset.sum_le_sum fun a ha => Finset.sum_le_sum_of_subset_of_nonneg (hsub_b_D a ha)
          (fun b _ _ => Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun e _ => (hT_nn a b d e).1)).trans ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub_a_D
          (fun a _ _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun e _ => (hT_nn a b d e).1)
      refine henlarge.trans_eq ?_
      symm
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      dsimp [T1]; ring
    have he_bd :
        ∑ b ∈ Finset.Icc 1 D, ∑ d ∈ Finset.Icc 1 D,
          (V b d / Real.sqrt ((b * d : ℕ) : ℝ)) *
            (∑ e ∈ Finset.Icc 1 D, (1 : ℝ) / ((e : ℝ) * (Nat.lcm d e : ℝ))) ≤
        8 * (Real.log (N : ℝ)) ^ B_m * (Real.log (N : ℝ)) ^ 2 := by
      have hstep :
          ∑ b ∈ Finset.Icc 1 D, ∑ d ∈ Finset.Icc 1 D,
            (V b d / Real.sqrt ((b * d : ℕ) : ℝ)) *
              (∑ e ∈ Finset.Icc 1 D, (1 : ℝ) / ((e : ℝ) * (Nat.lcm d e : ℝ))) ≤
          4 * Real.log (N : ℝ) *
            ∑ b ∈ Finset.Icc 1 D, ∑ d ∈ Finset.Icc 1 D,
              V b d / (Real.sqrt ((b * d : ℕ) : ℝ) * (d : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun d hd => ?_
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hlogd : Real.log (d : ℝ) ≤ Real.log (N : ℝ) :=
          Real.log_le_log (by exact_mod_cast hd1) (by exact_mod_cast (Finset.mem_Icc.mp hd).2.trans hDN)
        have he1 := sum_inv_mul_lcm_le d D hd1 hD1
        have he2 : 2 * (1 + Real.log (d : ℝ)) / (d : ℝ) ≤ 4 * Real.log (N : ℝ) / (d : ℝ) :=
          div_le_div_of_nonneg_right (by linarith only [hlogd, hlogN_ge2]) (by positivity)
        exact (mul_le_mul_of_nonneg_left (he1.trans he2) (div_nonneg (hV_nn b d) (Real.sqrt_nonneg _))).trans_eq (by ring)
      have hcs := cs_bd_sqrt_b_d_three_halves D N hD1 hDN hlogN_ge2 V hV_nn
      calc
        _ ≤ 4 * Real.log (N : ℝ) * (2 * (Real.log (N : ℝ)) ^ B_m * Real.log (N : ℝ)) :=
            hstep.trans (mul_le_mul_of_nonneg_left
              (hcs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_energy (by norm_num)) hlogN_pos.le))
              (by positivity))
        _ = 8 * (Real.log (N : ℝ)) ^ B_m * (Real.log (N : ℝ)) ^ 2 := by ring
    have hlog3 : (Real.log (N : ℝ)) ^ B_m * (Real.log (N : ℝ)) ^ (3 : ℕ) = (Real.log (N : ℝ)) ^ (B_m + 3) := by
      rw [← Real.rpow_natCast (Real.log (N : ℝ)) 3, ← Real.rpow_add hlogN_pos]; norm_num
    calc
      _ ≤ (4 * Real.sqrt 2 * Real.sqrt (M : ℝ) * (L : ℝ) * (2 / (Real.log (N : ℝ)) ^ B₀)) *
            (2 * Real.log (N : ℝ)) * (8 * (Real.log (N : ℝ)) ^ B_m * (Real.log (N : ℝ)) ^ 2) := by
          have hq : 4 * Real.sqrt 2 * Real.sqrt (M : ℝ) * (L : ℝ) / (Q₀ : ℝ) ≤
              4 * Real.sqrt 2 * Real.sqrt (M : ℝ) * (L : ℝ) * (2 / (Real.log (N : ℝ)) ^ B₀) := by
            rw [div_eq_mul_one_div]
            exact mul_le_mul_of_nonneg_left hinv_Q₀ (by positivity)
          have h12 := mul_le_mul hq hinv_a_sum (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
          have he_nn : 0 ≤ ∑ b ∈ Finset.Icc 1 D, ∑ d ∈ Finset.Icc 1 D,
              (V b d / Real.sqrt ((b * d : ℕ) : ℝ)) *
                ∑ e ∈ Finset.Icc 1 D, (1 : ℝ) / ((e : ℝ) * (Nat.lcm d e : ℝ)) :=
            Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun d _ =>
              mul_nonneg (div_nonneg (hV_nn b d) (Real.sqrt_nonneg _)) (Finset.sum_nonneg (fun _ _ => by positivity))
          exact h1.trans (mul_le_mul h12 he_bd he_nn (by positivity))
      _ = 128 * Real.sqrt 2 * Real.sqrt (M : ℝ) * (L : ℝ) *
            ((Real.log (N : ℝ)) ^ B_m * (Real.log (N : ℝ)) ^ (3 : ℕ)) / (Real.log (N : ℝ)) ^ B₀ := by ring
      _ = 128 * Real.sqrt 2 * Real.sqrt (M : ℝ) * (L : ℝ) *
            (Real.log (N : ℝ)) ^ (B_m + 3) / (Real.log (N : ℝ)) ^ B₀ := by rw [hlog3]
  -- Bound Sum 2 (via tau(N)^{1/2} / √M ≤ √Cdiv / N^{δ/4})
  have hSum2 :
      (∑ a ∈ N.divisors.filter (· ≤ D), ∑ b ∈ (N / a).divisors.filter (· ≤ D),
        ∑ d ∈ Finset.Icc 1 D, ∑ e ∈ Finset.Icc 1 D, T2 a b d e) ≤
      32 * Real.sqrt 2 * Real.sqrt Cdiv * Real.sqrt (M : ℝ) * (L : ℝ) *
        (Real.log (N : ℝ)) ^ (B_m + 2) / (N : ℝ) ^ (δ / 4) := by
    have h1 :
        (∑ a ∈ N.divisors.filter (· ≤ D), ∑ b ∈ (N / a).divisors.filter (· ≤ D),
          ∑ d ∈ Finset.Icc 1 D, ∑ e ∈ Finset.Icc 1 D, T2 a b d e) ≤
        (4 * (L : ℝ)) * (∑ a ∈ Finset.Icc 1 D, (1 : ℝ) / (a : ℝ)) *
          ∑ b ∈ N.divisors.filter (· ≤ D), ∑ d ∈ Finset.Icc 1 D,
            V b d * ∑ e ∈ Finset.Icc 1 D, (1 : ℝ) / ((e : ℝ) * (Nat.lcm d e : ℝ)) := by
      have henlarge :
          (∑ a ∈ N.divisors.filter (· ≤ D), ∑ b ∈ (N / a).divisors.filter (· ≤ D),
            ∑ d ∈ Finset.Icc 1 D, ∑ e ∈ Finset.Icc 1 D, T2 a b d e) ≤
          ∑ a ∈ Finset.Icc 1 D, ∑ b ∈ N.divisors.filter (· ≤ D),
            ∑ d ∈ Finset.Icc 1 D, ∑ e ∈ Finset.Icc 1 D, T2 a b d e := by
        refine (Finset.sum_le_sum fun a ha => Finset.sum_le_sum_of_subset_of_nonneg (hsub_b_N a ha)
          (fun b _ _ => Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun e _ => (hT_nn a b d e).2.1)).trans ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub_a_D
          (fun a _ _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun e _ => (hT_nn a b d e).2.1)
      refine henlarge.trans_eq ?_
      symm
      set C2 : ℝ := 4 * (L : ℝ)
      conv_lhs => enter [1]; rw [Finset.mul_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      dsimp [C2, T2]; ring
    have he_bd :
        ∑ b ∈ N.divisors.filter (· ≤ D), ∑ d ∈ Finset.Icc 1 D,
          V b d * (∑ e ∈ Finset.Icc 1 D, (1 : ℝ) / ((e : ℝ) * (Nat.lcm d e : ℝ))) ≤
        4 * Real.sqrt 2 * Real.sqrt Cdiv * (N : ℝ) ^ (δ / 4) * Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ B_m := by
      have hstep :
          ∑ b ∈ N.divisors.filter (· ≤ D), ∑ d ∈ Finset.Icc 1 D,
            V b d * (∑ e ∈ Finset.Icc 1 D, (1 : ℝ) / ((e : ℝ) * (Nat.lcm d e : ℝ))) ≤
          4 * Real.log (N : ℝ) *
            ∑ b ∈ N.divisors.filter (· ≤ D), ∑ d ∈ Finset.Icc 1 D, V b d / (d : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun d hd => ?_
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hlogd : Real.log (d : ℝ) ≤ Real.log (N : ℝ) :=
          Real.log_le_log (by exact_mod_cast hd1) (by exact_mod_cast (Finset.mem_Icc.mp hd).2.trans hDN)
        have he1 := sum_inv_mul_lcm_le d D hd1 hD1
        have he2 : 2 * (1 + Real.log (d : ℝ)) / (d : ℝ) ≤ 4 * Real.log (N : ℝ) / (d : ℝ) :=
          div_le_div_of_nonneg_right (by linarith only [hlogd, hlogN_ge2]) (by positivity)
        exact (mul_le_mul_of_nonneg_left (he1.trans he2) (hV_nn b d)).trans_eq (by ring)
      have htauN : (tau N : ℝ) ≤ Cdiv * (N : ℝ) ^ (δ / 2) := by
        have h1 := hdiv N (by omega)
        have h2 : (N : ℝ) ^ (δ / 8) ≤ (N : ℝ) ^ (δ / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast le_trans (by norm_num : 1 ≤ 2) hN_ge2) (by linarith only [hδ0])
        exact h1.trans (mul_le_mul_of_nonneg_left h2 hCdiv.le)
      have hsqrt_tau : Real.sqrt (2 * (tau N : ℝ)) ≤ Real.sqrt 2 * Real.sqrt Cdiv * (N : ℝ) ^ (δ / 4) := by
        have h1 : Real.sqrt (2 * (tau N : ℝ)) ≤ Real.sqrt (2 * Cdiv * (N : ℝ) ^ (δ / 2)) :=
          Real.sqrt_le_sqrt (by linarith only [htauN])
        have h2 : Real.sqrt ((N : ℝ) ^ (δ / 2)) = (N : ℝ) ^ (δ / 4) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]; congr 1; ring
        have h3 : Real.sqrt (2 * Cdiv * (N : ℝ) ^ (δ / 2)) = Real.sqrt 2 * Real.sqrt Cdiv * (N : ℝ) ^ (δ / 4) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), h2]
        exact h1.trans_eq h3
      have hcs := cs_bd_div_N_inv_d D N (by omega) V hV_nn
      calc
        _ ≤ 4 * Real.log (N : ℝ) *
              ((Real.sqrt 2 * Real.sqrt Cdiv * (N : ℝ) ^ (δ / 4)) * (Real.log (N : ℝ)) ^ B_m) :=
            hstep.trans (mul_le_mul_of_nonneg_left
              (hcs.trans (mul_le_mul hsqrt_tau hsqrt_energy (Real.sqrt_nonneg _) (by positivity))) (by positivity))
        _ = _ := by ring
    have hsqrtM : (N : ℝ) ^ (δ / 4) ≤ Real.sqrt (M : ℝ) / (N : ℝ) ^ (δ / 4) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : (N : ℝ) ^ (δ / 4) * (N : ℝ) ^ (δ / 4) = (N : ℝ) ^ (δ / 2) := by
        rw [← Real.rpow_add hN_pos]; congr 1; ring
      have h2 : (N : ℝ) ^ (δ / 2) ≤ Real.sqrt (M : ℝ) := by
        have h := Real.sqrt_le_sqrt hM
        rwa [Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le, show δ * (1 / 2) = δ / 2 by ring] at h
      linarith only [h1, h2]
    have hlog2 : (Real.log (N : ℝ)) ^ B_m * (Real.log (N : ℝ)) ^ (2 : ℕ) = (Real.log (N : ℝ)) ^ (B_m + 2) := by
      rw [← Real.rpow_natCast (Real.log (N : ℝ)) 2, ← Real.rpow_add hlogN_pos]; norm_num
    calc
      _ ≤ (4 * (L : ℝ)) * (2 * Real.log (N : ℝ)) *
            (4 * Real.sqrt 2 * Real.sqrt Cdiv * (N : ℝ) ^ (δ / 4) * Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ B_m) := by
          have h12 := mul_le_mul_of_nonneg_left hinv_a_sum (by positivity : (0 : ℝ) ≤ 4 * (L : ℝ))
          have he_nn : 0 ≤ ∑ b ∈ N.divisors.filter (· ≤ D), ∑ d ∈ Finset.Icc 1 D,
              V b d * ∑ e ∈ Finset.Icc 1 D, (1 : ℝ) / ((e : ℝ) * (Nat.lcm d e : ℝ)) :=
            Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun d _ =>
              mul_nonneg (hV_nn b d) (Finset.sum_nonneg (fun _ _ => by positivity))
          exact h1.trans (mul_le_mul h12 he_bd he_nn (by positivity))
      _ = 32 * Real.sqrt 2 * Real.sqrt Cdiv * (L : ℝ) *
            ((Real.log (N : ℝ)) ^ B_m * (Real.log (N : ℝ)) ^ (2 : ℕ)) * (N : ℝ) ^ (δ / 4) := by ring
      _ ≤ 32 * Real.sqrt 2 * Real.sqrt Cdiv * (L : ℝ) *
            (Real.log (N : ℝ)) ^ (B_m + 2) * (Real.sqrt (M : ℝ) / (N : ℝ) ^ (δ / 4)) := by
          rw [hlog2]; exact mul_le_mul_of_nonneg_left hsqrtM (by positivity)
      _ = _ := by ring
  -- Bound Sum 3 (via tau(N) * tau(d) / √L ≤ Cdiv^2 / N^{δ/4})
  have hSum3 :
      (∑ a ∈ N.divisors.filter (· ≤ D), ∑ b ∈ (N / a).divisors.filter (· ≤ D),
        ∑ d ∈ Finset.Icc 1 D, ∑ e ∈ Finset.Icc 1 D, T3 a b d e) ≤
      24 * Cdiv ^ 2 * Real.sqrt (M : ℝ) * (L : ℝ) *
        (Real.log (N : ℝ)) ^ (B_m + 1) / (N : ℝ) ^ (δ / 4) := by
    have h1 :
        (∑ a ∈ N.divisors.filter (· ≤ D), ∑ b ∈ (N / a).divisors.filter (· ≤ D),
          ∑ d ∈ Finset.Icc 1 D, ∑ e ∈ Finset.Icc 1 D, T3 a b d e) ≤
        (4 * Real.sqrt (M : ℝ) * Real.sqrt (L : ℝ)) *
          (∑ a ∈ N.divisors.filter (· ≤ D), (1 : ℝ) / Real.sqrt (a : ℝ)) *
          ∑ b ∈ Finset.Icc 1 D, ∑ d ∈ Finset.Icc 1 D,
            (V b d / Real.sqrt ((b * d : ℕ) : ℝ)) *
              ∑ e ∈ Finset.Icc 1 D, (1 : ℝ) / (Real.sqrt (e : ℝ) * (Nat.lcm d e : ℝ)) := by
      have henlarge :
          (∑ a ∈ N.divisors.filter (· ≤ D), ∑ b ∈ (N / a).divisors.filter (· ≤ D),
            ∑ d ∈ Finset.Icc 1 D, ∑ e ∈ Finset.Icc 1 D, T3 a b d e) ≤
          ∑ a ∈ N.divisors.filter (· ≤ D), ∑ b ∈ Finset.Icc 1 D,
            ∑ d ∈ Finset.Icc 1 D, ∑ e ∈ Finset.Icc 1 D, T3 a b d e :=
        Finset.sum_le_sum fun a ha => Finset.sum_le_sum_of_subset_of_nonneg (hsub_b_D a ha)
          (fun b _ _ => Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun e _ => (hT_nn a b d e).2.2.1)
      refine henlarge.trans_eq ?_
      symm
      set C3 : ℝ := 4 * Real.sqrt (M : ℝ) * Real.sqrt (L : ℝ)
      conv_lhs => enter [1]; rw [Finset.mul_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hsq_split : Real.sqrt (((a * b * d * e : ℕ) : ℝ)) =
          Real.sqrt (a : ℝ) * Real.sqrt ((b * d : ℕ) : ℝ) * Real.sqrt (e : ℝ) := by
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
        congr 1; push_cast; ring
      dsimp [C3, T3]; rw [hsq_split]; ring
    have ha_sum : ∑ a ∈ N.divisors.filter (· ≤ D), (1 : ℝ) / Real.sqrt (a : ℝ) ≤
        Cdiv * (N : ℝ) ^ (δ / 8) := by
      have hle1 : ∑ a ∈ N.divisors.filter (· ≤ D), (1 : ℝ) / Real.sqrt (a : ℝ) ≤
          ((N.divisors.filter (· ≤ D)).card : ℝ) := by
        calc
          _ ≤ ∑ _a ∈ N.divisors.filter (· ≤ D), (1 : ℝ) := by
              refine Finset.sum_le_sum fun a ha => ?_
              have ha1 : (1 : ℝ) ≤ (a : ℝ) := by
                exact_mod_cast Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (Finset.mem_filter.mp ha).1).1 (by omega)
              exact (div_le_one (Real.sqrt_pos.mpr (by linarith only [ha1]))).mpr (Real.one_le_sqrt.mpr ha1)
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : ((N.divisors.filter (· ≤ D)).card : ℝ) ≤ (tau N : ℝ) := by
        unfold tau; exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      exact (hle1.trans hcard).trans (hdiv N (by omega))
    have he_bd :
        ∑ b ∈ Finset.Icc 1 D, ∑ d ∈ Finset.Icc 1 D,
          (V b d / Real.sqrt ((b * d : ℕ) : ℝ)) *
            (∑ e ∈ Finset.Icc 1 D, (1 : ℝ) / (Real.sqrt (e : ℝ) * (Nat.lcm d e : ℝ))) ≤
        6 * Cdiv * (N : ℝ) ^ (δ / 8) * (Real.log (N : ℝ)) ^ B_m * Real.log (N : ℝ) := by
      have hstep :
          ∑ b ∈ Finset.Icc 1 D, ∑ d ∈ Finset.Icc 1 D,
            (V b d / Real.sqrt ((b * d : ℕ) : ℝ)) *
              (∑ e ∈ Finset.Icc 1 D, (1 : ℝ) / (Real.sqrt (e : ℝ) * (Nat.lcm d e : ℝ))) ≤
          3 * Cdiv * (N : ℝ) ^ (δ / 8) *
            ∑ b ∈ Finset.Icc 1 D, ∑ d ∈ Finset.Icc 1 D,
              V b d / (Real.sqrt ((b * d : ℕ) : ℝ) * (d : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun d hd => ?_
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hdN : (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).2.trans hDN
        have htaud : (tau d : ℝ) ≤ Cdiv * (N : ℝ) ^ (δ / 8) :=
          (hdiv d hd1).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hdN (by positivity)) hCdiv.le)
        have he1 := sum_inv_sqrt_mul_lcm_le d D hd1 hD1
        have he2 : 3 * (tau d : ℝ) / (d : ℝ) ≤ 3 * Cdiv * (N : ℝ) ^ (δ / 8) / (d : ℝ) :=
          div_le_div_of_nonneg_right (by nlinarith only [htaud]) (by positivity)
        exact (mul_le_mul_of_nonneg_left (he1.trans he2) (div_nonneg (hV_nn b d) (Real.sqrt_nonneg _))).trans_eq (by ring)
      have hcs := cs_bd_sqrt_b_d_three_halves D N hD1 hDN hlogN_ge2 V hV_nn
      calc
        _ ≤ 3 * Cdiv * (N : ℝ) ^ (δ / 8) * (2 * (Real.log (N : ℝ)) ^ B_m * Real.log (N : ℝ)) :=
            hstep.trans (mul_le_mul_of_nonneg_left
              (hcs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_energy (by norm_num)) hlogN_pos.le))
              (by positivity))
        _ = _ := by ring
    have hsqrtL : Real.sqrt (L : ℝ) * (N : ℝ) ^ (δ / 4) ≤ (L : ℝ) / (N : ℝ) ^ (δ / 4) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : (N : ℝ) ^ (δ / 4) * (N : ℝ) ^ (δ / 4) = (N : ℝ) ^ (δ / 2) := by
        rw [← Real.rpow_add hN_pos]; congr 1; ring
      have h2 : (N : ℝ) ^ (δ / 2) ≤ Real.sqrt (L : ℝ) := by
        have h := Real.sqrt_le_sqrt hL
        rwa [Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le, show δ * (1 / 2) = δ / 2 by ring] at h
      calc Real.sqrt (L : ℝ) * (N : ℝ) ^ (δ / 4) * (N : ℝ) ^ (δ / 4)
          = Real.sqrt (L : ℝ) * ((N : ℝ) ^ (δ / 4) * (N : ℝ) ^ (δ / 4)) := by ring
        _ = Real.sqrt (L : ℝ) * (N : ℝ) ^ (δ / 2) := by rw [h1]
        _ ≤ Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ) := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
        _ = (L : ℝ) := Real.mul_self_sqrt hL_rpos.le
    have hpow8 : (N : ℝ) ^ (δ / 8) * (N : ℝ) ^ (δ / 8) = (N : ℝ) ^ (δ / 4) := by
      rw [← Real.rpow_add hN_pos]; congr 1; ring
    have hlog1 : (Real.log (N : ℝ)) ^ B_m * Real.log (N : ℝ) = (Real.log (N : ℝ)) ^ (B_m + 1) := by
      conv_lhs => enter [2]; rw [← Real.rpow_one (Real.log (N : ℝ))]
      rw [← Real.rpow_add hlogN_pos]
    calc
      _ ≤ (4 * Real.sqrt (M : ℝ) * Real.sqrt (L : ℝ)) * (Cdiv * (N : ℝ) ^ (δ / 8)) *
            (6 * Cdiv * (N : ℝ) ^ (δ / 8) * (Real.log (N : ℝ)) ^ B_m * Real.log (N : ℝ)) := by
          have h12 := mul_le_mul_of_nonneg_left ha_sum (by positivity : (0 : ℝ) ≤ 4 * Real.sqrt (M : ℝ) * Real.sqrt (L : ℝ))
          have he_nn : 0 ≤ ∑ b ∈ Finset.Icc 1 D, ∑ d ∈ Finset.Icc 1 D,
              (V b d / Real.sqrt ((b * d : ℕ) : ℝ)) *
                ∑ e ∈ Finset.Icc 1 D, (1 : ℝ) / (Real.sqrt (e : ℝ) * (Nat.lcm d e : ℝ)) :=
            Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun d _ =>
              mul_nonneg (div_nonneg (hV_nn b d) (Real.sqrt_nonneg _)) (Finset.sum_nonneg (fun _ _ => by positivity))
          exact h1.trans (mul_le_mul h12 he_bd he_nn (by positivity))
      _ = 24 * Cdiv ^ 2 * Real.sqrt (M : ℝ) * ((Real.log (N : ℝ)) ^ B_m * Real.log (N : ℝ)) *
            (Real.sqrt (L : ℝ) * ((N : ℝ) ^ (δ / 8) * (N : ℝ) ^ (δ / 8))) := by ring
      _ ≤ 24 * Cdiv ^ 2 * Real.sqrt (M : ℝ) * (Real.log (N : ℝ)) ^ (B_m + 1) *
            ((L : ℝ) / (N : ℝ) ^ (δ / 4)) := by
          rw [hpow8, hlog1]
          exact mul_le_mul_of_nonneg_left hsqrtL (by positivity)
      _ = _ := by ring
  -- Bound Sum 4 (via D ≤ √(ML) / (log N)^B_D and d * e ≤ L₀^2)
  have hSum4 :
      (∑ a ∈ N.divisors.filter (· ≤ D), ∑ b ∈ (N / a).divisors.filter (· ≤ D),
        ∑ d ∈ Finset.Icc 1 D, ∑ e ∈ Finset.Icc 1 D, T4 a b d e) ≤
      72 * Real.sqrt 2 * Real.sqrt (M : ℝ) * (L : ℝ) *
        (Real.log (N : ℝ)) ^ B_m / (Real.log (N : ℝ)) ^ B_D := by
    have hpt4 : ∀ a ∈ Finset.Icc 1 D, ∀ b ∈ Finset.Icc 1 D,
        ∀ d ∈ Finset.Icc 1 D, ∀ e ∈ Finset.Icc 1 D,
        T4 a b d e ≤
          (4 * Real.sqrt 2 * (D : ℝ) * Real.sqrt (L : ℝ)) *
            ((1 : ℝ) / ((a : ℝ) ^ ((3 : ℝ) / 2))) *
            (V b d / ((b : ℝ) * (d : ℝ))) *
            ((1 : ℝ) / ((e : ℝ) ^ ((3 : ℝ) / 2))) := by
      intro a ha b hb d hd e he
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
      have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
      have hL1 : 1 ≤ Nat.lcm d e := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
      have hd_le_L : (d : ℝ) ≤ (Nat.lcm d e : ℝ) := by
        exact_mod_cast Nat.le_of_dvd hL1 (Nat.dvd_lcm_left d e)
      have he_le_L : (e : ℝ) ≤ (Nat.lcm d e : ℝ) := by
        exact_mod_cast Nat.le_of_dvd hL1 (Nat.dvd_lcm_right d e)
      have ha32 : (a : ℝ) * Real.sqrt (a : ℝ) = (a : ℝ) ^ ((3 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
          Real.rpow_add (by exact_mod_cast ha1), Real.rpow_one]
      have he32 : (e : ℝ) * Real.sqrt (e : ℝ) = (e : ℝ) ^ ((3 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
          Real.rpow_add (by exact_mod_cast he1), Real.rpow_one]
      have hden_le : (a : ℝ) ^ ((3 : ℝ) / 2) * ((b : ℝ) * (d : ℝ)) * (e : ℝ) ^ ((3 : ℝ) / 2) ≤
          (Nat.lcm d e : ℝ) * ((a : ℝ) * (b : ℝ) * (Nat.lcm d e : ℝ) * Real.sqrt ((a * e : ℕ) : ℝ)) := by
        rw [← ha32, ← he32, Nat.cast_mul, Real.sqrt_mul (by positivity)]
        have hde_le : (d : ℝ) * (e : ℝ) ≤ (Nat.lcm d e : ℝ) * (Nat.lcm d e : ℝ) :=
          mul_le_mul hd_le_L he_le_L (by positivity) (by positivity)
        have hpos_rest : 0 ≤ (a : ℝ) * (b : ℝ) * Real.sqrt (a : ℝ) * Real.sqrt (e : ℝ) := by positivity
        nlinarith only [hde_le, hpos_rest]
      have hdiv :
          (4 * Real.sqrt 2 * (D : ℝ) * Real.sqrt (L : ℝ) * V b d) /
              ((Nat.lcm d e : ℝ) * ((a : ℝ) * (b : ℝ) * (Nat.lcm d e : ℝ) * Real.sqrt ((a * e : ℕ) : ℝ))) ≤
          (4 * Real.sqrt 2 * (D : ℝ) * Real.sqrt (L : ℝ) * V b d) /
              ((a : ℝ) ^ ((3 : ℝ) / 2) * ((b : ℝ) * (d : ℝ)) * (e : ℝ) ^ ((3 : ℝ) / 2)) :=
        div_le_div_of_nonneg_left (mul_nonneg (by positivity) (hV_nn b d)) (by positivity) hden_le
      calc
        T4 a b d e = (4 * Real.sqrt 2 * (D : ℝ) * Real.sqrt (L : ℝ) * V b d) /
            ((Nat.lcm d e : ℝ) * ((a : ℝ) * (b : ℝ) * (Nat.lcm d e : ℝ) * Real.sqrt ((a * e : ℕ) : ℝ))) := by
          dsimp [T4]; ring
        _ ≤ _ := hdiv
        _ = _ := by ring
    have h1 :
        (∑ a ∈ N.divisors.filter (· ≤ D), ∑ b ∈ (N / a).divisors.filter (· ≤ D),
          ∑ d ∈ Finset.Icc 1 D, ∑ e ∈ Finset.Icc 1 D, T4 a b d e) ≤
        (4 * Real.sqrt 2 * (D : ℝ) * Real.sqrt (L : ℝ)) *
          (∑ a ∈ Finset.Icc 1 D, (1 : ℝ) / ((a : ℝ) ^ ((3 : ℝ) / 2))) *
          (∑ b ∈ Finset.Icc 1 D, ∑ d ∈ Finset.Icc 1 D, V b d / ((b : ℝ) * (d : ℝ))) *
          (∑ e ∈ Finset.Icc 1 D, (1 : ℝ) / ((e : ℝ) ^ ((3 : ℝ) / 2))) := by
      have henlarge :
          (∑ a ∈ N.divisors.filter (· ≤ D), ∑ b ∈ (N / a).divisors.filter (· ≤ D),
            ∑ d ∈ Finset.Icc 1 D, ∑ e ∈ Finset.Icc 1 D, T4 a b d e) ≤
          ∑ a ∈ Finset.Icc 1 D, ∑ b ∈ Finset.Icc 1 D,
            ∑ d ∈ Finset.Icc 1 D, ∑ e ∈ Finset.Icc 1 D, T4 a b d e := by
        refine (Finset.sum_le_sum fun a ha => Finset.sum_le_sum_of_subset_of_nonneg (hsub_b_D a ha)
          (fun b _ _ => Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun e _ => (hT_nn a b d e).2.2.2)).trans ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub_a_D
          (fun a _ _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun e _ => (hT_nn a b d e).2.2.2)
      refine henlarge.trans ((Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
          Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun e he => hpt4 a ha b hb d hd e he).trans_eq ?_)
      symm
      set C4 : ℝ := 4 * Real.sqrt 2 * (D : ℝ) * Real.sqrt (L : ℝ)
      conv_lhs => enter [1, 1]; rw [Finset.mul_sum]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      conv_lhs => enter [1]; rw [Finset.mul_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      conv_lhs => enter [1]; rw [Finset.mul_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]
    have hD_sqrtL : (D : ℝ) * Real.sqrt (L : ℝ) ≤ Real.sqrt (M : ℝ) * (L : ℝ) / (Real.log (N : ℝ)) ^ B_D := by
      calc (D : ℝ) * Real.sqrt (L : ℝ)
          ≤ (Real.sqrt ((M * L : ℕ) : ℝ) / (Real.log (N : ℝ)) ^ B_D) * Real.sqrt (L : ℝ) :=
            mul_le_mul_of_nonneg_right hD (Real.sqrt_nonneg _)
        _ = Real.sqrt (M : ℝ) * (Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ)) / (Real.log (N : ℝ)) ^ B_D := by
            rw [Nat.cast_mul, Real.sqrt_mul hM_rpos.le]; ring
        _ = Real.sqrt (M : ℝ) * (L : ℝ) / (Real.log (N : ℝ)) ^ B_D := by rw [Real.mul_self_sqrt hL_rpos.le]
    have ha3 := sum_inv_rpow_three_halves_le D
    have hcs4 := (cs_bd_inv_bd D V hV_nn).trans (mul_le_mul_of_nonneg_left hsqrt_energy (by norm_num))
    calc
      _ ≤ (4 * Real.sqrt 2 * (Real.sqrt (M : ℝ) * (L : ℝ) / (Real.log (N : ℝ)) ^ B_D)) *
            3 * (2 * (Real.log (N : ℝ)) ^ B_m) * 3 := by
          have p1 : 4 * Real.sqrt 2 * (D : ℝ) * Real.sqrt (L : ℝ) ≤
              4 * Real.sqrt 2 * (Real.sqrt (M : ℝ) * (L : ℝ) / (Real.log (N : ℝ)) ^ B_D) := by
            rw [mul_assoc (4 * Real.sqrt 2)]; exact mul_le_mul_of_nonneg_left hD_sqrtL (by positivity)
          have p12 := mul_le_mul p1 ha3 (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
          have p123 := mul_le_mul p12 hcs4
            (Finset.sum_nonneg (fun b _ => Finset.sum_nonneg (fun d _ => div_nonneg (hV_nn b d) (by positivity)))) (by positivity)
          exact h1.trans (mul_le_mul p123 ha3 (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity))
      _ = _ := by ring
  -- Combine all 4 terms with exponent drops!
  have hexp_drop_gen : ∀ E : ℝ, E + C_star + 4 + A / 2 ≤ B₀ →
      (Real.log (N : ℝ)) ^ (C_star + 4) * ((Real.log (N : ℝ)) ^ E / (Real.log (N : ℝ)) ^ B₀) ≤
        1 / (Real.log (N : ℝ)) ^ (A / 2) := by
    intro E hE
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      ← Real.rpow_add hlogN_pos, ← Real.rpow_add hlogN_pos]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogN_ge2]) (by linarith only [hE])
  have hexp_crush_gen : ∀ E : ℝ, E + C_star + 4 + A / 2 ≤ E_pow →
      (Real.log (N : ℝ)) ^ (C_star + 4) * ((Real.log (N : ℝ)) ^ E / (N : ℝ) ^ (δ / 4)) ≤
        1 / (Real.log (N : ℝ)) ^ (A / 2) := by
    intro E hE
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      ← Real.rpow_add hlogN_pos, ← Real.rpow_add hlogN_pos]
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogN_ge2]) (by linarith only [hE])).trans hlog_crush
  have hsqrt_S₂_bd : Real.sqrt S₂ ≤ K_half * Real.sqrt (M : ℝ) * (L : ℝ) / (Real.log (N : ℝ)) ^ (A / 2) := by
    have h1 := hexp_drop_gen (B_m + 3) (by dsimp [B₀]; linarith only [hBm, hCs, hA])
    have h2 := hexp_crush_gen (B_m + 2) (by dsimp [E_pow]; linarith only [hBm, hCs, hA])
    have h3 := hexp_crush_gen (B_m + 1) (by dsimp [E_pow]; linarith only [hBm, hCs, hA])
    have h4 := hexp_drop_gen B_m (by dsimp [B₀]; linarith only [hBm, hCs, hA])
    have hadd4 :
        (∑ a ∈ N.divisors.filter (· ≤ D), ∑ b ∈ (N / a).divisors.filter (· ≤ D),
          ∑ d ∈ Finset.Icc 1 D, ∑ e ∈ Finset.Icc 1 D, T1 a b d e)
        + (∑ a ∈ N.divisors.filter (· ≤ D), ∑ b ∈ (N / a).divisors.filter (· ≤ D),
          ∑ d ∈ Finset.Icc 1 D, ∑ e ∈ Finset.Icc 1 D, T2 a b d e)
        + (∑ a ∈ N.divisors.filter (· ≤ D), ∑ b ∈ (N / a).divisors.filter (· ≤ D),
          ∑ d ∈ Finset.Icc 1 D, ∑ e ∈ Finset.Icc 1 D, T3 a b d e)
        + (∑ a ∈ N.divisors.filter (· ≤ D), ∑ b ∈ (N / a).divisors.filter (· ≤ D),
          ∑ d ∈ Finset.Icc 1 D, ∑ e ∈ Finset.Icc 1 D, T4 a b d e) ≤
        128 * Real.sqrt 2 * Real.sqrt (M : ℝ) * (L : ℝ) * ((Real.log (N : ℝ)) ^ (B_m + 3) / (Real.log (N : ℝ)) ^ B₀)
        + 32 * Real.sqrt 2 * Real.sqrt Cdiv * Real.sqrt (M : ℝ) * (L : ℝ) * ((Real.log (N : ℝ)) ^ (B_m + 2) / (N : ℝ) ^ (δ / 4))
        + 24 * Cdiv ^ 2 * Real.sqrt (M : ℝ) * (L : ℝ) * ((Real.log (N : ℝ)) ^ (B_m + 1) / (N : ℝ) ^ (δ / 4))
        + 72 * Real.sqrt 2 * Real.sqrt (M : ℝ) * (L : ℝ) * ((Real.log (N : ℝ)) ^ B_m / (Real.log (N : ℝ)) ^ B₀) := by
      have h1' : _ ≤ 128 * Real.sqrt 2 * Real.sqrt (M : ℝ) * (L : ℝ) * ((Real.log (N : ℝ)) ^ (B_m + 3) / (Real.log (N : ℝ)) ^ B₀) :=
        hSum1.trans_eq (by ring)
      have h2' : _ ≤ 32 * Real.sqrt 2 * Real.sqrt Cdiv * Real.sqrt (M : ℝ) * (L : ℝ) * ((Real.log (N : ℝ)) ^ (B_m + 2) / (N : ℝ) ^ (δ / 4)) :=
        hSum2.trans_eq (by ring)
      have h3' : _ ≤ 24 * Cdiv ^ 2 * Real.sqrt (M : ℝ) * (L : ℝ) * ((Real.log (N : ℝ)) ^ (B_m + 1) / (N : ℝ) ^ (δ / 4)) :=
        hSum3.trans_eq (by ring)
      have h4' := hSum4.trans_eq
        (show 72 * Real.sqrt 2 * Real.sqrt (M : ℝ) * (L : ℝ) * (Real.log (N : ℝ)) ^ B_m / (Real.log (N : ℝ)) ^ B_D =
            72 * Real.sqrt 2 * Real.sqrt (M : ℝ) * (L : ℝ) * ((Real.log (N : ℝ)) ^ B_m / (Real.log (N : ℝ)) ^ B₀) by
          dsimp [B_D, B₀]; ring)
      exact add_le_add (add_le_add (add_le_add h1' h2') h3') h4'
    have hmul60 := hbilin_le.trans (mul_le_mul_of_nonneg_left hadd4 (by positivity))
    calc
      Real.sqrt S₂
        ≤ 60 * (128 * Real.sqrt 2 * Real.sqrt (M : ℝ) * (L : ℝ) *
              ((Real.log (N : ℝ)) ^ (C_star + 4) * ((Real.log (N : ℝ)) ^ (B_m + 3) / (Real.log (N : ℝ)) ^ B₀))
          + 32 * Real.sqrt 2 * Real.sqrt Cdiv * Real.sqrt (M : ℝ) * (L : ℝ) *
              ((Real.log (N : ℝ)) ^ (C_star + 4) * ((Real.log (N : ℝ)) ^ (B_m + 2) / (N : ℝ) ^ (δ / 4)))
          + 24 * Cdiv ^ 2 * Real.sqrt (M : ℝ) * (L : ℝ) *
              ((Real.log (N : ℝ)) ^ (C_star + 4) * ((Real.log (N : ℝ)) ^ (B_m + 1) / (N : ℝ) ^ (δ / 4)))
          + 72 * Real.sqrt 2 * Real.sqrt (M : ℝ) * (L : ℝ) *
              ((Real.log (N : ℝ)) ^ (C_star + 4) * ((Real.log (N : ℝ)) ^ B_m / (Real.log (N : ℝ)) ^ B₀))) := by
          exact hmul60.trans_eq (by ring)
      _ ≤ 60 * (128 * Real.sqrt 2 * Real.sqrt (M : ℝ) * (L : ℝ) * (1 / (Real.log (N : ℝ)) ^ (A / 2))
          + 32 * Real.sqrt 2 * Real.sqrt Cdiv * Real.sqrt (M : ℝ) * (L : ℝ) * (1 / (Real.log (N : ℝ)) ^ (A / 2))
          + 24 * Cdiv ^ 2 * Real.sqrt (M : ℝ) * (L : ℝ) * (1 / (Real.log (N : ℝ)) ^ (A / 2))
          + 72 * Real.sqrt 2 * Real.sqrt (M : ℝ) * (L : ℝ) * (1 / (Real.log (N : ℝ)) ^ (A / 2))) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          have b1 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 128 * Real.sqrt 2 * Real.sqrt (M : ℝ) * (L : ℝ))
          have b2 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 32 * Real.sqrt 2 * Real.sqrt Cdiv * Real.sqrt (M : ℝ) * (L : ℝ))
          have b3 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 24 * Cdiv ^ 2 * Real.sqrt (M : ℝ) * (L : ℝ))
          have b4 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 72 * Real.sqrt 2 * Real.sqrt (M : ℝ) * (L : ℝ))
          linarith only [b1, b2, b3, b4]
      _ = K_half * Real.sqrt (M : ℝ) * (L : ℝ) / (Real.log (N : ℝ)) ^ (A / 2) := by
          dsimp [K_half]; ring
  -- Square both sides and divide by M!
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_S₂_bd 2
  rw [Real.sq_sqrt hS₂_nn, div_pow, mul_pow, mul_pow, Real.sq_sqrt hM_rpos.le,
    ← Real.rpow_natCast ((Real.log (N : ℝ)) ^ (A / 2)) 2, ← Real.rpow_mul hlogN_pos.le,
    show A / 2 * ((2 : ℕ) : ℝ) = A by push_cast; ring] at hsq
  calc
    S₂ / (M : ℝ) ≤ (K_half ^ 2 * (M : ℝ) * (L : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A) / (M : ℝ) :=
      div_le_div_of_nonneg_right hsq hM_rpos.le
    _ = K_half ^ 2 * ((L : ℝ) ^ 2) / (Real.log (N : ℝ)) ^ A := by
      field_simp [hM_rpos.ne']

end Z9LargeSieveCore
