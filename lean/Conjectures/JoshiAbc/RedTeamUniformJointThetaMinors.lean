import Mathlib
import Conjectures.JoshiAbc.RedTeamJointThetaMinors

open scoped BigOperators

noncomputable section

namespace Conjectures.JoshiAbc.RedTeamUniformJointThetaMinors_aux

open Conjectures.JoshiAbc.RedTeamJointThetaMinors_aux

/-! ## A. The group algebra of `Fin L` -/

section GroupAlgebra

def convL {K : Type*} [CommRing K] {L : ℕ} [NeZero L] (a b : Fin L → K) : Fin L → K :=
  fun d => ∑ x : Fin L, a x * b (d - x)

def unitL {K : Type*} [CommRing K] {L : ℕ} [NeZero L] : Fin L → K :=
  fun d => if d = 0 then 1 else 0

def convPowL {K : Type*} [CommRing K] {L : ℕ} [NeZero L] (a : Fin L → K) : ℕ → (Fin L → K)
  | 0 => unitL
  | k + 1 => convL (convPowL a k) a

def evalL {K : Type*} [CommRing K] {L : ℕ} (a : Fin L → K) (w : K) : K :=
  ∑ d : Fin L, a d * w ^ d.val

lemma evalL_unitL {K : Type*} [CommRing K] {L : ℕ} [NeZero L] (w : K) :
    evalL (unitL (K := K) (L := L)) w = 1 := by
  unfold evalL unitL
  rw [Finset.sum_eq_single (0 : Fin L)]
  · simp
  · intro d _ hd; simp [hd]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma pow_finL_add {K : Type*} [CommRing K] {L : ℕ} [NeZero L] {w : K} (hw : w ^ L = 1)
    (x y : Fin L) : w ^ x.val * w ^ y.val = w ^ (x + y).val := by
  rw [← pow_add, Fin.val_add]
  have hdiv := (Nat.div_add_mod (x.val + y.val) L).symm
  conv_lhs => rw [hdiv, pow_add, pow_mul, hw, one_pow, one_mul]

lemma zpow_eq_finL_pow {K : Type*} [DivisionRing K] {L : ℕ} [NeZero L] {w : K} (hw : w ^ L = 1)
    (m : ℤ) : w ^ m = w ^ (Int.toNat (m % (L : ℤ))) := by
  have hL : (L : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have hw0 : w ≠ 0 := by
    intro h0; rw [h0, zero_pow (NeZero.ne L)] at hw; exact zero_ne_one hw
  have hmod_nn : 0 ≤ m % (L : ℤ) := Int.emod_nonneg m hL
  have hdiv : m = (L : ℤ) * (m / (L : ℤ)) + ((Int.toNat (m % (L : ℤ)) : ℕ) : ℤ) := by
    rw [Int.toNat_of_nonneg hmod_nn]
    exact (Int.mul_ediv_add_emod m (L : ℤ)).symm
  conv_lhs => rw [hdiv]
  rw [zpow_add₀ hw0, zpow_mul, zpow_natCast, hw, one_zpow, one_mul, zpow_natCast]

lemma evalL_convL {K : Type*} [CommRing K] {L : ℕ} [NeZero L] {w : K} (hw : w ^ L = 1)
    (a b : Fin L → K) : evalL (convL a b) w = evalL a w * evalL b w := by
  unfold evalL convL
  rw [Finset.sum_mul_sum]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Finset.sum_bij (fun d _ => d - x) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro d1 _ d2 _ h; exact sub_left_inj.mp h
  · intro y _; exact ⟨y + x, Finset.mem_univ _, add_sub_cancel_right y x⟩
  · intro d _
    have hdx : x + (d - x) = d := add_sub_cancel x d
    have hpow : w ^ x.val * w ^ (d - x).val = w ^ d.val := by
      rw [pow_finL_add hw, hdx]
    calc a x * b (d - x) * w ^ d.val = a x * b (d - x) * (w ^ x.val * w ^ (d - x).val) := by
          rw [hpow]
      _ = a x * w ^ x.val * (b (d - x) * w ^ (d - x).val) := by ring

lemma evalL_convPowL {K : Type*} [CommRing K] {L : ℕ} [NeZero L] {w : K} (hw : w ^ L = 1)
    (a : Fin L → K) (k : ℕ) : evalL (convPowL a k) w = (evalL a w) ^ k := by
  induction k with
  | zero => simp [convPowL, evalL_unitL]
  | succ m ih => rw [convPowL, evalL_convL hw, ih, pow_succ]

lemma norm_convL_le {K : Type*} [NormedField K] [IsUltrametricDist K] {L : ℕ} [NeZero L]
    {a b : Fin L → K} {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (ha : ∀ d, ‖a d‖ ≤ M) (hb : ∀ d, ‖b d‖ ≤ N) (d : Fin L) :
    ‖convL a b d‖ ≤ M * N := by
  unfold convL
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hM hN) fun x _ => ?_
  rw [norm_mul]
  exact mul_le_mul (ha x) (hb (d - x)) (norm_nonneg _) hM

lemma norm_convPowL_le {K : Type*} [NormedField K] [IsUltrametricDist K] {L : ℕ} [NeZero L]
    {a : Fin L → K} {M : ℝ} (hM : 0 ≤ M) (ha : ∀ d, ‖a d‖ ≤ M) (k : ℕ) (d : Fin L) :
    ‖convPowL a k d‖ ≤ M ^ k := by
  induction k generalizing d with
  | zero =>
    unfold convPowL unitL
    split_ifs <;> simp
  | succ m ih =>
    rw [convPowL, pow_succ]
    exact norm_convL_le (pow_nonneg hM m) hM ih ha d

lemma norm_evalL_le {K : Type*} [NormedField K] [IsUltrametricDist K] {L : ℕ}
    {a : Fin L → K} {M : ℝ} (hM : 0 ≤ M) (ha : ∀ d, ‖a d‖ ≤ M) {w : K} (hw : ‖w‖ = 1) :
    ‖evalL a w‖ ≤ M := by
  unfold evalL
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hM fun d _ => ?_
  rw [norm_mul, norm_pow, hw, one_pow, mul_one]
  exact ha d








end GroupAlgebra

/-! ## B. Roots of unity of prime order -/

section Roots

lemma gB_norm_one_sub_le {K : Type*} [NormedField K] [IsUltrametricDist K] {x : K}
    (hx : ‖x‖ ≤ 1) : ‖1 - x‖ ≤ 1 := by
  have h := IsUltrametricDist.norm_add_le_max (1 : K) (-x)
  rw [← sub_eq_add_neg, norm_neg, norm_one] at h
  exact h.trans (max_le le_rfl hx)

lemma gB_norm_one_sub_pow_le {K : Type*} [NormedField K] [IsUltrametricDist K] {x : K}
    (hx : ‖x‖ ≤ 1) (m : ℕ) : ‖1 - x ^ m‖ ≤ ‖1 - x‖ := by
  have h1 : 1 - x ^ m = (1 - x) * diffPoly m x 1 := by
    have h := pow_sub_pow_eq m x 1
    simpa using h
  rw [h1, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_diffPoly_le_one hx (by simp) m)

lemma gB_prim_norm_one {K : Type*} [NormedField K] {L : ℕ} (hL : L.Prime)
    {ζ : K} (hζ : IsPrimitiveRoot ζ L) : ‖ζ‖ = 1 := by
  have h := congrArg norm hζ.pow_eq_one
  rw [norm_pow, norm_one] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) hL.ne_zero).mp h

lemma gB_coprime_of_lt {L k : ℕ} (hL : L.Prime) (hk0 : 0 < k) (hkL : k < L) :
    Nat.Coprime k L := by
  refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hL).mpr fun hd => ?_)
  exact absurd (Nat.le_of_dvd hk0 hd) (by omega)

lemma gB_one_sub_pow_norm {K : Type*} [NormedField K] [IsUltrametricDist K] {L : ℕ}
    (hL : L.Prime) {ζ : K} (hζ : IsPrimitiveRoot ζ L) {k : ℕ} (hk : Nat.Coprime k L) :
    ‖1 - ζ ^ k‖ = ‖1 - ζ‖ := by
  have hζ1 := gB_prim_norm_one hL hζ
  refine le_antisymm (gB_norm_one_sub_pow_le hζ1.le k) ?_
  have : NeZero L := ⟨hL.ne_zero⟩
  have hζk : IsPrimitiveRoot (ζ ^ k) L := hζ.pow_of_coprime k hk
  obtain ⟨i, -, hi⟩ := hζk.eq_pow_of_pow_eq_one hζ.pow_eq_one
  have hζk1 : ‖ζ ^ k‖ ≤ 1 := by rw [norm_pow, hζ1, one_pow]
  have := gB_norm_one_sub_pow_le hζk1 i
  rwa [hi] at this

lemma prim_root_norms {K : Type*} [NormedField K] [IsUltrametricDist K] {L : ℕ} (hL : L.Prime)
    {ζ : K} (hζ : IsPrimitiveRoot ζ L) :
    ‖ζ‖ = 1 ∧ ‖1 - ζ‖ ≤ 1 ∧ 0 < ‖1 - ζ‖ ∧ ‖1 - ζ‖ ^ (L - 1) = ‖(L : K)‖ := by
  have hζ1 := gB_prim_norm_one hL hζ
  refine ⟨hζ1, gB_norm_one_sub_le hζ1.le, ?_, ?_⟩
  · refine norm_pos_iff.mpr (sub_ne_zero.mpr ?_)
    exact fun h => hζ.ne_one hL.one_lt h.symm
  · have hL1 : L - 1 + 1 = L := Nat.sub_add_cancel hL.one_le
    have hζ' : IsPrimitiveRoot ζ (L - 1 + 1) := by rwa [hL1]
    have hprod := hζ'.prod_one_sub_pow_eq_order
    have hcast : ((L - 1 : ℕ) : K) + 1 = (L : K) := by
      rw [← Nat.cast_add_one, hL1]
    rw [hcast] at hprod
    have hnorm := congrArg norm hprod
    rw [norm_prod] at hnorm
    have hcongr : ∏ k ∈ Finset.range (L - 1), ‖1 - ζ ^ (k + 1)‖ =
        ∏ _k ∈ Finset.range (L - 1), ‖1 - ζ‖ := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hkL := Finset.mem_range.mp hk
      exact gB_one_sub_pow_norm hL hζ (gB_coprime_of_lt hL (Nat.succ_pos k) (by omega))
    rw [hcongr, Finset.prod_const, Finset.card_range] at hnorm
    exact hnorm

lemma root_pow_sub_norm {K : Type*} [NormedField K] [IsUltrametricDist K] {L : ℕ} (hL : L.Prime)
    {ζ : K} (hζ : IsPrimitiveRoot ζ L) {a b : ℕ} (ha : a < L) (hb : b < L) (hab : a ≠ b) :
    ‖ζ ^ a - ζ ^ b‖ = ‖1 - ζ‖ := by
  have hζ1 := gB_prim_norm_one hL hζ
  have key : ∀ c d : ℕ, c < d → d < L → ‖ζ ^ d - ζ ^ c‖ = ‖1 - ζ‖ := by
    intro c d hcd hdL
    have hsub : ζ ^ d - ζ ^ c = -(ζ ^ c) * (1 - ζ ^ (d - c)) := by
      have : c + (d - c) = d := by omega
      calc ζ ^ d - ζ ^ c = ζ ^ (c + (d - c)) - ζ ^ c := by rw [this]
        _ = ζ ^ c * ζ ^ (d - c) - ζ ^ c := by rw [pow_add]
        _ = -(ζ ^ c) * (1 - ζ ^ (d - c)) := by ring
    rw [hsub, norm_mul, norm_neg, norm_pow, hζ1, one_pow, one_mul]
    exact gB_one_sub_pow_norm hL hζ (gB_coprime_of_lt hL (by omega) (by omega))
  rcases lt_or_gt_of_ne hab with h | h
  · rw [norm_sub_rev]; exact key a b h hb
  · exact key b a h ha

lemma root_pow_sub_one_norm_le {K : Type*} [NormedField K] [IsUltrametricDist K] {L : ℕ}
    (hL : L.Prime) {ζ : K} (hζ : IsPrimitiveRoot ζ L) (a : ℕ) :
    ‖ζ ^ a - 1‖ ≤ ‖1 - ζ‖ := by
  rw [norm_sub_rev]
  exact gB_norm_one_sub_pow_le (gB_prim_norm_one hL hζ).le a

lemma zeta_add_inv_norm {K : Type*} [NormedField K] [IsUltrametricDist K] {L : ℕ} (hL : L.Prime)
    (h5 : 5 ≤ L) {ζ : K} (hζ : IsPrimitiveRoot ζ L) : ‖ζ + ζ⁻¹‖ = 1 := by
  have hζ1 := gB_prim_norm_one hL hζ
  have hζ0 : ζ ≠ 0 := by
    intro h; rw [h, norm_zero] at hζ1; exact zero_ne_one hζ1
  have hpos : 0 < ‖1 - ζ‖ := (prim_root_norms hL hζ).2.2.1
  have h2 : ‖1 - ζ ^ 2‖ = ‖1 - ζ‖ :=
    gB_one_sub_pow_norm hL hζ (gB_coprime_of_lt hL (by norm_num) (by omega))
  have h4 : ‖1 - ζ ^ 4‖ = ‖1 - ζ‖ :=
    gB_one_sub_pow_norm hL hζ (gB_coprime_of_lt hL (by norm_num) (by omega))
  have hfac : 1 - ζ ^ 4 = (1 - ζ ^ 2) * (1 + ζ ^ 2) := by ring
  have hn : ‖1 + ζ ^ 2‖ = 1 := by
    have := congrArg norm hfac
    rw [norm_mul, h4, h2] at this
    have h' : ‖1 - ζ‖ * ‖1 + ζ ^ 2‖ = ‖1 - ζ‖ * 1 := by rw [mul_one]; exact this.symm
    exact mul_left_cancel₀ hpos.ne' h'
  have hsum : ζ + ζ⁻¹ = ζ⁻¹ * (1 + ζ ^ 2) := by
    field_simp
    ring
  rw [hsum, norm_mul, norm_inv, hζ1, hn]
  norm_num

lemma norm_natCast_padicComplex (p L : ℕ) [Fact p.Prime] (hL : L.Prime) :
    ‖((L : ℕ) : PadicComplex p)‖ = if p = L then (L : ℝ)⁻¹ else 1 := by
  have hext : ‖((L : ℕ) : PadicComplex p)‖ = ‖((L : ℕ) : Padic p)‖ := by
    rw [← map_natCast (algebraMap (Padic p) (PadicComplex p)) L]
    exact PadicComplex.norm_extends' p (L : Padic p)
  rw [hext]
  split_ifs with hpL
  · subst hpL
    exact Padic.norm_p
  · have hp : p.Prime := Fact.out
    refine Padic.norm_natCast_eq_one_iff.mpr ?_
    exact (Nat.coprime_primes hp hL).mpr hpL





end Roots

/-! ## C. Theta at the root of unity -/

lemma theta_zeta_props {p : ℕ} [Fact p.Prime] {q' ζ : PadicComplex p} {L : ℕ} (hL : L.Prime)
    (h5 : 5 ≤ L) (hq0 : 0 < ‖q'‖) (hq1 : ‖q'‖ < 1) (hζ : IsPrimitiveRoot ζ L) :
    Summable (AbcTheta.term q' ζ) ∧ ‖AbcTheta.theta q' ζ‖ = 1 := by
  have hζ1 : ‖ζ‖ = 1 := (prim_root_norms hL hζ).1
  have hζsum : ‖ζ + ζ⁻¹‖ = 1 := zeta_add_inv_norm hL h5 hζ
  have hterm_norm : ∀ n : ℤ, ‖AbcTheta.term q' ζ n‖ = ‖q'‖ ^ (n * (n + 1) / 2) := by
    intro n
    unfold AbcTheta.term
    rw [norm_mul, norm_zpow, norm_zpow, hζ1, one_zpow, mul_one]
  have hsumm : Summable (AbcTheta.term q' ζ) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · refine Summable.of_norm_bounded (summable_geometric_of_lt_one hq0.le hq1) fun n => ?_
      rw [hterm_norm n, ← zpow_natCast]
      have hexp : (n : ℤ) ≤ (n : ℤ) * ((n : ℤ) + 1) / 2 := by
        have h2 : 2 * (n : ℤ) ≤ (n : ℤ) * ((n : ℤ) + 1) := by
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · norm_num
          · have : (1 : ℤ) ≤ (n : ℤ) := by omega
            nlinarith
        omega
      exact zpow_le_zpow_right_of_le_one₀ hq0 hq1.le hexp
    · refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hq0.le hq1).mul_right ‖q'‖⁻¹) fun n => ?_
      rw [hterm_norm (-(n : ℤ))]
      have hge : (n : ℤ) - 1 ≤ (-(n : ℤ)) * (-(n : ℤ) + 1) / 2 := by
        have h2 : 2 * ((n : ℤ) - 1) ≤ (-(n : ℤ)) * (-(n : ℤ) + 1) := by
          rcases (show n = 0 ∨ n = 1 ∨ 2 ≤ n by omega) with rfl | rfl | hn2
          · norm_num
          · norm_num
          · have : (2 : ℤ) ≤ (n : ℤ) := by omega
            nlinarith
        omega
      have hrhs : ‖q'‖ ^ n * ‖q'‖⁻¹ = ‖q'‖ ^ ((n : ℤ) - 1) := by
        rw [← zpow_natCast, ← zpow_neg_one, ← zpow_add₀ hq0.ne', sub_eq_add_neg]
      rw [hrhs]
      exact zpow_le_zpow_right_of_le_one₀ hq0 hq1.le hge
  let tail : ℤ → PadicComplex p := fun n => if n = 0 ∨ n = -1 then 0 else AbcTheta.term q' ζ n
  have htail_summ : Summable tail := by
    refine (hsumm.indicator ({0, -1} : Set ℤ)ᶜ).congr fun n => ?_
    by_cases h : n = 0 ∨ n = -1 <;> simp [tail, h]
  have hdecomp : ∀ n : ℤ, AbcTheta.term q' ζ n =
      (if n = 0 then ζ else 0) + (if n = -1 then ζ⁻¹ else 0) + tail n := by
    intro n
    by_cases h0 : n = 0
    · subst h0; simp [tail, AbcTheta.term]
    · by_cases hm1 : n = -1
      · subst hm1; simp [tail, AbcTheta.term]
      · simp [tail, h0, hm1]
  have hs0 : Summable (fun n : ℤ => if n = (0 : ℤ) then ζ else 0) := (hasSum_ite_eq (0 : ℤ) ζ).summable
  have hsm1 : Summable (fun n : ℤ => if n = (-1 : ℤ) then ζ⁻¹ else 0) := (hasSum_ite_eq (-1 : ℤ) ζ⁻¹).summable
  have hsplit : AbcTheta.theta q' ζ = (ζ + ζ⁻¹) + ∑' n : ℤ, tail n := by
    unfold AbcTheta.theta
    rw [tsum_congr hdecomp, (hs0.add hsm1).tsum_add htail_summ, hs0.tsum_add hsm1, tsum_ite_eq, tsum_ite_eq]
  have htail_le : ‖∑' n : ℤ, tail n‖ ≤ ‖q'‖ := by
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hq0.le fun n => ?_
    by_cases h : n = 0 ∨ n = -1
    · simp [tail, h, hq0.le]
    · simp only [tail, h, ite_false, hterm_norm]
      have h1 : n ≠ 0 := fun hn => h (Or.inl hn)
      have h2 : n ≠ -1 := fun hn => h (Or.inr hn)
      have hexp : (1 : ℤ) ≤ n * (n + 1) / 2 := by
        have hpos : (2 : ℤ) ≤ n * (n + 1) := by
          rcases lt_or_gt_of_ne h1 with hlt | hgt
          · have : n ≤ -2 := by omega
            nlinarith
          · nlinarith
        omega
      simpa using zpow_le_zpow_right_of_le_one₀ hq0 hq1.le hexp
  refine ⟨hsumm, ?_⟩
  rw [hsplit]
  have hlt : ‖∑' n : ℤ, tail n‖ < ‖ζ + ζ⁻¹‖ := by rw [hζsum]; exact htail_le.trans_lt hq1
  rw [ultra_add_eq_left hlt, hζsum]

lemma sum_fin_succ_eq (m : ℕ) : ∑ j : Fin m, (j.val + 1) = m * (m + 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => j + 1) m]
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h2 : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
    obtain ⟨t, ht⟩ := h2
    have e1 : (k + 1) * (k + 1 + 1) = 2 * (t + (k + 1)) := by nlinarith [ht]
    rw [ht, e1, Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ (by norm_num)]

/-! ## D. Column representation -/

lemma col_poly_repr_gen {p : ℕ} [Fact p.Prime] {q' r ζ : PadicComplex p} {L : ℕ} [NeZero L]
    (hr : r ^ (2 * L) = q') (hr0 : 0 < ‖r‖) (hr1 : ‖r‖ < 1) (hζ1 : ‖ζ‖ = 1)
    (j : ℕ) (hj1 : 1 ≤ j) (hjL : 2 * j < L) :
    ∃ C' : Fin L → PadicComplex p, (∀ d, ‖C' d‖ ≤ ‖r‖ ^ 2) ∧
      ∀ w : PadicComplex p, w ^ L = 1 →
        Summable (AbcTheta.term q' ((r * w) ^ j * ζ)) ∧
        AbcTheta.theta q' ((r * w) ^ j * ζ) ≠ 0 ∧
        AbcTheta.theta q' ζ / AbcTheta.theta q' ((r * w) ^ j * ζ) =
          (AbcTheta.theta q' ζ * ζ) * r ^ j * (w ^ j + evalL C' w) := by
  have hr_ne : r ≠ 0 := norm_pos_iff.mp hr0
  have hζ_ne : ζ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hζ1; exact zero_ne_one hζ1
  have hL0 : (0 : ℤ) < (L : ℤ) := by omega
  have hj1Z : (1 : ℤ) ≤ (j : ℤ) := by exact_mod_cast hj1
  have hjLZ : 2 * (j : ℤ) < (L : ℤ) := by exact_mod_cast hjL
  let c : ℤ → PadicComplex p := fun n =>
    if n = -1 then 0 else r ^ ((L : ℤ) * n * (n + 1) + (j : ℤ) * (2 * n + 2)) * ζ ^ (2 * n + 2)
  have hexp_ge2 : ∀ n : ℤ, n ≠ -1 →
      (2 : ℤ) ≤ (L : ℤ) * n * (n + 1) + (j : ℤ) * (2 * n + 2) := by
    intro n hn
    have hfac : (L : ℤ) * n * (n + 1) + (j : ℤ) * (2 * n + 2) =
        (n + 1) * ((L : ℤ) * n + 2 * (j : ℤ)) := by ring
    rw [hfac]
    rcases (show n ≤ -2 ∨ 0 ≤ n by omega) with hle | hge
    · have h1 : (L : ℤ) * n + 2 * (j : ℤ) ≤ -2 := by nlinarith
      nlinarith
    · have h1 : 2 ≤ (L : ℤ) * n + 2 * (j : ℤ) := by nlinarith
      nlinarith
  have hc_norm : ∀ n : ℤ, ‖c n‖ ≤ ‖r‖ ^ 2 := by
    intro n
    by_cases hn : n = -1
    · simp [c, hn]
    · simp only [c, hn, ite_false, norm_mul, norm_zpow, hζ1, one_zpow, mul_one]
      have h := zpow_le_zpow_right_of_le_one₀ hr0 hr1.le (hexp_ge2 n hn)
      simpa using h
  have hc_norm_summ : Summable (fun n : ℤ => ‖c n‖) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
        (summable_geometric_of_lt_one hr0.le hr1)
      have hn : (n : ℤ) ≠ -1 := by omega
      simp only [c, hn, ite_false, norm_mul, norm_zpow, hζ1, one_zpow, mul_one, ← zpow_natCast]
      have hn0 : (0 : ℤ) ≤ (n : ℤ) := by positivity
      have hexp : (n : ℤ) ≤ (L : ℤ) * (n : ℤ) * ((n : ℤ) + 1) + (j : ℤ) * (2 * (n : ℤ) + 2) := by
        have h1 : 0 ≤ (L : ℤ) * (n : ℤ) * ((n : ℤ) + 1) := by positivity
        nlinarith
      exact zpow_le_zpow_right_of_le_one₀ hr0 hr1.le hexp
    · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
        ((summable_geometric_of_lt_one hr0.le hr1).mul_right (‖r‖ ^ (-2 : ℤ)))
      by_cases hn1 : n = 1
      · subst hn1; simp [c]; positivity
      · have hn : -(n : ℤ) ≠ -1 := by omega
        simp only [c, hn, ite_false, norm_mul, norm_zpow, hζ1, one_zpow, mul_one]
        have hrhs : ‖r‖ ^ n * ‖r‖ ^ (-2 : ℤ) = ‖r‖ ^ ((n : ℤ) - 2) := by
          rw [← zpow_natCast, ← zpow_add₀ hr0.ne', sub_eq_add_neg]
        rw [hrhs]
        have hexp : (n : ℤ) - 2 ≤
            (L : ℤ) * (-(n : ℤ)) * (-(n : ℤ) + 1) + (j : ℤ) * (2 * (-(n : ℤ)) + 2) := by
          rcases (show n = 0 ∨ 2 ≤ n by omega) with rfl | hn2
          · push_cast; linarith
          · have hn2Z : (2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn2
            have hfac : (L : ℤ) * (-(n : ℤ)) * (-(n : ℤ) + 1) + (j : ℤ) * (2 * (-(n : ℤ)) + 2) =
                ((n : ℤ) - 1) * ((L : ℤ) * (n : ℤ) - 2 * (j : ℤ)) := by ring
            rw [hfac]
            have h1 : 1 ≤ (L : ℤ) * (n : ℤ) - 2 * (j : ℤ) := by nlinarith
            nlinarith
        exact zpow_le_zpow_right_of_le_one₀ hr0 hr1.le hexp
  have hc_summ : Summable c := Summable.of_norm hc_norm_summ
  let B : Fin L → PadicComplex p := fun d =>
    ∑' n : ℤ, if (j : ℤ) * (2 * n + 2) % (L : ℤ) = (d.val : ℤ) then c n else 0
  have hB_summ : ∀ d : Fin L, Summable (fun n : ℤ =>
      if (j : ℤ) * (2 * n + 2) % (L : ℤ) = (d.val : ℤ) then c n else 0) :=
    fun d => (hc_summ.indicator {n : ℤ | (j : ℤ) * (2 * n + 2) % (L : ℤ) = (d.val : ℤ)}).congr
      fun n => by
        by_cases h : (j : ℤ) * (2 * n + 2) % (L : ℤ) = (d.val : ℤ) <;> simp [h]
  have hB_norm : ∀ d : Fin L, ‖B d‖ ≤ ‖r‖ ^ 2 := fun d => by
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun n => ?_
    split_ifs
    · exact hc_norm n
    · simp
  let negB : Fin L → PadicComplex p := fun d => -B d
  have hnegB_norm : ∀ d : Fin L, ‖negB d‖ ≤ ‖r‖ ^ 2 := fun d => by simpa [negB] using hB_norm d
  have hr2_lt1 : ‖r‖ ^ 2 < 1 := by nlinarith
  let C : Fin L → PadicComplex p := fun d => ∑' k : ℕ, convPowL negB (k + 1) d
  have hC_summ : ∀ d : Fin L, Summable (fun k : ℕ => convPowL negB (k + 1) d) := fun d => by
    have hgeom : Summable (fun k : ℕ => (‖r‖ ^ 2) ^ (k + 1)) :=
      ((summable_geometric_of_lt_one (by positivity) hr2_lt1).mul_left (‖r‖ ^ 2)).congr fun k =>
        (pow_succ' (‖r‖ ^ 2) k).symm
    exact Summable.of_norm_bounded hgeom fun k =>
      norm_convPowL_le (by positivity) hnegB_norm (k + 1) d
  have hC_norm : ∀ d : Fin L, ‖C d‖ ≤ ‖r‖ ^ 2 := fun d => by
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun k => ?_
    exact (norm_convPowL_le (by positivity) hnegB_norm (k + 1) d).trans
      (by rw [pow_succ']; exact mul_le_of_le_one_right (by positivity)
            (pow_le_one₀ (by positivity) hr2_lt1.le))
  let jFin : Fin L := ⟨j, by omega⟩
  let C' : Fin L → PadicComplex p := fun d => C (d - jFin)
  refine ⟨C', fun d => hC_norm (d - jFin), ?_⟩
  intro w hw
  have hLne : L ≠ 0 := NeZero.ne L
  have hw_ne : w ≠ 0 := by
    intro h0; rw [h0, zero_pow hLne] at hw; exact zero_ne_one hw
  have hw1 : ‖w‖ = 1 := by
    have h := congrArg norm hw
    rw [norm_pow, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) hLne).mp h
  have hrw_ne : (r * w) ^ j * ζ ≠ 0 := mul_ne_zero (pow_ne_zero j (mul_ne_zero hr_ne hw_ne)) hζ_ne
  have hterm_mul : ∀ n : ℤ, ((r * w) ^ j * ζ) * AbcTheta.term q' ((r * w) ^ j * ζ) n =
      (if n = -1 then 1 else 0) + c n * w ^ ((j : ℤ) * (2 * n + 2)) := by
    intro n
    unfold AbcTheta.term
    have heven : 2 ∣ n * (n + 1) := (Int.even_mul_succ_self n).two_dvd
    have hdiv2 : (2 * (L : ℤ)) * (n * (n + 1) / 2) = (L : ℤ) * n * (n + 1) := by
      rcases heven with ⟨k, hk⟩
      rw [hk, Int.mul_ediv_cancel_left k (by decide), mul_assoc (L : ℤ) n, hk]; ring
    by_cases hn : n = -1
    · subst hn
      have he1 : (-1 : ℤ) * (-1 + 1) / 2 = 0 := by norm_num
      have he2 : 2 * (-1 : ℤ) + 1 = -1 := by norm_num
      rw [he1, he2, zpow_zero, one_mul, zpow_neg_one, mul_inv_cancel₀ hrw_ne]
      simp [c]
    · simp only [hn, ite_false, zero_add, c]
      have hqpow : q' ^ (n * (n + 1) / 2) = r ^ ((L : ℤ) * n * (n + 1)) := by
        rw [← hr, ← zpow_natCast r (2 * L), ← zpow_mul]
        push_cast
        rw [hdiv2]
      have hpow_rw : ((r * w) ^ j * ζ) * ((r * w) ^ j * ζ) ^ (2 * n + 1) =
          ((r * w) ^ j * ζ) ^ (2 * n + 2) := by
        conv_rhs => rw [show (2 * n + 2 : ℤ) = 1 + (2 * n + 1) by ring, zpow_add₀ hrw_ne, zpow_one]
      rw [hqpow]
      calc ((r * w) ^ j * ζ) * (r ^ ((L : ℤ) * n * (n + 1)) * ((r * w) ^ j * ζ) ^ (2 * n + 1))
          = r ^ ((L : ℤ) * n * (n + 1)) * (((r * w) ^ j * ζ) * ((r * w) ^ j * ζ) ^ (2 * n + 1)) := by
            ring
        _ = r ^ ((L : ℤ) * n * (n + 1)) * ((r * w) ^ j * ζ) ^ (2 * n + 2) := by rw [hpow_rw]
        _ = r ^ ((L : ℤ) * n * (n + 1)) *
              ((r ^ (j : ℤ) * w ^ (j : ℤ)) ^ (2 * n + 2) * ζ ^ (2 * n + 2)) := by
            rw [mul_zpow, mul_pow, ← zpow_natCast r j, ← zpow_natCast w j]
        _ = r ^ ((L : ℤ) * n * (n + 1)) * (r ^ ((j : ℤ) * (2 * n + 2)) *
              w ^ ((j : ℤ) * (2 * n + 2)) * ζ ^ (2 * n + 2)) := by
            rw [mul_zpow, ← zpow_mul, ← zpow_mul]
        _ = (r ^ ((L : ℤ) * n * (n + 1)) * r ^ ((j : ℤ) * (2 * n + 2))) * ζ ^ (2 * n + 2) *
              w ^ ((j : ℤ) * (2 * n + 2)) := by ring
        _ = r ^ ((L : ℤ) * n * (n + 1) + (j : ℤ) * (2 * n + 2)) * ζ ^ (2 * n + 2) *
              w ^ ((j : ℤ) * (2 * n + 2)) := by
            rw [← zpow_add₀ hr_ne]
  have hcw_summ : Summable (fun n : ℤ => c n * w ^ ((j : ℤ) * (2 * n + 2))) := by
    refine Summable.of_norm_bounded hc_norm_summ fun n => ?_
    rw [norm_mul, norm_zpow, hw1, one_zpow, mul_one]
  have hm1_summ : Summable (fun n : ℤ => if n = (-1 : ℤ) then (1 : PadicComplex p) else 0) :=
    (hasSum_ite_eq (-1 : ℤ) (1 : PadicComplex p)).summable
  have htheta_summ : Summable (AbcTheta.term q' ((r * w) ^ j * ζ)) := by
    have hmul_summ : Summable (fun n : ℤ =>
        ((r * w) ^ j * ζ) * AbcTheta.term q' ((r * w) ^ j * ζ) n) :=
      (hm1_summ.add hcw_summ).congr fun n => (hterm_mul n).symm
    exact (hmul_summ.mul_left (((r * w) ^ j * ζ)⁻¹)).congr fun n => by
      rw [← mul_assoc, inv_mul_cancel₀ hrw_ne, one_mul]
  have hevalB : evalL B w = ∑' n : ℤ, c n * w ^ ((j : ℤ) * (2 * n + 2)) := by
    unfold evalL
    have hterm_d : ∀ d : Fin L, B d * w ^ d.val =
        ∑' n : ℤ, (if (j : ℤ) * (2 * n + 2) % (L : ℤ) = (d.val : ℤ) then c n * w ^ d.val else 0) := by
      intro d
      dsimp only [B]
      rw [← (hB_summ d).tsum_mul_right]
      exact tsum_congr fun n => by split_ifs <;> simp
    simp_rw [hterm_d]
    have hsumm_d : ∀ d : Fin L, Summable (fun n : ℤ =>
        if (j : ℤ) * (2 * n + 2) % (L : ℤ) = (d.val : ℤ) then c n * w ^ d.val else 0) := fun d =>
      ((hB_summ d).mul_right (w ^ d.val)).congr fun n => by split_ifs <;> simp
    rw [← Summable.tsum_finsetSum (fun d _ => hsumm_d d)]
    refine tsum_congr fun n => ?_
    have hmod_nn : 0 ≤ (j : ℤ) * (2 * n + 2) % (L : ℤ) := Int.emod_nonneg _ (by omega)
    have hmod_lt : (j : ℤ) * (2 * n + 2) % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos _ hL0
    let d0 : Fin L := ⟨Int.toNat ((j : ℤ) * (2 * n + 2) % (L : ℤ)), by omega⟩
    have hd0 : (j : ℤ) * (2 * n + 2) % (L : ℤ) = (d0.val : ℤ) := by
      dsimp only [d0]; exact (Int.toNat_of_nonneg hmod_nn).symm
    rw [Finset.sum_eq_single d0]
    · simp only [hd0, ite_true]
      congr 1
      exact (zpow_eq_finL_pow hw ((j : ℤ) * (2 * n + 2))).symm
    · intro d _ hne
      have hneZ : (j : ℤ) * (2 * n + 2) % (L : ℤ) ≠ (d.val : ℤ) := by
        rw [hd0]; intro h; exact hne (Fin.ext (by exact_mod_cast h.symm))
      simp [hneZ]
    · intro h; exact absurd (Finset.mem_univ _) h
  have htheta_eq : ((r * w) ^ j * ζ) * AbcTheta.theta q' ((r * w) ^ j * ζ) = 1 + evalL B w := by
    unfold AbcTheta.theta
    rw [← htheta_summ.tsum_mul_left, tsum_congr hterm_mul, hm1_summ.tsum_add hcw_summ, tsum_ite_eq,
      hevalB]
  have hB_val_lt1 : ‖evalL B w‖ < 1 := by
    have hle : ‖evalL B w‖ ≤ ‖r‖ ^ 2 := by
      unfold evalL
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun d _ => ?_
      rw [norm_mul, norm_pow, hw1, one_pow, mul_one]
      exact hB_norm d
    exact hle.trans_lt hr2_lt1
  have h1B_ne : 1 + evalL B w ≠ 0 := by
    intro h0
    have h1 : ‖(1 : PadicComplex p) + evalL B w‖ = 1 := by
      simpa using ultra_add_eq_left
        (by simpa using hB_val_lt1 : ‖evalL B w‖ < ‖(1 : PadicComplex p)‖)
    rw [h0, norm_zero] at h1; norm_num at h1
  have hevalC : 1 + evalL C w = (1 + evalL B w)⁻¹ := by
    have hneg_lt : ‖-(evalL B w)‖ < 1 := by rwa [norm_neg]
    have hgeom : HasSum (fun k : ℕ => (-(evalL B w)) ^ k) (1 - (-(evalL B w)))⁻¹ :=
      hasSum_geometric_of_norm_lt_one hneg_lt
    have heval_negB : evalL negB w = -(evalL B w) := by
      unfold evalL negB
      simp [Finset.sum_neg_distrib]
    have hC_eval : evalL C w = ∑' k : ℕ, (-(evalL B w)) ^ (k + 1) := by
      unfold evalL
      have hterm : ∀ d : Fin L, C d * w ^ d.val = ∑' k : ℕ, convPowL negB (k + 1) d * w ^ d.val :=
        fun d => (Summable.tsum_mul_right (w ^ d.val) (hC_summ d)).symm
      simp_rw [hterm]
      rw [← Summable.tsum_finsetSum (fun d _ => (hC_summ d).mul_right (w ^ d.val))]
      refine tsum_congr fun k => ?_
      change evalL (convPowL negB (k + 1)) w = (-(evalL B w)) ^ (k + 1)
      rw [evalL_convPowL hw, heval_negB]
    rw [hC_eval, show (1 + evalL B w)⁻¹ = (1 - (-(evalL B w)))⁻¹ by ring, ← hgeom.tsum_eq,
      hgeom.summable.tsum_eq_zero_add, pow_zero]
  have hwC : w ^ j * evalL C w = evalL C' w := by
    unfold evalL
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun d _ => d + jFin) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ h; exact add_right_cancel h
    · intro d _; exact ⟨d - jFin, Finset.mem_univ _, sub_add_cancel d jFin⟩
    · intro d _
      dsimp only [C']
      rw [add_sub_cancel_right]
      have hpow : w ^ j * w ^ d.val = w ^ (d + jFin).val := by
        have h1 : w ^ j = w ^ jFin.val := rfl
        rw [h1, mul_comm (w ^ jFin.val) (w ^ d.val), pow_finL_add hw]
      calc w ^ j * (C d * w ^ d.val) = C d * (w ^ j * w ^ d.val) := by ring
        _ = C d * w ^ (d + jFin).val := by rw [hpow]
  have htheta_ne : AbcTheta.theta q' ((r * w) ^ j * ζ) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at htheta_eq; exact h1B_ne htheta_eq.symm
  have hinv_theta : (AbcTheta.theta q' ((r * w) ^ j * ζ))⁻¹ =
      ((r * w) ^ j * ζ) * (1 + evalL C w) := by
    rw [hevalC]
    apply mul_left_cancel₀ htheta_ne
    rw [mul_inv_cancel₀ htheta_ne]
    symm
    calc AbcTheta.theta q' ((r * w) ^ j * ζ) * (((r * w) ^ j * ζ) * (1 + evalL B w)⁻¹)
        = (((r * w) ^ j * ζ) * AbcTheta.theta q' ((r * w) ^ j * ζ)) * (1 + evalL B w)⁻¹ := by ring
      _ = (1 + evalL B w) * (1 + evalL B w)⁻¹ := by rw [htheta_eq]
      _ = 1 := mul_inv_cancel₀ h1B_ne
  refine ⟨htheta_summ, htheta_ne, ?_⟩
  rw [div_eq_mul_inv, hinv_theta, mul_pow]
  calc AbcTheta.theta q' ζ * (r ^ j * w ^ j * ζ * (1 + evalL C w))
      = (AbcTheta.theta q' ζ * ζ) * r ^ j * (w ^ j + w ^ j * evalL C w) := by ring
    _ = (AbcTheta.theta q' ζ * ζ) * r ^ j * (w ^ j + evalL C' w) := by rw [hwC]

/-! ## E. Determinants -/

section Det


lemma gE1_det_expand {K : Type*} [Field K] {m N : ℕ} (c : Fin m → Fin N → K) (e : Fin m → K) :
    (Matrix.of fun j i => ∑ d : Fin N, c j d * e i ^ d.val).det =
      ∑ g : Fin m → Fin N, (∏ j, c j (g j)) * (Matrix.of fun j i => e i ^ (g j).val).det := by
  have h := (Matrix.detRowAlternating (n := Fin m) (R := K)).toMultilinearMap.map_sum
    (fun j (d : Fin N) => c j d • fun i => e i ^ d.val)
  simp only [AlternatingMap.coe_multilinearMap] at h
  have h2 : (fun j => ∑ d : Fin N, c j d • fun i => e i ^ d.val) =
      (Matrix.of fun j i => ∑ d : Fin N, c j d * e i ^ d.val) := by
    ext j i; simp [Finset.sum_apply]
  rw [h2] at h
  rw [Matrix.det, h]
  refine Finset.sum_congr rfl fun g _ => ?_
  have := (Matrix.detRowAlternating (n := Fin m) (R := K)).toMultilinearMap.map_smul_univ
    (fun j => c j (g j)) (fun j i => e i ^ (g j).val)
  simp only [AlternatingMap.coe_multilinearMap, RingHom.id_apply, smul_eq_mul] at this
  rw [this]; rfl

lemma gE1_inj_sum (m : ℕ) (g : Fin m → ℕ) (hg : Function.Injective g) :
    m * (m - 1) / 2 ≤ ∑ j, g j := by
  have h := Finset.sum_range_le_sum (s := (Finset.univ.image fun j => (g j : ℤ))) (c := 0)
    (by intro x hx; simp at hx; obtain ⟨j, rfl⟩ := hx; positivity)
  rw [Finset.card_image_of_injective _ (fun a b h => hg (by exact_mod_cast h)), Finset.sum_image
    (fun a _ b _ h => hg (by exact_mod_cast h))] at h
  simp only [zero_add, Finset.card_univ, Fintype.card_fin] at h
  have h2 := Finset.sum_range_id_mul_two m
  have : ((∑ n ∈ Finset.range m, n : ℕ) : ℤ) ≤ ((∑ j, g j : ℕ) : ℤ) := by push_cast; exact h
  omega

lemma gE1_pow_expand {K : Type*} [CommRing K] (x : K) {n N : ℕ} (hn : n < N) :
    x ^ n = ∑ k : Fin N, (n.choose k.val : K) * (x - 1) ^ k.val := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (n.choose k : K) * (x - 1) ^ k) N]
  have hx : x = (x - 1) + 1 := by ring
  conv_lhs => rw [hx, add_pow]
  rw [← Finset.sum_subset (Finset.range_subset_range.2 (show n + 1 ≤ N by omega))]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_comm]
  · intro k hk hk'
    simp only [Finset.mem_range] at hk hk'
    simp [Nat.choose_eq_zero_of_lt (show n < k by omega)]

lemma gE1_norm_det_inj {K : Type*} [NormedField K] {m : ℕ}
    (e : Fin m → K) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (he : ∀ i, ‖e i‖ ≤ ρ)
    (g : Fin m → ℕ) (hg : Function.Injective g) [IsUltrametricDist K] :
    ‖(Matrix.of fun (j : Fin m) (i : Fin m) => e i ^ g j).det‖ ≤ ρ ^ (m * (m - 1) / 2) := by
  rw [Matrix.det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun σ _ => ?_
  have h1 : ‖∏ i, (Matrix.of fun (j : Fin m) (i : Fin m) => e i ^ g j) (σ i) i‖ ≤
      ρ ^ (∑ i, g (σ i)) := by
    rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
    simp only [Matrix.of_apply, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (he i) _
  have h2 : ∑ i, g (σ i) = ∑ j, g j := Equiv.sum_comp σ g
  rw [h2] at h1
  have h3 : ρ ^ (∑ j, g j) ≤ ρ ^ (m * (m - 1) / 2) :=
    pow_le_pow_of_le_one hρ0 hρ1 (gE1_inj_sum m g hg)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h, one_smul]; exact h1.trans h3
  · rw [h, Units.neg_smul, one_smul, norm_neg]; exact h1.trans h3

/-- Monomial determinants at points within `ρ` of `1` are divisible by `ρ ^ (m(m-1)/2)`. -/
lemma norm_det_pow_le {K : Type*} [NormedField K] [IsUltrametricDist K] {m : ℕ}
    (w : Fin m → K) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hw : ∀ i, ‖w i - 1‖ ≤ ρ)
    (f : Fin m → ℕ) :
    ‖(Matrix.of fun (j : Fin m) (i : Fin m) => w i ^ f j).det‖ ≤ ρ ^ (m * (m - 1) / 2) := by
  set N := ∑ j, f j + 1 with hN
  have hfN : ∀ j, f j < N := fun j => by
    have := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  have hM : (Matrix.of fun (j : Fin m) (i : Fin m) => w i ^ f j) =
      Matrix.of fun j i => ∑ d : Fin N, ((f j).choose d.val : K) * (w i - 1) ^ d.val := by
    ext j i
    simp only [Matrix.of_apply]
    exact gE1_pow_expand (w i) (hfN j)
  rw [hM, gE1_det_expand]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun g _ => ?_
  rw [norm_mul]
  have hc : ‖∏ j, ((f j).choose (g j).val : K)‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      fun j _ => IsUltrametricDist.norm_natCast_le_one K _
  by_cases hg : Function.Injective fun j => (g j).val
  · have hd := gE1_norm_det_inj (fun i => w i - 1) hρ0 hρ1 hw (fun j => (g j).val) hg
    calc _ ≤ 1 * ρ ^ (m * (m - 1) / 2) :=
          mul_le_mul hc hd (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  · have hz : (Matrix.of fun (j : Fin m) (i : Fin m) => (w i - 1) ^ (g j).val).det = 0 := by
      simp only [Function.Injective, not_forall] at hg
      obtain ⟨a, b, hab, hne⟩ := hg
      exact Matrix.det_zero_of_row_eq hne (by ext i; simp [hab])
    rw [hz, norm_zero, mul_zero]; positivity

lemma gE2_det_succ_eq {K : Type*} [Field K] {m : ℕ} (w : Fin m → K) :
    (Matrix.of fun (j i : Fin m) => w i ^ (j.val + 1)).det =
      (∏ i, w i) * ∏ i, ∏ j ∈ Finset.Ioi i, (w j - w i) := by
  rw [← Matrix.det_vandermonde, ← Matrix.det_transpose (Matrix.vandermonde w),
    ← Matrix.det_mul_row]
  congr 1; ext j i; simp [Matrix.vandermonde, pow_succ, mul_comm]

lemma gE2_sum_card_Ioi (m : ℕ) :
    ∑ i : Fin m, (Finset.Ioi i).card = m * (m - 1) / 2 := by
  simp_rw [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i => m - 1 - i) m,
    Finset.sum_range_reflect (fun i => i) m]
  have h := Finset.sum_range_id_mul_two m
  omega

/-- The leading (Vandermonde) determinant. -/
lemma norm_det_vandermonde_succ {K : Type*} [NormedField K] {m : ℕ} (w : Fin m → K) {ρ : ℝ}
    (hw1 : ∀ i, ‖w i‖ = 1) (hdiff : ∀ i i', i ≠ i' → ‖w i - w i'‖ = ρ) :
    ‖(Matrix.of fun (j : Fin m) (i : Fin m) => w i ^ (j.val + 1)).det‖ =
      ρ ^ (m * (m - 1) / 2) := by
  rw [gE2_det_succ_eq, norm_mul, norm_prod, norm_prod]
  simp_rw [norm_prod, hw1]
  have hin : ∀ i : Fin m, ∏ j ∈ Finset.Ioi i, ‖w j - w i‖ = ρ ^ (Finset.Ioi i).card := by
    intro i
    rw [Finset.prod_congr rfl (g := fun _ => ρ), Finset.prod_const]
    intro j hj
    exact hdiff j i (ne_of_gt (Finset.mem_Ioi.mp hj))
  simp_rw [hin]
  rw [Finset.prod_const_one, one_mul, Finset.prod_pow_eq_pow_sum, gE2_sum_card_Ioi]

lemma gE2_det_multilinear {K : Type*} [Field K] {m L : ℕ} (c : Fin m → Fin L → K)
    (w : Fin m → K) :
    (Matrix.of fun j i => ∑ d : Fin L, c j d * w i ^ d.val).det =
      ∑ f : Fin m → Fin L, (∏ j, c j (f j)) * (Matrix.of fun j i => w i ^ (f j).val).det := by
  have h := (Matrix.detRowAlternating (n := Fin m) (R := K)).toMultilinearMap.map_sum
    (fun j (d : Fin L) => c j d • fun i => w i ^ d.val)
  simp only [AlternatingMap.coe_multilinearMap] at h
  have h2 : (fun j => ∑ d : Fin L, c j d • fun i => w i ^ d.val) =
      (Matrix.of fun j i => ∑ d : Fin L, c j d * w i ^ d.val) := by
    ext j i; simp [Finset.sum_apply]
  rw [h2] at h
  rw [Matrix.det, h]
  refine Finset.sum_congr rfl fun f _ => ?_
  have := (Matrix.detRowAlternating (n := Fin m) (R := K)).toMultilinearMap.map_smul_univ
    (fun j => c j (f j)) (fun j i => w i ^ (f j).val)
  simp only [AlternatingMap.coe_multilinearMap, RingHom.id_apply, smul_eq_mul] at this
  rw [this]; rfl

/-- Perturbed determinant: small corrections do not change the norm. -/
lemma norm_det_perturbed_gen {K : Type*} [NormedField K] [IsUltrametricDist K] {m L : ℕ}
    [NeZero L] (hmL : m < L) (w : Fin m → K) (hwL : ∀ i, w i ^ L = 1) {ρ ε : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hw1 : ∀ i, ‖w i‖ = 1)
    (hdiff : ∀ i i', i ≠ i' → ‖w i - w i'‖ = ρ) (hnear : ∀ i, ‖w i - 1‖ ≤ ρ)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (C : Fin m → Fin L → K) (hC : ∀ j d, ‖C j d‖ ≤ ε) :
    ‖(Matrix.of fun (j : Fin m) (i : Fin m) => w i ^ (j.val + 1) + evalL (C j) (w i)).det‖ =
      ρ ^ (m * (m - 1) / 2) := by
  classical
  set N := m * (m - 1) / 2 with hN
  let f0 : Fin m → Fin L := fun j => ⟨j.val + 1, by omega⟩
  let c : Fin m → Fin L → K := fun j d => (if d = f0 j then 1 else 0) + C j d
  have hentry : (Matrix.of fun (j : Fin m) (i : Fin m) => w i ^ (j.val + 1) + evalL (C j) (w i))
      = Matrix.of fun j i => ∑ d : Fin L, c j d * w i ^ d.val := by
    ext j i
    simp only [Matrix.of_apply, c, add_mul, Finset.sum_add_distrib, evalL, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, f0]
  rw [hentry, gE2_det_multilinear, ← Finset.add_sum_erase _ _ (Finset.mem_univ f0)]
  have hc_le : ∀ j d, ‖c j d‖ ≤ 1 := by
    intro j d
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ((hC j d).trans hε1.le))
    split_ifs <;> simp
  have hc0 : ∀ j, ‖c j (f0 j)‖ = 1 := by
    intro j
    simp only [c, ite_true]
    rw [ultra_add_eq_left (by simpa using (hC j (f0 j)).trans_lt hε1), norm_one]
  have hlead : ‖(∏ j, c j (f0 j)) * (Matrix.of fun j i => w i ^ (f0 j).val).det‖ = ρ ^ N := by
    rw [norm_mul, norm_prod]
    simp_rw [hc0]
    rw [Finset.prod_const_one, one_mul]
    exact norm_det_vandermonde_succ w hw1 hdiff
  have hρN : 0 < ρ ^ N := pow_pos hρ0 N
  have hrest : ‖∑ f ∈ Finset.univ.erase f0,
      (∏ j, c j (f j)) * (Matrix.of fun j i => w i ^ (f j).val).det‖ ≤ ε * ρ ^ N := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) ?_
    intro f hf
    have hne : f ≠ f0 := Finset.ne_of_mem_erase hf
    obtain ⟨j0, hj0⟩ : ∃ j0, f j0 ≠ f0 j0 := Function.ne_iff.mp hne
    rw [norm_mul, norm_prod]
    have hdet := norm_det_pow_le w hρ0.le hρ1 hnear (fun j => (f j).val)
    have hprod : ∏ j, ‖c j (f j)‖ ≤ ε := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j0)]
      have h1 : ‖c j0 (f j0)‖ ≤ ε := by
        simp only [c, hj0, ite_false, zero_add]
        exact hC _ _
      have h2 : ∏ j ∈ Finset.univ.erase j0, ‖c j (f j)‖ ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hc_le j (f j))
      calc ‖c j0 (f j0)‖ * ∏ j ∈ Finset.univ.erase j0, ‖c j (f j)‖ ≤ ε * 1 :=
            mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) hε0
        _ = ε := mul_one ε
    exact mul_le_mul hprod hdet (norm_nonneg _) hε0
  have hlt : ‖∑ f ∈ Finset.univ.erase f0,
      (∏ j, c j (f j)) * (Matrix.of fun j i => w i ^ (f j).val).det‖ <
      ‖(∏ j, c j (f0 j)) * (Matrix.of fun j i => w i ^ (f0 j).val).det‖ := by
    rw [hlead]
    calc _ ≤ ε * ρ ^ N := hrest
      _ < 1 * ρ ^ N := mul_lt_mul_of_pos_right hε1 hρN
      _ = ρ ^ N := one_mul _
  rw [ultra_add_eq_left hlt, hlead]


end Det

end Conjectures.JoshiAbc.RedTeamUniformJointThetaMinors_aux

open Conjectures.JoshiAbc.RedTeamJointThetaMinors_aux
  Conjectures.JoshiAbc.RedTeamUniformJointThetaMinors_aux in
theorem Conjectures.JoshiAbc.RedTeamUniformJointThetaMinors :
by
  classical
  exact
    ∀ p ℓ : ℕ, ∀ hp : p.Prime, ℓ.Prime → 7 ≤ ℓ → by
      letI : Fact p.Prime := ⟨hp⟩
      exact
        ∀ q : Padic p, 0 < ‖q‖ → ‖q‖ < 1 →
          let K := PadicComplex p
          let Q := algebraMap (Padic p) K q
          let m := (ℓ-1)/2
          let term := fun (x : K) (n : ℤ) => Q^(n*(n+1)/2) * x^(2*n+1)
          let theta := fun (x : K) => ∑' n : ℤ, term x n
          (∃ r z : K, r^(2*ℓ) = Q ∧ IsPrimitiveRoot z ℓ) ∧
          ∀ r z : K, r^(2*ℓ) = Q → IsPrimitiveRoot z ℓ →
            Summable (term z) ∧ theta z ≠ 0 ∧
            (∀ (j : Fin m) (i : Fin ℓ),
              let x := (r*z^i.val)^(j.val+1)*z
              Summable (term x) ∧ theta x ≠ 0 ∧ ‖theta z / theta x‖ = ‖r‖^(j.val+1)) ∧
            ‖1-z‖^(ℓ-1) = (if p=ℓ then (ℓ : ℝ)⁻¹ else 1) ∧
            ∀ σ : Fin m → Fin ℓ, Function.Injective σ →
              let M : Matrix (Fin m) (Fin m) K := fun j i =>
                theta z / theta ((r*z^(σ i).val)^(j.val+1)*z)
              ‖M.det‖ = ‖r‖^(m*(m+1)/2) * ‖1-z‖^(m*(m-1)/2) := by
  classical
  intro p ℓ hp hℓ h7
  have hpF : Fact p.Prime := ⟨hp⟩
  have hℓ0 : NeZero ℓ := ⟨hℓ.ne_zero⟩
  intro q hq0 hq1
  dsimp only
  have hQn : ‖algebraMap (Padic p) (PadicComplex p) q‖ = ‖q‖ := PadicComplex.norm_extends' p q
  refine ⟨?_, ?_⟩
  · obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap (Padic p) (PadicComplex p) q)
      (by omega : 0 < 2 * ℓ)
    obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (PadicComplex p) ℓ
    exact ⟨r, z, hr, hz⟩
  intro r z hr hz
  set Q := algebraMap (Padic p) (PadicComplex p) q with hQ
  have hr_norm : ‖r‖ ^ (2 * ℓ) = ‖q‖ := by rw [← norm_pow, hr, hQn]
  have hr0 : 0 < ‖r‖ := by
    by_contra! h
    have he := le_antisymm h (norm_nonneg r)
    rw [he, zero_pow (by omega : 2 * ℓ ≠ 0)] at hr_norm
    linarith
  have hr1 : ‖r‖ < 1 := by
    by_contra! h
    have hh : 1 ≤ ‖r‖ ^ (2 * ℓ) := one_le_pow₀ h
    linarith
  have hr2 : ‖r‖ ^ 2 < 1 := by nlinarith
  obtain ⟨hz1, hρ1, hρ0, hρL⟩ := prim_root_norms hℓ hz
  obtain ⟨hsz, hthz⟩ := theta_zeta_props hℓ (by omega) (by rw [hQn]; exact hq0)
    (by rw [hQn]; exact hq1) hz
  have hthz0 : AbcTheta.theta Q z ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hthz; norm_num at hthz
  have hs1 : ‖AbcTheta.theta Q z * z‖ = 1 := by rw [norm_mul, hthz, hz1, one_mul]
  have hcol : ∀ j : Fin ((ℓ - 1) / 2), ∃ C' : Fin ℓ → PadicComplex p,
      (∀ d, ‖C' d‖ ≤ ‖r‖ ^ 2) ∧
      ∀ w : PadicComplex p, w ^ ℓ = 1 →
        Summable (AbcTheta.term Q ((r * w) ^ (j.val + 1) * z)) ∧
        AbcTheta.theta Q ((r * w) ^ (j.val + 1) * z) ≠ 0 ∧
        AbcTheta.theta Q z / AbcTheta.theta Q ((r * w) ^ (j.val + 1) * z) =
          (AbcTheta.theta Q z * z) * r ^ (j.val + 1) * (w ^ (j.val + 1) + evalL C' w) :=
    fun j => col_poly_repr_gen hr hr0 hr1 hz1 (j.val + 1) (by omega)
      (by have := j.isLt; omega)
  choose C hC hrep using hcol
  have hzpow : ∀ a : ℕ, (z ^ a) ^ ℓ = 1 := fun a => by
    rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
  have hzpow1 : ∀ a : ℕ, ‖z ^ a‖ = 1 := fun a => by rw [norm_pow, hz1, one_pow]
  -- the bracket `w ^ a + evalL C w` has norm one
  have hbracket : ∀ (j : Fin ((ℓ - 1) / 2)) (a : ℕ),
      ‖(z ^ a) ^ (j.val + 1) + evalL (C j) (z ^ a)‖ = 1 := by
    intro j a
    have hE : ‖evalL (C j) (z ^ a)‖ ≤ ‖r‖ ^ 2 :=
      norm_evalL_le (by positivity) (hC j) (hzpow1 a)
    have hlead : ‖(z ^ a) ^ (j.val + 1)‖ = 1 := by rw [norm_pow, hzpow1 a, one_pow]
    rw [ultra_add_eq_left (by rw [hlead]; exact hE.trans_lt hr2), hlead]
  refine ⟨hsz, hthz0, ?_, ?_, ?_⟩
  · intro j i
    obtain ⟨hs, hne, heq⟩ := hrep j (z ^ i.val) (hzpow i.val)
    refine ⟨hs, hne, ?_⟩
    change ‖AbcTheta.theta Q z / AbcTheta.theta Q ((r * z ^ i.val) ^ (j.val + 1) * z)‖ = _
    rw [heq, norm_mul, norm_mul, hs1, norm_pow, hbracket j i.val, one_mul, mul_one]
  · rw [hρL, norm_natCast_padicComplex p ℓ hℓ]
  · intro σ hσ
    have hmL : (ℓ - 1) / 2 < ℓ := by omega
    let w : Fin ((ℓ - 1) / 2) → PadicComplex p := fun i => z ^ (σ i).val
    let E : Matrix (Fin ((ℓ - 1) / 2)) (Fin ((ℓ - 1) / 2)) (PadicComplex p) :=
      Matrix.of fun j i => w i ^ (j.val + 1) + evalL (C j) (w i)
    have hM : (Matrix.of fun (j : Fin ((ℓ - 1) / 2)) (i : Fin ((ℓ - 1) / 2)) =>
        AbcTheta.theta Q z / AbcTheta.theta Q ((r * z ^ (σ i).val) ^ (j.val + 1) * z)) =
        Matrix.of fun j i => ((AbcTheta.theta Q z * z) * r ^ (j.val + 1)) * E j i := by
      ext j i
      simp only [Matrix.of_apply, E, w]
      rw [(hrep j (z ^ (σ i).val) (hzpow _)).2.2]
    change ‖(Matrix.of fun (j : Fin ((ℓ - 1) / 2)) (i : Fin ((ℓ - 1) / 2)) =>
        AbcTheta.theta Q z / AbcTheta.theta Q ((r * z ^ (σ i).val) ^ (j.val + 1) * z)).det‖ = _
    rw [hM, Matrix.det_mul_column, norm_mul]
    have hprod : ‖∏ j : Fin ((ℓ - 1) / 2), (AbcTheta.theta Q z * z) * r ^ (j.val + 1)‖ =
        ‖r‖ ^ ((ℓ - 1) / 2 * ((ℓ - 1) / 2 + 1) / 2) := by
      rw [norm_prod]
      simp only [norm_mul, hthz, hz1, one_mul, norm_pow]
      rw [Finset.prod_pow_eq_pow_sum, sum_fin_succ_eq]
    have hdetE : ‖E.det‖ = ‖1 - z‖ ^ ((ℓ - 1) / 2 * ((ℓ - 1) / 2 - 1) / 2) := by
      refine norm_det_perturbed_gen hmL w (fun i => hzpow _) hρ0 hρ1 (fun i => hzpow1 _)
        ?_ ?_ (by positivity) hr2 C hC
      · intro i i' hii'
        exact root_pow_sub_norm hℓ hz (σ i).isLt (σ i').isLt
          (fun h => hii' (hσ (Fin.ext h)))
      · intro i
        exact root_pow_sub_one_norm_le hℓ hz _
    rw [hprod, hdetE]
