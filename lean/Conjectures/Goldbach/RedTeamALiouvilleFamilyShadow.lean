import Mathlib
import Conjectures.Goldbach.RedTeamAGeometryProgressionShadow

namespace Conjectures.Goldbach.RedTeamALiouvilleFamilyShadow_aux

open Conjectures.Goldbach.RedTeamAGeometryProgressionShadow_aux

/-- Elementary upper bound on log x via a small fractional power. -/
theorem log_le_inv_alpha_rpow {x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    Real.log x ≤ x ^ α / α := by
  have h1 : Real.log (x ^ α) ≤ x ^ α := by
    have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)
    linarith
  rw [Real.log_rpow hx] at h1
  exact (le_div_iff₀ hα).mpr (by linarith)

/-- Upper bound log (n + 2) <= 96 * n ^ (1 / 48) for n >= 4. -/
theorem log_add_two_le_rpow (n : ℕ) (hn : 4 ≤ n) :
    Real.log ((n : ℝ) + 2) ≤ 96 * (n : ℝ) ^ (1 / 48 : ℝ) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have h1 : Real.log ((n : ℝ) + 2) ≤ ((n : ℝ) + 2) ^ (1 / 48 : ℝ) / (1 / 48 : ℝ) :=
    log_le_inv_alpha_rpow hn2pos (by norm_num)
  have h2 : (n : ℝ) + 2 ≤ 2 * (n : ℝ) := by
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h3 : ((n : ℝ) + 2) ^ (1 / 48 : ℝ) ≤ (2 * (n : ℝ)) ^ (1 / 48 : ℝ) :=
    Real.rpow_le_rpow hn2pos.le h2 (by norm_num)
  have h4 : (2 * (n : ℝ)) ^ (1 / 48 : ℝ) = (2 : ℝ) ^ (1 / 48 : ℝ) * (n : ℝ) ^ (1 / 48 : ℝ) :=
    Real.mul_rpow (by norm_num) hnpos.le
  have h5 : (2 : ℝ) ^ (1 / 48 : ℝ) ≤ 2 := by
    calc (2 : ℝ) ^ (1 / 48 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have h6 : 0 ≤ (n : ℝ) ^ (1 / 48 : ℝ) := Real.rpow_nonneg hnpos.le _
  have h7 : (2 : ℝ) ^ (1 / 48 : ℝ) * (n : ℝ) ^ (1 / 48 : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 48 : ℝ) :=
    mul_le_mul_of_nonneg_right h5 h6
  linarith

/-- Elementary threshold where 4 * K * (log (n + 2))^3 <= (1 / 10) * n^(1/8). -/
theorem extra_budget_threshold (K : ℝ) (hK : 0 < K) :
    ∃ N : ℕ, 256 ≤ N ∧ ∀ n ≥ N,
      4 * K * (Real.log ((n : ℝ) + 2)) ^ 2 * Real.log (n : ℝ) ≤ (1 / 10 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) := by
  let M : ℕ := max 256 (Nat.ceil (40 * K * (96 : ℝ) ^ 3))
  refine ⟨M ^ 16, ?_, ?_⟩
  · have hM : 256 ≤ M := le_max_left _ _
    have hM1 : 1 ≤ M := by omega
    calc 256 ≤ M := hM
      _ = M ^ 1 := (pow_one M).symm
      _ ≤ M ^ 16 := Nat.pow_le_pow_right hM1 (by norm_num)
  · intro n hn
    have hM256 : 256 ≤ M := le_max_left _ _
    have hn256 : 256 ≤ n := by
      have hM1 : 1 ≤ M := by omega
      exact le_trans hM256 (le_trans (by simpa using Nat.pow_le_pow_right hM1 (show 1 ≤ 16 by omega)) hn)
    have hn4 : 4 ≤ n := by omega
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog_le : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 2) :=
      Real.log_le_log hnpos (by linarith)
    have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hlog2 : Real.log ((n : ℝ) + 2) ≤ 96 * (n : ℝ) ^ (1 / 48 : ℝ) := log_add_two_le_rpow n hn4
    have hlog2_nn : 0 ≤ Real.log ((n : ℝ) + 2) := le_trans hlog0 hlog_le
    have hcube : (Real.log ((n : ℝ) + 2)) ^ 2 * Real.log (n : ℝ)
        ≤ (96 : ℝ) ^ 3 * (n : ℝ) ^ (1 / 16 : ℝ) := by
      have hsq : (Real.log ((n : ℝ) + 2)) ^ 2 ≤ (96 * (n : ℝ) ^ (1 / 48 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hlog2_nn hlog2 2
      have h1 : (Real.log ((n : ℝ) + 2)) ^ 2 * Real.log (n : ℝ)
          ≤ (96 * (n : ℝ) ^ (1 / 48 : ℝ)) ^ 2 * (96 * (n : ℝ) ^ (1 / 48 : ℝ)) :=
        mul_le_mul hsq (hlog_le.trans hlog2) hlog0 (by positivity)
      have hr : ((n : ℝ) ^ (1 / 48 : ℝ)) ^ 3 = (n : ℝ) ^ (1 / 16 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]
        norm_num
      calc (Real.log ((n : ℝ) + 2)) ^ 2 * Real.log (n : ℝ)
          ≤ (96 * (n : ℝ) ^ (1 / 48 : ℝ)) ^ 2 * (96 * (n : ℝ) ^ (1 / 48 : ℝ)) := h1
        _ = (96 : ℝ) ^ 3 * ((n : ℝ) ^ (1 / 48 : ℝ)) ^ 3 := by ring
        _ = (96 : ℝ) ^ 3 * (n : ℝ) ^ (1 / 16 : ℝ) := by rw [hr]
    have hM_le : 40 * K * (96 : ℝ) ^ 3 ≤ (M : ℝ) := by
      have hM_nat : Nat.ceil (40 * K * (96 : ℝ) ^ 3) ≤ M := le_max_right _ _
      exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hM_nat)
    have hMn : (M : ℝ) ≤ (n : ℝ) ^ (1 / 16 : ℝ) := by
      have h1 : ((M : ℝ) ^ 16) ≤ (n : ℝ) := by exact_mod_cast hn
      have h2 : ((M : ℝ) ^ (16 : ℕ)) ^ (1 / 16 : ℝ) ≤ (n : ℝ) ^ (1 / 16 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      have h3 : ((M : ℝ) ^ (16 : ℕ)) ^ (1 / 16 : ℝ) = (M : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      rwa [h3] at h2
    have hsplit : (n : ℝ) ^ (1 / 8 : ℝ) = (n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) := by
      rw [← Real.rpow_add hnpos]
      norm_num
    have hnp : 0 ≤ (n : ℝ) ^ (1 / 16 : ℝ) := Real.rpow_nonneg hnpos.le _
    calc 4 * K * (Real.log ((n : ℝ) + 2)) ^ 2 * Real.log (n : ℝ)
        = 4 * K * ((Real.log ((n : ℝ) + 2)) ^ 2 * Real.log (n : ℝ)) := by ring
      _ ≤ 4 * K * ((96 : ℝ) ^ 3 * (n : ℝ) ^ (1 / 16 : ℝ)) :=
          mul_le_mul_of_nonneg_left hcube (by positivity)
      _ = (1 / 10 : ℝ) * (40 * K * (96 : ℝ) ^ 3) * (n : ℝ) ^ (1 / 16 : ℝ) := by ring
      _ ≤ (1 / 10 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) := by
          have := mul_le_mul_of_nonneg_right (hM_le.trans hMn) hnp
          linarith
      _ = (1 / 10 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) := by rw [hsplit]; ring

/-- Elementary threshold where (log n)^3 <= n^(1/8). -/
theorem log_cube_le_rpow_threshold :
    ∃ N : ℕ, 256 ≤ N ∧ ∀ n ≥ N, (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
  obtain ⟨N, hN256, hN⟩ := extra_budget_threshold 1 one_pos
  refine ⟨N, hN256, fun n hn => ?_⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hle : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 2) := Real.log_le_log hnpos (by linarith)
  have h1 := hN n hn
  have hsq : (Real.log (n : ℝ)) ^ 2 ≤ (Real.log ((n : ℝ) + 2)) ^ 2 :=
    pow_le_pow_left₀ hlog0 hle 2
  have hcube : (Real.log (n : ℝ)) ^ 3 ≤ (Real.log ((n : ℝ) + 2)) ^ 2 * Real.log (n : ℝ) := by
    rw [show (Real.log (n : ℝ)) ^ 3 = (Real.log (n : ℝ)) ^ 2 * Real.log (n : ℝ) by ring]
    exact mul_le_mul_of_nonneg_right hsq hlog0
  have hrp : 0 ≤ (n : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_nonneg hnpos.le _
  linarith

/-- Sum of 2^(-e) over e in range N with e0 <= e is at most 2 / 2^e0. -/
theorem geom_inv_two_pow_sum (e₀ N : ℕ) :
    ∑ e ∈ (Finset.range N).filter (fun e => e₀ ≤ e), (1 : ℝ) / (2 : ℝ) ^ e
      ≤ 2 / (2 : ℝ) ^ e₀ := by
  have haux : ∀ m : ℕ, ∑ k ∈ Finset.range m, (1 : ℝ) / (2 : ℝ) ^ k ≤ 2 := by
    intro m
    have heq : ∑ k ∈ Finset.range m, (1 : ℝ) / (2 : ℝ) ^ k = 2 - 2 / (2 : ℝ) ^ m := by
      induction m with
      | zero => norm_num
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        ring
    rw [heq]
    have hp : (0 : ℝ) ≤ 2 / (2 : ℝ) ^ m := by positivity
    linarith
  have hsub : (Finset.range N).filter (fun e => e₀ ≤ e) ⊆
      (Finset.range N).image (fun k => e₀ + k) := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image] at he ⊢
    exact ⟨e - e₀, by omega, by omega⟩
  calc ∑ e ∈ (Finset.range N).filter (fun e => e₀ ≤ e), (1 : ℝ) / (2 : ℝ) ^ e
      ≤ ∑ e ∈ (Finset.range N).image (fun k => e₀ + k), (1 : ℝ) / (2 : ℝ) ^ e :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ k ∈ Finset.range N, (1 : ℝ) / (2 : ℝ) ^ (e₀ + k) := by
        rw [Finset.sum_image]
        intro a _ b _ hab
        dsimp only at hab
        omega
    _ = (1 / (2 : ℝ) ^ e₀) * ∑ k ∈ Finset.range N, (1 : ℝ) / (2 : ℝ) ^ k := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [pow_add]
        field_simp
    _ ≤ (1 / (2 : ℝ) ^ e₀) * 2 :=
        mul_le_mul_of_nonneg_left (haux N) (by positivity)
    _ = 2 / (2 : ℝ) ^ e₀ := by ring

/-- Tail sum of 2^(-e) over e in range N with a <= 2^e is at most 2 / a. -/
theorem geom_inv_two_pow_tail {a : ℝ} (ha : 0 < a) (N : ℕ) :
    ∑ e ∈ (Finset.range N).filter (fun e => a ≤ (2 : ℝ) ^ e), (1 : ℝ) / (2 : ℝ) ^ e ≤ 2 / a := by
  classical
  set S := (Finset.range N).filter (fun e => a ≤ (2 : ℝ) ^ e) with hS
  rcases S.eq_empty_or_nonempty with h0 | hne
  · rw [h0, Finset.sum_empty]
    positivity
  · let e₀ := S.min' hne
    have he₀_mem : e₀ ∈ S := Finset.min'_mem S hne
    have he₀_a : a ≤ (2 : ℝ) ^ e₀ := (Finset.mem_filter.mp he₀_mem).2
    have hsub : S ⊆ (Finset.range N).filter (fun e => e₀ ≤ e) := by
      intro e he
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1, Finset.min'_le S e he⟩
    calc ∑ e ∈ S, (1 : ℝ) / (2 : ℝ) ^ e
        ≤ ∑ e ∈ (Finset.range N).filter (fun e => e₀ ≤ e), (1 : ℝ) / (2 : ℝ) ^ e :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ 2 / (2 : ℝ) ^ e₀ := geom_inv_two_pow_sum e₀ N
      _ ≤ 2 / a := div_le_div_of_nonneg_left (by norm_num) ha he₀_a

/-- 10 * log (9 / 10) <= -1. -/
theorem ten_mul_log_nine_tenths : 10 * Real.log (9 / 10 : ℝ) ≤ -1 := by
  have h1 : (1 : ℝ) - (10 / 9 : ℝ)⁻¹ ≤ Real.log (10 / 9 : ℝ) :=
    Real.one_sub_inv_le_log_of_pos (by norm_num)
  have h2 : Real.log (9 / 10 : ℝ) = -Real.log (10 / 9 : ℝ) := by
    rw [show (9 / 10 : ℝ) = (10 / 9 : ℝ)⁻¹ by norm_num, Real.log_inv]
  norm_num at h1
  linarith

/-- Clean standalone proof of 2 ^ L.length <= L.prod when all elements are >= 2. -/
theorem list_two_pow_le_prod (L : List ℕ) (hL : ∀ p ∈ L, 2 ≤ p) :
    2 ^ L.length ≤ L.prod := by
  induction L with
  | nil => simp
  | cons p ps ih =>
    simp only [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (hL p (by simp)) (ih fun q hq => hL q (by simp [hq]))

/-- Corrected two_pow_cardFactors_le. -/
theorem cardFactors_le_log2 {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ArithmeticFunction.cardFactors m ≤ Nat.log 2 n := by
  have hm0 : m ≠ 0 := by omega
  have h2 : 2 ^ ArithmeticFunction.cardFactors m ≤ m := by
    rw [ArithmeticFunction.cardFactors_apply]
    calc 2 ^ m.primeFactorsList.length
        ≤ m.primeFactorsList.prod :=
          list_two_pow_le_prod _ (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).two_le)
      _ = m := Nat.prod_primeFactorsList hm0
  exact Nat.le_log_of_pow_le (by norm_num) (h2.trans hmn)

/-- Rewriting powerTest in terms of (-t)^cardFactors and Squarefree. -/
def powerTestVal (n d p : ℕ) (useMu : Bool) (t : ℝ) : ℝ :=
  let m := (n - p) / d ^ 2
  if useMu then (ArithmeticFunction.moebius m : ℝ) * t ^ ArithmeticFunction.cardFactors m
  else (-t) ^ ArithmeticFunction.cardFactors m

theorem powerTestVal_eq (n d p : ℕ) (useMu : Bool) (t : ℝ) :
    powerTestVal n d p useMu t =
      if useMu = false ∨ Squarefree ((n - p) / d ^ 2)
      then (-t) ^ ArithmeticFunction.cardFactors ((n - p) / d ^ 2)
      else 0 := by
  unfold powerTestVal
  dsimp only
  cases useMu with
  | false => simp
  | true =>
    simp only [Bool.true_eq_false, false_or, ↓reduceIte]
    set m := (n - p) / d ^ 2
    by_cases hsq : Squarefree m
    · rw [ite_eq_left hsq, ArithmeticFunction.moebius_apply_of_squarefree hsq]
      push_cast
      rw [← mul_pow]
      ring_nf
    · rw [ite_eq_right hsq, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
      simp

/-- Scaling property of gcost. -/
theorem gcost_two_mul (K t : ℝ) : gcost (2 * K) t = 2 * gcost K t := by
  unfold gcost
  split_ifs <;> ring

theorem gcost_nonneg {K : ℝ} (hK : 0 ≤ K) {t : ℝ} (ht : 0 < t) : 0 ≤ gcost K t := by
  unfold gcost
  split_ifs
  · positivity
  · apply mul_nonneg hK
    apply Real.log_nonneg
    have : 0 < 1 / t := by positivity
    linarith

/-- Layer subset of V for the Liouville/Moebius test. -/
def layerX (n q r d k : ℕ) (useMu : Bool) (V : Finset ℕ) : Finset ℕ :=
  V.filter (fun p =>
    p < n ∧ p % q = r ∧ d ^ 2 ∣ n - p ∧
    ArithmeticFunction.cardFactors ((n - p) / d ^ 2) = k ∧
    (useMu = false ∨ Squarefree ((n - p) / d ^ 2)))

/-- Pairwise disjointness of layerX over (r, k) for fixed (n, q, d, useMu, V). -/
theorem layerX_disjoint (n q d : ℕ) (useMu : Bool) (V : Finset ℕ) :
    Set.PairwiseDisjoint (↑(Finset.range q ×ˢ Finset.range (Nat.log 2 n + 1)) : Set (ℕ × ℕ))
      (fun rk => layerX n q rk.1 d rk.2 useMu V) := by
  intro rk1 _ rk2 _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  simp only [layerX, Finset.mem_filter] at hp1 hp2
  apply hne
  ext
  · exact hp1.2.2.1.symm.trans hp2.2.2.1
  · exact hp1.2.2.2.2.1.symm.trans hp2.2.2.2.2.1

/-- Sum of cardinalities of layerX over (r, k) is at most V.card. -/
theorem sum_card_layerX_le (n q d : ℕ) (useMu : Bool) (V : Finset ℕ) :
    ∑ rk ∈ Finset.range q ×ˢ Finset.range (Nat.log 2 n + 1),
      (layerX n q rk.1 d rk.2 useMu V).card ≤ V.card := by
  rw [← Finset.card_biUnion (layerX_disjoint n q d useMu V)]
  apply Finset.card_le_card
  intro p hp
  rw [Finset.mem_biUnion] at hp
  obtain ⟨rk, _, hp'⟩ := hp
  exact (Finset.mem_filter.mp hp').1

/-- Extra blocks at level e for a set X. -/
noncomputable def FextLvl (n : ℕ) (X : Finset ℕ) (e : ℕ) : Finset (Finset ℕ) :=
  let L := ⌊Real.log ((n : ℝ) + 2)⌋₊
  let Kmax := Nat.log 2 n
  (Finset.Icc 1 L ×ˢ (Finset.Icc 1 L ×ˢ (Finset.univ : Finset Bool))).biUnion fun t =>
    let q := t.1
    let d := t.2.1
    let useMu := t.2.2
    (Finset.range q ×ˢ Finset.range (Kmax + 1)).biUnion fun rk =>
      let Z := layerX n q rk.1 d rk.2 useMu X
      (Finset.range (Z.card / 2 ^ e)).image (fun j => blk Z e j)

/-- Every set S in FextLvl n X e is a subset of X with card = 2^e. -/
theorem FextLvl_spec (hD : DyadicProp) (n : ℕ) (X : Finset ℕ) (e : ℕ) (S : Finset ℕ)
    (hS : S ∈ FextLvl n X e) : S ⊆ X ∧ S.card = 2 ^ e := by
  unfold FextLvl at hS
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range] at hS
  obtain ⟨t, _, rk, _, j, hj, rfl⟩ := hS
  have hfull : (j + 1) * 2 ^ e ≤ (layerX n t.1 rk.1 t.2.1 rk.2 t.2.2 X).card := by
    have hpos : 0 < 2 ^ e := by positivity
    have h1 : j + 1 ≤ (layerX n t.1 rk.1 t.2.1 rk.2 t.2.2 X).card / 2 ^ e := hj
    calc (j + 1) * 2 ^ e ≤ ((layerX n t.1 rk.1 t.2.1 rk.2 t.2.2 X).card / 2 ^ e) * 2 ^ e :=
          Nat.mul_le_mul_right _ h1
      _ ≤ (layerX n t.1 rk.1 t.2.1 rk.2 t.2.2 X).card := Nat.div_mul_le_self _ _
  refine ⟨?_, hD.1 _ e j hfull⟩
  unfold blk layerX
  exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)

/-- Cardinality upper bound on FextLvl n X e. -/
theorem FextLvl_card_le (n : ℕ) (X : Finset ℕ) (e : ℕ) :
    ((FextLvl n X e).card : ℝ) ≤
      2 * ((⌊Real.log ((n : ℝ) + 2)⌋₊ : ℕ) : ℝ) ^ 2 * (X.card : ℝ) / (2 : ℝ) ^ e := by
  unfold FextLvl
  set L := ⌊Real.log ((n : ℝ) + 2)⌋₊
  set Kmax := Nat.log 2 n
  have h1 : (FextLvl n X e).card ≤
      ∑ t ∈ Finset.Icc 1 L ×ˢ (Finset.Icc 1 L ×ˢ (Finset.univ : Finset Bool)),
        ∑ rk ∈ Finset.range t.1 ×ˢ Finset.range (Kmax + 1),
          (layerX n t.1 rk.1 t.2.1 rk.2 t.2.2 X).card / 2 ^ e := by
    unfold FextLvl
    calc _ ≤ ∑ t ∈ Finset.Icc 1 L ×ˢ (Finset.Icc 1 L ×ˢ (Finset.univ : Finset Bool)),
            ((Finset.range t.1 ×ˢ Finset.range (Kmax + 1)).biUnion fun rk =>
              (Finset.range ((layerX n t.1 rk.1 t.2.1 rk.2 t.2.2 X).card / 2 ^ e)).image
                (fun j => blk (layerX n t.1 rk.1 t.2.1 rk.2 t.2.2 X) e j)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ t ∈ Finset.Icc 1 L ×ˢ (Finset.Icc 1 L ×ˢ (Finset.univ : Finset Bool)),
            ∑ rk ∈ Finset.range t.1 ×ˢ Finset.range (Kmax + 1),
              ((Finset.range ((layerX n t.1 rk.1 t.2.1 rk.2 t.2.2 X).card / 2 ^ e)).image
                (fun j => blk (layerX n t.1 rk.1 t.2.1 rk.2 t.2.2 X) e j)).card :=
          Finset.sum_le_sum fun t _ => Finset.card_biUnion_le
      _ ≤ ∑ t ∈ Finset.Icc 1 L ×ˢ (Finset.Icc 1 L ×ˢ (Finset.univ : Finset Bool)),
            ∑ rk ∈ Finset.range t.1 ×ˢ Finset.range (Kmax + 1),
              (layerX n t.1 rk.1 t.2.1 rk.2 t.2.2 X).card / 2 ^ e := by
          apply Finset.sum_le_sum; intro t _
          apply Finset.sum_le_sum; intro rk _
          exact Finset.card_image_le.trans (by rw [Finset.card_range])
  have hinner : ∀ t : ℕ × ℕ × Bool,
      ((∑ rk ∈ Finset.range t.1 ×ˢ Finset.range (Kmax + 1),
        (layerX n t.1 rk.1 t.2.1 rk.2 t.2.2 X).card / 2 ^ e : ℕ) : ℝ)
        ≤ (X.card : ℝ) / (2 : ℝ) ^ e := by
    intro t
    have hpow : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
    rw [Nat.cast_sum]
    calc ∑ rk ∈ Finset.range t.1 ×ˢ Finset.range (Kmax + 1),
            (((layerX n t.1 rk.1 t.2.1 rk.2 t.2.2 X).card / 2 ^ e : ℕ) : ℝ)
        ≤ ∑ rk ∈ Finset.range t.1 ×ˢ Finset.range (Kmax + 1),
            ((layerX n t.1 rk.1 t.2.1 rk.2 t.2.2 X).card : ℝ) / (2 : ℝ) ^ e := by
          apply Finset.sum_le_sum; intro rk _
          rw [le_div_iff₀ hpow]
          exact_mod_cast Nat.div_mul_le_self _ (2 ^ e)
      _ = (∑ rk ∈ Finset.range t.1 ×ˢ Finset.range (Kmax + 1),
            ((layerX n t.1 rk.1 t.2.1 rk.2 t.2.2 X).card : ℝ)) / (2 : ℝ) ^ e := by
          rw [Finset.sum_div]
      _ ≤ (X.card : ℝ) / (2 : ℝ) ^ e := by
          apply div_le_div_of_nonneg_right _ hpow.le
          exact_mod_cast sum_card_layerX_le n t.1 t.2.1 t.2.2 X
  have h1R : ((FextLvl n X e).card : ℝ) ≤
      ∑ t ∈ Finset.Icc 1 L ×ˢ (Finset.Icc 1 L ×ˢ (Finset.univ : Finset Bool)),
        ((∑ rk ∈ Finset.range t.1 ×ˢ Finset.range (Kmax + 1),
          (layerX n t.1 rk.1 t.2.1 rk.2 t.2.2 X).card / 2 ^ e : ℕ) : ℝ) := by
    have := Nat.cast_le (α := ℝ).mpr h1
    simpa only [Nat.cast_sum] using this
  have hcard_prod : ((Finset.Icc 1 L ×ˢ (Finset.Icc 1 L ×ˢ (Finset.univ : Finset Bool))).card : ℝ)
      = 2 * (L : ℝ) ^ 2 := by
    simp only [Finset.card_product, Nat.card_Icc, Finset.card_univ, Fintype.card_bool]
    have hL : L + 1 - 1 = L := by omega
    rw [hL]
    push_cast
    ring
  calc ((FextLvl n X e).card : ℝ)
      ≤ ∑ t ∈ Finset.Icc 1 L ×ˢ (Finset.Icc 1 L ×ˢ (Finset.univ : Finset Bool)),
          ((X.card : ℝ) / (2 : ℝ) ^ e) := h1R.trans (Finset.sum_le_sum fun t _ => hinner t)
    _ = ((Finset.Icc 1 L ×ˢ (Finset.Icc 1 L ×ˢ (Finset.univ : Finset Bool))).card : ℝ) *
          ((X.card : ℝ) / (2 : ℝ) ^ e) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = 2 * (L : ℝ) ^ 2 * (X.card : ℝ) / (2 : ℝ) ^ e := by rw [hcard_prod]; ring

/-- Union of all extra blocks with 2^e >= n^(1/8). -/
noncomputable def Fext (n : ℕ) (X : Finset ℕ) : Finset (Finset ℕ) :=
  ((Finset.range (n + 2)).filter (fun e => (n : ℝ) ^ (1 / 8 : ℝ) ≤ (2 : ℝ) ^ e)).biUnion
    (fun e => FextLvl n X e)

/-- Membership in Fext for any valid layerX block. -/
theorem mem_Fext_of_layer (n : ℕ) (X : Finset ℕ) (hXr : X ⊆ Finset.range (n + 1))
    (q r d k e j : ℕ) (useMu : Bool)
    (hq1 : 1 ≤ q) (hqL : q ≤ ⌊Real.log ((n : ℝ) + 2)⌋₊)
    (hr : r < q)
    (hd1 : 1 ≤ d) (hdL : d ≤ ⌊Real.log ((n : ℝ) + 2)⌋₊)
    (hk : k ≤ Nat.log 2 n)
    (hae : (n : ℝ) ^ (1 / 8 : ℝ) ≤ (2 : ℝ) ^ e)
    (hfull : (j + 1) * 2 ^ e ≤ (layerX n q r d k useMu X).card) :
    blk (layerX n q r d k useMu X) e j ∈ Fext n X := by
  unfold Fext
  rw [Finset.mem_biUnion]
  have hZc : (layerX n q r d k useMu X).card ≤ n + 1 := by
    have h1 : (layerX n q r d k useMu X).card ≤ X.card := Finset.card_filter_le _ _
    have h2 : X.card ≤ n + 1 := by
      have := Finset.card_le_card hXr
      rwa [Finset.card_range] at this
    omega
  have he_lt : e < n + 2 := by
    have h1 : 2 ^ e ≤ (j + 1) * 2 ^ e := Nat.le_mul_of_pos_left _ (by omega)
    have h2 : e < 2 ^ e := Nat.lt_two_pow_self
    omega
  refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr he_lt, hae⟩, ?_⟩
  unfold FextLvl
  simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ,
    and_true, Finset.mem_range, Finset.mem_image]
  refine ⟨⟨q, d, useMu⟩, ⟨⟨hq1, hqL⟩, ⟨hd1, hdL⟩⟩, ⟨r, k⟩, ⟨hr, by omega⟩, j, ?_, rfl⟩
  have hpos : 0 < 2 ^ e := by positivity
  have h1 : j + 1 ≤ (layerX n q r d k useMu X).card / 2 ^ e :=
    (Nat.le_div_iff_mul_le hpos).mpr hfull
  exact Nat.lt_of_succ_le h1

/-- Subadditivity of nonnegative sums over Finset.biUnion. -/
theorem sum_biUnion_le_nonneg {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (f : β → ℝ) (hf : ∀ a ∈ s, ∀ b ∈ t a, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hnn : ∀ b ∈ t a ∪ s.biUnion t, 0 ≤ f b := by
      intro b hb
      rcases Finset.mem_union.mp hb with hb1 | hb2
      · exact hf a (Finset.mem_insert_self a s) b hb1
      · obtain ⟨a', ha', hb'⟩ := Finset.mem_biUnion.mp hb2
        exact hf a' (Finset.mem_insert_of_mem ha') b hb'
    have hunion : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ ∑ b ∈ t a, f b + ∑ b ∈ s.biUnion t, f b := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hinter : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b :=
        Finset.sum_nonneg fun b hb => hf a (Finset.mem_insert_self a s) b (Finset.mem_inter.mp hb).1
      linarith
    have ih' := ih fun a' ha' b hb => hf a' (Finset.mem_insert_of_mem ha') b hb
    linarith

/-- Total entropy cost of Fext with discrepancy target 1 is at most X.card / 10. -/
theorem Fext_cost_le (K : ℝ) (hK : 0 < K) (hD : DyadicProp) (n : ℕ) (hn : 256 ≤ n)
    (hbud : 4 * K * (Real.log ((n : ℝ) + 2)) ^ 2 * Real.log (n : ℝ) ≤ (1 / 10 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ))
    (X : Finset ℕ) (hXr : X ⊆ Finset.range (n + 1)) :
    ∑ S ∈ Fext n X, gcost K (1 / Real.sqrt (S.card : ℝ)) ≤ (X.card : ℝ) / 10 := by
  have hcardX : X.card ≤ n + 1 := by
    have := Finset.card_le_card hXr
    rwa [Finset.card_range] at this
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hterm : ∀ e ∈ (Finset.range (n + 2)).filter (fun e => (n : ℝ) ^ (1 / 8 : ℝ) ≤ (2 : ℝ) ^ e),
      ∀ S ∈ FextLvl n X e, gcost K (1 / Real.sqrt (S.card : ℝ)) ≤ K * Real.log (n : ℝ) := by
    intro e _ S hS
    obtain ⟨hSX, hScard⟩ := FextLvl_spec hD n X e S hS
    have hSpos : 1 ≤ S.card := by rw [hScard]; exact Nat.one_le_two_pow
    have hS1 : (1 : ℝ) ≤ Real.sqrt (S.card : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      exact_mod_cast hSpos
    have hlt2 : ¬ (2 : ℝ) ≤ 1 / Real.sqrt (S.card : ℝ) := by
      have : 1 / Real.sqrt (S.card : ℝ) ≤ 1 := div_le_one_of_le₀ hS1 (by positivity)
      linarith
    unfold gcost
    rw [if_neg hlt2, one_div_one_div]
    apply mul_le_mul_of_nonneg_left _ hK.le
    apply Real.log_le_log (by positivity)
    have hSlen : (S.card : ℝ) ≤ (n : ℝ) + 1 := by
      exact_mod_cast (Finset.card_le_card hSX).trans hcardX
    have hn256R : (256 : ℝ) ≤ n := by exact_mod_cast hn
    have hsq : Real.sqrt (S.card : ℝ) ≤ (n : ℝ) - 2 := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    linarith
  have hnonneg : ∀ S ∈ Fext n X, 0 ≤ gcost K (1 / Real.sqrt (S.card : ℝ)) := by
    intro S hS
    unfold Fext at hS
    rw [Finset.mem_biUnion] at hS
    obtain ⟨e, _, hSe⟩ := hS
    obtain ⟨_, hScard⟩ := FextLvl_spec hD n X e S hSe
    apply gcost_nonneg hK.le
    rw [hScard]
    positivity
  have hL_le : ((⌊Real.log ((n : ℝ) + 2)⌋₊ : ℕ) : ℝ) ≤ Real.log ((n : ℝ) + 2) :=
    Nat.floor_le (Real.log_nonneg (by linarith))
  have hLsq : ((⌊Real.log ((n : ℝ) + 2)⌋₊ : ℕ) : ℝ) ^ 2 ≤ (Real.log ((n : ℝ) + 2)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hL_le 2
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have ha0 : (0 : ℝ) < (n : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hnpos _
  calc ∑ S ∈ Fext n X, gcost K (1 / Real.sqrt (S.card : ℝ))
      ≤ ∑ e ∈ (Finset.range (n + 2)).filter (fun e => (n : ℝ) ^ (1 / 8 : ℝ) ≤ (2 : ℝ) ^ e),
          ∑ S ∈ FextLvl n X e, gcost K (1 / Real.sqrt (S.card : ℝ)) := by
        unfold Fext
        exact sum_biUnion_le_nonneg _ _ _ (fun e he S hS => by
          apply hnonneg S
          unfold Fext
          exact Finset.mem_biUnion.mpr ⟨e, he, hS⟩)
    _ ≤ ∑ e ∈ (Finset.range (n + 2)).filter (fun e => (n : ℝ) ^ (1 / 8 : ℝ) ≤ (2 : ℝ) ^ e),
          ((FextLvl n X e).card : ℝ) * (K * Real.log (n : ℝ)) := by
        apply Finset.sum_le_sum
        intro e he
        calc ∑ S ∈ FextLvl n X e, gcost K (1 / Real.sqrt (S.card : ℝ))
            ≤ ∑ _S ∈ FextLvl n X e, (K * Real.log (n : ℝ)) :=
              Finset.sum_le_sum fun S hS => hterm e he S hS
          _ = ((FextLvl n X e).card : ℝ) * (K * Real.log (n : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ e ∈ (Finset.range (n + 2)).filter (fun e => (n : ℝ) ^ (1 / 8 : ℝ) ≤ (2 : ℝ) ^ e),
          (2 * (Real.log ((n : ℝ) + 2)) ^ 2 * (X.card : ℝ) / (2 : ℝ) ^ e) * (K * Real.log (n : ℝ)) := by
        apply Finset.sum_le_sum
        intro e _
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        calc ((FextLvl n X e).card : ℝ)
            ≤ 2 * ((⌊Real.log ((n : ℝ) + 2)⌋₊ : ℕ) : ℝ) ^ 2 * (X.card : ℝ) / (2 : ℝ) ^ e :=
              FextLvl_card_le n X e
          _ ≤ 2 * (Real.log ((n : ℝ) + 2)) ^ 2 * (X.card : ℝ) / (2 : ℝ) ^ e := by
              apply div_le_div_of_nonneg_right _ (by positivity)
              have := mul_le_mul_of_nonneg_left hLsq (by norm_num : (0 : ℝ) ≤ 2)
              exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
    _ = (2 * K * (Real.log ((n : ℝ) + 2)) ^ 2 * Real.log (n : ℝ) * (X.card : ℝ)) *
          ∑ e ∈ (Finset.range (n + 2)).filter (fun e => (n : ℝ) ^ (1 / 8 : ℝ) ≤ (2 : ℝ) ^ e),
            (1 : ℝ) / (2 : ℝ) ^ e := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _
        ring
    _ ≤ (2 * K * (Real.log ((n : ℝ) + 2)) ^ 2 * Real.log (n : ℝ) * (X.card : ℝ)) *
          (2 / (n : ℝ) ^ (1 / 8 : ℝ)) := by
        apply mul_le_mul_of_nonneg_left (geom_inv_two_pow_tail ha0 (n + 2)) (by positivity)
    _ = (4 * K * (Real.log ((n : ℝ) + 2)) ^ 2 * Real.log (n : ℝ) / (n : ℝ) ^ (1 / 8 : ℝ)) *
          (X.card : ℝ) := by ring
    _ ≤ (1 / 10 : ℝ) * (X.card : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        rw [div_le_iff₀ ha0]
        linarith
    _ = (X.card : ℝ) / 10 := by ring

/-- Window discrepancy bound for a single layerX set given block bounds <= 1 above n^(1/8). -/
theorem layer_window_bound (hD : DyadicProp) (n : ℕ) (hn : 256 ≤ n)
    (ψ : ℕ → ℤ) (hψ : ∀ k, ψ k = 0 ∨ ψ k = 1 ∨ ψ k = -1)
    (Z : Finset ℕ) (hZc : Z.card ≤ n + 1)
    (hblk : ∀ e j : ℕ, (n : ℝ) ^ (1 / 8 : ℝ) ≤ (2 : ℝ) ^ e →
      (j + 1) * 2 ^ e ≤ Z.card → |((∑ k ∈ blk Z e j, ψ k : ℤ) : ℝ)| ≤ 1)
    (l u : ℕ) :
    |((∑ k ∈ Z ∩ Finset.Icc l u, ψ k : ℤ) : ℝ)|
      ≤ 12 * (n : ℝ) ^ (1 / 8 : ℝ) + 2 * ((Nat.log 2 (n + 1) : ℝ) + 1) := by
  classical
  obtain ⟨T, hT1, hT2, hT3⟩ := hD.2 Z l u
  rw [hT3 ψ, Int.cast_sum]
  set a := (n : ℝ) ^ (1 / 8 : ℝ) with ha_def
  have ha1 : 1 ≤ a := by
    have := round_assembly_two_le n hn
    linarith
  have hTe : ∀ p ∈ T, p.1 ∈ Finset.range (Nat.log 2 (n + 1) + 1) := by
    intro p hp
    have hfull := hT1 p hp
    have h1 : 2 ^ p.1 ≤ (p.2 + 1) * 2 ^ p.1 := Nat.le_mul_of_pos_left _ (by omega)
    have h2 : 2 ^ p.1 ≤ n + 1 := h1.trans (hfull.trans hZc)
    rw [Finset.mem_range]
    have h3 : p.1 ≤ Nat.log 2 (n + 1) := Nat.le_log_of_pow_le (by norm_num) h2
    omega
  have hblock : ∀ p ∈ T, |((∑ k ∈ blk Z p.1 p.2, ψ k : ℤ) : ℝ)| ≤
      (if (2 : ℝ) ^ p.1 < a then (2 : ℝ) ^ p.1 else 0) + 1 := by
    intro p hp
    have hfull := hT1 p hp
    have hcard := hD.1 Z p.1 p.2 hfull
    by_cases hlt : (2 : ℝ) ^ p.1 < a
    · rw [if_pos hlt]
      have htriv := round_assembly_triv ψ hψ (blk Z p.1 p.2)
      rw [hcard, Nat.cast_pow, Nat.cast_ofNat] at htriv
      linarith
    · rw [if_neg hlt, zero_add]
      exact hblk p.1 p.2 (not_lt.mp hlt) hfull
  have hsm_sub : Finset.range (Nat.log 2 (n + 1) + 1) ⊆ Finset.range (n + 2) := by
    intro e he
    rw [Finset.mem_range] at he ⊢
    have : Nat.log 2 (n + 1) ≤ n + 1 := Nat.log_le_self 2 (n + 1)
    have hlt : Nat.log 2 (n + 1) < n + 1 := by
      have : 2 ^ Nat.log 2 (n + 1) ≤ n + 1 := Nat.pow_log_le_self 2 (by omega)
      have : Nat.log 2 (n + 1) < 2 ^ Nat.log 2 (n + 1) := Nat.lt_two_pow_self
      omega
    omega
  calc |∑ p ∈ T, ((∑ k ∈ blk Z p.1 p.2, ψ k : ℤ) : ℝ)|
      ≤ ∑ p ∈ T, |((∑ k ∈ blk Z p.1 p.2, ψ k : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ T, ((if (2 : ℝ) ^ p.1 < a then (2 : ℝ) ^ p.1 else 0) + 1) :=
        Finset.sum_le_sum hblock
    _ = ∑ e ∈ Finset.range (Nat.log 2 (n + 1) + 1),
          ∑ p ∈ T.filter (fun p => p.1 = e),
            ((if (2 : ℝ) ^ p.1 < a then (2 : ℝ) ^ p.1 else 0) + 1) :=
        (Finset.sum_fiberwise_of_maps_to hTe _).symm
    _ ≤ ∑ e ∈ Finset.range (Nat.log 2 (n + 1) + 1),
          2 * ((if (2 : ℝ) ^ e < a then (2 : ℝ) ^ e else 0) + 1) := by
        apply Finset.sum_le_sum
        intro e _
        have heq : ∑ p ∈ T.filter (fun p => p.1 = e),
              ((if (2 : ℝ) ^ p.1 < a then (2 : ℝ) ^ p.1 else 0) + 1)
            = ((T.filter (fun p => p.1 = e)).card : ℝ) *
              ((if (2 : ℝ) ^ e < a then (2 : ℝ) ^ e else 0) + 1) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
        rw [heq]
        apply mul_le_mul_of_nonneg_right _ (by split_ifs <;> positivity)
        exact_mod_cast hT2 e
    _ = 2 * (∑ e ∈ Finset.range (Nat.log 2 (n + 1) + 1),
            (if (2 : ℝ) ^ e < a then (2 : ℝ) ^ e else 0)) +
          2 * ((Nat.log 2 (n + 1) : ℝ) + 1) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
        push_cast
        ring
    _ ≤ 2 * (∑ e ∈ Finset.range (n + 2), (if (2 : ℝ) ^ e < a then (2 : ℝ) ^ e else 0)) +
          2 * ((Nat.log 2 (n + 1) : ℝ) + 1) := by
        have hle : ∑ e ∈ Finset.range (Nat.log 2 (n + 1) + 1),
              (if (2 : ℝ) ^ e < a then (2 : ℝ) ^ e else 0) ≤
            ∑ e ∈ Finset.range (n + 2), (if (2 : ℝ) ^ e < a then (2 : ℝ) ^ e else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsm_sub (fun _ _ _ => by split_ifs <;> positivity)
        linarith
    _ ≤ 2 * (6 * a) + 2 * ((Nat.log 2 (n + 1) : ℝ) + 1) := by
        have hsm := round_assembly_smsum a (by linarith) (n + 2)
        linarith
    _ = 12 * (n : ℝ) ^ (1 / 8 : ℝ) + 2 * ((Nat.log 2 (n + 1) : ℝ) + 1) := by ring

/-- Extended single-round main theorem: progression bounds (same as RedTeamAGeometryProgressionShadow)
    plus block bounds <= 1 on Fext. -/
theorem round_assembly_main_ext {K : ℝ} (hK : 0 < K) (hE : EntropyProp K) (hD : DyadicProp)
    (hW : CountProp) :
    ∃ C₂ : ℝ, ∃ N_ext : ℕ, 0 < C₂ ∧ 256 ≤ N_ext ∧
      ∀ (n : ℕ) (X Y : Finset ℕ) (ε₀ : ℝ), N_ext ≤ n → Y ⊆ X →
        X ⊆ Finset.range (n + 1) → 0 < ε₀ → ε₀ ≤ 1 →
        (∀ (q r : ℕ) (S : Finset ℕ), 0 < q → S ⊆ X → (∀ k ∈ S, k % q = r) →
            (n : ℝ) ^ (1 / 8 : ℝ) ≤ (S.card : ℝ) → (q : ℝ) * (S.card : ℝ) ≤ 2 * ε₀ * n) →
        ∃ ψ : ℕ → ℤ, (∀ k, ψ k = 0 ∨ ψ k = 1 ∨ ψ k = -1) ∧ (∀ k, ψ k ≠ 0 → k ∈ X) ∧
          X.card ≤ 10 * (X.filter (fun k => ψ k ≠ 0)).card ∧
          (∀ l h q r : ℕ, 0 < q →
            |((∑ k ∈ X ∩ prog l h q r, ψ k : ℤ) : ℝ)| ≤ C₂ * ((n : ℝ) ^ (1 / 8 : ℝ)
              + Real.sqrt (((n : ℝ) ^ (1 / 8 : ℝ)) ^ 3 * (ε₀ ^ (1 / 8 : ℝ)) ^ 2
                * (X.card : ℝ) ^ (1 / 8 : ℝ))) ∧
            |((∑ k ∈ Y ∩ prog l h q r, ψ k : ℤ) : ℝ)| ≤ C₂ * ((n : ℝ) ^ (1 / 8 : ℝ)
              + Real.sqrt (((n : ℝ) ^ (1 / 8 : ℝ)) ^ 3 * (ε₀ ^ (1 / 8 : ℝ)) ^ 2
                * (X.card : ℝ) ^ (1 / 8 : ℝ)))) ∧
          (∀ q r d k l u : ℕ, ∀ useMu : Bool,
            1 ≤ q → q ≤ ⌊Real.log ((n : ℝ) + 2)⌋₊ → r < q →
            1 ≤ d → d ≤ ⌊Real.log ((n : ℝ) + 2)⌋₊ → k ≤ Nat.log 2 n →
            |((∑ p ∈ layerX n q r d k useMu X ∩ Finset.Icc l u, ψ p : ℤ) : ℝ)|
              ≤ 12 * (n : ℝ) ^ (1 / 8 : ℝ) + 2 * ((Nat.log 2 (n + 1) : ℝ) + 1)) := by
  classical
  obtain ⟨N_ext, hN256, hbud⟩ := extra_budget_threshold K hK
  obtain ⟨ρ, hρ4, hρlo, _⟩ := round_assembly_rho
  have hρ1 : 1 < ρ := by linarith
  have hgeom : 2 * (1 + ρ) / (ρ - 1) ≤ 25 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  set K2 : ℝ := 2 * K with hK2_def
  have hK2 : 0 < K2 := by positivity
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : ℝ, T₀ = 11000 * K2 + 1 := ⟨_, rfl⟩
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = 2750 * K2 + 3 := ⟨_, rfl⟩
  obtain ⟨cerr, hcerr⟩ : ∃ cerr : ℝ, cerr = 3 * (Real.log A + 16) := ⟨_, rfl⟩
  have hT0 : 0 < T₀ := by rw [hT₀]; linarith
  have hA3 : 3 ≤ A := by rw [hAdef]; linarith
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg (by linarith)
  have hcerr0 : 0 < cerr := by rw [hcerr]; linarith
  refine ⟨12 + 50 * cerr * Real.sqrt T₀, N_ext, by positivity, hN256, ?_⟩
  intro n X Y ε₀ hn hYX hXr hε0 hε1 hocc
  have hn256 : 256 ≤ n := le_trans hN256 hn
  have hlc := round_assembly_level_count hD hW n X Y ε₀ hn256 hYX hXr hε0 hε1 hocc
  have ha2 : 2 ≤ (n : ℝ) ^ (1 / 8 : ℝ) := round_assembly_two_le n hn256
  have hM0 : 0 ≤ ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 3 * (ε₀ ^ (1 / 8 : ℝ)) ^ 2
      * (X.card : ℝ) ^ (1 / 8 : ℝ) := by positivity
  have hcardX : X.card ≤ n + 1 := by
    have := Finset.card_le_card hXr
    rwa [Finset.card_range] at this
  set M := ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 3 * (ε₀ ^ (1 / 8 : ℝ)) ^ 2 * (X.card : ℝ) ^ (1 / 8 : ℝ)
  set a := (n : ℝ) ^ (1 / 8 : ℝ)
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℝ, μ = T₀ * (M + 1) := ⟨_, rfl⟩
  have hμ0 : 0 < μ := by rw [hμdef]; positivity
  obtain ⟨x, hx0, hx4⟩ := round_assembly_fourth μ hμ0
  have hu0 : ∀ e : ℕ, 0 < x * ρ ^ e := fun e => by positivity
  have hu4 : ∀ e : ℕ, (2 : ℝ) ^ e = μ * (x * ρ ^ e) ^ 4 := by
    intro e
    rw [mul_pow, hx4, ← pow_mul, mul_comm e 4, pow_mul, hρ4]
    field_simp
  let Dl : ℕ → ℝ := fun e => round_assembly_lam A (x * ρ ^ e) * Real.sqrt ((2 : ℝ) ^ e)
  have hDl_pos : ∀ e, 0 < Dl e := fun e =>
    mul_pos (round_assembly_lam_pos A _ hA3 (hu0 e)) (Real.sqrt_pos.mpr (by positivity))
  have hDsum : ∑ e ∈ Finset.range (n + 2), Dl e ≤ 25 * (cerr * Real.sqrt μ) := by
    rw [hcerr]
    exact round_assembly_Dsum ρ x μ A hρ1 hgeom hx0 hμ0 hA3 hu4 (n + 2)
  set Fprog : Finset (Finset ℕ) :=
    X.powerset.filter (fun S => round_assembly_P a X S ∨ round_assembly_P a Y S) with hFprog_def
  have hFprog_mem : ∀ S, S ∈ Fprog ↔ S ⊆ X ∧ (round_assembly_P a X S ∨ round_assembly_P a Y S) :=
    fun S => by simp [hFprog_def]
  have hFprog : ∀ S ∈ Fprog, round_assembly_P a X S ∨ round_assembly_P a Y S :=
    fun S hS => ((hFprog_mem S).mp hS).2
  have hFinfo : ∀ S ∈ Fprog, ∃ e : ℕ, S.card = 2 ^ e ∧ Nat.log 2 S.card = e := by
    intro S hS
    rcases hFprog S hS with hP | hP
    · obtain ⟨e, q, r, j, _, _, _, _, h5, h6, _, _⟩ := round_assembly_P_unpack hD a _ S hP
      exact ⟨e, h5, h6⟩
    · obtain ⟨e, q, r, j, _, _, _, _, h5, h6, _, _⟩ := round_assembly_P_unpack hD a _ S hP
      exact ⟨e, h5, h6⟩
  let Dprog : Finset ℕ → ℝ := fun S => Dl (Nat.log 2 S.card)
  have hcostS : ∀ S ∈ Fprog, gcost K2 (Dprog S / Real.sqrt (S.card : ℝ))
      = gcost K2 (round_assembly_lam A (x * ρ ^ (Nat.log 2 S.card))) := by
    intro S hS
    obtain ⟨e, h5, h6⟩ := hFinfo S hS
    dsimp only [Dprog, Dl]
    rw [h6]
    have hc : (S.card : ℝ) = (2 : ℝ) ^ e := by rw [h5, Nat.cast_pow, Nat.cast_ofNat]
    rw [hc, mul_div_assoc, div_self (Real.sqrt_pos.mpr (by positivity)).ne', mul_one]
  have hcost_prog_2K : ∑ S ∈ Fprog, gcost K2 (Dprog S / Real.sqrt (S.card : ℝ)) ≤ (X.card : ℝ) / 5 := by
    rw [Finset.sum_congr rfl hcostS]
    have hmaps : ∀ S ∈ Fprog, Nat.log 2 S.card ∈ Finset.range (n + 2) := by
      intro S hS
      rw [Finset.mem_range]
      have h1 : Nat.log 2 S.card ≤ S.card := Nat.log_le_self 2 _
      have h2 : S.card ≤ X.card := Finset.card_le_card ((hFprog_mem S).mp hS).1
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib : ∀ e ∈ Finset.range (n + 2),
        ∑ S ∈ Fprog.filter (fun S => Nat.log 2 S.card = e),
          gcost K2 (round_assembly_lam A (x * ρ ^ (Nat.log 2 S.card)))
        = ((Fprog.filter (fun S => Nat.log 2 S.card = e)).card : ℝ)
          * gcost K2 (round_assembly_lam A (x * ρ ^ e)) := by
      intro e _
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl (fun S hS => by rw [(Finset.mem_filter.mp hS).2])
    rw [Finset.sum_congr rfl hfib]
    have hNc := hlc Fprog hFprog
    exact round_assembly_costsum K2 A T₀ ρ x μ M (X.card) hK2 hAdef hT₀ hρ1 hgeom hx0 hM0 hμdef
      (Nat.cast_nonneg _) hu4 _ (fun e => Nat.cast_nonneg _) hNc (n + 2)
  have hcost_prog : ∑ S ∈ Fprog, gcost K (Dprog S / Real.sqrt (S.card : ℝ)) ≤ (X.card : ℝ) / 10 := by
    have h2 : ∑ S ∈ Fprog, gcost K2 (Dprog S / Real.sqrt (S.card : ℝ)) =
        2 * ∑ S ∈ Fprog, gcost K (Dprog S / Real.sqrt (S.card : ℝ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun S _ => gcost_two_mul K _
    linarith
  set Fe := Fext n X with hFe_def
  have hcost_ext : ∑ S ∈ Fe, gcost K (1 / Real.sqrt (S.card : ℝ)) ≤ (X.card : ℝ) / 10 :=
    Fext_cost_le K hK hD n hn256 (hbud n hn) X hXr
  let Fcomb : Finset (Finset ℕ) := Fprog ∪ Fe
  let Dcomb : Finset ℕ → ℝ := fun S =>
    if S ∈ Fe then (if S ∈ Fprog then min (Dprog S) 1 else 1) else Dprog S
  have hFe_spec : ∀ S ∈ Fe, S ⊆ X ∧ S.Nonempty := by
    intro S hS
    rw [hFe_def] at hS
    unfold Fext at hS
    rw [Finset.mem_biUnion] at hS
    obtain ⟨e, _, hSe⟩ := hS
    obtain ⟨hsub, hcard⟩ := FextLvl_spec hD n X e S hSe
    exact ⟨hsub, Finset.card_pos.mp (by rw [hcard]; positivity)⟩
  have hFcomb1 : ∀ S ∈ Fcomb, S ⊆ X ∧ S.Nonempty ∧ 0 < Dcomb S := by
    intro S hS
    rcases Finset.mem_union.mp hS with hP | hE'
    · obtain ⟨e, h5, _⟩ := hFinfo S hP
      refine ⟨((hFprog_mem S).mp hP).1, Finset.card_pos.mp (by rw [h5]; positivity), ?_⟩
      dsimp only [Dcomb]
      split_ifs
      · exact lt_min (hDl_pos _) (zero_lt_one : (0 : ℝ) < 1)
      · exact hDl_pos _
    · obtain ⟨hsub, hne⟩ := hFe_spec S hE'
      refine ⟨hsub, hne, ?_⟩
      dsimp only [Dcomb]
      rw [ite_eq_left hE']
      split_ifs
      · exact lt_min (hDl_pos _) (zero_lt_one : (0 : ℝ) < 1)
      · exact (zero_lt_one : (0 : ℝ) < 1)
  have hcost_comb : ∑ S ∈ Fcomb, gcost K (Dcomb S / Real.sqrt (S.card : ℝ)) ≤ (X.card : ℝ) / 5 := by
    have hpt : ∀ S ∈ Fcomb,
        gcost K (Dcomb S / Real.sqrt (S.card : ℝ)) ≤
          (if S ∈ Fprog then gcost K (Dprog S / Real.sqrt (S.card : ℝ)) else 0) +
          (if S ∈ Fe then gcost K (1 / Real.sqrt (S.card : ℝ)) else 0) := by
      intro S hS
      obtain ⟨_, hne, _⟩ := hFcomb1 S hS
      have hsqpos : 0 < Real.sqrt (S.card : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast Finset.card_pos.mpr hne)
      have hgp_nn : 0 ≤ gcost K (Dprog S / Real.sqrt (S.card : ℝ)) :=
        gcost_nonneg hK.le (div_pos (hDl_pos _) hsqpos)
      have hge_nn : 0 ≤ gcost K (1 / Real.sqrt (S.card : ℝ)) :=
        gcost_nonneg hK.le (div_pos one_pos hsqpos)
      dsimp only [Dcomb]
      by_cases hE' : S ∈ Fe <;> by_cases hP : S ∈ Fprog
      · simp only [hE', hP, ↓reduceIte]
        rcases le_total (Dprog S) 1 with hle | hle
        · rw [min_eq_left hle]; linarith
        · rw [min_eq_right hle]; linarith
      · simp only [hE', hP, ↓reduceIte, zero_add]; exact le_rfl
      · simp only [hE', hP, ↓reduceIte, add_zero]; exact le_rfl
      · exact absurd hS (by simp [Fcomb, hE', hP])
    have hsum1 : ∑ S ∈ Fcomb, (if S ∈ Fprog then gcost K (Dprog S / Real.sqrt (S.card : ℝ)) else 0)
        = ∑ S ∈ Fprog, gcost K (Dprog S / Real.sqrt (S.card : ℝ)) := by
      rw [← Finset.sum_filter]
      congr 1
      ext S
      simp [Fcomb]
    have hsum2 : ∑ S ∈ Fcomb, (if S ∈ Fe then gcost K (1 / Real.sqrt (S.card : ℝ)) else 0)
        = ∑ S ∈ Fe, gcost K (1 / Real.sqrt (S.card : ℝ)) := by
      rw [← Finset.sum_filter]
      congr 1
      ext S
      simp [Fcomb]
    calc ∑ S ∈ Fcomb, gcost K (Dcomb S / Real.sqrt (S.card : ℝ))
        ≤ ∑ S ∈ Fcomb, ((if S ∈ Fprog then gcost K (Dprog S / Real.sqrt (S.card : ℝ)) else 0) +
            (if S ∈ Fe then gcost K (1 / Real.sqrt (S.card : ℝ)) else 0)) :=
          Finset.sum_le_sum hpt
      _ = (∑ S ∈ Fprog, gcost K (Dprog S / Real.sqrt (S.card : ℝ))) +
          (∑ S ∈ Fe, gcost K (1 / Real.sqrt (S.card : ℝ))) := by
          rw [Finset.sum_add_distrib, hsum1, hsum2]
      _ ≤ (X.card : ℝ) / 10 + (X.card : ℝ) / 10 := by linarith
      _ = (X.card : ℝ) / 5 := by ring
  obtain ⟨ψ, hψ1, hψ2, hψ3, hψ4⟩ := hE X Fcomb Dcomb hFcomb1 hcost_comb
  have hψ_prog : ∀ S ∈ Fprog, |((∑ k ∈ S, ψ k : ℤ) : ℝ)| ≤ Dprog S := by
    intro S hS
    have h1 := hψ4 S (Finset.mem_union_left _ hS)
    dsimp only [Dcomb] at h1
    by_cases hE' : S ∈ Fe
    · rw [if_pos hE', if_pos hS] at h1
      exact h1.trans (min_le_left _ _)
    · rw [if_neg hE'] at h1
      exact h1
  have hψ_ext : ∀ S ∈ Fe, |((∑ k ∈ S, ψ k : ℤ) : ℝ)| ≤ 1 := by
    intro S hS
    have h1 := hψ4 S (Finset.mem_union_right _ hS)
    dsimp only [Dcomb] at h1
    rw [if_pos hS] at h1
    split_ifs at h1
    · exact h1.trans (min_le_right _ _)
    · exact h1
  refine ⟨ψ, hψ1, hψ2, hψ3, ?_, ?_⟩
  · have hwin : ∀ V : Finset ℕ, V ⊆ X →
        (∀ S, round_assembly_P a V S → S ⊆ X → S ∈ Fprog) → ∀ l h q r : ℕ, 0 < q →
        |((∑ k ∈ V ∩ prog l h q r, ψ k : ℤ) : ℝ)|
          ≤ (12 + 50 * cerr * Real.sqrt T₀) * (a + Real.sqrt M) := by
      intro V hVX hVF l h q r hq
      have h1 := round_assembly_window hD n a Dl (fun e => (hDl_pos e).le) ψ hψ1 V
        ((Finset.card_le_card hVX).trans hcardX) ?_ l h q r hq
      · refine h1.trans (le_trans ?_ (round_assembly_fin a M T₀ cerr μ (by linarith) hM0 hT0
          hcerr0.le hμdef))
        have h2 := round_assembly_smsum a (by linarith) (n + 2)
        linarith
      · intro q' r' e j hq' hae hfull
        have hP : round_assembly_P a V (blk (V.filter (fun k => k % q' = r')) e j) :=
          ⟨e, q', r', j, hae, hq', hfull, rfl⟩
        have hsubX : blk (V.filter (fun k => k % q' = r')) e j ⊆ X := by
          unfold blk
          exact (Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hVX)
        have h1 := hψ_prog _ (hVF _ hP hsubX)
        dsimp only [Dprog] at h1
        rw [hD.1 _ e j hfull, Nat.log_pow (by norm_num)] at h1
        exact h1
    intro l h q r hq
    exact ⟨hwin X (Finset.Subset.refl _) (fun S hP hs => (hFprog_mem S).mpr ⟨hs, Or.inl hP⟩)
        l h q r hq,
      hwin Y hYX (fun S hP hs => (hFprog_mem S).mpr ⟨hs, Or.inr hP⟩) l h q r hq⟩
  · intro q r d k l u useMu hq1 hqL hr hd1 hdL hk
    have hZc : (layerX n q r d k useMu X).card ≤ n + 1 :=
      (Finset.card_filter_le _ _).trans hcardX
    exact layer_window_bound hD n hn256 ψ hψ1 (layerX n q r d k useMu X) hZc
      (fun e j hae hfull => hψ_ext _ (mem_Fext_of_layer n X hXr q r d k e j useMu
        hq1 hqL hr hd1 hdL hk hae hfull)) l u

/-- Single-round property specialized to prime subsets X, carrying both progression
    and layerX window bounds. -/
def PrimeRoundProp (C : ℝ) (N : ℕ) : Prop :=
  ∀ n ≥ N, ∀ X Y : Finset ℕ, Y ⊆ X → X ⊆ Finset.range (n + 1) → (∀ p ∈ X, Nat.Prime p) →
    ∃ ψ : ℕ → ℤ, (∀ k, ψ k = 0 ∨ ψ k = 1 ∨ ψ k = -1) ∧ (∀ k, ψ k ≠ 0 → k ∈ X) ∧
      X.card ≤ 10 * (X.filter (fun k => ψ k ≠ 0)).card ∧
      (∀ l h q r : ℕ, l ≤ h → h ≤ n → 0 < q → r < q →
        |((∑ k ∈ X ∩ prog l h q r, ψ k : ℤ) : ℝ)|
          ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
            * ((X.card : ℝ) * Real.log n / n) ^ (1 / 16 : ℝ) ∧
        |((∑ k ∈ Y ∩ prog l h q r, ψ k : ℤ) : ℝ)|
          ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
            * ((X.card : ℝ) * Real.log n / n) ^ (1 / 16 : ℝ)) ∧
      (∀ q r d k l u : ℕ, ∀ useMu : Bool,
        1 ≤ q → q ≤ ⌊Real.log ((n : ℝ) + 2)⌋₊ → r < q →
        1 ≤ d → d ≤ ⌊Real.log ((n : ℝ) + 2)⌋₊ → k ≤ Nat.log 2 n →
        |((∑ p ∈ layerX n q r d k useMu X ∩ Finset.Icc l u, ψ p : ℤ) : ℝ)|
          ≤ 12 * (n : ℝ) ^ (1 / 8 : ℝ) + 2 * ((Nat.log 2 (n + 1) : ℝ) + 1))

theorem prime_round_assembly {K C₁ : ℝ} {N₁ : ℕ} (hK : 0 < K) (hE : EntropyProp K)
    (hC₁ : 0 < C₁) (hS : SieveProp C₁ N₁) (hD : DyadicProp) (hW : CountProp) :
    ∃ C : ℝ, ∃ N : ℕ, 0 < C ∧ 256 ≤ N ∧ PrimeRoundProp C N := by
  classical
  obtain ⟨C₂, N_ext, hC₂, hN256, hmain⟩ := round_assembly_main_ext hK hE hD hW
  have hc0 : 0 < C₁ ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hC₁ _
  refine ⟨C₂ * (2 + C₁ ^ (1 / 8 : ℝ)),
    max (max N_ext N₁) (Nat.ceil (Real.exp (C₁ ^ 2))),
    by positivity, le_trans hN256 (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro n hn X Y hYX hXr hpr
  have hnExt : N_ext ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn256 : 256 ≤ n := le_trans hN256 hnExt
  have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnexp : Real.exp (C₁ ^ 2) ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hn)
  have hnR : (256 : ℝ) ≤ n := by exact_mod_cast hn256
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hlogC : C₁ ^ 2 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]
    exact hnexp
  have hlog1 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]
    linarith [Real.exp_one_lt_three]
  have hlog0 : 0 < Real.log n := by linarith
  have hlogn : Real.log n ≤ n := (Real.log_le_sub_one_of_pos hn0).trans (by linarith)
  rcases X.eq_empty_or_nonempty with hX0 | hXne
  · subst hX0
    refine ⟨fun _ => 0, fun _ => Or.inl rfl, fun k hk => absurd rfl hk, by simp, ?_, ?_⟩
    · intro l h q r _ _ _ _
      simp only [Finset.sum_const_zero, Int.cast_zero, abs_zero]
      exact ⟨by positivity, by positivity⟩
    · intro q r d k l u useMu _ _ _ _ _ _
      simp only [Finset.sum_const_zero, Int.cast_zero, abs_zero]
      positivity
  have hs1 : (1 : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hXne
  have hP0 : 0 ≤ (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
      * ((X.card : ℝ) * Real.log n / n) ^ (1 / 16 : ℝ) := by positivity
  have hsl : 0 < Real.sqrt (Real.log n) := Real.sqrt_pos.mpr hlog0
  have hε0 : 0 < C₁ / Real.sqrt (Real.log n) := by positivity
  have hε1 : C₁ / Real.sqrt (Real.log n) ≤ 1 := by
    rw [div_le_one hsl]
    exact (Real.le_sqrt' hC₁).mpr hlogC
  have hocc : ∀ (q r : ℕ) (S : Finset ℕ), 0 < q → S ⊆ X → (∀ k ∈ S, k % q = r) →
      (n : ℝ) ^ (1 / 8 : ℝ) ≤ (S.card : ℝ) →
      (q : ℝ) * (S.card : ℝ) ≤ 2 * (C₁ / Real.sqrt (Real.log n)) * n := by
    intro q r S hq hSX hres hν
    have h2 : 2 ≤ S.card := by
      have : (2 : ℝ) ≤ (S.card : ℝ) := (round_assembly_two_le n hn256).trans hν
      exact_mod_cast this
    have h := round_assembly_occ_prime hC₁ hS n q r S hnN₁ (by omega) hq (hSX.trans hXr)
      (fun p hp => hpr p (hSX hp)) hres h2 hν
    rw [show 2 * (C₁ / Real.sqrt (Real.log n)) * (n : ℝ)
      = 2 * C₁ * n / Real.sqrt (Real.log n) by ring, le_div_iff₀ hsl]
    exact h
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := hmain n X Y _ hnExt hYX hXr hε0 hε1 hocc
  obtain ⟨hf1, _⟩ := round_assembly_final_prime n X.card (Real.log n) C₁ hn1 hs1 hlog1 hlogn hC₁
  have key_p : ∀ z : ℝ, z ≤ C₂ * ((n : ℝ) ^ (1 / 8 : ℝ)
        + Real.sqrt (((n : ℝ) ^ (1 / 8 : ℝ)) ^ 3
          * ((C₁ / Real.sqrt (Real.log n)) ^ (1 / 8 : ℝ)) ^ 2 * (X.card : ℝ) ^ (1 / 8 : ℝ))) →
      z ≤ C₂ * (2 + C₁ ^ (1 / 8 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
        * ((X.card : ℝ) * Real.log n / n) ^ (1 / 16 : ℝ) := by
    intro z hz
    calc z ≤ C₂ * ((n : ℝ) ^ (1 / 8 : ℝ)
        + Real.sqrt (((n : ℝ) ^ (1 / 8 : ℝ)) ^ 3
          * ((C₁ / Real.sqrt (Real.log n)) ^ (1 / 8 : ℝ)) ^ 2
          * (X.card : ℝ) ^ (1 / 8 : ℝ))) := hz
      _ ≤ C₂ * ((1 + C₁ ^ (1 / 8 : ℝ)) * ((n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
          * ((X.card : ℝ) * Real.log n / n) ^ (1 / 16 : ℝ))) :=
        mul_le_mul_of_nonneg_left hf1 hC₂.le
      _ ≤ C₂ * ((2 + C₁ ^ (1 / 8 : ℝ)) * ((n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
          * ((X.card : ℝ) * Real.log n / n) ^ (1 / 16 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hP0) hC₂.le
      _ = C₂ * (2 + C₁ ^ (1 / 8 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
          * ((X.card : ℝ) * Real.log n / n) ^ (1 / 16 : ℝ) := by ring
  refine ⟨ψ, h1, h2, h3, ?_, h5⟩
  intro l h q r _ _ hq _
  obtain ⟨hx, hy⟩ := h4 l h q r hq
  exact ⟨key_p _ hx, key_p _ hy⟩

/-- Iterate prime rounds to obtain a full +-1 coloring on X. -/
theorem iterate_prime_rounds {C : ℝ} {N : ℕ} (hC : 0 < C) (hR : PrimeRoundProp C N)
    (n : ℕ) (hn : n ≥ N) (hn1 : 1 ≤ n) :
    ∀ s : ℕ, ∀ X Y : Finset ℕ, X.card = s → Y ⊆ X → X ⊆ Finset.range (n + 1) →
      (∀ p ∈ X, Nat.Prime p) →
      ∃ ε : ℕ → ℤ, (∀ k ∈ X, ε k = 1 ∨ ε k = -1) ∧ (∀ k, k ∉ X → ε k = 0) ∧
        (∀ l h q r : ℕ, l ≤ h → h ≤ n → 0 < q → r < q →
          |((∑ k ∈ X ∩ prog l h q r, ε k : ℤ) : ℝ)|
            ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
              / (1 - (9 / 10 : ℝ) ^ (1 / 16 : ℝ))
              * ((X.card : ℝ) * Real.log n / n) ^ (1 / 16 : ℝ) ∧
          |((∑ k ∈ Y ∩ prog l h q r, ε k : ℤ) : ℝ)|
            ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
              / (1 - (9 / 10 : ℝ) ^ (1 / 16 : ℝ))
              * ((X.card : ℝ) * Real.log n / n) ^ (1 / 16 : ℝ)) ∧
        (∀ q r d k l u : ℕ, ∀ useMu : Bool,
          1 ≤ q → q ≤ ⌊Real.log ((n : ℝ) + 2)⌋₊ → r < q →
          1 ≤ d → d ≤ ⌊Real.log ((n : ℝ) + 2)⌋₊ → k ≤ Nat.log 2 n →
          |((∑ p ∈ layerX n q r d k useMu X ∩ Finset.Icc l u, ε p : ℤ) : ℝ)|
            ≤ (12 * (n : ℝ) ^ (1 / 8 : ℝ) + 2 * ((Nat.log 2 (n + 1) : ℝ) + 1)) *
              (if X.card = 0 then 0 else 1 + 10 * Real.log (X.card : ℝ))) := by
  classical
  have hc : (0 : ℝ) < 1 / 16 := by norm_num
  have hρ1 : (9 / 10 : ℝ) ^ (1 / 16 : ℝ) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hc
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  have hA' : 0 ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) := by positivity
  set Bstep : ℝ := 12 * (n : ℝ) ^ (1 / 8 : ℝ) + 2 * ((Nat.log 2 (n + 1) : ℝ) + 1)
  have hBstep0 : 0 ≤ Bstep := by positivity
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro X Y hs hYX hXr hpr
    obtain ⟨ψ, hψ, hsupp, hcol, hb, hbl⟩ := hR n hn X Y hYX hXr hpr
    by_cases hX0 : X = ∅
    · refine ⟨fun _ => 0, ?_, fun _ _ => rfl, ?_, ?_⟩
      · intro k hk; rw [hX0] at hk; simp at hk
      · intro l h q r _ _ _ _
        have hY0 : Y = ∅ := by rw [hX0] at hYX; exact Finset.subset_empty.mp hYX
        simp only [Finset.sum_const_zero, Int.cast_zero, abs_zero]
        exact ⟨by positivity, by positivity⟩
      · intro q r d k l u useMu _ _ _ _ _ _
        simp only [hX0, Finset.card_empty, ↓reduceIte, mul_zero, layerX, Finset.filter_empty,
          Finset.empty_inter, Finset.sum_empty, Int.cast_zero, abs_zero, le_refl]
    · have hXpos : 0 < X.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hX0)
      set X' := X.filter (fun k => ψ k = 0) with hX'
      set Y' := Y.filter (fun k => ψ k = 0) with hY'
      have hsplit : X'.card + (X.filter (fun k => ψ k ≠ 0)).card = X.card := by
        rw [hX']; exact Finset.card_filter_add_card_filter_not (s := X) (p := fun k => ψ k = 0)
      have hlt : X'.card < s := by omega
      have hY'X' : Y' ⊆ X' := by
        intro k hk
        simp only [hX', hY', Finset.mem_filter] at hk ⊢
        exact ⟨hYX hk.1, hk.2⟩
      have hX'r : X' ⊆ Finset.range (n + 1) := (Finset.filter_subset _ _).trans hXr
      have hpr' : ∀ p ∈ X', Nat.Prime p := fun p hp => hpr p (Finset.mem_filter.mp hp).1
      obtain ⟨ε', hε', hε'0, hb', hbl'⟩ := ih X'.card hlt X' Y' rfl hY'X' hX'r hpr'
      have hcards : (X'.card : ℝ) ≤ 9 / 10 * (X.card : ℝ) := by
        have h1 : (X.card : ℝ) ≤ 10 * ((X.filter (fun k => ψ k ≠ 0)).card : ℝ) := by
          exact_mod_cast hcol
        have h2 : (X'.card : ℝ) + ((X.filter (fun k => ψ k ≠ 0)).card : ℝ) = (X.card : ℝ) := by
          exact_mod_cast hsplit
        linarith
      have hmemX' : ∀ k, k ∈ X' ↔ k ∈ X ∧ ψ k = 0 := fun k => by
        simp only [hX', Finset.mem_filter]
      refine ⟨fun k => ψ k + ε' k, ?_, ?_, ?_, ?_⟩
      · intro k hk
        by_cases h0 : ψ k = 0
        · have := hε' k ((hmemX' k).mpr ⟨hk, h0⟩)
          simpa [h0] using this
        · have h1 : ε' k = 0 := hε'0 k (fun h => h0 ((hmemX' k).mp h).2)
          rcases hψ k with h | h | h
          · exact absurd h h0
          · left; simp [h, h1]
          · right; simp [h, h1]
      · intro k hk
        have h1 : ψ k = 0 := by
          by_contra h; exact hk (hsupp k h)
        have h2 : ε' k = 0 := hε'0 k (fun h => hk ((hmemX' k).mp h).1)
        simp [h1, h2]
      · intro l h q r hlh hhn hq hr
        obtain ⟨hx1, hy1⟩ := hb l h q r hlh hhn hq hr
        obtain ⟨hx2, hy2⟩ := hb' l h q r hlh hhn hq hr
        have eX : (∑ k ∈ X ∩ prog l h q r, ε' k) = ∑ k ∈ X' ∩ prog l h q r, ε' k := by
          symm
          apply Finset.sum_subset
          · intro k hk
            rw [Finset.mem_inter] at hk ⊢
            exact ⟨((hmemX' k).mp hk.1).1, hk.2⟩
          · intro k hk1 hk
            apply hε'0
            intro h'
            apply hk
            rw [Finset.mem_inter] at hk1 ⊢
            exact ⟨h', hk1.2⟩
        have eY : (∑ k ∈ Y ∩ prog l h q r, ε' k) = ∑ k ∈ Y' ∩ prog l h q r, ε' k := by
          symm
          apply Finset.sum_subset
          · intro k hk
            rw [Finset.mem_inter] at hk ⊢
            simp only [hY', Finset.mem_filter] at hk
            exact ⟨hk.1.1, hk.2⟩
          · intro k hk1 hk
            apply hε'0
            intro h'
            apply hk
            rw [Finset.mem_inter] at hk1 ⊢
            simp only [hY', Finset.mem_filter]
            exact ⟨⟨hk1.1, ((hmemX' k).mp h').2⟩, hk1.2⟩
        have sX : ((∑ k ∈ X ∩ prog l h q r, (ψ k + ε' k) : ℤ) : ℝ)
            = ((∑ k ∈ X ∩ prog l h q r, ψ k : ℤ) : ℝ) + ((∑ k ∈ X' ∩ prog l h q r, ε' k : ℤ) : ℝ) := by
          rw [Finset.sum_add_distrib, eX]; push_cast; ring
        have sY : ((∑ k ∈ Y ∩ prog l h q r, (ψ k + ε' k) : ℤ) : ℝ)
            = ((∑ k ∈ Y ∩ prog l h q r, ψ k : ℤ) : ℝ) + ((∑ k ∈ Y' ∩ prog l h q r, ε' k : ℤ) : ℝ) := by
          rw [Finset.sum_add_distrib, eY]; push_cast; ring
        have hT2 : ((X'.card : ℝ) * Real.log n / n) ^ (1 / 16 : ℝ)
            ≤ (9 / 10 : ℝ) ^ (1 / 16 : ℝ) * ((X.card : ℝ) * Real.log n / n) ^ (1 / 16 : ℝ) := by
          apply pow_step hc (by positivity)
          rw [← mul_div_assoc, ← mul_assoc]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcards hlog0) hnpos.le
        exact ⟨by rw [sX]; exact round_step hρ1 hA' hT2 hx1 hx2,
          by rw [sY]; exact round_step hρ1 hA' hT2 hy1 hy2⟩
      · intro q r d k l u useMu hq1 hqL hr hd1 hdL hk
        have hl1 := hbl q r d k l u useMu hq1 hqL hr hd1 hdL hk
        have hl2 := hbl' q r d k l u useMu hq1 hqL hr hd1 hdL hk
        have eL : (∑ p ∈ layerX n q r d k useMu X ∩ Finset.Icc l u, ε' p) =
            ∑ p ∈ layerX n q r d k useMu X' ∩ Finset.Icc l u, ε' p := by
          symm
          apply Finset.sum_subset
          · intro p hp
            simp only [layerX, Finset.mem_inter, Finset.mem_filter] at hp ⊢
            exact ⟨⟨((hmemX' p).mp hp.1.1).1, hp.1.2⟩, hp.2⟩
          · intro p hp1 hp
            apply hε'0
            intro h'
            apply hp
            simp only [layerX, Finset.mem_inter, Finset.mem_filter] at hp1 ⊢
            exact ⟨⟨h', hp1.1.2⟩, hp1.2⟩
        have sL : ((∑ p ∈ layerX n q r d k useMu X ∩ Finset.Icc l u, (ψ p + ε' p) : ℤ) : ℝ) =
            ((∑ p ∈ layerX n q r d k useMu X ∩ Finset.Icc l u, ψ p : ℤ) : ℝ) +
            ((∑ p ∈ layerX n q r d k useMu X' ∩ Finset.Icc l u, ε' p : ℤ) : ℝ) := by
          rw [Finset.sum_add_distrib, eL]; push_cast; ring
        rw [if_neg (Nat.ne_of_gt hXpos)]
        rw [sL]
        have htri : |((∑ p ∈ layerX n q r d k useMu X ∩ Finset.Icc l u, ψ p : ℤ) : ℝ) +
              ((∑ p ∈ layerX n q r d k useMu X' ∩ Finset.Icc l u, ε' p : ℤ) : ℝ)| ≤
            Bstep + Bstep * (if X'.card = 0 then 0 else 1 + 10 * Real.log (X'.card : ℝ)) :=
          (abs_add_le _ _).trans (add_le_add hl1 hl2)
        refine htri.trans ?_
        by_cases hX'0 : X'.card = 0
        · rw [if_pos hX'0, mul_zero, add_zero]
          have hlogX : 0 ≤ Real.log (X.card : ℝ) := Real.log_nonneg (by exact_mod_cast hXpos)
          nlinarith
        · rw [if_neg hX'0]
          have hX'pos : (0 : ℝ) < (X'.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hX'0
          have hXposR : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast hXpos
          have hlogstep : 10 * Real.log (X'.card : ℝ) ≤ 10 * Real.log (X.card : ℝ) - 1 := by
            have h1 : Real.log (X'.card : ℝ) ≤ Real.log (9 / 10 * (X.card : ℝ)) :=
              Real.log_le_log hX'pos hcards
            rw [Real.log_mul (by norm_num) hXposR.ne'] at h1
            have h2 := ten_mul_log_nine_tenths
            linarith
          nlinarith

/-- Prime-subset reflection theorem combining progression bounds and Liouville/Moebius sums. -/
theorem main_prime_case :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ N₀, Even n →
      ∀ E : Finset ℕ, E ⊆ Finset.range (n + 1) → (∀ p ∈ E, Nat.Prime p) →
        ∃ U : Finset ℕ, U ⊆ E ∧ (∀ p ∈ U, n - p ∉ U) ∧
          (∀ l u q r : ℕ, l ≤ u → u ≤ n → 0 < q → r < q →
            |2 * ((U ∩ prog l u q r).card : ℝ) - ((E ∩ prog l u q r).card : ℝ)|
              ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)) ∧
          (∀ l u q d r : ℕ, l ≤ u → u ≤ n → 0 < q → 0 < d →
            (q : ℝ) ≤ Real.log ((n : ℝ) + 2) → (d : ℝ) ≤ Real.log ((n : ℝ) + 2) → r < q →
            ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ useMu : Bool,
              let T := E.filter (fun p => l < p ∧ p ≤ u ∧ p < n ∧ p % q = r ∧ d ^ 2 ∣ n - p)
              |∑ p ∈ T, (2 * (if p ∈ U then (1 : ℝ) else 0) - 1) * powerTestVal n d p useMu t|
                ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)) := by
  classical
  obtain ⟨K, hK, hE⟩ := entropy_coloring
  obtain ⟨C₁, N₁, hC₁, hS⟩ := sieve_occupancy
  obtain ⟨N₂, hCh⟩ := cheb_card
  obtain ⟨C₀, N₀', hC₀, hN256, hR⟩ := prime_round_assembly hK hE hC₁ hS dyadic_blocks count_rich
  obtain ⟨N₃, hN₃_256, hlog3⟩ := log_cube_le_rpow_threshold
  have hc : (0 : ℝ) < 1 / 16 := by norm_num
  have hρ1 : (9 / 10 : ℝ) ^ (1 / 16 : ℝ) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hc
  have h1ρ : 0 < 1 - (9 / 10 : ℝ) ^ (1 / 16 : ℝ) := by linarith
  have h4c : 0 < (4 : ℝ) ^ (1 / 16 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  set Ccore : ℝ := C₀ / (1 - (9 / 10 : ℝ) ^ (1 / 16 : ℝ)) * (4 : ℝ) ^ (1 / 16 : ℝ)
  have hCcore : 0 < Ccore := by positivity
  set Cfin : ℝ := max (2 * Ccore + 1) (Ccore + 2311)
  have hCfin : 0 < Cfin := by positivity
  refine ⟨Cfin, hCfin, max (max N₀' N₂) N₃, ?_, ?_⟩
  · have : 256 ≤ max (max N₀' N₂) N₃ := le_trans hN256 (le_trans (le_max_left _ _) (le_max_left _ _))
    omega
  intro n hn _ E hEsub hEprime
  have hnR : N₀' ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnN₂ : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnN₃ : N₃ ≤ n := le_trans (le_max_right _ _) hn
  have hn256 : 256 ≤ n := le_trans hN256 hnR
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog1 : 1 ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le hnpos]
    have : (256 : ℝ) ≤ n := by exact_mod_cast hn256
    linarith [Real.exp_one_lt_three]
  have hlogpos : 0 < Real.log (n : ℝ) := by linarith
  have hLpos : 0 < (Real.log (n : ℝ)) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hlogpos _
  have hEn : ∀ k ∈ E, k ≤ n := fun k hk => by
    have := Finset.mem_range.mp (hEsub hk); omega
  set X : Finset ℕ := E.filter (fun k => 2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)) with hX
  set Y : Finset ℕ := E.filter (fun k => 2 * k < n ∧ n - k ∈ E) with hY
  have hYX : Y ⊆ X := by
    intro k hk
    simp only [hX, hY, Finset.mem_filter] at hk ⊢
    exact ⟨hk.1, Or.inl hk.2.1⟩
  have hXr : X ⊆ Finset.range (n + 1) := (Finset.filter_subset _ _).trans hEsub
  have hXprime : ∀ p ∈ X, Nat.Prime p := fun p hp => hEprime p (Finset.mem_filter.mp hp).1
  obtain ⟨ε, hε, _, hb_iter, hbl_iter⟩ :=
    iterate_prime_rounds hC₀ hR n hnR (by omega) X.card X Y rfl hYX hXr hXprime
  have hch := hCh n hnN₂ X hXr hXprime
  have hT' : ((X.card : ℝ) * Real.log n / n) ^ (1 / 16 : ℝ) ≤ (4 : ℝ) ^ (1 / 16 : ℝ) := by
    apply Real.rpow_le_rpow (by positivity) _ hc.le
    rw [div_le_iff₀ hnpos]; exact hch
  have hprog_bound : ∀ l u q r : ℕ, l ≤ u → u ≤ n → 0 < q → r < q →
      |((∑ k ∈ X ∩ prog l u q r, ε k : ℤ) : ℝ)| ≤ Ccore * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) ∧
      |((∑ k ∈ Y ∩ prog l u q r, ε k : ℤ) : ℝ)| ≤ Ccore * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) := by
    intro l u q r hlu hun hq hr
    obtain ⟨hx2, hy2⟩ := hb_iter l u q r hlu hun hq hr
    have hK' : 0 ≤ C₀ * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
        / (1 - (9 / 10 : ℝ) ^ (1 / 16 : ℝ)) := by positivity
    have e2 : Ccore * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
        = C₀ * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
          / (1 - (9 / 10 : ℝ) ^ (1 / 16 : ℝ)) * (4 : ℝ) ^ (1 / 16 : ℝ) := by
      dsimp only [Ccore]; ring
    exact ⟨by rw [e2]; exact hx2.trans (mul_le_mul_of_nonneg_left hT' hK'),
      by rw [e2]; exact hy2.trans (mul_le_mul_of_nonneg_left hT' hK')⟩
  let χ : ℕ → ℤ := fun k => if 2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E) then ε k
     else if n < 2 * k ∧ n - k ∈ E then - ε (n - k) else -1
  have hχ1 : ∀ k, (2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)) → χ k = ε k := by
    intro k h; simp only [χ]; exact ite_eq_left_of_eq_true _ _ (eq_true h)
  have hχ2 : ∀ k, ¬ (2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)) → (n < 2 * k ∧ n - k ∈ E) →
      χ k = - ε (n - k) := by
    intro k h h'; simp only [χ]
    rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_left_of_eq_true _ _ (eq_true h')]
  have hχ3 : ∀ k, ¬ (2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)) → ¬ (n < 2 * k ∧ n - k ∈ E) →
      χ k = -1 := by
    intro k h h'; simp only [χ]
    rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h')]
  have hεY : ∀ j, j ∈ E → 2 * j < n → ε j = 1 ∨ ε j = -1 := by
    intro j hj h2
    exact hε j (by simp only [hX, Finset.mem_filter]; exact ⟨hj, Or.inl h2⟩)
  have hχpm : ∀ k ∈ E, χ k = 1 ∨ χ k = -1 := by
    intro k hk
    have hkn := hEn k hk
    by_cases c1 : 2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)
    · rw [hχ1 k c1]
      exact hε k (by simp only [hX, Finset.mem_filter]; exact ⟨hk, c1⟩)
    · by_cases c2 : n < 2 * k ∧ n - k ∈ E
      · rw [hχ2 k c1 c2]
        rcases hεY (n - k) c2.2 (by omega) with h | h <;> simp [h]
      · rw [hχ3 k c1 c2]; right; rfl
  set U : Finset ℕ := E.filter (fun k => χ k = 1) with hU_def
  have h1_le_scale : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) := by
    rw [le_div_iff₀ hLpos, one_mul]
    calc (Real.log n) ^ (1 / 8 : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) :=
          Real.rpow_le_rpow hlogpos.le (Real.log_le_self (by linarith)) (by norm_num)
      _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  refine ⟨U, Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · -- Reflection-free: ∀ p ∈ U, n - p ∉ U
    intro k hk hk'
    simp only [hU_def, Finset.mem_filter] at hk hk'
    obtain ⟨hkE, hk1⟩ := hk
    obtain ⟨hkE', hk1'⟩ := hk'
    have hkn := hEn k hkE
    have hnk : n - (n - k) = k := by omega
    rcases lt_trichotomy (2 * k) n with h | h | h
    · have e1 : χ k = ε k := hχ1 k (Or.inl h)
      have c1 : ¬ (2 * (n - k) < n ∨ (n < 2 * (n - k) ∧ n - (n - k) ∉ E)) := by
        rw [hnk]; rintro (h' | h')
        · omega
        · exact h'.2 hkE
      have c2 : n < 2 * (n - k) ∧ n - (n - k) ∈ E := by
        rw [hnk]; exact ⟨by omega, hkE⟩
      have e2 := hχ2 (n - k) c1 c2
      rw [hnk] at e2
      rw [e2, ← e1, hk1] at hk1'
      omega
    · have c1 : ¬ (2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)) := by
        rintro (h' | h') <;> omega
      have c2 : ¬ (n < 2 * k ∧ n - k ∈ E) := by
        rintro ⟨h', _⟩; omega
      rw [hχ3 k c1 c2] at hk1
      omega
    · have e1 : χ (n - k) = ε (n - k) := hχ1 (n - k) (Or.inl (by omega))
      have c1 : ¬ (2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)) := by
        rintro (h' | h')
        · omega
        · exact h'.2 hkE'
      have e2 := hχ2 k c1 ⟨h, hkE'⟩
      rw [e2, ← e1, hk1'] at hk1
      omega
  · -- Progression window bound
    intro l u q r hlu hun hq hr
    obtain ⟨hX3, _⟩ := hprog_bound l u q r hlu hun hq hr
    obtain ⟨_, hY4⟩ := hprog_bound (n - u) (n - l) q ((n + (q - r)) % q)
      (by omega) (by omega) hq (Nat.mod_lt _ hq)
    set P := prog l u q r with hP
    set P' := prog (n - u) (n - l) q ((n + (q - r)) % q) with hP'
    set Tmid := ((E ∩ P).filter (fun k => ¬ (2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)))).filter
      (fun k => ¬ (n < 2 * k ∧ n - k ∈ E)) with hTmid
    have hTcard : Tmid.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb'
      simp only [hTmid, Finset.mem_filter, Finset.mem_inter] at ha hb'
      have ha1 := hEn a ha.1.1.1
      have hb1 := hEn b hb'.1.1.1
      have ha2 : 2 * a = n := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h' | h'
        · exact ha.1.2 (Or.inl h')
        · by_cases hmem : n - a ∈ E
          · exact ha.2 ⟨h', hmem⟩
          · exact ha.1.2 (Or.inr ⟨h', hmem⟩)
      have hb2 : 2 * b = n := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h' | h'
        · exact hb'.1.2 (Or.inl h')
        · by_cases hmem : n - b ∈ E
          · exact hb'.2 ⟨h', hmem⟩
          · exact hb'.1.2 (Or.inr ⟨h', hmem⟩)
      omega
    have hsum : (∑ k ∈ E ∩ P, χ k) = (∑ k ∈ X ∩ P, ε k) - (∑ k ∈ Y ∩ P', ε k) - (Tmid.card : ℤ) := by
      rw [← Finset.sum_filter_add_sum_filter_not (E ∩ P)
        (fun k => 2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E))]
      rw [← Finset.sum_filter_add_sum_filter_not
        ((E ∩ P).filter (fun k => ¬ (2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E))))
        (fun k => n < 2 * k ∧ n - k ∈ E)]
      have s1 : (∑ k ∈ (E ∩ P).filter (fun k => 2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)), χ k)
          = ∑ k ∈ X ∩ P, ε k := by
        rw [hX, Finset.filter_inter]
        apply Finset.sum_congr rfl
        intro k hk
        exact hχ1 k (Finset.mem_filter.mp hk).2
      have s2 : (∑ k ∈ ((E ∩ P).filter (fun k => ¬ (2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)))).filter
          (fun k => n < 2 * k ∧ n - k ∈ E), χ k) = - ∑ k ∈ Y ∩ P', ε k := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_nbij' (fun k => n - k) (fun k => n - k) ?_ ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_inter] at hk
          have hkn := hEn k hk.1.1.1
          simp only [hY, Finset.mem_inter, Finset.mem_filter]
          refine ⟨⟨hk.2.2, by omega, ?_⟩, ?_⟩
          · have : n - (n - k) = k := by omega
            rw [this]; exact hk.1.1.1
          · rw [hP', mem_prog_refl hkn hlu hun hr]; exact hk.1.1.2
        · intro j hj
          simp only [hY, Finset.mem_inter, Finset.mem_filter] at hj
          have hjn := hEn j hj.1.1
          have hnj : n - (n - j) = j := by omega
          simp only [Finset.mem_filter, Finset.mem_inter]
          refine ⟨⟨⟨hj.1.2.2, ?_⟩, ?_⟩, ?_⟩
          · have := (mem_prog_refl (k := n - j) (n := n) (l := l) (h := u) (q := q) (r := r)
              (by omega) hlu hun hr).mp
            apply this
            rw [hnj]; exact hj.2
          · rintro (h' | h')
            · omega
            · apply h'.2; rw [hnj]; exact hj.1.1
          · refine ⟨by omega, ?_⟩
            rw [hnj]; exact hj.1.1
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_inter] at hk
          have hkn := hEn k hk.1.1.1; omega
        · intro j hj
          simp only [hY, Finset.mem_inter, Finset.mem_filter] at hj
          have hjn := hEn j hj.1.1; omega
        · intro k hk
          simp only [Finset.mem_filter] at hk
          exact hχ2 k hk.1.2 hk.2
      have s3 : (∑ k ∈ Tmid, χ k) = - (Tmid.card : ℤ) := by
        rw [Finset.sum_congr rfl (fun k hk => by
          simp only [hTmid, Finset.mem_filter] at hk
          exact hχ3 k hk.1.2 hk.2)]
        simp
      rw [s1, s2, s3]; ring
    have hcard : (2 * ((U ∩ P).card : ℤ) - ((E ∩ P).card : ℤ)) = ∑ k ∈ E ∩ P, χ k := by
      rw [hU_def, Finset.filter_inter]
      exact two_card_sub (E ∩ P) χ (fun k hk => hχpm k (Finset.mem_inter.mp hk).1)
    have hreal : (2 * ((U ∩ P).card : ℝ) - ((E ∩ P).card : ℝ))
        = ((∑ k ∈ X ∩ P, ε k : ℤ) : ℝ) - ((∑ k ∈ Y ∩ P', ε k : ℤ) : ℝ) - (Tmid.card : ℝ) := by
      have := congrArg (fun z : ℤ => (z : ℝ)) (hcard.trans hsum)
      push_cast at this ⊢
      exact this
    have hT1 : (Tmid.card : ℝ) ≤ 1 := by exact_mod_cast hTcard
    have hT0 : (0 : ℝ) ≤ (Tmid.card : ℝ) := by positivity
    have hbound1 : |2 * ((U ∩ P).card : ℝ) - ((E ∩ P).card : ℝ)| ≤
        (2 * Ccore + 1) * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) := by
      rw [hreal, abs_le]
      have hx := abs_le.mp hX3
      have hy := abs_le.mp hY4
      have e : (2 * Ccore + 1) * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
          = 2 * (Ccore * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ))
            + (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) := by ring
      rw [e]
      constructor <;> linarith
    refine hbound1.trans ?_
    have hle : 2 * Ccore + 1 ≤ Cfin := le_max_left _ _
    have hs0 : 0 ≤ (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_right hle hs0
    simpa [mul_div_assoc] using this
  · -- Liouville / Moebius damped family bound
    intro l u q d r hlu hun hq hd hqlog hdlog hr t ht0 ht1 useMu
    dsimp only
    set T := E.filter (fun p => l < p ∧ p ≤ u ∧ p < n ∧ p % q = r ∧ d ^ 2 ∣ n - p) with hT_def
    have hsign_eq : ∀ p ∈ T, (2 * (if p ∈ U then (1 : ℝ) else 0) - 1) = (χ p : ℝ) := by
      intro p hp
      have hpE : p ∈ E := (Finset.mem_filter.mp hp).1
      rcases hχpm p hpE with h1 | h1
      · have hpU : p ∈ U := Finset.mem_filter.mpr ⟨hpE, h1⟩
        rw [ite_eq_left hpU, h1]; norm_num
      · have hpU : p ∉ U := by
          intro hm
          have := (Finset.mem_filter.mp hm).2
          omega
        rw [ite_eq_right hpU, h1]; norm_num
    rw [Finset.sum_congr rfl (fun p hp => by rw [hsign_eq p hp])]
    -- Split T into X-part, Y-reflected part, and midpoint part
    rw [← Finset.sum_filter_add_sum_filter_not T
      (fun k => 2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E))]
    rw [← Finset.sum_filter_add_sum_filter_not
      (T.filter (fun k => ¬ (2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E))))
      (fun k => n < 2 * k ∧ n - k ∈ E)]
    set T1 := T.filter (fun k => 2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)) with hT1_def
    set T2 := (T.filter (fun k => ¬ (2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)))).filter
      (fun k => n < 2 * k ∧ n - k ∈ E) with hT2_def
    set T3 := (T.filter (fun k => ¬ (2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)))).filter
      (fun k => ¬ (n < 2 * k ∧ n - k ∈ E)) with hT3_def
    -- Part 3: midpoint T3 has card <= 1 and |term| <= 1
    have hT3_bound : |∑ p ∈ T3, (χ p : ℝ) * powerTestVal n d p useMu t| ≤ 1 := by
      have hT3card : T3.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb'
        simp only [hT3_def, hT_def, Finset.mem_filter] at ha hb'
        have ha1 := hEn a ha.1.1.1
        have hb1 := hEn b hb'.1.1.1
        have ha2 : 2 * a = n := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with h' | h'
          · exact ha.1.2 (Or.inl h')
          · by_cases hmem : n - a ∈ E
            · exact ha.2 ⟨h', hmem⟩
            · exact ha.1.2 (Or.inr ⟨h', hmem⟩)
        have hb2 : 2 * b = n := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with h' | h'
          · exact hb'.1.2 (Or.inl h')
          · by_cases hmem : n - b ∈ E
            · exact hb'.2 ⟨h', hmem⟩
            · exact hb'.1.2 (Or.inr ⟨h', hmem⟩)
        omega
      have hterm1 : ∀ p ∈ T3, |(χ p : ℝ) * powerTestVal n d p useMu t| ≤ 1 := by
        intro p hp
        have hpE : p ∈ E := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
        have hχa : |(χ p : ℝ)| = 1 := by
          rcases hχpm p hpE with h | h <;> simp [h]
        rw [abs_mul, hχa, one_mul, powerTestVal_eq]
        split_ifs
        · rw [abs_pow, abs_neg, abs_of_nonneg ht0]
          exact pow_le_one₀ ht0 ht1
        · simp
      calc |∑ p ∈ T3, (χ p : ℝ) * powerTestVal n d p useMu t|
          ≤ ∑ p ∈ T3, |(χ p : ℝ) * powerTestVal n d p useMu t| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ T3, (1 : ℝ) := Finset.sum_le_sum hterm1
        _ = (T3.card : ℝ) := by simp
        _ ≤ 1 := by exact_mod_cast hT3card
    -- Part 2: Y-reflected T2 is empty for d >= 2 or l = u, and equals t * (Y ∩ prog ...) for d = 1
    have hT2_bound : |∑ p ∈ T2, (χ p : ℝ) * powerTestVal n d p useMu t| ≤
        Ccore * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) := by
      by_cases hd1 : d = 1
      · by_cases hlt : l < u
        · set P' := prog (n - u) (n - (l + 1)) q ((n + (q - r)) % q) with hP'_def
          have hbij : (∑ p ∈ T2, (χ p : ℝ) * powerTestVal n d p useMu t) =
              t * ((∑ j ∈ Y ∩ P', ε j : ℤ) : ℝ) := by
            rw [Int.cast_sum, Finset.mul_sum]
            refine Finset.sum_nbij' (fun k => n - k) (fun j => n - j) ?_ ?_ ?_ ?_ ?_
            · intro k hk
              simp only [hT2_def, hT_def, Finset.mem_filter] at hk
              have hkn := hEn k hk.1.1.1
              simp only [hY, hP'_def, prog, Finset.mem_inter, Finset.mem_filter, Finset.mem_Icc]
              refine ⟨⟨hk.2.2, by omega, ?_⟩, ⟨⟨by omega, by omega⟩, ?_⟩⟩
              · have : n - (n - k) = k := by omega
                rw [this]; exact hk.1.1.1
              · exact (refl_mod hkn hr).mpr hk.1.1.2.2.2.2.1
            · intro j hj
              simp only [hY, hP'_def, prog, Finset.mem_inter, Finset.mem_filter, Finset.mem_Icc] at hj
              have hjP : Nat.Prime j := hEprime j hj.1.1
              have hjpos : 0 < j := hjP.pos
              have hjn := hEn j hj.1.1
              have hnj : n - (n - j) = j := by omega
              simp only [hT2_def, hT_def, Finset.mem_filter]
              refine ⟨⟨⟨hj.1.2.2, by omega, by omega, by omega, ?_, ?_⟩, ?_⟩, ?_⟩
              · exact (refl_mod (show n - j ≤ n by omega) hr).mp (by rw [hnj]; exact hj.2.2)
              · rw [hd1]; simp
              · rintro (h' | h')
                · omega
                · apply h'.2; rw [hnj]; exact hj.1.1
              · refine ⟨by omega, ?_⟩
                rw [hnj]; exact hj.1.1
            · intro k hk
              simp only [hT2_def, hT_def, Finset.mem_filter] at hk
              have hkn := hEn k hk.1.1.1; omega
            · intro j hj
              simp only [hY, Finset.mem_inter, Finset.mem_filter] at hj
              have hjn := hEn j hj.1.1; omega
            · intro k hk
              simp only [hT2_def, hT_def, Finset.mem_filter] at hk
              have hχk := hχ2 k hk.1.2 hk.2
              have hjP : Nat.Prime (n - k) := hEprime (n - k) hk.2.2
              rw [hχk, powerTestVal_eq, hd1]
              have hsq : Squarefree ((n - k) / 1 ^ 2) := by simpa using hjP.squarefree
              have hcf : ArithmeticFunction.cardFactors ((n - k) / 1 ^ 2) = 1 := by
                simpa using ArithmeticFunction.cardFactors_apply_prime hjP
              rw [if_pos (Or.inr hsq), hcf, pow_one]
              push_cast
              ring
          rw [hbij, abs_mul, abs_of_nonneg ht0]
          obtain ⟨_, hY4⟩ := hprog_bound (n - u) (n - (l + 1)) q ((n + (q - r)) % q)
            (by omega) (by omega) hq (Nat.mod_lt _ hq)
          calc t * |((∑ j ∈ Y ∩ P', ε j : ℤ) : ℝ)|
              ≤ 1 * |((∑ j ∈ Y ∩ P', ε j : ℤ) : ℝ)| :=
                mul_le_mul_of_nonneg_right ht1 (abs_nonneg _)
            _ = |((∑ j ∈ Y ∩ P', ε j : ℤ) : ℝ)| := one_mul _
            _ ≤ Ccore * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) := hY4
        · have hT2empty : T2 = ∅ := by
            ext k
            simp only [hT2_def, hT_def, Finset.mem_filter, Finset.notMem_empty, iff_false]
            intro hk
            omega
          rw [hT2empty, Finset.sum_empty, abs_zero]
          positivity
      · have hT2empty : T2 = ∅ := by
          ext k
          simp only [hT2_def, hT_def, Finset.mem_filter, Finset.notMem_empty, iff_false]
          intro hk
          have hjP : Nat.Prime (n - k) := hEprime (n - k) hk.2.2
          have hdvd : d ^ 2 ∣ n - k := hk.1.1.2.2.2.2.2
          have hdvd1 : d ∣ n - k := dvd_trans (dvd_pow_self d (by norm_num)) hdvd
          rcases hjP.eq_one_or_self_of_dvd d hdvd1 with h | h
          · exact hd1 h
          · rw [h] at hdvd
            have hle : (n - k) ^ 2 ≤ n - k := Nat.le_of_dvd hjP.pos hdvd
            have h2 := hjP.two_le
            nlinarith
        rw [hT2empty, Finset.sum_empty, abs_zero]
        positivity
    -- Part 1: X-side T1 decomposed over k in range (Nat.log 2 n + 1)
    have hT1_bound : |∑ p ∈ T1, (χ p : ℝ) * powerTestVal n d p useMu t| ≤
        2310 * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) := by
      have hqL : q ≤ ⌊Real.log ((n : ℝ) + 2)⌋₊ := Nat.le_floor hqlog
      have hdL : d ≤ ⌊Real.log ((n : ℝ) + 2)⌋₊ := Nat.le_floor hdlog
      set l' := l + 1
      set u' := min u (n - 1)
      have hT1_eq : (∑ p ∈ T1, (χ p : ℝ) * powerTestVal n d p useMu t) =
          ∑ k ∈ Finset.range (Nat.log 2 n + 1),
            (-t) ^ k * ((∑ p ∈ layerX n q r d k useMu X ∩ Finset.Icc l' u', ε p : ℤ) : ℝ) := by
        have hstep1 : ∑ p ∈ T1, (χ p : ℝ) * powerTestVal n d p useMu t =
            ∑ p ∈ T1.filter (fun p => useMu = false ∨ Squarefree ((n - p) / d ^ 2)),
              (ε p : ℝ) * (-t) ^ ArithmeticFunction.cardFactors ((n - p) / d ^ 2) := by
          rw [← Finset.sum_filter_add_sum_filter_not T1
            (fun p => useMu = false ∨ Squarefree ((n - p) / d ^ 2))]
          have hzero : ∑ p ∈ T1.filter (fun p => ¬ (useMu = false ∨ Squarefree ((n - p) / d ^ 2))),
              (χ p : ℝ) * powerTestVal n d p useMu t = 0 := by
            apply Finset.sum_eq_zero
            intro p hp
            rw [powerTestVal_eq, if_neg (Finset.mem_filter.mp hp).2, mul_zero]
          rw [hzero, add_zero]
          apply Finset.sum_congr rfl
          intro p hp
          have hp1 := (Finset.mem_filter.mp hp).1
          have hcond := (Finset.mem_filter.mp hp).2
          rw [hχ1 p (Finset.mem_filter.mp hp1).2, powerTestVal_eq, if_pos hcond]
        rw [hstep1]
        have hmaps : ∀ p ∈ T1.filter (fun p => useMu = false ∨ Squarefree ((n - p) / d ^ 2)),
            ArithmeticFunction.cardFactors ((n - p) / d ^ 2) ∈ Finset.range (Nat.log 2 n + 1) := by
          intro p hp
          simp only [hT1_def, hT_def, Finset.mem_filter, Finset.mem_range] at hp ⊢
          have hlt : p < n := hp.1.1.2.2.2.1
          have hdvd : d ^ 2 ∣ n - p := hp.1.1.2.2.2.2.2
          have hd2pos : 0 < d ^ 2 := by positivity
          have hm1 : 1 ≤ (n - p) / d ^ 2 := by
            rcases hdvd with ⟨m, hm⟩
            rw [hm, Nat.mul_div_cancel_left m hd2pos]
            by_contra hm0
            have hm0' : m = 0 := by omega
            rw [hm0', mul_zero] at hm
            omega
          have hmn : (n - p) / d ^ 2 ≤ n := (Nat.div_le_self _ _).trans (Nat.sub_le n p)
          have := cardFactors_le_log2 hm1 hmn
          omega
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        apply Finset.sum_congr rfl
        intro k _
        rw [Int.cast_sum, Finset.mul_sum]
        have hset : (T1.filter (fun p => useMu = false ∨ Squarefree ((n - p) / d ^ 2))).filter
              (fun p => ArithmeticFunction.cardFactors ((n - p) / d ^ 2) = k) =
            layerX n q r d k useMu X ∩ Finset.Icc l' u' := by
          ext p
          simp only [hT1_def, hT_def, hX, layerX, Finset.mem_filter, Finset.mem_inter,
            Finset.mem_Icc, l', u', le_min_iff]
          constructor
          · rintro ⟨⟨⟨⟨hpE, h1, h2, h3, h4, h5⟩, hXcond⟩, hsq⟩, hcf⟩
            exact ⟨⟨⟨hpE, hXcond⟩, h3, h4, h5, hcf, hsq⟩, by omega, h2, by omega⟩
          · rintro ⟨⟨⟨hpE, hXcond⟩, h3, h4, h5, hcf, hsq⟩, hl1, hu1, hn1'⟩
            exact ⟨⟨⟨⟨hpE, by omega, hu1, h3, h4, h5⟩, hXcond⟩, hsq⟩, hcf⟩
        rw [hset]
        apply Finset.sum_congr rfl
        intro p hp
        have hcf : ArithmeticFunction.cardFactors ((n - p) / d ^ 2) = k :=
          (Finset.mem_filter.mp (Finset.mem_inter.mp hp).1).2.2.2.2.1
        rw [hcf, mul_comm]
      rw [hT1_eq]
      set Bstep : ℝ := 12 * (n : ℝ) ^ (1 / 8 : ℝ) + 2 * ((Nat.log 2 (n + 1) : ℝ) + 1)
      have hfactor_le : (if X.card = 0 then (0 : ℝ) else 1 + 10 * Real.log (X.card : ℝ)) ≤
          1 + 10 * Real.log ((n : ℝ) + 1) := by
        split_ifs with h0
        · have : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith only [hn1])
          linarith only [this]
        · have hXpos : 0 < X.card := Nat.pos_of_ne_zero h0
          have hXc : (X.card : ℝ) ≤ (n : ℝ) + 1 := by
            have := Finset.card_le_card hXr
            rw [Finset.card_range] at this
            exact_mod_cast this
          have h1 := Real.log_le_log (by exact_mod_cast hXpos) hXc
          linarith only [h1]
      have hlogn1 : Real.log ((n : ℝ) + 1) ≤ 2 * Real.log (n : ℝ) := by
        have hn256R : (256 : ℝ) ≤ n := by exact_mod_cast hn256
        have h1 : (n : ℝ) + 1 ≤ (n : ℝ) * (n : ℝ) := by nlinarith only [hn256R]
        calc Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) * (n : ℝ)) :=
              Real.log_le_log (by positivity) h1
          _ = 2 * Real.log (n : ℝ) := by rw [Real.log_mul hnpos.ne' hnpos.ne']; ring
      have hnatlog2 : (Nat.log 2 (n + 1) : ℝ) ≤ 2 * Real.log ((n : ℝ) + 1) := by
        have h1 : (2 : ℝ) ^ Nat.log 2 (n + 1) ≤ (n : ℝ) + 1 := by
          exact_mod_cast Nat.pow_log_le_self 2 (by omega)
        have h2 : Real.log ((2 : ℝ) ^ Nat.log 2 (n + 1)) ≤ Real.log ((n : ℝ) + 1) :=
          Real.log_le_log (by positivity) h1
        rw [Real.log_pow] at h2
        have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
        have hnl0 : (0 : ℝ) ≤ (Nat.log 2 (n + 1) : ℝ) := Nat.cast_nonneg _
        nlinarith only [h2, hl2, hnl0]
      have hnatlog2_n : (Nat.log 2 n : ℝ) ≤ 4 * Real.log (n : ℝ) := by
        have hmono : (Nat.log 2 n : ℝ) ≤ (Nat.log 2 (n + 1) : ℝ) := by
          exact_mod_cast Nat.log_mono_right (by omega)
        linarith only [hmono, hnatlog2, hlogn1]
      have hBstep_le : Bstep ≤ 22 * (n : ℝ) ^ (1 / 8 : ℝ) := by
        have hlog_le_n18 : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
          have hlc := hlog3 n hnN₃
          have h1 : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := by
            have : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlog1]
            nlinarith only [this, hlog1]
          linarith only [h1, hlc]
        have h1_le_n18 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
          have := round_assembly_two_le n hn256
          linarith only [this]
        dsimp only [Bstep]
        linarith only [hnatlog2, hlogn1, hlog_le_n18, h1_le_n18]
      have hterm_k : ∀ k ∈ Finset.range (Nat.log 2 n + 1),
          |(-t) ^ k * ((∑ p ∈ layerX n q r d k useMu X ∩ Finset.Icc l' u', ε p : ℤ) : ℝ)| ≤
            22 * (n : ℝ) ^ (1 / 8 : ℝ) * (21 * Real.log (n : ℝ)) := by
        intro k hk
        rw [Finset.mem_range] at hk
        rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg ht0]
        have hpow1 : t ^ k ≤ 1 := pow_le_one₀ ht0 ht1
        have hl_k := hbl_iter q r d k l' u' useMu hq hqL hr hd hdL (by omega)
        have hBpos : 0 ≤ Bstep := by positivity
        have hbound_k : |((∑ p ∈ layerX n q r d k useMu X ∩ Finset.Icc l' u', ε p : ℤ) : ℝ)| ≤
            22 * (n : ℝ) ^ (1 / 8 : ℝ) * (21 * Real.log (n : ℝ)) := by
          calc _ ≤ Bstep * (if X.card = 0 then 0 else 1 + 10 * Real.log (X.card : ℝ)) := hl_k
            _ ≤ Bstep * (1 + 10 * Real.log ((n : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_left hfactor_le hBpos
            _ ≤ (22 * (n : ℝ) ^ (1 / 8 : ℝ)) * (21 * Real.log (n : ℝ)) := by
                have hlogn1_nn : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith only [hn1])
                apply mul_le_mul hBstep_le (by linarith only [hlogn1, hlog1])
                  (by linarith only [hlogn1_nn]) (by positivity)
        calc t ^ k * |((∑ p ∈ layerX n q r d k useMu X ∩ Finset.Icc l' u', ε p : ℤ) : ℝ)|
            ≤ 1 * |((∑ p ∈ layerX n q r d k useMu X ∩ Finset.Icc l' u', ε p : ℤ) : ℝ)| :=
              mul_le_mul_of_nonneg_right hpow1 (abs_nonneg _)
          _ = |((∑ p ∈ layerX n q r d k useMu X ∩ Finset.Icc l' u', ε p : ℤ) : ℝ)| := one_mul _
          _ ≤ 22 * (n : ℝ) ^ (1 / 8 : ℝ) * (21 * Real.log (n : ℝ)) := hbound_k
      have hcard_k : ((Finset.range (Nat.log 2 n + 1)).card : ℝ) ≤ 5 * Real.log (n : ℝ) := by
        rw [Finset.card_range]
        push_cast
        linarith
      have hprod_le : (5 * Real.log (n : ℝ)) * (22 * (n : ℝ) ^ (1 / 8 : ℝ) * (21 * Real.log (n : ℝ)))
          ≤ 2310 * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) := by
        have hlc := hlog3 n hnN₃
        have hL_le_log : (Real.log (n : ℝ)) ^ (1 / 8 : ℝ) ≤ Real.log (n : ℝ) := by
          calc (Real.log (n : ℝ)) ^ (1 / 8 : ℝ) ≤ (Real.log (n : ℝ)) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hlog1 (by norm_num)
            _ = Real.log (n : ℝ) := Real.rpow_one _
        have hsq_le : (Real.log (n : ℝ)) ^ 2 * (Real.log (n : ℝ)) ^ (1 / 8 : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
          calc (Real.log (n : ℝ)) ^ 2 * (Real.log (n : ℝ)) ^ (1 / 8 : ℝ)
              ≤ (Real.log (n : ℝ)) ^ 2 * Real.log (n : ℝ) :=
                mul_le_mul_of_nonneg_left hL_le_log (by positivity)
            _ = (Real.log (n : ℝ)) ^ 3 := by ring
            _ ≤ (n : ℝ) ^ (1 / 8 : ℝ) := hlc
        have hsplit : (n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_add hnpos]
          norm_num
        rw [le_div_iff₀ hLpos]
        have hleft : (5 * Real.log (n : ℝ)) * (22 * (n : ℝ) ^ (1 / 8 : ℝ) * (21 * Real.log (n : ℝ))) *
              (Real.log (n : ℝ)) ^ (1 / 8 : ℝ) =
            2310 * (n : ℝ) ^ (1 / 8 : ℝ) * ((Real.log (n : ℝ)) ^ 2 * (Real.log (n : ℝ)) ^ (1 / 8 : ℝ)) := by
          ring
        rw [hleft, ← hsplit]
        have := mul_le_mul_of_nonneg_left hsq_le (show 0 ≤ 2310 * (n : ℝ) ^ (1 / 8 : ℝ) by positivity)
        linarith
      calc |∑ k ∈ Finset.range (Nat.log 2 n + 1),
              (-t) ^ k * ((∑ p ∈ layerX n q r d k useMu X ∩ Finset.Icc l' u', ε p : ℤ) : ℝ)|
          ≤ ∑ k ∈ Finset.range (Nat.log 2 n + 1),
              |(-t) ^ k * ((∑ p ∈ layerX n q r d k useMu X ∩ Finset.Icc l' u', ε p : ℤ) : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.range (Nat.log 2 n + 1),
              (22 * (n : ℝ) ^ (1 / 8 : ℝ) * (21 * Real.log (n : ℝ))) :=
            Finset.sum_le_sum hterm_k
        _ = ((Finset.range (Nat.log 2 n + 1)).card : ℝ) *
              (22 * (n : ℝ) ^ (1 / 8 : ℝ) * (21 * Real.log (n : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (5 * Real.log (n : ℝ)) * (22 * (n : ℝ) ^ (1 / 8 : ℝ) * (21 * Real.log (n : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_k (by positivity)
        _ ≤ 2310 * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) := hprod_le
    -- Combine Part 1 + Part 2 + Part 3
    have hcomb : |∑ p ∈ T1, (χ p : ℝ) * powerTestVal n d p useMu t +
        (∑ p ∈ T2, (χ p : ℝ) * powerTestVal n d p useMu t +
         ∑ p ∈ T3, (χ p : ℝ) * powerTestVal n d p useMu t)| ≤
        Cfin * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) := by
      have htri : |∑ p ∈ T1, (χ p : ℝ) * powerTestVal n d p useMu t +
          (∑ p ∈ T2, (χ p : ℝ) * powerTestVal n d p useMu t +
           ∑ p ∈ T3, (χ p : ℝ) * powerTestVal n d p useMu t)| ≤
          |∑ p ∈ T1, (χ p : ℝ) * powerTestVal n d p useMu t| +
          |∑ p ∈ T2, (χ p : ℝ) * powerTestVal n d p useMu t| +
          |∑ p ∈ T3, (χ p : ℝ) * powerTestVal n d p useMu t| := by
        have h1 := abs_add_le (∑ p ∈ T1, (χ p : ℝ) * powerTestVal n d p useMu t)
          (∑ p ∈ T2, (χ p : ℝ) * powerTestVal n d p useMu t +
           ∑ p ∈ T3, (χ p : ℝ) * powerTestVal n d p useMu t)
        have h2 := abs_add_le (∑ p ∈ T2, (χ p : ℝ) * powerTestVal n d p useMu t)
          (∑ p ∈ T3, (χ p : ℝ) * powerTestVal n d p useMu t)
        linarith
      have hle : Ccore + 2311 ≤ Cfin := le_max_right _ _
      have hs0 : 0 ≤ (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_right hle hs0
      have e : (Ccore + 2311) * ((n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)) =
          Ccore * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) +
          2310 * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) +
          (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) := by ring
      have e' : Cfin * ((n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)) =
          Cfin * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) := by ring
      linarith
    exact hcomb

end Conjectures.Goldbach.RedTeamALiouvilleFamilyShadow_aux

theorem Conjectures.Goldbach.RedTeamALiouvilleFamilyShadow : (
by
  classical
  exact
    let prog := fun (l u q r : ℕ) => (Finset.Icc l u).filter (fun p => p % q = r)
    let powerTest := fun (n d p : ℕ) (useMu : Bool) (t : ℝ) =>
      let m := (n-p)/d^2
      if useMu then (ArithmeticFunction.moebius m : ℝ) * t ^ ArithmeticFunction.cardFactors m
      else (-t) ^ ArithmeticFunction.cardFactors m
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ N₀, Even n →
      ∀ E : Finset ℕ, E ⊆ Finset.range (n+1) →
        ∃ U : Finset ℕ, U ⊆ E ∧ (∀ p ∈ U, n-p ∉ U) ∧
          (∀ l u q r : ℕ, l ≤ u → u ≤ n → 0 < q → r < q →
            let err := |2 * ((U ∩ prog l u q r).card:ℝ) - ((E ∩ prog l u q r).card:ℝ)|
            err ≤ C*(n:ℝ)^(1/4:ℝ) ∧
              ((∀ p ∈ E, Nat.Prime p) →
                err ≤ C*(n:ℝ)^(1/4:ℝ)/(Real.log n)^(1/8:ℝ))) ∧
          ((∀ p ∈ E, Nat.Prime p) →
            ∀ l u q d r : ℕ, l ≤ u → u ≤ n → 0 < q → 0 < d →
              (q:ℝ) ≤ Real.log ((n:ℝ)+2) → (d:ℝ) ≤ Real.log ((n:ℝ)+2) → r < q →
              ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ useMu : Bool,
                let T := E.filter (fun p => l < p ∧ p ≤ u ∧ p < n ∧ p % q = r ∧ d^2 ∣ n-p)
                |∑ p ∈ T, (2*(if p ∈ U then (1:ℝ) else 0)-1)*powerTest n d p useMu t|
                  ≤ C*(n:ℝ)^(1/4:ℝ)/(Real.log n)^(1/8:ℝ))
) := by
  classical
  obtain ⟨Cg, hCg, Ng, hgen⟩ := Conjectures.Goldbach.RedTeamAGeometryProgressionShadow_aux.result
  obtain ⟨Cp, hCp, Np, hNp4, hprime⟩ :=
    Conjectures.Goldbach.RedTeamALiouvilleFamilyShadow_aux.main_prime_case
  refine ⟨max Cg Cp, lt_of_lt_of_le hCg (le_max_left _ _), max (max Ng Np) 4, le_max_right _ _, ?_⟩
  intro n hn heven E hE
  have hn4 : 4 ≤ n := le_trans (le_max_right _ _) hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog1 : 1 ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le hnpos]
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn4
    linarith [Real.exp_one_lt_three]
  have hLge1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ (1 / 8 : ℝ) :=
    Real.one_le_rpow hlog1 (by norm_num)
  by_cases hEp : ∀ p ∈ E, Nat.Prime p
  · have hnNp : Np ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    obtain ⟨U, hUE, hUref, hUprog, hUliou⟩ := hprime n hnNp heven E hE hEp
    refine ⟨U, hUE, hUref, ?_, ?_⟩
    · intro l u q r hlu hun hq hr
      have h1 := hUprog l u q r hlu hun hq hr
      have h2 : Cp * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) ≤
          max Cg Cp * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      have h3 : max Cg Cp * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) ≤
          max Cg Cp * (n : ℝ) ^ (1 / 4 : ℝ) :=
        div_le_self (by positivity) hLge1
      exact ⟨(h1.trans h2).trans h3, fun _ => h1.trans h2⟩
    · intro _ l u q d r hlu hun hq hd hqlog hdlog hr t ht0 ht1 useMu
      have h1 := hUliou l u q d r hlu hun hq hd hqlog hdlog hr t ht0 ht1 useMu
      have h2 : Cp * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) ≤
          max Cg Cp * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      exact h1.trans h2
  · have hnNg : Ng ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    obtain ⟨U, hUE, hUref, hUprog⟩ := hgen n hnNg heven E hE
    refine ⟨U, hUE, hUref, ?_, fun h => absurd h hEp⟩
    intro l u q r hlu hun hq hr
    obtain ⟨h1, _⟩ := hUprog l u q r hlu hun hq hr
    have h2 : Cg * (n : ℝ) ^ (1 / 4 : ℝ) ≤ max Cg Cp * (n : ℝ) ^ (1 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    exact ⟨h1.trans h2, fun h => absurd h hEp⟩
