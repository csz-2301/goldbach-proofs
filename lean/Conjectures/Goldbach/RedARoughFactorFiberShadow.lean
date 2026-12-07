import Mathlib
import Conjectures.Goldbach.RedTeamALiouvilleFamilyShadow
import Conjectures.Goldbach.RoughFifthBridge

namespace Conjectures.Goldbach.RedARoughFactorFiberShadow_aux

open Conjectures.Goldbach.RedTeamAGeometryProgressionShadow_aux
open Conjectures.Goldbach.RedTeamALiouvilleFamilyShadow_aux

/-! ## Group 1: fibre classes and the fibre block family -/

/-- Fibre class of V: residue a mod q, rough reflected part with Omega = j, minFac in the
    dyadic cell [i 2^m, (i+1) 2^m). -/
def fibX (n q a j m i : ℕ) (V : Finset ℕ) : Finset ℕ :=
  V.filter (fun p => p % q = a ∧ n < 3 * p ∧ 3 * p < 2 * n ∧ n < (n - p).minFac ^ 5 ∧
    Squarefree (n - p) ∧ ArithmeticFunction.cardFactors (n - p) = j ∧
    (n - p).minFac / 2 ^ m = i)

theorem fibX_disjoint (n q j m : ℕ) (V : Finset ℕ) :
    Set.PairwiseDisjoint (↑(Finset.range q ×ˢ Finset.range (n + 2)) : Set (ℕ × ℕ))
      (fun ai => fibX n q ai.1 j m ai.2 V) := by
  intro ai1 _ ai2 _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  simp only [fibX, Finset.mem_filter] at hp1 hp2
  apply hne
  ext
  · exact hp1.2.1.symm.trans hp2.2.1
  · exact hp1.2.2.2.2.2.2.2.symm.trans hp2.2.2.2.2.2.2.2

theorem sum_card_fibX_le (n q j m : ℕ) (V : Finset ℕ) :
    ∑ ai ∈ Finset.range q ×ˢ Finset.range (n + 2), (fibX n q ai.1 j m ai.2 V).card ≤ V.card := by
  rw [← Finset.card_biUnion (fibX_disjoint n q j m V)]
  apply Finset.card_le_card
  intro p hp
  rw [Finset.mem_biUnion] at hp
  obtain ⟨ai, _, hp'⟩ := hp
  exact (Finset.mem_filter.mp hp').1

/-- Fibre blocks at block level e: indices (q, (j, m)) outside, (a, i) inside. -/
noncomputable def FfibLvl (n : ℕ) (X : Finset ℕ) (e : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 ⌊Real.log ((n : ℝ) + 2)⌋₊ ×ˢ
      (Finset.range 5 ×ˢ Finset.range (Nat.log 2 (n + 1) + 1))).biUnion fun t =>
    (Finset.range t.1 ×ˢ Finset.range (n + 2)).biUnion fun ai =>
      (Finset.range ((fibX n t.1 ai.1 t.2.1 t.2.2 ai.2 X).card / 2 ^ e)).image
        (fun b => blk (fibX n t.1 ai.1 t.2.1 t.2.2 ai.2 X) e b)

theorem FfibLvl_spec (hD : DyadicProp) (n : ℕ) (X : Finset ℕ) (e : ℕ) (S : Finset ℕ)
    (hS : S ∈ FfibLvl n X e) : S ⊆ X ∧ S.card = 2 ^ e := by
  unfold FfibLvl at hS
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range] at hS
  obtain ⟨t, _, ai, _, b, hb, rfl⟩ := hS
  have hfull : (b + 1) * 2 ^ e ≤ (fibX n t.1 ai.1 t.2.1 t.2.2 ai.2 X).card := by
    have h1 : b + 1 ≤ (fibX n t.1 ai.1 t.2.1 t.2.2 ai.2 X).card / 2 ^ e := hb
    calc (b + 1) * 2 ^ e ≤ ((fibX n t.1 ai.1 t.2.1 t.2.2 ai.2 X).card / 2 ^ e) * 2 ^ e :=
          Nat.mul_le_mul_right _ h1
      _ ≤ (fibX n t.1 ai.1 t.2.1 t.2.2 ai.2 X).card := Nat.div_mul_le_self _ _
  refine ⟨?_, hD.1 _ e b hfull⟩
  unfold blk fibX
  exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)

theorem FfibLvl_card_le (n : ℕ) (X : Finset ℕ) (e : ℕ) :
    ((FfibLvl n X e).card : ℝ) ≤
      5 * ((⌊Real.log ((n : ℝ) + 2)⌋₊ : ℕ) : ℝ) * ((Nat.log 2 (n + 1) : ℝ) + 1) *
        (X.card : ℝ) / (2 : ℝ) ^ e := by
  set L := ⌊Real.log ((n : ℝ) + 2)⌋₊
  set M := Nat.log 2 (n + 1)
  have h1 : (FfibLvl n X e).card ≤
      ∑ t ∈ Finset.Icc 1 L ×ˢ (Finset.range 5 ×ˢ Finset.range (M + 1)),
        ∑ ai ∈ Finset.range t.1 ×ˢ Finset.range (n + 2),
          (fibX n t.1 ai.1 t.2.1 t.2.2 ai.2 X).card / 2 ^ e := by
    unfold FfibLvl
    calc _ ≤ ∑ t ∈ Finset.Icc 1 L ×ˢ (Finset.range 5 ×ˢ Finset.range (M + 1)),
            ((Finset.range t.1 ×ˢ Finset.range (n + 2)).biUnion fun ai =>
              (Finset.range ((fibX n t.1 ai.1 t.2.1 t.2.2 ai.2 X).card / 2 ^ e)).image
                (fun b => blk (fibX n t.1 ai.1 t.2.1 t.2.2 ai.2 X) e b)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ t ∈ Finset.Icc 1 L ×ˢ (Finset.range 5 ×ˢ Finset.range (M + 1)),
            ∑ ai ∈ Finset.range t.1 ×ˢ Finset.range (n + 2),
              ((Finset.range ((fibX n t.1 ai.1 t.2.1 t.2.2 ai.2 X).card / 2 ^ e)).image
                (fun b => blk (fibX n t.1 ai.1 t.2.1 t.2.2 ai.2 X) e b)).card :=
          Finset.sum_le_sum fun t _ => Finset.card_biUnion_le
      _ ≤ ∑ t ∈ Finset.Icc 1 L ×ˢ (Finset.range 5 ×ˢ Finset.range (M + 1)),
            ∑ ai ∈ Finset.range t.1 ×ˢ Finset.range (n + 2),
              (fibX n t.1 ai.1 t.2.1 t.2.2 ai.2 X).card / 2 ^ e := by
          apply Finset.sum_le_sum; intro t _
          apply Finset.sum_le_sum; intro ai _
          exact Finset.card_image_le.trans (by rw [Finset.card_range])
  have hinner : ∀ t : ℕ × ℕ × ℕ,
      ((∑ ai ∈ Finset.range t.1 ×ˢ Finset.range (n + 2),
        (fibX n t.1 ai.1 t.2.1 t.2.2 ai.2 X).card / 2 ^ e : ℕ) : ℝ)
        ≤ (X.card : ℝ) / (2 : ℝ) ^ e := by
    intro t
    have hpow : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
    rw [Nat.cast_sum]
    calc ∑ ai ∈ Finset.range t.1 ×ˢ Finset.range (n + 2),
            (((fibX n t.1 ai.1 t.2.1 t.2.2 ai.2 X).card / 2 ^ e : ℕ) : ℝ)
        ≤ ∑ ai ∈ Finset.range t.1 ×ˢ Finset.range (n + 2),
            ((fibX n t.1 ai.1 t.2.1 t.2.2 ai.2 X).card : ℝ) / (2 : ℝ) ^ e := by
          apply Finset.sum_le_sum; intro ai _
          rw [le_div_iff₀ hpow]
          exact_mod_cast Nat.div_mul_le_self _ (2 ^ e)
      _ = (∑ ai ∈ Finset.range t.1 ×ˢ Finset.range (n + 2),
            ((fibX n t.1 ai.1 t.2.1 t.2.2 ai.2 X).card : ℝ)) / (2 : ℝ) ^ e := by
          rw [Finset.sum_div]
      _ ≤ (X.card : ℝ) / (2 : ℝ) ^ e := by
          apply div_le_div_of_nonneg_right _ hpow.le
          exact_mod_cast sum_card_fibX_le n t.1 t.2.1 t.2.2 X
  have h1R : ((FfibLvl n X e).card : ℝ) ≤
      ∑ t ∈ Finset.Icc 1 L ×ˢ (Finset.range 5 ×ˢ Finset.range (M + 1)),
        ((∑ ai ∈ Finset.range t.1 ×ˢ Finset.range (n + 2),
          (fibX n t.1 ai.1 t.2.1 t.2.2 ai.2 X).card / 2 ^ e : ℕ) : ℝ) := by
    have := Nat.cast_le (α := ℝ).mpr h1
    simpa only [Nat.cast_sum] using this
  have hcard_prod : ((Finset.Icc 1 L ×ˢ (Finset.range 5 ×ˢ Finset.range (M + 1))).card : ℝ)
      = 5 * (L : ℝ) * ((M : ℝ) + 1) := by
    simp only [Finset.card_product, Nat.card_Icc, Finset.card_range]
    have hL : L + 1 - 1 = L := by omega
    rw [hL]
    push_cast
    ring
  calc ((FfibLvl n X e).card : ℝ)
      ≤ ∑ t ∈ Finset.Icc 1 L ×ˢ (Finset.range 5 ×ˢ Finset.range (M + 1)),
          ((X.card : ℝ) / (2 : ℝ) ^ e) := h1R.trans (Finset.sum_le_sum fun t _ => hinner t)
    _ = ((Finset.Icc 1 L ×ˢ (Finset.range 5 ×ˢ Finset.range (M + 1))).card : ℝ) *
          ((X.card : ℝ) / (2 : ℝ) ^ e) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = 5 * (L : ℝ) * ((M : ℝ) + 1) * (X.card : ℝ) / (2 : ℝ) ^ e := by rw [hcard_prod]; ring

/-- Union of all fibre blocks with 2^e >= n^(1/8). -/
noncomputable def Ffib (n : ℕ) (X : Finset ℕ) : Finset (Finset ℕ) :=
  ((Finset.range (n + 2)).filter (fun e => (n : ℝ) ^ (1 / 8 : ℝ) ≤ (2 : ℝ) ^ e)).biUnion
    (fun e => FfibLvl n X e)

theorem mem_Ffib_of_fib (n : ℕ) (X : Finset ℕ) (hXr : X ⊆ Finset.range (n + 1))
    (q a j m i e b : ℕ) (hq1 : 1 ≤ q) (hqL : q ≤ ⌊Real.log ((n : ℝ) + 2)⌋₊) (ha : a < q)
    (hj : j ≤ 4) (hm : m ≤ Nat.log 2 (n + 1)) (hi : i ≤ n)
    (hae : (n : ℝ) ^ (1 / 8 : ℝ) ≤ (2 : ℝ) ^ e)
    (hfull : (b + 1) * 2 ^ e ≤ (fibX n q a j m i X).card) :
    blk (fibX n q a j m i X) e b ∈ Ffib n X := by
  unfold Ffib
  rw [Finset.mem_biUnion]
  have hZc : (fibX n q a j m i X).card ≤ n + 1 := by
    have h1 : (fibX n q a j m i X).card ≤ X.card := Finset.card_filter_le _ _
    have h2 : X.card ≤ n + 1 := by
      have := Finset.card_le_card hXr
      rwa [Finset.card_range] at this
    omega
  have he_lt : e < n + 2 := by
    have h1 : 2 ^ e ≤ (b + 1) * 2 ^ e := Nat.le_mul_of_pos_left _ (by omega)
    have h2 : e < 2 ^ e := Nat.lt_two_pow_self
    omega
  refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr he_lt, hae⟩, ?_⟩
  unfold FfibLvl
  simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_Icc, Finset.mem_range,
    Finset.mem_image]
  refine ⟨⟨q, j, m⟩, ⟨⟨hq1, hqL⟩, (show j < 5 by omega), (show m < Nat.log 2 (n + 1) + 1 by omega)⟩,
    ⟨a, i⟩, ⟨ha, (show i < n + 2 by omega)⟩, b, ?_, rfl⟩
  have hpos : 0 < 2 ^ e := by positivity
  have h1 : b + 1 ≤ (fibX n q a j m i X).card / 2 ^ e :=
    (Nat.le_div_iff_mul_le hpos).mpr hfull
  exact Nat.lt_of_succ_le h1

/-! ## Group 2: cost of the fibre family and of the combined extra family -/

theorem natlog2_succ_le (n : ℕ) (hn : 256 ≤ n) :
    (Nat.log 2 (n + 1) : ℝ) + 1 ≤ 3 * Real.log ((n : ℝ) + 2) := by
  have hnR : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (2 : ℝ) ^ Nat.log 2 (n + 1) ≤ (n : ℝ) + 1 := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have h2 : Real.log ((2 : ℝ) ^ Nat.log 2 (n + 1)) ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_pow] at h2
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hnl0 : (0 : ℝ) ≤ (Nat.log 2 (n + 1) : ℝ) := Nat.cast_nonneg _
  have hlog1 : 1 ≤ Real.log ((n : ℝ) + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_three]
  nlinarith only [h2, hl2, hnl0, hlog1]

theorem Ffib_cost_le (K : ℝ) (hK : 0 < K) (hD : DyadicProp) (n : ℕ) (hn : 256 ≤ n)
    (hbud : 4 * (15 * K) * (Real.log ((n : ℝ) + 2)) ^ 2 * Real.log (n : ℝ)
      ≤ (1 / 10 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ))
    (X : Finset ℕ) (hXr : X ⊆ Finset.range (n + 1)) :
    ∑ S ∈ Ffib n X, gcost K (1 / Real.sqrt (S.card : ℝ)) ≤ (X.card : ℝ) / 20 := by
  have hcardX : X.card ≤ n + 1 := by
    have := Finset.card_le_card hXr
    rwa [Finset.card_range] at this
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hterm : ∀ e ∈ (Finset.range (n + 2)).filter (fun e => (n : ℝ) ^ (1 / 8 : ℝ) ≤ (2 : ℝ) ^ e),
      ∀ S ∈ FfibLvl n X e, gcost K (1 / Real.sqrt (S.card : ℝ)) ≤ K * Real.log (n : ℝ) := by
    intro e _ S hS
    obtain ⟨hSX, hScard⟩ := FfibLvl_spec hD n X e S hS
    have hSpos : 1 ≤ S.card := by rw [hScard]; exact Nat.one_le_two_pow
    have hS1 : (1 : ℝ) ≤ Real.sqrt (S.card : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      exact_mod_cast hSpos
    have hlt2 : ¬ (2 : ℝ) ≤ 1 / Real.sqrt (S.card : ℝ) := by
      have : 1 / Real.sqrt (S.card : ℝ) ≤ 1 := div_le_one_of_le₀ hS1 (by positivity)
      linarith
    unfold gcost
    rw [ite_eq_right hlt2, one_div_one_div]
    apply mul_le_mul_of_nonneg_left _ hK.le
    apply Real.log_le_log (by positivity)
    have hSlen : (S.card : ℝ) ≤ (n : ℝ) + 1 := by
      exact_mod_cast (Finset.card_le_card hSX).trans hcardX
    have hn256R : (256 : ℝ) ≤ n := by exact_mod_cast hn
    have hsq : Real.sqrt (S.card : ℝ) ≤ (n : ℝ) - 2 := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    linarith
  have hnonneg : ∀ S ∈ Ffib n X, 0 ≤ gcost K (1 / Real.sqrt (S.card : ℝ)) := by
    intro S hS
    unfold Ffib at hS
    rw [Finset.mem_biUnion] at hS
    obtain ⟨e, _, hSe⟩ := hS
    obtain ⟨_, hScard⟩ := FfibLvl_spec hD n X e S hSe
    apply gcost_nonneg hK.le
    rw [hScard]
    positivity
  have hL_le : ((⌊Real.log ((n : ℝ) + 2)⌋₊ : ℕ) : ℝ) ≤ Real.log ((n : ℝ) + 2) :=
    Nat.floor_le (Real.log_nonneg (by linarith))
  have hM := natlog2_succ_le n hn
  have hlog2 : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hM0 : (0 : ℝ) ≤ (Nat.log 2 (n + 1) : ℝ) + 1 := by positivity
  have hLM : 5 * ((⌊Real.log ((n : ℝ) + 2)⌋₊ : ℕ) : ℝ) * ((Nat.log 2 (n + 1) : ℝ) + 1)
      ≤ 15 * (Real.log ((n : ℝ) + 2)) ^ 2 := by
    have hL0 : (0 : ℝ) ≤ ((⌊Real.log ((n : ℝ) + 2)⌋₊ : ℕ) : ℝ) := Nat.cast_nonneg _
    have := mul_le_mul hL_le hM hM0 hlog2
    nlinarith
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have ha0 : (0 : ℝ) < (n : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hnpos _
  calc ∑ S ∈ Ffib n X, gcost K (1 / Real.sqrt (S.card : ℝ))
      ≤ ∑ e ∈ (Finset.range (n + 2)).filter (fun e => (n : ℝ) ^ (1 / 8 : ℝ) ≤ (2 : ℝ) ^ e),
          ∑ S ∈ FfibLvl n X e, gcost K (1 / Real.sqrt (S.card : ℝ)) := by
        unfold Ffib
        exact sum_biUnion_le_nonneg _ _ _ (fun e he S hS => by
          apply hnonneg S
          unfold Ffib
          exact Finset.mem_biUnion.mpr ⟨e, he, hS⟩)
    _ ≤ ∑ e ∈ (Finset.range (n + 2)).filter (fun e => (n : ℝ) ^ (1 / 8 : ℝ) ≤ (2 : ℝ) ^ e),
          ((FfibLvl n X e).card : ℝ) * (K * Real.log (n : ℝ)) := by
        apply Finset.sum_le_sum
        intro e he
        calc ∑ S ∈ FfibLvl n X e, gcost K (1 / Real.sqrt (S.card : ℝ))
            ≤ ∑ _S ∈ FfibLvl n X e, (K * Real.log (n : ℝ)) :=
              Finset.sum_le_sum fun S hS => hterm e he S hS
          _ = ((FfibLvl n X e).card : ℝ) * (K * Real.log (n : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ e ∈ (Finset.range (n + 2)).filter (fun e => (n : ℝ) ^ (1 / 8 : ℝ) ≤ (2 : ℝ) ^ e),
          (15 * (Real.log ((n : ℝ) + 2)) ^ 2 * (X.card : ℝ) / (2 : ℝ) ^ e) *
            (K * Real.log (n : ℝ)) := by
        apply Finset.sum_le_sum
        intro e _
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        calc ((FfibLvl n X e).card : ℝ)
            ≤ 5 * ((⌊Real.log ((n : ℝ) + 2)⌋₊ : ℕ) : ℝ) * ((Nat.log 2 (n + 1) : ℝ) + 1) *
                (X.card : ℝ) / (2 : ℝ) ^ e := FfibLvl_card_le n X e
          _ ≤ 15 * (Real.log ((n : ℝ) + 2)) ^ 2 * (X.card : ℝ) / (2 : ℝ) ^ e := by
              apply div_le_div_of_nonneg_right _ (by positivity)
              exact mul_le_mul_of_nonneg_right hLM (Nat.cast_nonneg _)
    _ = (15 * K * (Real.log ((n : ℝ) + 2)) ^ 2 * Real.log (n : ℝ) * (X.card : ℝ)) *
          ∑ e ∈ (Finset.range (n + 2)).filter (fun e => (n : ℝ) ^ (1 / 8 : ℝ) ≤ (2 : ℝ) ^ e),
            (1 : ℝ) / (2 : ℝ) ^ e := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _
        ring
    _ ≤ (15 * K * (Real.log ((n : ℝ) + 2)) ^ 2 * Real.log (n : ℝ) * (X.card : ℝ)) *
          (2 / (n : ℝ) ^ (1 / 8 : ℝ)) := by
        apply mul_le_mul_of_nonneg_left (geom_inv_two_pow_tail ha0 (n + 2)) (by positivity)
    _ = (30 * K * (Real.log ((n : ℝ) + 2)) ^ 2 * Real.log (n : ℝ) / (n : ℝ) ^ (1 / 8 : ℝ)) *
          (X.card : ℝ) := by ring
    _ ≤ (1 / 20 : ℝ) * (X.card : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        rw [div_le_iff₀ ha0]
        linarith
    _ = (X.card : ℝ) / 20 := by ring

theorem FextFib_spec (hD : DyadicProp) (n : ℕ) (X : Finset ℕ) :
    ∀ S ∈ Fext n X ∪ Ffib n X, S ⊆ X ∧ S.Nonempty := by
  intro S hS
  rcases Finset.mem_union.mp hS with h | h
  · unfold Fext at h
    rw [Finset.mem_biUnion] at h
    obtain ⟨e, _, hSe⟩ := h
    obtain ⟨hsub, hcard⟩ := FextLvl_spec hD n X e S hSe
    exact ⟨hsub, Finset.card_pos.mp (by rw [hcard]; positivity)⟩
  · unfold Ffib at h
    rw [Finset.mem_biUnion] at h
    obtain ⟨e, _, hSe⟩ := h
    obtain ⟨hsub, hcard⟩ := FfibLvl_spec hD n X e S hSe
    exact ⟨hsub, Finset.card_pos.mp (by rw [hcard]; positivity)⟩

theorem FextFib_cost_le (K : ℝ) (hK : 0 < K) (hD : DyadicProp) (n : ℕ) (hn : 256 ≤ n)
    (hbud2 : 4 * (2 * K) * (Real.log ((n : ℝ) + 2)) ^ 2 * Real.log (n : ℝ)
      ≤ (1 / 10 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ))
    (hbud15 : 4 * (15 * K) * (Real.log ((n : ℝ) + 2)) ^ 2 * Real.log (n : ℝ)
      ≤ (1 / 10 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ))
    (X : Finset ℕ) (hXr : X ⊆ Finset.range (n + 1)) :
    ∑ S ∈ Fext n X ∪ Ffib n X, gcost K (1 / Real.sqrt (S.card : ℝ)) ≤ (X.card : ℝ) / 10 := by
  have hext2 := Fext_cost_le (2 * K) (by positivity) hD n hn hbud2 X hXr
  have hext : ∑ S ∈ Fext n X, gcost K (1 / Real.sqrt (S.card : ℝ)) ≤ (X.card : ℝ) / 20 := by
    have h2 : ∑ S ∈ Fext n X, gcost (2 * K) (1 / Real.sqrt (S.card : ℝ)) =
        2 * ∑ S ∈ Fext n X, gcost K (1 / Real.sqrt (S.card : ℝ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun S _ => gcost_two_mul K _
    linarith
  have hfib := Ffib_cost_le K hK hD n hn hbud15 X hXr
  have hnn : ∀ S ∈ Fext n X ∪ Ffib n X, 0 ≤ gcost K (1 / Real.sqrt (S.card : ℝ)) := by
    intro S hS
    obtain ⟨_, hne⟩ := FextFib_spec hD n X S hS
    exact gcost_nonneg hK.le (by
      have : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
      positivity)
  have hinter : 0 ≤ ∑ S ∈ Fext n X ∩ Ffib n X, gcost K (1 / Real.sqrt (S.card : ℝ)) :=
    Finset.sum_nonneg fun S hS => hnn S (Finset.mem_union_left _ (Finset.mem_inter.mp hS).1)
  have h := Finset.sum_union_inter (s₁ := Fext n X) (s₂ := Ffib n X)
    (f := fun S => gcost K (1 / Real.sqrt (S.card : ℝ)))
  linarith

/-! ## Group 3: single round with an arbitrary extra family (generalised round_assembly_main_ext) -/

theorem round_assembly_main_gen {K : ℝ} (hK : 0 < K) (hE : EntropyProp K) (hD : DyadicProp)
    (hW : CountProp) :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ (n : ℕ) (X Y : Finset ℕ) (ε₀ : ℝ) (Fe : Finset (Finset ℕ)), 256 ≤ n → Y ⊆ X →
        X ⊆ Finset.range (n + 1) → 0 < ε₀ → ε₀ ≤ 1 →
        (∀ (q r : ℕ) (S : Finset ℕ), 0 < q → S ⊆ X → (∀ k ∈ S, k % q = r) →
            (n : ℝ) ^ (1 / 8 : ℝ) ≤ (S.card : ℝ) → (q : ℝ) * (S.card : ℝ) ≤ 2 * ε₀ * n) →
        (∀ S ∈ Fe, S ⊆ X ∧ S.Nonempty) →
        ∑ S ∈ Fe, gcost K (1 / Real.sqrt (S.card : ℝ)) ≤ (X.card : ℝ) / 10 →
        ∃ ψ : ℕ → ℤ, (∀ k, ψ k = 0 ∨ ψ k = 1 ∨ ψ k = -1) ∧ (∀ k, ψ k ≠ 0 → k ∈ X) ∧
          X.card ≤ 10 * (X.filter (fun k => ψ k ≠ 0)).card ∧
          (∀ l h q r : ℕ, 0 < q →
            |((∑ k ∈ X ∩ prog l h q r, ψ k : ℤ) : ℝ)| ≤ C₂ * ((n : ℝ) ^ (1 / 8 : ℝ)
              + Real.sqrt (((n : ℝ) ^ (1 / 8 : ℝ)) ^ 3 * (ε₀ ^ (1 / 8 : ℝ)) ^ 2
                * (X.card : ℝ) ^ (1 / 8 : ℝ))) ∧
            |((∑ k ∈ Y ∩ prog l h q r, ψ k : ℤ) : ℝ)| ≤ C₂ * ((n : ℝ) ^ (1 / 8 : ℝ)
              + Real.sqrt (((n : ℝ) ^ (1 / 8 : ℝ)) ^ 3 * (ε₀ ^ (1 / 8 : ℝ)) ^ 2
                * (X.card : ℝ) ^ (1 / 8 : ℝ)))) ∧
          (∀ S ∈ Fe, |((∑ k ∈ S, ψ k : ℤ) : ℝ)| ≤ 1) := by
  classical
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
  refine ⟨12 + 50 * cerr * Real.sqrt T₀, by positivity, ?_⟩
  intro n X Y ε₀ Fe hn256 hYX hXr hε0 hε1 hocc hFe_spec hcost_ext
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
  let Fcomb : Finset (Finset ℕ) := Fprog ∪ Fe
  let Dcomb : Finset ℕ → ℝ := fun S =>
    if S ∈ Fe then (if S ∈ Fprog then min (Dprog S) 1 else 1) else Dprog S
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
    · simp only [hE', hS, ↓reduceIte] at h1
      exact h1.trans (min_le_left _ _)
    · simp only [hE', ↓reduceIte] at h1
      exact h1
  have hψ_ext : ∀ S ∈ Fe, |((∑ k ∈ S, ψ k : ℤ) : ℝ)| ≤ 1 := by
    intro S hS
    have h1 := hψ4 S (Finset.mem_union_right _ hS)
    dsimp only [Dcomb] at h1
    simp only [hS, ↓reduceIte] at h1
    split_ifs at h1
    · exact h1.trans (min_le_right _ _)
    · exact h1
  refine ⟨ψ, hψ1, hψ2, hψ3, ?_, hψ_ext⟩
  have hwin : ∀ V : Finset ℕ, V ⊆ X →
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

/-! ## Group 4: single round with layer and fibre window bounds -/

theorem round_assembly_main_ext2 {K : ℝ} (hK : 0 < K) (hE : EntropyProp K) (hD : DyadicProp)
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
              ≤ 12 * (n : ℝ) ^ (1 / 8 : ℝ) + 2 * ((Nat.log 2 (n + 1) : ℝ) + 1)) ∧
          (∀ q a j m i l u : ℕ,
            1 ≤ q → q ≤ ⌊Real.log ((n : ℝ) + 2)⌋₊ → a < q → j ≤ 4 →
            m ≤ Nat.log 2 (n + 1) → i ≤ n →
            |((∑ p ∈ fibX n q a j m i X ∩ Finset.Icc l u, ψ p : ℤ) : ℝ)|
              ≤ 12 * (n : ℝ) ^ (1 / 8 : ℝ) + 2 * ((Nat.log 2 (n + 1) : ℝ) + 1)) := by
  classical
  obtain ⟨N2, hN2, hb2⟩ := extra_budget_threshold (2 * K) (by positivity)
  obtain ⟨N15, hN15, hb15⟩ := extra_budget_threshold (15 * K) (by positivity)
  obtain ⟨C₂, hC₂, hgen⟩ := round_assembly_main_gen hK hE hD hW
  refine ⟨C₂, max N2 N15, hC₂, le_trans hN2 (le_max_left _ _), ?_⟩
  intro n X Y ε₀ hn hYX hXr hε0 hε1 hocc
  have hn2 : N2 ≤ n := le_trans (le_max_left _ _) hn
  have hn15 : N15 ≤ n := le_trans (le_max_right _ _) hn
  have hn256 : 256 ≤ n := le_trans hN2 hn2
  have hcardX : X.card ≤ n + 1 := by
    have := Finset.card_le_card hXr
    rwa [Finset.card_range] at this
  obtain ⟨ψ, hψ1, hψ2, hψ3, hψ4, hψ5⟩ := hgen n X Y ε₀ (Fext n X ∪ Ffib n X) hn256 hYX hXr
    hε0 hε1 hocc (FextFib_spec hD n X)
    (FextFib_cost_le K hK hD n hn256 (hb2 n hn2) (hb15 n hn15) X hXr)
  refine ⟨ψ, hψ1, hψ2, hψ3, hψ4, ?_, ?_⟩
  · intro q r d k l u useMu hq1 hqL hr hd1 hdL hk
    have hZc : (layerX n q r d k useMu X).card ≤ n + 1 :=
      (Finset.card_filter_le _ _).trans hcardX
    exact layer_window_bound hD n hn256 ψ hψ1 (layerX n q r d k useMu X) hZc
      (fun e j hae hfull => hψ5 _ (Finset.mem_union_left _ (mem_Fext_of_layer n X hXr q r d k e j
        useMu hq1 hqL hr hd1 hdL hk hae hfull))) l u
  · intro q a j m i l u hq1 hqL ha hj hm hi
    have hZc : (fibX n q a j m i X).card ≤ n + 1 :=
      (Finset.card_filter_le _ _).trans hcardX
    exact layer_window_bound hD n hn256 ψ hψ1 (fibX n q a j m i X) hZc
      (fun e b hae hfull => hψ5 _ (Finset.mem_union_right _ (mem_Ffib_of_fib n X hXr q a j m i e b
        hq1 hqL ha hj hm hi hae hfull))) l u

/-! ## Group 5: prime round property with the fibre conjunct -/

def PrimeRoundProp2 (C : ℝ) (N : ℕ) : Prop :=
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
          ≤ 12 * (n : ℝ) ^ (1 / 8 : ℝ) + 2 * ((Nat.log 2 (n + 1) : ℝ) + 1)) ∧
      (∀ q a j m i l u : ℕ,
        1 ≤ q → q ≤ ⌊Real.log ((n : ℝ) + 2)⌋₊ → a < q → j ≤ 4 →
        m ≤ Nat.log 2 (n + 1) → i ≤ n →
        |((∑ p ∈ fibX n q a j m i X ∩ Finset.Icc l u, ψ p : ℤ) : ℝ)|
          ≤ 12 * (n : ℝ) ^ (1 / 8 : ℝ) + 2 * ((Nat.log 2 (n + 1) : ℝ) + 1))

theorem prime_round_assembly2 {K C₁ : ℝ} {N₁ : ℕ} (hK : 0 < K) (hE : EntropyProp K)
    (hC₁ : 0 < C₁) (hS : SieveProp C₁ N₁) (hD : DyadicProp) (hW : CountProp) :
    ∃ C : ℝ, ∃ N : ℕ, 0 < C ∧ 256 ≤ N ∧ PrimeRoundProp2 C N := by
  classical
  obtain ⟨C₂, N_ext, hC₂, hN256, hmain⟩ := round_assembly_main_ext2 hK hE hD hW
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
    refine ⟨fun _ => 0, fun _ => Or.inl rfl, fun k hk => absurd rfl hk, by simp, ?_, ?_, ?_⟩
    · intro l h q r _ _ _ _
      simp only [Finset.sum_const_zero, Int.cast_zero, abs_zero]
      exact ⟨by positivity, by positivity⟩
    · intro q r d k l u useMu _ _ _ _ _ _
      simp only [Finset.sum_const_zero, Int.cast_zero, abs_zero]
      positivity
    · intro q a j m i l u _ _ _ _ _ _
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
  obtain ⟨ψ, h1, h2, h3, h4, h5, h6⟩ := hmain n X Y _ hnExt hYX hXr hε0 hε1 hocc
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
  refine ⟨ψ, h1, h2, h3, ?_, h5, h6⟩
  intro l h q r _ _ hq _
  obtain ⟨hx, hy⟩ := h4 l h q r hq
  exact ⟨key_p _ hx, key_p _ hy⟩

/-! ## Group 6: iteration of prime rounds -/

theorem iter_window_step (B : ℝ) (hB : 0 ≤ B) (X X' Z Z' : Finset ℕ) (ψ ε' : ℕ → ℤ)
    (hXpos : 0 < X.card) (hcards : (X'.card : ℝ) ≤ 9 / 10 * (X.card : ℝ))
    (hZ' : Z' ⊆ Z) (hvan : ∀ k ∈ Z, k ∉ Z' → ε' k = 0)
    (h1 : |((∑ k ∈ Z, ψ k : ℤ) : ℝ)| ≤ B)
    (h2 : |((∑ k ∈ Z', ε' k : ℤ) : ℝ)|
      ≤ B * (if X'.card = 0 then 0 else 1 + 10 * Real.log (X'.card : ℝ))) :
    |((∑ k ∈ Z, (ψ k + ε' k) : ℤ) : ℝ)|
      ≤ B * (if X.card = 0 then 0 else 1 + 10 * Real.log (X.card : ℝ)) := by
  have eZ : (∑ k ∈ Z, ε' k) = ∑ k ∈ Z', ε' k := by
    symm
    exact Finset.sum_subset hZ' (fun k hk hk' => hvan k hk hk')
  have sZ : ((∑ k ∈ Z, (ψ k + ε' k) : ℤ) : ℝ)
      = ((∑ k ∈ Z, ψ k : ℤ) : ℝ) + ((∑ k ∈ Z', ε' k : ℤ) : ℝ) := by
    rw [Finset.sum_add_distrib, eZ]; push_cast; ring
  rw [sZ, ite_eq_right (Nat.ne_of_gt hXpos)]
  have htri := (abs_add_le ((∑ k ∈ Z, ψ k : ℤ) : ℝ) ((∑ k ∈ Z', ε' k : ℤ) : ℝ)).trans
    (add_le_add h1 h2)
  refine htri.trans ?_
  by_cases hX'0 : X'.card = 0
  · rw [ite_eq_left hX'0, mul_zero, add_zero]
    have hlogX : 0 ≤ Real.log (X.card : ℝ) := Real.log_nonneg (by exact_mod_cast hXpos)
    nlinarith
  · rw [ite_eq_right hX'0]
    have hX'pos : (0 : ℝ) < (X'.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hX'0
    have hXposR : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast hXpos
    have hlogstep : 10 * Real.log (X'.card : ℝ) ≤ 10 * Real.log (X.card : ℝ) - 1 := by
      have h1 : Real.log (X'.card : ℝ) ≤ Real.log (9 / 10 * (X.card : ℝ)) :=
        Real.log_le_log hX'pos hcards
      rw [Real.log_mul (by norm_num) hXposR.ne'] at h1
      have h2 := ten_mul_log_nine_tenths
      linarith
    nlinarith

theorem iterate_prime_rounds2 {C : ℝ} {N : ℕ} (hC : 0 < C) (hR : PrimeRoundProp2 C N)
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
              (if X.card = 0 then 0 else 1 + 10 * Real.log (X.card : ℝ))) ∧
        (∀ q a j m i l u : ℕ,
          1 ≤ q → q ≤ ⌊Real.log ((n : ℝ) + 2)⌋₊ → a < q → j ≤ 4 →
          m ≤ Nat.log 2 (n + 1) → i ≤ n →
          |((∑ p ∈ fibX n q a j m i X ∩ Finset.Icc l u, ε p : ℤ) : ℝ)|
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
    obtain ⟨ψ, hψ, hsupp, hcol, hb, hbl, hbf⟩ := hR n hn X Y hYX hXr hpr
    by_cases hX0 : X = ∅
    · refine ⟨fun _ => 0, ?_, fun _ _ => rfl, ?_, ?_, ?_⟩
      · intro k hk; rw [hX0] at hk; simp at hk
      · intro l h q r _ _ _ _
        simp only [Finset.sum_const_zero, Int.cast_zero, abs_zero]
        exact ⟨by positivity, by positivity⟩
      · intro q r d k l u useMu _ _ _ _ _ _
        simp only [hX0, Finset.card_empty, ↓reduceIte, mul_zero, layerX, Finset.filter_empty,
          Finset.empty_inter, Finset.sum_empty, Int.cast_zero, abs_zero, le_refl]
      · intro q a j m i l u _ _ _ _ _ _
        simp only [hX0, Finset.card_empty, ↓reduceIte, mul_zero, fibX, Finset.filter_empty,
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
      obtain ⟨ε', hε', hε'0, hb', hbl', hbf'⟩ := ih X'.card hlt X' Y' rfl hY'X' hX'r hpr'
      have hcards : (X'.card : ℝ) ≤ 9 / 10 * (X.card : ℝ) := by
        have h1 : (X.card : ℝ) ≤ 10 * ((X.filter (fun k => ψ k ≠ 0)).card : ℝ) := by
          exact_mod_cast hcol
        have h2 : (X'.card : ℝ) + ((X.filter (fun k => ψ k ≠ 0)).card : ℝ) = (X.card : ℝ) := by
          exact_mod_cast hsplit
        linarith
      have hmemX' : ∀ k, k ∈ X' ↔ k ∈ X ∧ ψ k = 0 := fun k => by
        simp only [hX', Finset.mem_filter]
      refine ⟨fun k => ψ k + ε' k, ?_, ?_, ?_, ?_, ?_⟩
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
            = ((∑ k ∈ X ∩ prog l h q r, ψ k : ℤ) : ℝ)
              + ((∑ k ∈ X' ∩ prog l h q r, ε' k : ℤ) : ℝ) := by
          rw [Finset.sum_add_distrib, eX]; push_cast; ring
        have sY : ((∑ k ∈ Y ∩ prog l h q r, (ψ k + ε' k) : ℤ) : ℝ)
            = ((∑ k ∈ Y ∩ prog l h q r, ψ k : ℤ) : ℝ)
              + ((∑ k ∈ Y' ∩ prog l h q r, ε' k : ℤ) : ℝ) := by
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
        refine iter_window_step Bstep hBstep0 X X'
          (layerX n q r d k useMu X ∩ Finset.Icc l u) (layerX n q r d k useMu X' ∩ Finset.Icc l u)
          ψ ε' hXpos hcards ?_ ?_ hl1 hl2
        · intro p hp
          simp only [layerX, Finset.mem_inter, Finset.mem_filter] at hp ⊢
          exact ⟨⟨((hmemX' p).mp hp.1.1).1, hp.1.2⟩, hp.2⟩
        · intro p hp1 hp
          apply hε'0
          intro h'
          apply hp
          simp only [layerX, Finset.mem_inter, Finset.mem_filter] at hp1 ⊢
          exact ⟨⟨h', hp1.1.2⟩, hp1.2⟩
      · intro q a j m i l u hq1 hqL ha hj hm hi
        have hl1 := hbf q a j m i l u hq1 hqL ha hj hm hi
        have hl2 := hbf' q a j m i l u hq1 hqL ha hj hm hi
        refine iter_window_step Bstep hBstep0 X X'
          (fibX n q a j m i X ∩ Finset.Icc l u) (fibX n q a j m i X' ∩ Finset.Icc l u)
          ψ ε' hXpos hcards ?_ ?_ hl1 hl2
        · intro p hp
          simp only [fibX, Finset.mem_inter, Finset.mem_filter] at hp ⊢
          exact ⟨⟨((hmemX' p).mp hp.1.1).1, hp.1.2⟩, hp.2⟩
        · intro p hp1 hp
          apply hε'0
          intro h'
          apply hp
          simp only [fibX, Finset.mem_inter, Finset.mem_filter] at hp1 ⊢
          exact ⟨⟨h', hp1.1.2⟩, hp1.2⟩

/-! ## Reflection split of E -/

def Xpart (n : ℕ) (E : Finset ℕ) : Finset ℕ :=
  E.filter (fun k => 2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E))

def Ypart (n : ℕ) (E : Finset ℕ) : Finset ℕ :=
  E.filter (fun k => 2 * k < n ∧ n - k ∈ E)

def chiOf (n : ℕ) (E : Finset ℕ) (ε : ℕ → ℤ) (k : ℕ) : ℤ :=
  if 2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E) then ε k
  else if n < 2 * k ∧ n - k ∈ E then -ε (n - k) else -1

def Uof (n : ℕ) (E : Finset ℕ) (ε : ℕ → ℤ) : Finset ℕ :=
  E.filter (fun k => chiOf n E ε k = 1)

/-- The fibre window set of the target statement. -/
def Bset (n : ℕ) (E : Finset ℕ) (l u q a z j : ℕ) : Finset ℕ :=
  (E ∩ prog l u q a).filter (fun p => n < 3 * p ∧ 3 * p < 2 * n ∧
    n < (n - p).minFac ^ 5 ∧ (n - p).minFac ≤ z ∧ Squarefree (n - p) ∧
    ArithmeticFunction.cardFactors (n - p) = j)

/-! ## Group 7: the core colouring of the X part -/

theorem bstep_factor_le (n : ℕ) (hn : 256 ≤ n)
    (hlog3 : (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (1 / 8 : ℝ))
    (X : Finset ℕ) (hXr : X ⊆ Finset.range (n + 1)) :
    (12 * (n : ℝ) ^ (1 / 8 : ℝ) + 2 * ((Nat.log 2 (n + 1) : ℝ) + 1)) *
        (if X.card = 0 then 0 else 1 + 10 * Real.log (X.card : ℝ))
      ≤ 22 * (n : ℝ) ^ (1 / 8 : ℝ) * (21 * Real.log (n : ℝ)) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog1 : 1 ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le hnpos]
    have : (256 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [Real.exp_one_lt_three]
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
  have hfac0 : (0 : ℝ) ≤ (if X.card = 0 then (0 : ℝ) else 1 + 10 * Real.log (X.card : ℝ)) := by
    split_ifs with h0
    · exact le_rfl
    · have hXpos : 0 < X.card := Nat.pos_of_ne_zero h0
      have := Real.log_nonneg (show (1 : ℝ) ≤ (X.card : ℝ) by exact_mod_cast hXpos)
      linarith
  have hlogn1 : Real.log ((n : ℝ) + 1) ≤ 2 * Real.log (n : ℝ) := by
    have hn256R : (256 : ℝ) ≤ n := by exact_mod_cast hn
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
  have hBstep_le : 12 * (n : ℝ) ^ (1 / 8 : ℝ) + 2 * ((Nat.log 2 (n + 1) : ℝ) + 1)
      ≤ 22 * (n : ℝ) ^ (1 / 8 : ℝ) := by
    have hlog_le_n18 : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
      have h1 : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := by
        have : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlog1]
        nlinarith only [this, hlog1]
      linarith only [h1, hlog3]
    have h1_le_n18 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
      have := round_assembly_two_le n hn
      linarith only [this]
    linarith only [hnatlog2, hlogn1, hlog_le_n18, h1_le_n18]
  have hBpos : 0 ≤ 12 * (n : ℝ) ^ (1 / 8 : ℝ) + 2 * ((Nat.log 2 (n + 1) : ℝ) + 1) := by
    positivity
  have hlogn1_nn : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith only [hn1])
  calc (12 * (n : ℝ) ^ (1 / 8 : ℝ) + 2 * ((Nat.log 2 (n + 1) : ℝ) + 1)) *
        (if X.card = 0 then 0 else 1 + 10 * Real.log (X.card : ℝ))
      ≤ (22 * (n : ℝ) ^ (1 / 8 : ℝ)) * (21 * Real.log (n : ℝ)) :=
        mul_le_mul hBstep_le (by linarith only [hfactor_le, hlogn1, hlog1]) hfac0 (by positivity)
    _ = 22 * (n : ℝ) ^ (1 / 8 : ℝ) * (21 * Real.log (n : ℝ)) := by ring

theorem coloring_core :
    ∃ Ccore : ℝ, 0 < Ccore ∧ ∃ N : ℕ, 256 ≤ N ∧ ∀ n ≥ N, ∀ E : Finset ℕ,
      E ⊆ Finset.range (n + 1) → (∀ p ∈ E, Nat.Prime p) →
      ∃ ε : ℕ → ℤ, (∀ k ∈ Xpart n E, ε k = 1 ∨ ε k = -1) ∧
        (∀ l u q r : ℕ, l ≤ u → u ≤ n → 0 < q → r < q →
          |((∑ k ∈ Xpart n E ∩ prog l u q r, ε k : ℤ) : ℝ)|
            ≤ Ccore * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) ∧
          |((∑ k ∈ Ypart n E ∩ prog l u q r, ε k : ℤ) : ℝ)|
            ≤ Ccore * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)) ∧
        (∀ q r d k l u : ℕ, ∀ useMu : Bool,
          1 ≤ q → q ≤ ⌊Real.log ((n : ℝ) + 2)⌋₊ → r < q →
          1 ≤ d → d ≤ ⌊Real.log ((n : ℝ) + 2)⌋₊ → k ≤ Nat.log 2 n →
          |((∑ p ∈ layerX n q r d k useMu (Xpart n E) ∩ Finset.Icc l u, ε p : ℤ) : ℝ)|
            ≤ 22 * (n : ℝ) ^ (1 / 8 : ℝ) * (21 * Real.log (n : ℝ))) ∧
        (∀ q a j m i l u : ℕ,
          1 ≤ q → q ≤ ⌊Real.log ((n : ℝ) + 2)⌋₊ → a < q → j ≤ 4 →
          m ≤ Nat.log 2 (n + 1) → i ≤ n →
          |((∑ p ∈ fibX n q a j m i (Xpart n E) ∩ Finset.Icc l u, ε p : ℤ) : ℝ)|
            ≤ 22 * (n : ℝ) ^ (1 / 8 : ℝ) * (21 * Real.log (n : ℝ))) := by
  obtain ⟨K, hK, hE⟩ := entropy_coloring
  obtain ⟨C₁, N₁, hC₁, hS⟩ := sieve_occupancy
  obtain ⟨N₂, hCh⟩ := cheb_card
  obtain ⟨C₀, N₀', hC₀, hN256, hR⟩ :=
    prime_round_assembly2 hK hE hC₁ hS dyadic_blocks count_rich
  obtain ⟨N₃, _, hlog3⟩ := log_cube_le_rpow_threshold
  have hc : (0 : ℝ) < 1 / 16 := by norm_num
  have hρ1 : (9 / 10 : ℝ) ^ (1 / 16 : ℝ) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hc
  have h1ρ : 0 < 1 - (9 / 10 : ℝ) ^ (1 / 16 : ℝ) := by linarith
  have h4c : 0 < (4 : ℝ) ^ (1 / 16 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨C₀ / (1 - (9 / 10 : ℝ) ^ (1 / 16 : ℝ)) * (4 : ℝ) ^ (1 / 16 : ℝ), by positivity,
    max (max N₀' N₂) N₃, ?_, ?_⟩
  · have : 256 ≤ max (max N₀' N₂) N₃ :=
      le_trans hN256 (le_trans (le_max_left _ _) (le_max_left _ _))
    omega
  intro n hn E hEsub hEprime
  have hnR : N₀' ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnN₂ : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnN₃ : N₃ ≤ n := le_trans (le_max_right _ _) hn
  have hn256 : 256 ≤ n := le_trans hN256 hnR
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog1 : 1 ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le hnpos]
    have : (256 : ℝ) ≤ n := by exact_mod_cast hn256
    linarith [Real.exp_one_lt_three]
  have hlogpos : 0 < Real.log (n : ℝ) := by linarith
  have hLpos : 0 < (Real.log (n : ℝ)) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hlogpos _
  have hYX : Ypart n E ⊆ Xpart n E := by
    intro k hk
    simp only [Xpart, Ypart, Finset.mem_filter] at hk ⊢
    exact ⟨hk.1, Or.inl hk.2.1⟩
  have hXr : Xpart n E ⊆ Finset.range (n + 1) := (Finset.filter_subset _ _).trans hEsub
  have hXprime : ∀ p ∈ Xpart n E, Nat.Prime p := fun p hp =>
    hEprime p (Finset.mem_filter.mp hp).1
  obtain ⟨ε, hε, _, hb_iter, hbl_iter, hbf_iter⟩ :=
    iterate_prime_rounds2 hC₀ hR n hnR (by omega) (Xpart n E).card (Xpart n E) (Ypart n E)
      rfl hYX hXr hXprime
  have hch := hCh n hnN₂ (Xpart n E) hXr hXprime
  have hT' : (((Xpart n E).card : ℝ) * Real.log n / n) ^ (1 / 16 : ℝ)
      ≤ (4 : ℝ) ^ (1 / 16 : ℝ) := by
    apply Real.rpow_le_rpow (by positivity) _ hc.le
    rw [div_le_iff₀ hnpos]; exact hch
  have hl3 := hlog3 n hnN₃
  refine ⟨ε, hε, ?_, ?_, ?_⟩
  · intro l u q r hlu hun hq hr
    obtain ⟨hx2, hy2⟩ := hb_iter l u q r hlu hun hq hr
    have hK' : 0 ≤ C₀ * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
        / (1 - (9 / 10 : ℝ) ^ (1 / 16 : ℝ)) := by positivity
    have e2 : C₀ / (1 - (9 / 10 : ℝ) ^ (1 / 16 : ℝ)) * (4 : ℝ) ^ (1 / 16 : ℝ)
          * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
        = C₀ * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
          / (1 - (9 / 10 : ℝ) ^ (1 / 16 : ℝ)) * (4 : ℝ) ^ (1 / 16 : ℝ) := by
      ring
    exact ⟨by rw [e2]; exact hx2.trans (mul_le_mul_of_nonneg_left hT' hK'),
      by rw [e2]; exact hy2.trans (mul_le_mul_of_nonneg_left hT' hK')⟩
  · intro q r d k l u useMu hq1 hqL hr hd1 hdL hk
    exact (hbl_iter q r d k l u useMu hq1 hqL hr hd1 hdL hk).trans
      (bstep_factor_le n hn256 hl3 (Xpart n E) hXr)
  · intro q a j m i l u hq1 hqL ha hj hm hi
    exact (hbf_iter q a j m i l u hq1 hqL ha hj hm hi).trans
      (bstep_factor_le n hn256 hl3 (Xpart n E) hXr)

/-! ## Group 8: elementary facts about chiOf and Uof -/

theorem chiOf_c1 (n : ℕ) (E : Finset ℕ) (ε : ℕ → ℤ) (k : ℕ)
    (h : 2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)) : chiOf n E ε k = ε k := by
  unfold chiOf
  rw [ite_eq_left h]

theorem chiOf_c2 (n : ℕ) (E : Finset ℕ) (ε : ℕ → ℤ) (k : ℕ)
    (h1 : n < 2 * k) (h2 : n - k ∈ E) : chiOf n E ε k = -ε (n - k) := by
  unfold chiOf
  have hc : ¬ (2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)) := by
    rintro (h | h)
    · omega
    · exact h.2 h2
  rw [ite_eq_right hc, ite_eq_left ⟨h1, h2⟩]

theorem chiOf_mid (n : ℕ) (E : Finset ℕ) (ε : ℕ → ℤ) (k : ℕ) (h : 2 * k = n) :
    chiOf n E ε k = -1 := by
  unfold chiOf
  have hc : ¬ (2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)) := by
    rintro (h' | h') <;> omega
  have hc2 : ¬ (n < 2 * k ∧ n - k ∈ E) := by
    rintro ⟨h', _⟩; omega
  rw [ite_eq_right hc, ite_eq_right hc2]

theorem chi_pm (n : ℕ) (E : Finset ℕ) (hEsub : E ⊆ Finset.range (n + 1)) (ε : ℕ → ℤ)
    (hε : ∀ k ∈ Xpart n E, ε k = 1 ∨ ε k = -1) :
    ∀ k ∈ E, chiOf n E ε k = 1 ∨ chiOf n E ε k = -1 := by
  intro k hk
  have hkn : k ≤ n := by have := Finset.mem_range.mp (hEsub hk); omega
  by_cases c1 : 2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)
  · rw [chiOf_c1 n E ε k c1]
    exact hε k (Finset.mem_filter.mpr ⟨hk, c1⟩)
  · by_cases c2 : n < 2 * k ∧ n - k ∈ E
    · rw [chiOf_c2 n E ε k c2.1 c2.2]
      have hX : n - k ∈ Xpart n E := Finset.mem_filter.mpr ⟨c2.2, Or.inl (by omega)⟩
      rcases hε (n - k) hX with h | h <;> simp [h]
    · have hmid : 2 * k = n := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h' | h'
        · exact c1 (Or.inl h')
        · by_cases hm : n - k ∈ E
          · exact c2 ⟨h', hm⟩
          · exact c1 (Or.inr ⟨h', hm⟩)
      rw [chiOf_mid n E ε k hmid]
      right; rfl

theorem Uof_subset (n : ℕ) (E : Finset ℕ) (ε : ℕ → ℤ) : Uof n E ε ⊆ E :=
  Finset.filter_subset _ _

theorem Uof_refl (n : ℕ) (E : Finset ℕ) (hEsub : E ⊆ Finset.range (n + 1)) (ε : ℕ → ℤ) :
    ∀ p ∈ Uof n E ε, n - p ∉ Uof n E ε := by
  intro k hk hk'
  simp only [Uof, Finset.mem_filter] at hk hk'
  obtain ⟨hkE, hk1⟩ := hk
  obtain ⟨hkE', hk1'⟩ := hk'
  have hkn : k ≤ n := by have := Finset.mem_range.mp (hEsub hkE); omega
  have hnk : n - (n - k) = k := by omega
  rcases lt_trichotomy (2 * k) n with h | h | h
  · have e1 : chiOf n E ε k = ε k := chiOf_c1 n E ε k (Or.inl h)
    have e2 := chiOf_c2 n E ε (n - k) (by omega) (by rw [hnk]; exact hkE)
    rw [hnk] at e2
    rw [e2, ← e1, hk1] at hk1'
    omega
  · rw [chiOf_mid n E ε k h] at hk1
    omega
  · have e1 : chiOf n E ε (n - k) = ε (n - k) := chiOf_c1 n E ε (n - k) (Or.inl (by omega))
    have e2 := chiOf_c2 n E ε k h hkE'
    rw [e2, ← e1, hk1'] at hk1
    omega

theorem two_card_sub_U (n : ℕ) (E : Finset ℕ) (hEsub : E ⊆ Finset.range (n + 1))
    (ε : ℕ → ℤ) (hε : ∀ k ∈ Xpart n E, ε k = 1 ∨ ε k = -1) (S : Finset ℕ) (hS : S ⊆ E) :
    2 * ((Uof n E ε ∩ S).card : ℝ) - (S.card : ℝ) = ∑ p ∈ S, (chiOf n E ε p : ℝ) := by
  have hset : Uof n E ε ∩ S = S.filter (fun k => chiOf n E ε k = 1) := by
    ext p
    simp only [Uof, Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨_, h⟩, hp⟩; exact ⟨hp, h⟩
    · rintro ⟨hp, h⟩; exact ⟨⟨hS hp, h⟩, hp⟩
  have h := two_card_sub S (chiOf n E ε) (fun k hk => chi_pm n E hEsub ε hε k (hS hk))
  rw [hset]
  have := congrArg (fun z : ℤ => (z : ℝ)) h
  push_cast at this
  exact this

theorem sign_eq_chi (n : ℕ) (E : Finset ℕ) (hEsub : E ⊆ Finset.range (n + 1))
    (ε : ℕ → ℤ) (hε : ∀ k ∈ Xpart n E, ε k = 1 ∨ ε k = -1) :
    ∀ p ∈ E, (2 * (if p ∈ Uof n E ε then (1 : ℝ) else 0) - 1) = (chiOf n E ε p : ℝ) := by
  intro p hpE
  rcases chi_pm n E hEsub ε hε p hpE with h1 | h1
  · have hpU : p ∈ Uof n E ε := Finset.mem_filter.mpr ⟨hpE, h1⟩
    rw [ite_eq_left hpU, h1]; norm_num
  · have hpU : p ∉ Uof n E ε := by
      intro hm
      have := (Finset.mem_filter.mp hm).2
      omega
    rw [ite_eq_right hpU, h1]; norm_num

theorem chi_sum_split (n : ℕ) (E : Finset ℕ) (ε : ℕ → ℤ) (S : Finset ℕ) (w : ℕ → ℝ) :
    ∑ p ∈ S, (chiOf n E ε p : ℝ) * w p =
      ∑ p ∈ S.filter (fun k => 2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)), (ε p : ℝ) * w p
      - ∑ p ∈ S.filter (fun k => n < 2 * k ∧ n - k ∈ E), (ε (n - p) : ℝ) * w p
      - ∑ p ∈ S.filter (fun k => 2 * k = n), w p := by
  rw [← Finset.sum_filter_add_sum_filter_not S (fun k => 2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E))]
  rw [← Finset.sum_filter_add_sum_filter_not (S.filter (fun k => ¬ (2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E))))
    (fun k => n < 2 * k ∧ n - k ∈ E)]
  have s1 : ∑ p ∈ S.filter (fun k => 2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)), (chiOf n E ε p : ℝ) * w p
      = ∑ p ∈ S.filter (fun k => 2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)), (ε p : ℝ) * w p := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [chiOf_c1 n E ε p (Finset.mem_filter.mp hp).2]
  have e2 : (S.filter (fun k => ¬ (2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)))).filter
      (fun k => n < 2 * k ∧ n - k ∈ E) = S.filter (fun k => n < 2 * k ∧ n - k ∈ E) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      refine ⟨⟨h1, ?_⟩, h3⟩
      rintro (h | h)
      · omega
      · exact h.2 h3.2
  have e3 : (S.filter (fun k => ¬ (2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)))).filter
      (fun k => ¬ (n < 2 * k ∧ n - k ∈ E)) = S.filter (fun k => 2 * k = n) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, ?_⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with h' | h'
      · exact h2 (Or.inl h')
      · by_cases hm : n - p ∈ E
        · exact h3 ⟨h', hm⟩
        · exact h2 (Or.inr ⟨h', hm⟩)
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, ?_⟩, ?_⟩
      · rintro (h | h) <;> omega
      · rintro ⟨h, _⟩; omega
  rw [e2, e3, s1]
  have s2 : ∑ p ∈ S.filter (fun k => n < 2 * k ∧ n - k ∈ E), (chiOf n E ε p : ℝ) * w p
      = - ∑ p ∈ S.filter (fun k => n < 2 * k ∧ n - k ∈ E), (ε (n - p) : ℝ) * w p := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    have hp2 := (Finset.mem_filter.mp hp).2
    rw [chiOf_c2 n E ε p hp2.1 hp2.2]
    push_cast; ring
  have s3 : ∑ p ∈ S.filter (fun k => 2 * k = n), (chiOf n E ε p : ℝ) * w p
      = - ∑ p ∈ S.filter (fun k => 2 * k = n), w p := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    rw [chiOf_mid n E ε p (Finset.mem_filter.mp hp).2]
    push_cast; ring
  rw [s2, s3]
  ring

theorem mid_card_le_one (n : ℕ) (S : Finset ℕ) :
    (S.filter (fun k => 2 * k = n)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter] at ha hb
  omega

theorem scale_ge_one (n : ℕ) (hn : 256 ≤ n) :
    (1 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog1 : 1 ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le hnpos]
    have : (256 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [Real.exp_one_lt_three]
  have hlogpos : 0 < Real.log (n : ℝ) := by linarith
  have hLpos : 0 < (Real.log (n : ℝ)) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hlogpos _
  rw [le_div_iff₀ hLpos, one_mul]
  calc (Real.log n) ^ (1 / 8 : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) :=
        Real.rpow_le_rpow hlogpos.le (Real.log_le_self (by linarith)) (by norm_num)
    _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)

/-! ## Group 9: the progression conjunct -/

theorem prog_conj (Ccore : ℝ) (hC : 0 ≤ Ccore) (n : ℕ) (hn : 256 ≤ n) (E : Finset ℕ)
    (hEsub : E ⊆ Finset.range (n + 1)) (ε : ℕ → ℤ)
    (hε : ∀ k ∈ Xpart n E, ε k = 1 ∨ ε k = -1)
    (hprog : ∀ l u q r : ℕ, l ≤ u → u ≤ n → 0 < q → r < q →
      |((∑ k ∈ Xpart n E ∩ prog l u q r, ε k : ℤ) : ℝ)|
        ≤ Ccore * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) ∧
      |((∑ k ∈ Ypart n E ∩ prog l u q r, ε k : ℤ) : ℝ)|
        ≤ Ccore * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ))
    (l u q r : ℕ) (hlu : l ≤ u) (hun : u ≤ n) (hq : 0 < q) (hr : r < q) :
    |2 * ((Uof n E ε ∩ prog l u q r).card : ℝ) - ((E ∩ prog l u q r).card : ℝ)|
      ≤ (2 * Ccore + 1) * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) := by
  have hX3 := (hprog l u q r hlu hun hq hr).1
  have hY4 := (hprog (n - u) (n - l) q ((n + (q - r)) % q) (by omega) (by omega) hq
    (Nat.mod_lt _ hq)).2
  have hEn : ∀ k ∈ E, k ≤ n := fun k hk => by
    have := Finset.mem_range.mp (hEsub hk); omega
  set P := prog l u q r with hP
  set P' := prog (n - u) (n - l) q ((n + (q - r)) % q) with hP'
  have hUP : Uof n E ε ∩ P = Uof n E ε ∩ (E ∩ P) := by
    rw [← Finset.inter_assoc, Finset.inter_eq_left.mpr (Uof_subset n E ε)]
  rw [hUP, two_card_sub_U n E hEsub ε hε (E ∩ P) Finset.inter_subset_left]
  have hsplit := chi_sum_split n E ε (E ∩ P) (fun _ => 1)
  simp only [mul_one] at hsplit
  rw [hsplit]
  have s1 : ∑ p ∈ (E ∩ P).filter (fun k => 2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)), (ε p : ℝ)
      = ((∑ k ∈ Xpart n E ∩ P, ε k : ℤ) : ℝ) := by
    push_cast
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext k
    simp only [Xpart, Finset.mem_filter, Finset.mem_inter]
    tauto
  have s2 : ∑ p ∈ (E ∩ P).filter (fun k => n < 2 * k ∧ n - k ∈ E), (ε (n - p) : ℝ)
      = ((∑ k ∈ Ypart n E ∩ P', ε k : ℤ) : ℝ) := by
    push_cast
    refine Finset.sum_nbij' (fun k => n - k) (fun k => n - k) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_inter] at hk
      have hkn := hEn k hk.1.1
      simp only [Ypart, Finset.mem_filter, Finset.mem_inter]
      refine ⟨⟨hk.2.2, by omega, ?_⟩, ?_⟩
      · have : n - (n - k) = k := by omega
        rw [this]; exact hk.1.1
      · rw [hP', mem_prog_refl hkn hlu hun hr]; exact hk.1.2
    · intro j hj
      simp only [Ypart, Finset.mem_filter, Finset.mem_inter] at hj
      have hjn := hEn j hj.1.1
      have hnj : n - (n - j) = j := by omega
      simp only [Finset.mem_filter, Finset.mem_inter]
      refine ⟨⟨hj.1.2.2, ?_⟩, by omega, ?_⟩
      · have := (mem_prog_refl (k := n - j) (n := n) (l := l) (h := u) (q := q) (r := r)
          (by omega) hlu hun hr).mp
        apply this
        rw [hnj]; exact hj.2
      · rw [hnj]; exact hj.1.1
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_inter] at hk
      have hkn := hEn k hk.1.1; omega
    · intro j hj
      simp only [Ypart, Finset.mem_filter, Finset.mem_inter] at hj
      have hjn := hEn j hj.1.1; omega
    · intro k _
      rfl
  have s3 : 0 ≤ ∑ p ∈ (E ∩ P).filter (fun k => 2 * k = n), (1 : ℝ) ∧
      ∑ p ∈ (E ∩ P).filter (fun k => 2 * k = n), (1 : ℝ) ≤ 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    refine ⟨by positivity, ?_⟩
    exact_mod_cast mid_card_le_one n (E ∩ P)
  rw [s1, s2, abs_le]
  have hx := abs_le.mp hX3
  have hy := abs_le.mp hY4
  have hs1 := scale_ge_one n hn
  have e : (2 * Ccore + 1) * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
      = 2 * (Ccore * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ))
        + (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) := by ring
  rw [e]
  have hc0 : 0 ≤ Ccore * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) :=
    div_nonneg (mul_nonneg hC (by positivity)) (by positivity)
  constructor <;> linarith [s3.1, s3.2]

/-! ## Group 10: Liouville family, X part -/

theorem liou_T1 (n : ℕ) (hn : 256 ≤ n)
    (hlog3 : (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (1 / 8 : ℝ))
    (E : Finset ℕ) (ε : ℕ → ℤ)
    (hlayer : ∀ q r d k l u : ℕ, ∀ useMu : Bool,
      1 ≤ q → q ≤ ⌊Real.log ((n : ℝ) + 2)⌋₊ → r < q →
      1 ≤ d → d ≤ ⌊Real.log ((n : ℝ) + 2)⌋₊ → k ≤ Nat.log 2 n →
      |((∑ p ∈ layerX n q r d k useMu (Xpart n E) ∩ Finset.Icc l u, ε p : ℤ) : ℝ)|
        ≤ 22 * (n : ℝ) ^ (1 / 8 : ℝ) * (21 * Real.log (n : ℝ)))
    (l u q d r : ℕ) (hq : 0 < q) (hd : 0 < d)
    (hqlog : (q : ℝ) ≤ Real.log ((n : ℝ) + 2)) (hdlog : (d : ℝ) ≤ Real.log ((n : ℝ) + 2))
    (hr : r < q) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (useMu : Bool) :
    |∑ p ∈ (E.filter (fun p => l < p ∧ p ≤ u ∧ p < n ∧ p % q = r ∧ d ^ 2 ∣ n - p)).filter
        (fun k => 2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)),
      (ε p : ℝ) * powerTestVal n d p useMu t|
      ≤ 2310 * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog1 : 1 ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le hnpos]
    have : (256 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [Real.exp_one_lt_three]
  have hlogpos : 0 < Real.log (n : ℝ) := by linarith
  have hLpos : 0 < (Real.log (n : ℝ)) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hlogpos _
  have hqL : q ≤ ⌊Real.log ((n : ℝ) + 2)⌋₊ := Nat.le_floor hqlog
  have hdL : d ≤ ⌊Real.log ((n : ℝ) + 2)⌋₊ := Nat.le_floor hdlog
  set T1 := (E.filter (fun p => l < p ∧ p ≤ u ∧ p < n ∧ p % q = r ∧ d ^ 2 ∣ n - p)).filter
        (fun k => 2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)) with hT1_def
  set l' := l + 1
  set u' := min u (n - 1)
  have hT1_eq : (∑ p ∈ T1, (ε p : ℝ) * powerTestVal n d p useMu t) =
      ∑ k ∈ Finset.range (Nat.log 2 n + 1),
        (-t) ^ k * ((∑ p ∈ layerX n q r d k useMu (Xpart n E) ∩ Finset.Icc l' u', ε p : ℤ) : ℝ) := by
    have hstep1 : ∑ p ∈ T1, (ε p : ℝ) * powerTestVal n d p useMu t =
        ∑ p ∈ T1.filter (fun p => useMu = false ∨ Squarefree ((n - p) / d ^ 2)),
          (ε p : ℝ) * (-t) ^ ArithmeticFunction.cardFactors ((n - p) / d ^ 2) := by
      rw [← Finset.sum_filter_add_sum_filter_not T1
        (fun p => useMu = false ∨ Squarefree ((n - p) / d ^ 2))]
      have hzero : ∑ p ∈ T1.filter (fun p => ¬ (useMu = false ∨ Squarefree ((n - p) / d ^ 2))),
          (ε p : ℝ) * powerTestVal n d p useMu t = 0 := by
        apply Finset.sum_eq_zero
        intro p hp
        have hc := (Finset.mem_filter.mp hp).2
        rw [powerTestVal_eq]
        split_ifs
        rw [mul_zero]
      rw [hzero, add_zero]
      apply Finset.sum_congr rfl
      intro p hp
      have hcond := (Finset.mem_filter.mp hp).2
      rw [powerTestVal_eq]
      split_ifs
      rfl
    rw [hstep1]
    have hmaps : ∀ p ∈ T1.filter (fun p => useMu = false ∨ Squarefree ((n - p) / d ^ 2)),
        ArithmeticFunction.cardFactors ((n - p) / d ^ 2) ∈ Finset.range (Nat.log 2 n + 1) := by
      intro p hp
      simp only [hT1_def, Finset.mem_filter, Finset.mem_range] at hp ⊢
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
        layerX n q r d k useMu (Xpart n E) ∩ Finset.Icc l' u' := by
      ext p
      simp only [hT1_def, Xpart, layerX, Finset.mem_filter, Finset.mem_inter,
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
  have hterm_k : ∀ k ∈ Finset.range (Nat.log 2 n + 1),
      |(-t) ^ k * ((∑ p ∈ layerX n q r d k useMu (Xpart n E) ∩ Finset.Icc l' u', ε p : ℤ) : ℝ)| ≤
        22 * (n : ℝ) ^ (1 / 8 : ℝ) * (21 * Real.log (n : ℝ)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg ht0]
    have hpow1 : t ^ k ≤ 1 := pow_le_one₀ ht0 ht1
    have hbound_k := hlayer q r d k l' u' useMu (by omega) hqL hr (by omega) hdL (by omega)
    calc t ^ k * |((∑ p ∈ layerX n q r d k useMu (Xpart n E) ∩ Finset.Icc l' u', ε p : ℤ) : ℝ)|
        ≤ 1 * |((∑ p ∈ layerX n q r d k useMu (Xpart n E) ∩ Finset.Icc l' u', ε p : ℤ) : ℝ)| :=
          mul_le_mul_of_nonneg_right hpow1 (abs_nonneg _)
      _ = |((∑ p ∈ layerX n q r d k useMu (Xpart n E) ∩ Finset.Icc l' u', ε p : ℤ) : ℝ)| :=
          one_mul _
      _ ≤ 22 * (n : ℝ) ^ (1 / 8 : ℝ) * (21 * Real.log (n : ℝ)) := hbound_k
  have hlogn1 : Real.log ((n : ℝ) + 1) ≤ 2 * Real.log (n : ℝ) := by
    have hn256R : (256 : ℝ) ≤ n := by exact_mod_cast hn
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
  have hcard_k : ((Finset.range (Nat.log 2 n + 1)).card : ℝ) ≤ 5 * Real.log (n : ℝ) := by
    rw [Finset.card_range]
    push_cast
    linarith
  have hprod_le : (5 * Real.log (n : ℝ)) * (22 * (n : ℝ) ^ (1 / 8 : ℝ) * (21 * Real.log (n : ℝ)))
      ≤ 2310 * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) := by
    have hL_le_log : (Real.log (n : ℝ)) ^ (1 / 8 : ℝ) ≤ Real.log (n : ℝ) := by
      calc (Real.log (n : ℝ)) ^ (1 / 8 : ℝ) ≤ (Real.log (n : ℝ)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hlog1 (by norm_num)
        _ = Real.log (n : ℝ) := Real.rpow_one _
    have hsq_le : (Real.log (n : ℝ)) ^ 2 * (Real.log (n : ℝ)) ^ (1 / 8 : ℝ)
        ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
      calc (Real.log (n : ℝ)) ^ 2 * (Real.log (n : ℝ)) ^ (1 / 8 : ℝ)
          ≤ (Real.log (n : ℝ)) ^ 2 * Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_left hL_le_log (by positivity)
        _ = (Real.log (n : ℝ)) ^ 3 := by ring
        _ ≤ (n : ℝ) ^ (1 / 8 : ℝ) := hlog3
    have hsplit : (n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hnpos]
      norm_num
    rw [le_div_iff₀ hLpos]
    have hleft : (5 * Real.log (n : ℝ)) * (22 * (n : ℝ) ^ (1 / 8 : ℝ) * (21 * Real.log (n : ℝ))) *
          (Real.log (n : ℝ)) ^ (1 / 8 : ℝ) =
        2310 * (n : ℝ) ^ (1 / 8 : ℝ) *
          ((Real.log (n : ℝ)) ^ 2 * (Real.log (n : ℝ)) ^ (1 / 8 : ℝ)) := by
      ring
    rw [hleft, ← hsplit]
    have := mul_le_mul_of_nonneg_left hsq_le
      (show 0 ≤ 2310 * (n : ℝ) ^ (1 / 8 : ℝ) by positivity)
    linarith
  calc |∑ k ∈ Finset.range (Nat.log 2 n + 1),
          (-t) ^ k * ((∑ p ∈ layerX n q r d k useMu (Xpart n E) ∩ Finset.Icc l' u', ε p : ℤ) : ℝ)|
      ≤ ∑ k ∈ Finset.range (Nat.log 2 n + 1),
          |(-t) ^ k * ((∑ p ∈ layerX n q r d k useMu (Xpart n E) ∩ Finset.Icc l' u', ε p : ℤ) : ℝ)| :=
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

/-! ## Group 11: Liouville family, reflected and midpoint parts, assembly -/

theorem liou_T2 (Ccore : ℝ) (hC : 0 ≤ Ccore) (n : ℕ) (hn : 256 ≤ n) (E : Finset ℕ)
    (hEsub : E ⊆ Finset.range (n + 1)) (hEprime : ∀ p ∈ E, Nat.Prime p) (ε : ℕ → ℤ)
    (hprogY : ∀ l u q r : ℕ, l ≤ u → u ≤ n → 0 < q → r < q →
      |((∑ k ∈ Ypart n E ∩ prog l u q r, ε k : ℤ) : ℝ)|
        ≤ Ccore * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ))
    (l u q d r : ℕ) (hlu : l ≤ u) (hun : u ≤ n) (hq : 0 < q) (hd : 0 < d) (hr : r < q)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (useMu : Bool) :
    |∑ p ∈ (E.filter (fun p => l < p ∧ p ≤ u ∧ p < n ∧ p % q = r ∧ d ^ 2 ∣ n - p)).filter
        (fun k => n < 2 * k ∧ n - k ∈ E),
      (ε (n - p) : ℝ) * powerTestVal n d p useMu t|
      ≤ Ccore * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) := by
  have hEn : ∀ k ∈ E, k ≤ n := fun k hk => Nat.lt_succ_iff.mp (Finset.mem_range.mp (hEsub hk))
  by_cases hd1 : d = 1
  · by_cases hlt : l < u
    · set P' := prog (n - u) (n - (l + 1)) q ((n + (q - r)) % q) with hP'_def
      have hbij : (∑ p ∈ (E.filter (fun p => l < p ∧ p ≤ u ∧ p < n ∧ p % q = r ∧
            d ^ 2 ∣ n - p)).filter (fun k => n < 2 * k ∧ n - k ∈ E),
            (ε (n - p) : ℝ) * powerTestVal n d p useMu t) =
          -t * ((∑ j ∈ Ypart n E ∩ P', ε j : ℤ) : ℝ) := by
        rw [Int.cast_sum, Finset.mul_sum]
        refine Finset.sum_nbij' (fun k => n - k) (fun j => n - j) ?_ ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_filter] at hk
          have hkn := hEn k hk.1.1
          simp only [Ypart, hP'_def, prog, Finset.mem_inter, Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨hk.2.2, by omega, ?_⟩, ⟨⟨by omega, by omega⟩, ?_⟩⟩
          · have : n - (n - k) = k := by omega
            rw [this]; exact hk.1.1
          · exact (refl_mod hkn hr).mpr hk.1.2.2.2.2.1
        · intro j hj
          simp only [Ypart, hP'_def, prog, Finset.mem_inter, Finset.mem_filter,
            Finset.mem_Icc] at hj
          have hjP : Nat.Prime j := hEprime j hj.1.1
          have hjpos : 0 < j := hjP.pos
          have hjn := hEn j hj.1.1
          have hnj : n - (n - j) = j := by omega
          simp only [Finset.mem_filter]
          refine ⟨⟨hj.1.2.2, by omega, by omega, by omega, ?_, ?_⟩, ?_, ?_⟩
          · exact (refl_mod (show n - j ≤ n by omega) hr).mp (by rw [hnj]; exact hj.2.2)
          · rw [hd1]; simp
          · omega
          · rw [hnj]; exact hj.1.1
        · intro k hk
          simp only [Finset.mem_filter] at hk
          have hkn := hEn k hk.1.1; omega
        · intro j hj
          simp only [Ypart, Finset.mem_inter, Finset.mem_filter] at hj
          have hjn := hEn j hj.1.1; omega
        · intro k hk
          simp only [Finset.mem_filter] at hk
          have hjP : Nat.Prime (n - k) := hEprime (n - k) hk.2.2
          rw [powerTestVal_eq, hd1]
          have hsq : Squarefree ((n - k) / 1 ^ 2) := by simpa using hjP.squarefree
          have hcf : ArithmeticFunction.cardFactors ((n - k) / 1 ^ 2) = 1 := by
            simpa using ArithmeticFunction.cardFactors_apply_prime hjP
          have hite : (if useMu = false ∨ Squarefree ((n - k) / 1 ^ 2)
              then (-t) ^ ArithmeticFunction.cardFactors ((n - k) / 1 ^ 2) else (0 : ℝ))
              = (-t) ^ ArithmeticFunction.cardFactors ((n - k) / 1 ^ 2) :=
            ite_eq_left (Or.inr hsq)
          rw [hite, hcf, pow_one]
          ring
      rw [hbij, abs_mul, abs_neg, abs_of_nonneg ht0]
      have hY4 := hprogY (n - u) (n - (l + 1)) q ((n + (q - r)) % q)
        (by omega) (by omega) hq (Nat.mod_lt _ hq)
      calc t * |((∑ j ∈ Ypart n E ∩ P', ε j : ℤ) : ℝ)|
          ≤ 1 * |((∑ j ∈ Ypart n E ∩ P', ε j : ℤ) : ℝ)| :=
            mul_le_mul_of_nonneg_right ht1 (abs_nonneg _)
        _ = |((∑ j ∈ Ypart n E ∩ P', ε j : ℤ) : ℝ)| := one_mul _
        _ ≤ Ccore * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) := hY4
    · have hT2empty : (E.filter (fun p => l < p ∧ p ≤ u ∧ p < n ∧ p % q = r ∧
            d ^ 2 ∣ n - p)).filter (fun k => n < 2 * k ∧ n - k ∈ E) = ∅ := by
        ext k
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        intro hk
        omega
      rw [hT2empty, Finset.sum_empty, abs_zero]
      positivity
  · have hT2empty : (E.filter (fun p => l < p ∧ p ≤ u ∧ p < n ∧ p % q = r ∧
          d ^ 2 ∣ n - p)).filter (fun k => n < 2 * k ∧ n - k ∈ E) = ∅ := by
      ext k
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      intro hk
      have hjP : Nat.Prime (n - k) := hEprime (n - k) hk.2.2
      have hdvd : d ^ 2 ∣ n - k := hk.1.2.2.2.2.2
      have hdvd1 : d ∣ n - k := dvd_trans (dvd_pow_self d (by norm_num)) hdvd
      rcases hjP.eq_one_or_self_of_dvd d hdvd1 with h | h
      · exact hd1 h
      · rw [h] at hdvd
        have hle : (n - k) ^ 2 ≤ n - k := Nat.le_of_dvd hjP.pos hdvd
        have h2 := hjP.two_le
        nlinarith
    rw [hT2empty, Finset.sum_empty, abs_zero]
    positivity

theorem liou_T3 (n d : ℕ) (S : Finset ℕ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (useMu : Bool) :
    |∑ p ∈ S.filter (fun k => 2 * k = n), powerTestVal n d p useMu t| ≤ 1 := by
  have hterm : ∀ p ∈ S.filter (fun k => 2 * k = n), |powerTestVal n d p useMu t| ≤ 1 := by
    intro p _
    rw [powerTestVal_eq]
    split_ifs
    · rw [abs_pow, abs_neg, abs_of_nonneg ht0]
      exact pow_le_one₀ ht0 ht1
    · simp
  calc |∑ p ∈ S.filter (fun k => 2 * k = n), powerTestVal n d p useMu t|
      ≤ ∑ p ∈ S.filter (fun k => 2 * k = n), |powerTestVal n d p useMu t| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ S.filter (fun k => 2 * k = n), (1 : ℝ) := Finset.sum_le_sum hterm
    _ = ((S.filter (fun k => 2 * k = n)).card : ℝ) := by simp
    _ ≤ 1 := by exact_mod_cast mid_card_le_one n S

theorem liou_conj (Ccore : ℝ) (hC : 0 ≤ Ccore) (n : ℕ) (hn : 256 ≤ n)
    (hlog3 : (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (1 / 8 : ℝ))
    (E : Finset ℕ) (hEsub : E ⊆ Finset.range (n + 1)) (hEprime : ∀ p ∈ E, Nat.Prime p)
    (ε : ℕ → ℤ) (hε : ∀ k ∈ Xpart n E, ε k = 1 ∨ ε k = -1)
    (hprogY : ∀ l u q r : ℕ, l ≤ u → u ≤ n → 0 < q → r < q →
      |((∑ k ∈ Ypart n E ∩ prog l u q r, ε k : ℤ) : ℝ)|
        ≤ Ccore * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ))
    (hlayer : ∀ q r d k l u : ℕ, ∀ useMu : Bool,
      1 ≤ q → q ≤ ⌊Real.log ((n : ℝ) + 2)⌋₊ → r < q →
      1 ≤ d → d ≤ ⌊Real.log ((n : ℝ) + 2)⌋₊ → k ≤ Nat.log 2 n →
      |((∑ p ∈ layerX n q r d k useMu (Xpart n E) ∩ Finset.Icc l u, ε p : ℤ) : ℝ)|
        ≤ 22 * (n : ℝ) ^ (1 / 8 : ℝ) * (21 * Real.log (n : ℝ))) :
    ∀ l u q d r : ℕ, l ≤ u → u ≤ n → 0 < q → 0 < d →
      (q : ℝ) ≤ Real.log ((n : ℝ) + 2) → (d : ℝ) ≤ Real.log ((n : ℝ) + 2) → r < q →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ useMu : Bool,
        |∑ p ∈ E.filter (fun p => l < p ∧ p ≤ u ∧ p < n ∧ p % q = r ∧ d ^ 2 ∣ n - p),
          (2 * (if p ∈ Uof n E ε then (1 : ℝ) else 0) - 1) * powerTestVal n d p useMu t|
          ≤ (Ccore + 2311) * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) := by
  intro l u q d r hlu hun hq hd hqlog hdlog hr t ht0 ht1 useMu
  have hTE : E.filter (fun p => l < p ∧ p ≤ u ∧ p < n ∧ p % q = r ∧ d ^ 2 ∣ n - p) ⊆ E :=
    Finset.filter_subset _ _
  rw [Finset.sum_congr rfl (fun p hp => by rw [sign_eq_chi n E hEsub ε hε p (hTE hp)])]
  have hsplit := chi_sum_split n E ε
    (E.filter (fun p => l < p ∧ p ≤ u ∧ p < n ∧ p % q = r ∧ d ^ 2 ∣ n - p))
    (fun p => powerTestVal n d p useMu t)
  beta_reduce at hsplit
  rw [hsplit]
  have h1 := abs_le.mp
    (liou_T1 n hn hlog3 E ε hlayer l u q d r hq hd hqlog hdlog hr t ht0 ht1 useMu)
  have h2 := abs_le.mp (liou_T2 Ccore hC n hn E hEsub hEprime ε hprogY l u q d r hlu hun hq hd hr
    t ht0 ht1 useMu)
  have h3 := abs_le.mp (liou_T3 n d
    (E.filter (fun p => l < p ∧ p ≤ u ∧ p < n ∧ p % q = r ∧ d ^ 2 ∣ n - p)) t ht0 ht1 useMu)
  have hs1 := scale_ge_one n hn
  have e : (Ccore + 2311) * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
      = 2310 * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
        + Ccore * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
        + (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) := by ring
  rw [e, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-! ## Group 12: fibre conjunct, X part (dyadic cells of the least prime factor) -/

theorem G10_card_le (T : Finset (ℕ × ℕ)) (L : ℕ) (h1 : ∀ t ∈ T, t.1 ≤ L)
    (h2 : ∀ e' : ℕ, (T.filter (fun p => p.1 = e')).card ≤ 2) : T.card ≤ 2 * (L + 1) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.range (L + 1))
    (fun x hx => Finset.mem_range.mpr (Nat.lt_succ_of_le (h1 x hx)))]
  calc ∑ b ∈ Finset.range (L + 1), (T.filter (fun a => a.1 = b)).card
      ≤ ∑ _b ∈ Finset.range (L + 1), 2 := Finset.sum_le_sum (fun b _ => h2 b)
    _ = 2 * (L + 1) := by simp [mul_comm]

theorem G10_swap (T : Finset (ℕ × ℕ)) (W : Finset ℕ) (g : ℕ → ℕ) (f : ℕ → ℤ) :
    ∑ t ∈ T, ∑ p ∈ W.filter (fun p => g p / 2 ^ t.1 = t.2), f p
      = ∑ p ∈ W, ((T.filter (fun t => g p / 2 ^ t.1 = t.2)).card : ℤ) * f p := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

theorem fib_dyadic_decomp (n q a j z l u : ℕ) (V : Finset ℕ) (f : ℕ → ℤ) :
    ∃ T : Finset (ℕ × ℕ), (∀ t ∈ T, t.1 ≤ Nat.log 2 (n + 1) ∧ t.2 ≤ n) ∧
      T.card ≤ 2 * (Nat.log 2 (n + 1) + 1) ∧
      ∑ p ∈ (V ∩ Finset.Icc l u).filter (fun p => p % q = a ∧ n < 3 * p ∧ 3 * p < 2 * n ∧
          n < (n - p).minFac ^ 5 ∧ (n - p).minFac ≤ z ∧ Squarefree (n - p) ∧
          ArithmeticFunction.cardFactors (n - p) = j), f p
        = ∑ t ∈ T, ∑ p ∈ fibX n q a j t.1 t.2 V ∩ Finset.Icc l u, f p := by
  obtain ⟨T, hT1, hT2, hT3⟩ := dyadic_blocks_nat (min z n + 1) 0 0 (min z n + 1) le_rfl
  simp only [pow_zero, mul_one, zero_le, true_and] at hT1 hT3
  have hT1' : ∀ t ∈ T, t.1 ≤ Nat.log 2 (n + 1) ∧ t.2 ≤ n := by
    intro t ht
    have h := hT1 t ht
    have hpos : 1 ≤ 2 ^ t.1 := Nat.one_le_two_pow
    have hmin : min z n ≤ n := min_le_right z n
    constructor
    · apply Nat.le_log_of_pow_le (by norm_num)
      have : 2 ^ t.1 ≤ (t.2 + 1) * 2 ^ t.1 := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      omega
    · have : t.2 + 1 ≤ (t.2 + 1) * 2 ^ t.1 := Nat.le_mul_of_pos_right _ hpos
      omega
  refine ⟨T, hT1', G10_card_le T _ (fun t ht => (hT1' t ht).1) hT2, ?_⟩
  set W := (V ∩ Finset.Icc l u).filter (fun p => p % q = a ∧ n < 3 * p ∧ 3 * p < 2 * n ∧
    n < (n - p).minFac ^ 5 ∧ Squarefree (n - p) ∧
    ArithmeticFunction.cardFactors (n - p) = j) with hW
  have hfib : ∀ t : ℕ × ℕ, fibX n q a j t.1 t.2 V ∩ Finset.Icc l u
      = W.filter (fun p => (n - p).minFac / 2 ^ t.1 = t.2) := by
    intro t
    ext p
    simp only [fibX, hW, Finset.mem_inter, Finset.mem_filter]
    tauto
  simp only [hfib]
  rw [G10_swap T W (fun p => (n - p).minFac) f]
  have hL : (V ∩ Finset.Icc l u).filter (fun p => p % q = a ∧ n < 3 * p ∧ 3 * p < 2 * n ∧
          n < (n - p).minFac ^ 5 ∧ (n - p).minFac ≤ z ∧ Squarefree (n - p) ∧
          ArithmeticFunction.cardFactors (n - p) = j)
      = W.filter (fun p => (n - p).minFac ≤ z) := by
    ext p
    simp only [hW, Finset.mem_filter]
    tauto
  rw [hL, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [hT3]
  have hp' := (Finset.mem_filter.mp hp).2
  have hpn : p < n := by omega
  have hmf : (n - p).minFac ≤ n - p := Nat.minFac_le (by omega)
  by_cases hz : (n - p).minFac ≤ z
  · have hlt : (n - p).minFac < min z n + 1 := by
      have := le_min hz (hmf.trans (Nat.sub_le n p))
      omega
    rw [ite_eq_left_iff.mpr (fun h => absurd hz h), ite_eq_left_iff.mpr (fun h => absurd hlt h)]
    simp
  · have hlt : ¬ (n - p).minFac < min z n + 1 := by
      intro h
      have := min_le_left z n
      omega
    rw [ite_eq_right_iff.mpr (fun h => absurd h hz), ite_eq_right_iff.mpr (fun h => absurd h hlt)]
    simp

theorem G11_bset_filter_eq (n : ℕ) (E : Finset ℕ) (l u q a z j : ℕ) :
    (Bset n E l u q a z j).filter (fun k => 2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)) =
      (Xpart n E ∩ Finset.Icc l u).filter (fun p => p % q = a ∧ n < 3 * p ∧ 3 * p < 2 * n ∧
          n < (n - p).minFac ^ 5 ∧ (n - p).minFac ≤ z ∧ Squarefree (n - p) ∧
          ArithmeticFunction.cardFactors (n - p) = j) := by
  ext p
  simp only [Bset, Xpart, prog, Finset.mem_filter, Finset.mem_inter, Finset.mem_Icc]
  tauto

theorem G11_count_le (n : ℕ) (hn : 256 ≤ n) :
    2 * ((Nat.log 2 (n + 1) : ℝ) + 1) ≤ 10 * Real.log (n : ℝ) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog1 : 1 ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le hnpos]
    have : (256 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [Real.exp_one_lt_three]
  have hlogn1 : Real.log ((n : ℝ) + 1) ≤ 2 * Real.log (n : ℝ) := by
    have hn256R : (256 : ℝ) ≤ n := by exact_mod_cast hn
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
  linarith only [hlogn1, hnatlog2, hlog1]

theorem G11_prod_le (n : ℕ) (hn : 256 ≤ n)
    (hlog3 : (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (1 / 8 : ℝ)) :
    (10 * Real.log (n : ℝ)) * (22 * (n : ℝ) ^ (1 / 8 : ℝ) * (21 * Real.log (n : ℝ)))
      ≤ 4620 * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog1 : 1 ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le hnpos]
    have : (256 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [Real.exp_one_lt_three]
  have hlogpos : 0 < Real.log (n : ℝ) := by linarith
  have hLpos : 0 < (Real.log (n : ℝ)) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hlogpos _
  have hL_le_log : (Real.log (n : ℝ)) ^ (1 / 8 : ℝ) ≤ Real.log (n : ℝ) := by
    calc (Real.log (n : ℝ)) ^ (1 / 8 : ℝ) ≤ (Real.log (n : ℝ)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hlog1 (by norm_num)
      _ = Real.log (n : ℝ) := Real.rpow_one _
  have hsq_le : (Real.log (n : ℝ)) ^ 2 * (Real.log (n : ℝ)) ^ (1 / 8 : ℝ)
      ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
    calc (Real.log (n : ℝ)) ^ 2 * (Real.log (n : ℝ)) ^ (1 / 8 : ℝ)
        ≤ (Real.log (n : ℝ)) ^ 2 * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_left hL_le_log (by positivity)
      _ = (Real.log (n : ℝ)) ^ 3 := by ring
      _ ≤ (n : ℝ) ^ (1 / 8 : ℝ) := hlog3
  have hsplit : (n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hnpos]
    norm_num
  rw [le_div_iff₀ hLpos]
  have hleft : (10 * Real.log (n : ℝ)) * (22 * (n : ℝ) ^ (1 / 8 : ℝ) * (21 * Real.log (n : ℝ))) *
        (Real.log (n : ℝ)) ^ (1 / 8 : ℝ) =
      4620 * (n : ℝ) ^ (1 / 8 : ℝ) *
        ((Real.log (n : ℝ)) ^ 2 * (Real.log (n : ℝ)) ^ (1 / 8 : ℝ)) := by
    ring
  rw [hleft, ← hsplit]
  have := mul_le_mul_of_nonneg_left hsq_le
    (show 0 ≤ 4620 * (n : ℝ) ^ (1 / 8 : ℝ) by positivity)
  linarith

theorem fib_X_bound (n : ℕ) (hn : 256 ≤ n)
    (hlog3 : (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (1 / 8 : ℝ))
    (E : Finset ℕ) (ε : ℕ → ℤ)
    (hfib : ∀ q a j m i l u : ℕ,
      1 ≤ q → q ≤ ⌊Real.log ((n : ℝ) + 2)⌋₊ → a < q → j ≤ 4 →
      m ≤ Nat.log 2 (n + 1) → i ≤ n →
      |((∑ p ∈ fibX n q a j m i (Xpart n E) ∩ Finset.Icc l u, ε p : ℤ) : ℝ)|
        ≤ 22 * (n : ℝ) ^ (1 / 8 : ℝ) * (21 * Real.log (n : ℝ)))
    (l u q a z j : ℕ) (hq : 0 < q) (hqL : q ≤ ⌊Real.log ((n : ℝ) + 2)⌋₊) (ha : a < q)
    (hj : j ≤ 4) :
    |∑ p ∈ (Bset n E l u q a z j).filter (fun k => 2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)),
      (ε p : ℝ)|
      ≤ 4620 * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog1 : 1 ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le hnpos]
    have : (256 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [Real.exp_one_lt_three]
  rw [G11_bset_filter_eq]
  obtain ⟨T, hT, hTc, hsum⟩ := fib_dyadic_decomp n q a j z l u (Xpart n E) ε
  rw [← Int.cast_sum, hsum, Int.cast_sum]
  have hB : 0 ≤ 22 * (n : ℝ) ^ (1 / 8 : ℝ) * (21 * Real.log (n : ℝ)) := by
    have h0 : 0 ≤ (n : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_nonneg hnpos.le _
    have h1 : 0 ≤ Real.log (n : ℝ) := by linarith
    positivity
  have hterm : ∀ t ∈ T,
      |((∑ p ∈ fibX n q a j t.1 t.2 (Xpart n E) ∩ Finset.Icc l u, ε p : ℤ) : ℝ)|
        ≤ 22 * (n : ℝ) ^ (1 / 8 : ℝ) * (21 * Real.log (n : ℝ)) := fun t ht =>
    hfib q a j t.1 t.2 l u (by omega) hqL ha hj (hT t ht).1 (hT t ht).2
  have hTcR : (T.card : ℝ) ≤ 10 * Real.log (n : ℝ) := by
    have h1 : (T.card : ℝ) ≤ 2 * ((Nat.log 2 (n + 1) : ℝ) + 1) := by exact_mod_cast hTc
    linarith [G11_count_le n hn]
  calc |∑ t ∈ T, ((∑ p ∈ fibX n q a j t.1 t.2 (Xpart n E) ∩ Finset.Icc l u, ε p : ℤ) : ℝ)|
      ≤ ∑ t ∈ T, |((∑ p ∈ fibX n q a j t.1 t.2 (Xpart n E) ∩ Finset.Icc l u, ε p : ℤ) : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t ∈ T, 22 * (n : ℝ) ^ (1 / 8 : ℝ) * (21 * Real.log (n : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (T.card : ℝ) * (22 * (n : ℝ) ^ (1 / 8 : ℝ) * (21 * Real.log (n : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (10 * Real.log (n : ℝ)) * (22 * (n : ℝ) ^ (1 / 8 : ℝ) * (21 * Real.log (n : ℝ))) :=
        mul_le_mul_of_nonneg_right hTcR hB
    _ ≤ 4620 * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) := G11_prod_le n hn hlog3

/-! ## Group 13: fibre conjunct, reflected part and assembly -/

theorem fib_Y_bound (Ccore : ℝ) (hC : 0 ≤ Ccore) (n : ℕ) (hn : 256 ≤ n) (E : Finset ℕ)
    (hEsub : E ⊆ Finset.range (n + 1)) (hEprime : ∀ p ∈ E, Nat.Prime p) (ε : ℕ → ℤ)
    (hprogY : ∀ l u q r : ℕ, l ≤ u → u ≤ n → 0 < q → r < q →
      |((∑ k ∈ Ypart n E ∩ prog l u q r, ε k : ℤ) : ℝ)|
        ≤ Ccore * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ))
    (l u q a z j : ℕ) (hlu : l ≤ u) (hun : u ≤ n) (hq : 0 < q) (ha : a < q) :
    |∑ p ∈ (Bset n E l u q a z j).filter (fun k => n < 2 * k ∧ n - k ∈ E), (ε (n - p) : ℝ)|
      ≤ Ccore * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) := by
  have hs0 : 0 ≤ Ccore * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) := by
    have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
    positivity
  by_cases hj : j ≠ 1
  · have hempty : (Bset n E l u q a z j).filter (fun k => n < 2 * k ∧ n - k ∈ E) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro p hp
      simp only [Bset, Finset.mem_filter, Finset.mem_inter] at hp
      have hpr := hEprime _ hp.2.2
      exact hj (hp.1.2.2.2.2.2.2 ▸ ArithmeticFunction.cardFactors_apply_prime hpr)
    rw [hempty, Finset.sum_empty, abs_zero]
    exact hs0
  obtain rfl : j = 1 := not_not.mp hj
  have hr'q : (n + (q - a)) % q < q := Nat.mod_lt _ hq
  have hsum : ∑ p ∈ (Bset n E l u q a z 1).filter (fun k => n < 2 * k ∧ n - k ∈ E),
        (ε (n - p) : ℝ)
      = ((∑ k ∈ Ypart n E ∩ prog (max (n - u) (n / 3 + 1)) (min (n - l) z) q
          ((n + (q - a)) % q), ε k : ℤ) : ℝ) := by
    rw [Int.cast_sum]
    apply Finset.sum_nbij' (fun p => n - p) (fun m => n - m)
    · intro p hp
      simp only [Bset, prog, Finset.mem_filter, Finset.mem_inter, Finset.mem_Icc] at hp
      have hpn : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hEsub hp.1.1.1))
      have hm := hEprime _ hp.2.2
      have hmf : (n - p).minFac = n - p := hm.minFac_eq
      rw [hmf] at hp
      simp only [Ypart, prog, Finset.mem_filter, Finset.mem_inter, Finset.mem_Icc,
        max_le_iff, le_min_iff]
      refine ⟨⟨hp.2.2, by omega, by rw [Nat.sub_sub_self hpn]; exact hp.1.1.1⟩,
        ⟨⟨by omega, by omega⟩, by omega, hp.1.2.2.2.2.1⟩, ?_⟩
      exact (refl_mod hpn ha).mpr hp.1.1.2.2
    · intro m hm
      simp only [Ypart, prog, Finset.mem_filter, Finset.mem_inter, Finset.mem_Icc,
        max_le_iff, le_min_iff] at hm
      have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hEsub hm.1.1))
      have hmp := hEprime _ hm.1.1
      have h2 := hmp.two_le
      have h5 : 3 * m ≤ m ^ 5 := by
        have h16 : 2 ^ 4 ≤ m ^ 4 := Nat.pow_le_pow_left h2 4
        rw [pow_succ]
        nlinarith
      have hres : (n - m) % q = a := by
        apply (refl_mod (Nat.sub_le n m) ha).mp
        rw [Nat.sub_sub_self hmn]
        exact hm.2.2
      simp only [Bset, prog, Finset.mem_filter, Finset.mem_inter, Finset.mem_Icc,
        Nat.sub_sub_self hmn, hmp.minFac_eq]
      refine ⟨⟨⟨hm.1.2.2, ⟨by omega, by omega⟩, hres⟩, by omega, by omega, by omega,
        hm.2.1.2.2, hmp.squarefree, ArithmeticFunction.cardFactors_apply_prime hmp⟩,
        by omega, hm.1.1⟩
    · intro p hp
      have hp' := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      have hpn : p ≤ n :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (hEsub (Finset.mem_inter.mp hp').1))
      exact Nat.sub_sub_self hpn
    · intro m hm
      have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp
        (hEsub (Finset.mem_filter.mp (Finset.mem_inter.mp hm).1).1))
      exact Nat.sub_sub_self hmn
    · intro p _
      rfl
  rw [hsum]
  by_cases hle : max (n - u) (n / 3 + 1) ≤ min (n - l) z
  · exact hprogY _ _ q _ hle (le_trans (min_le_left _ _) (Nat.sub_le n l)) hq hr'q
  · have hemp : prog (max (n - u) (n / 3 + 1)) (min (n - l) z) q ((n + (q - a)) % q) = ∅ := by
      unfold prog
      rw [Finset.Icc_eq_empty hle, Finset.filter_empty]
    rw [hemp, Finset.inter_empty, Finset.sum_empty, Int.cast_zero, abs_zero]
    exact hs0

theorem fib_conj (Ccore : ℝ) (hC : 0 ≤ Ccore) (n : ℕ) (hn : 256 ≤ n)
    (hlog3 : (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (1 / 8 : ℝ))
    (E : Finset ℕ) (hEsub : E ⊆ Finset.range (n + 1)) (hEprime : ∀ p ∈ E, Nat.Prime p)
    (ε : ℕ → ℤ) (hε : ∀ k ∈ Xpart n E, ε k = 1 ∨ ε k = -1)
    (hprogY : ∀ l u q r : ℕ, l ≤ u → u ≤ n → 0 < q → r < q →
      |((∑ k ∈ Ypart n E ∩ prog l u q r, ε k : ℤ) : ℝ)|
        ≤ Ccore * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ))
    (hfib : ∀ q a j m i l u : ℕ,
      1 ≤ q → q ≤ ⌊Real.log ((n : ℝ) + 2)⌋₊ → a < q → j ≤ 4 →
      m ≤ Nat.log 2 (n + 1) → i ≤ n →
      |((∑ p ∈ fibX n q a j m i (Xpart n E) ∩ Finset.Icc l u, ε p : ℤ) : ℝ)|
        ≤ 22 * (n : ℝ) ^ (1 / 8 : ℝ) * (21 * Real.log (n : ℝ))) :
    ∀ l u q a z j : ℕ, l ≤ u → u ≤ n → 0 < q → (q : ℝ) ≤ Real.log ((n : ℝ) + 2) →
      a < q → j ≤ 4 →
      |2 * ((Uof n E ε ∩ Bset n E l u q a z j).card : ℝ) - ((Bset n E l u q a z j).card : ℝ)|
        ≤ (Ccore + 4621) * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) := by
  intro l u q a z j hlu hun hq hqlog ha hj
  have hqL : q ≤ ⌊Real.log ((n : ℝ) + 2)⌋₊ := Nat.le_floor hqlog
  have hBE : Bset n E l u q a z j ⊆ E := fun p hp =>
    (Finset.mem_inter.mp (Finset.mem_filter.mp hp).1).1
  rw [two_card_sub_U n E hEsub ε hε _ hBE]
  have hsplit := chi_sum_split n E ε (Bset n E l u q a z j) (fun _ => (1 : ℝ))
  simp only [mul_one] at hsplit
  rw [hsplit]
  have h1 := abs_le.mp (fib_X_bound n hn hlog3 E ε hfib l u q a z j hq hqL ha hj)
  have h2 := abs_le.mp (fib_Y_bound Ccore hC n hn E hEsub hEprime ε hprogY l u q a z j hlu hun hq ha)
  have h3 : |∑ p ∈ (Bset n E l u q a z j).filter (fun k => 2 * k = n), (1 : ℝ)| ≤ 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast mid_card_le_one n _
  have h3' := abs_le.mp h3
  have hs1 := scale_ge_one n hn
  have e : (Ccore + 4621) * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
      = 4620 * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
        + Ccore * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
        + (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) := by ring
  rw [e, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3'.1, h3'.2]

/-! ## Assembly of the prime case -/

theorem main_prime_case2 :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ N₀, Even n →
      ∀ E : Finset ℕ, E ⊆ Finset.range (n + 1) → (∀ p ∈ E, Nat.Prime p) →
        ∃ U : Finset ℕ, U ⊆ E ∧ (∀ p ∈ U, n - p ∉ U) ∧
          (∀ l u q r : ℕ, l ≤ u → u ≤ n → 0 < q → r < q →
            |2 * ((U ∩ prog l u q r).card : ℝ) - ((E ∩ prog l u q r).card : ℝ)|
              ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)) ∧
          (∀ l u q a z j : ℕ, l ≤ u → u ≤ n → 0 < q → (q : ℝ) ≤ Real.log ((n : ℝ) + 2) →
            a < q → j ≤ 4 →
            |2 * ((U ∩ Bset n E l u q a z j).card : ℝ) - ((Bset n E l u q a z j).card : ℝ)|
              ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)) ∧
          (∀ l u q d r : ℕ, l ≤ u → u ≤ n → 0 < q → 0 < d →
            (q : ℝ) ≤ Real.log ((n : ℝ) + 2) → (d : ℝ) ≤ Real.log ((n : ℝ) + 2) → r < q →
            ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ useMu : Bool,
              |∑ p ∈ E.filter (fun p => l < p ∧ p ≤ u ∧ p < n ∧ p % q = r ∧ d ^ 2 ∣ n - p),
                (2 * (if p ∈ U then (1 : ℝ) else 0) - 1) * powerTestVal n d p useMu t|
                ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)) := by
  obtain ⟨Ccore, hCcore, Nc, hNc256, hcore⟩ := coloring_core
  obtain ⟨N₃, _, hlog3⟩ := log_cube_le_rpow_threshold
  refine ⟨2 * Ccore + 4621, by positivity, max Nc N₃, ?_, ?_⟩
  · have := le_max_left Nc N₃
    omega
  intro n hn _ E hEsub hEprime
  have hnc : Nc ≤ n := le_trans (le_max_left _ _) hn
  have hn3 : N₃ ≤ n := le_trans (le_max_right _ _) hn
  have hn256 : 256 ≤ n := le_trans hNc256 hnc
  have hl3 := hlog3 n hn3
  obtain ⟨ε, hε, hprog, hlayer, hfib⟩ := hcore n hnc E hEsub hEprime
  have hprogY : ∀ l u q r : ℕ, l ≤ u → u ≤ n → 0 < q → r < q →
      |((∑ k ∈ Ypart n E ∩ prog l u q r, ε k : ℤ) : ℝ)|
        ≤ Ccore * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) :=
    fun l u q r hlu hun hq hr => (hprog l u q r hlu hun hq hr).2
  have hs0 : 0 ≤ (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) := by positivity
  have hmono : ∀ c : ℝ, c ≤ 2 * Ccore + 4621 → ∀ x : ℝ,
      x ≤ c * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) →
      x ≤ (2 * Ccore + 4621) * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) := by
    intro c hc x hx
    refine hx.trans ?_
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hc hs0
  refine ⟨Uof n E ε, Uof_subset n E ε, Uof_refl n E hEsub ε, ?_, ?_, ?_⟩
  · intro l u q r hlu hun hq hr
    exact hmono _ (by linarith) _
      (prog_conj Ccore hCcore.le n hn256 E hEsub ε hε hprog l u q r hlu hun hq hr)
  · intro l u q a z j hlu hun hq hqlog ha hj
    exact hmono _ (by linarith) _
      (fib_conj Ccore hCcore.le n hn256 hl3 E hEsub hEprime ε hε hprogY hfib
        l u q a z j hlu hun hq hqlog ha hj)
  · intro l u q d r hlu hun hq hd hqlog hdlog hr t ht0 ht1 useMu
    exact hmono _ (by linarith) _
      (liou_conj Ccore hCcore.le n hn256 hl3 E hEsub hEprime ε hε hprogY hlayer
        l u q d r hlu hun hq hd hqlog hdlog hr t ht0 ht1 useMu)

end Conjectures.Goldbach.RedARoughFactorFiberShadow_aux

theorem Conjectures.Goldbach.RedARoughFactorFiberShadow : (by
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
            ∀ l u q a z j : ℕ, l ≤ u → u ≤ n → 0 < q → (q : ℝ) ≤ Real.log (n+2 : ℕ) →
              a < q → j ≤ 4 →
              let B := (E ∩ prog l u q a).filter (fun p => n < 3*p ∧ 3*p < 2*n ∧
                n < (n-p).minFac^5 ∧ (n-p).minFac ≤ z ∧ Squarefree (n-p) ∧
                ArithmeticFunction.cardFactors (n-p) = j)
              |2*((U ∩ B).card : ℝ) - (B.card : ℝ)| ≤
                C*(n : ℝ)^(1/4 : ℝ)/(Real.log n)^(1/8 : ℝ)) ∧
          ((∀ p ∈ E, Nat.Prime p) →
            ∀ l u q d r : ℕ, l ≤ u → u ≤ n → 0 < q → 0 < d →
              (q:ℝ) ≤ Real.log ((n:ℝ)+2) → (d:ℝ) ≤ Real.log ((n:ℝ)+2) → r < q →
              ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ useMu : Bool,
                let T := E.filter (fun p => l < p ∧ p ≤ u ∧ p < n ∧ p % q = r ∧ d^2 ∣ n-p)
                |∑ p ∈ T, (2*(if p ∈ U then (1:ℝ) else 0)-1)*powerTest n d p useMu t|
                  ≤ C*(n:ℝ)^(1/4:ℝ)/(Real.log n)^(1/8:ℝ))) := by
  classical
  obtain ⟨Cg, hCg, Ng, hgen⟩ := Conjectures.Goldbach.RedTeamAGeometryProgressionShadow_aux.result
  obtain ⟨Cp, hCp, Np, hNp4, hprime⟩ :=
    Conjectures.Goldbach.RedARoughFactorFiberShadow_aux.main_prime_case2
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
  have h2 : Cp * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) ≤
      max Cg Cp * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  by_cases hEp : ∀ p ∈ E, Nat.Prime p
  · have hnNp : Np ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    obtain ⟨U, hUE, hUref, hUprog, hUfib, hUliou⟩ := hprime n hnNp heven E hE hEp
    refine ⟨U, hUE, hUref, ?_, ?_, ?_⟩
    · intro l u q r hlu hun hq hr
      have h1 := hUprog l u q r hlu hun hq hr
      have h3 : max Cg Cp * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) ≤
          max Cg Cp * (n : ℝ) ^ (1 / 4 : ℝ) :=
        div_le_self (by positivity) hLge1
      exact ⟨(h1.trans h2).trans h3, fun _ => h1.trans h2⟩
    · intro _ l u q a z j hlu hun hq hqlog ha hj
      have e : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
      rw [e] at hqlog
      exact (hUfib l u q a z j hlu hun hq hqlog ha hj).trans h2
    · intro _ l u q d r hlu hun hq hd hqlog hdlog hr t ht0 ht1 useMu
      exact (hUliou l u q d r hlu hun hq hd hqlog hdlog hr t ht0 ht1 useMu).trans h2
  · have hnNg : Ng ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    obtain ⟨U, hUE, hUref, hUprog⟩ := hgen n hnNg heven E hE
    refine ⟨U, hUE, hUref, ?_, fun h => absurd h hEp, fun h => absurd h hEp⟩
    intro l u q r hlu hun hq hr
    obtain ⟨h1, _⟩ := hUprog l u q r hlu hun hq hr
    have h2 : Cg * (n : ℝ) ^ (1 / 4 : ℝ) ≤ max Cg Cp * (n : ℝ) ^ (1 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    exact ⟨h1.trans h2, fun h => absurd h hEp⟩
