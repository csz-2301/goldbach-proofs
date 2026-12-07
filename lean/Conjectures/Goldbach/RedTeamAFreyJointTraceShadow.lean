import Mathlib
import Conjectures.Goldbach.RedTeamAGeometryProgressionShadow

namespace Conjectures.Goldbach.RedTeamAFreyJointTraceShadow_aux

open Conjectures.Goldbach.RedTeamAGeometryProgressionShadow_aux

/-- Frey curve Frobenius trace computed via Jacobi sum. -/
def trFrey (n a ell : ℕ) : ℤ :=
  -∑ x ∈ Finset.range ell, jacobiSym ((x : ℤ) * ((x : ℤ) - a) * ((x : ℤ) - n)) ell

/-- Single trace-fiber layer set in `X` or `Y` for given `(isY, q, ell, j, r, t, s)`. -/
def freyLayer (n : ℕ) (X Y : Finset ℕ) (isY : Bool) (q ell j r : ℕ) (t s : ℤ) : Finset ℕ :=
  if isY then
    Y.filter (fun k => k < n ∧ 0 < k ∧ (n - k) % q = r ∧
      ¬ ell ∣ n * (n - k) * k ∧ ¬ j ∣ n * (n - k) * k ∧
      trFrey n (n - k) ell = t ∧ trFrey n (n - k) j = s)
  else
    X.filter (fun a => a < n ∧ 0 < a ∧ a % q = r ∧
      ¬ ell ∣ n * a * (n - a) ∧ ¬ j ∣ n * a * (n - a) ∧
      trFrey n a ell = t ∧ trFrey n a j = s)

lemma freyLayer_subset (n : ℕ) (X Y : Finset ℕ) (hYX : Y ⊆ X) (isY : Bool)
    (q ell j r : ℕ) (t s : ℤ) :
    freyLayer n X Y isY q ell j r t s ⊆ X := by
  unfold freyLayer
  split_ifs
  · exact (Finset.filter_subset _ _).trans hYX
  · exact Finset.filter_subset _ _

lemma freyLayer_disjoint (n : ℕ) (X Y : Finset ℕ) (isY : Bool) (q ell j : ℕ)
    {k1 k2 : ℕ × ℤ × ℤ} (hne : k1 ≠ k2) :
    Disjoint (freyLayer n X Y isY q ell j k1.1 k1.2.1 k1.2.2)
      (freyLayer n X Y isY q ell j k2.1 k2.2.1 k2.2.2) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  unfold freyLayer at hx1 hx2
  split_ifs at hx1 hx2
  · simp only [Finset.mem_filter] at hx1 hx2
    rcases hx1 with ⟨_, _, _, hr1, _, _, ht1, hs1⟩
    rcases hx2 with ⟨_, _, _, hr2, _, _, ht2, hs2⟩
    exact hne (Prod.ext (hr1.symm.trans hr2) (Prod.ext (ht1.symm.trans ht2) (hs1.symm.trans hs2)))
  · simp only [Finset.mem_filter] at hx1 hx2
    rcases hx1 with ⟨_, _, _, hr1, _, _, ht1, hs1⟩
    rcases hx2 with ⟨_, _, _, hr2, _, _, ht2, hs2⟩
    exact hne (Prod.ext (hr1.symm.trans hr2) (Prod.ext (ht1.symm.trans ht2) (hs1.symm.trans hs2)))

lemma blk_disjoint_of_ne (Z : Finset ℕ) (e : ℕ) {m1 m2 : ℕ} (hne : m1 ≠ m2) :
    Disjoint (blk Z e m1) (blk Z e m2) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  unfold blk at hx1 hx2
  simp only [Finset.mem_filter] at hx1 hx2
  exact hne (hx1.2.symm.trans hx2.2)

lemma sum_biUnion_le_nonneg {α β : Type} [DecidableEq α] [DecidableEq β]
    (I : Finset α) (t : α → Finset β) (f : β → ℝ)
    (hf : ∀ a ∈ I, ∀ b ∈ t a, 0 ≤ f b) :
    ∑ b ∈ I.biUnion t, f b ≤ ∑ a ∈ I, ∑ b ∈ t a, f b := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ ∑ b ∈ t a, f b + ∑ b ∈ s.biUnion t, f b := by
      have hsub := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hinter : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b :=
        Finset.sum_nonneg (fun b hb => hf a (Finset.mem_insert_self a s) b (Finset.mem_inter.mp hb).1)
      linarith
    have h2 := ih (fun x hx b hb => hf x (Finset.mem_insert_of_mem hx) b hb)
    linarith

lemma gcost_mul_two (K t : ℝ) : gcost (2 * K) t = 2 * gcost K t := by
  unfold gcost
  split_ifs <;> ring

lemma gcost_nonneg {K t : ℝ} (hK : 0 < K) (ht : 0 < t) : 0 ≤ gcost K t := by
  unfold gcost
  split_ifs
  · positivity
  · have h1 : (1 : ℝ) ≤ 2 + 1 / t := by
      have : (0 : ℝ) < 1 / t := by positivity
      linarith
    exact mul_nonneg hK.le (Real.log_nonneg h1)

lemma gcost_antitone {K t1 t2 : ℝ} (hK : 0 < K) (ht1 : 0 < t1) (hle : t1 ≤ t2) :
    gcost K t2 ≤ gcost K t1 := by
  have ht2 : 0 < t2 := ht1.trans_le hle
  unfold gcost
  by_cases h2 : 2 ≤ t2
  · by_cases h1 : 2 ≤ t1
    · rw [ite_eq_left h2, ite_eq_left h1]
      apply mul_le_mul_of_nonneg_left _ hK.le
      apply Real.exp_le_exp.mpr
      have hsq : t1 ^ 2 ≤ t2 ^ 2 := by nlinarith
      linarith
    · rw [ite_eq_left h2, ite_eq_right h1]
      apply mul_le_mul_of_nonneg_left _ hK.le
      have hexp : Real.exp (-(t2 ^ 2) / 9) ≤ Real.exp (-(4 / 9 : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have : (4 : ℝ) ≤ t2 ^ 2 := by nlinarith
        linarith
      have hlog : Real.log (5 / 2 : ℝ) ≤ Real.log (2 + 1 / t1) := by
        apply Real.log_le_log (by norm_num)
        have ht1' : t1 < 2 := lt_of_not_ge h1
        have hinv : (1 / 2 : ℝ) ≤ 1 / t1 := by
          rw [div_le_div_iff₀ (by norm_num) ht1]
          linarith
        linarith
      have hmid : Real.exp (-(4 / 9 : ℝ)) ≤ Real.log (5 / 2 : ℝ) := by
        have h1' : Real.exp (-(4 / 9 : ℝ)) ≤ (7 / 10 : ℝ) := by
          have hadd := Real.add_one_le_exp (4 / 9 : ℝ)
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
          linarith
        have h2' : (7 / 10 : ℝ) ≤ Real.log (5 / 2 : ℝ) := by
          rw [Real.le_log_iff_exp_le (by norm_num)]
          have hlt : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
          have h7 : Real.exp (7 / 10 : ℝ) ^ 10 = Real.exp 7 := by
            rw [← Real.exp_nat_mul]; norm_num
          have h7b : Real.exp 7 = Real.exp 1 ^ 7 := by
            rw [← Real.exp_nat_mul]; norm_num
          have hpow : Real.exp (7 / 10 : ℝ) ^ 10 ≤ (5 / 2 : ℝ) ^ 10 := by
            rw [h7, h7b]
            have h10 : Real.exp 1 ^ 7 < (2.7182818286 : ℝ) ^ 7 :=
              pow_lt_pow_left₀ hlt (Real.exp_pos 1).le (by norm_num)
            have hnum : (2.7182818286 : ℝ) ^ 7 < (5 / 2 : ℝ) ^ 10 := by norm_num
            linarith
          exact (pow_le_pow_iff_left₀ (Real.exp_pos (7 / 10 : ℝ)).le
            (by norm_num : (0 : ℝ) ≤ 5 / 2) (show 10 ≠ 0 by norm_num)).mp hpow
        linarith
      linarith
  · have h1 : ¬ 2 ≤ t1 := fun h => h2 (h.trans hle)
    rw [ite_eq_right h2, ite_eq_right h1]
    apply mul_le_mul_of_nonneg_left _ hK.le
    apply Real.log_le_log (by positivity)
    have hinv : 1 / t2 ≤ 1 / t1 := one_div_le_one_div_of_le ht1 hle
    linarith

lemma gcost_min_le {K a b : ℝ} (hK : 0 < K) (ha : 0 < a) (hb : 0 < b) :
    gcost K (min a b) ≤ gcost K a + gcost K b := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab]
    linarith [gcost_nonneg hK hb]
  · rw [min_eq_right hba]
    linarith [gcost_nonneg hK ha]

/-- Keys `(r, t, s)` realized by elements of `X` or `Y`. -/
def freyKeys (n : ℕ) (X Y : Finset ℕ) (isY : Bool) (q ell j : ℕ) : Finset (ℕ × ℤ × ℤ) :=
  if isY then
    Y.image (fun k => ((n - k) % q, trFrey n (n - k) ell, trFrey n (n - k) j))
  else
    X.image (fun a => (a % q, trFrey n a ell, trFrey n a j))

lemma mem_freyKeys_of_nonempty {n : ℕ} {X Y : Finset ℕ} {isY : Bool} {q ell j r : ℕ} {t s : ℤ}
    (hne : (freyLayer n X Y isY q ell j r t s).Nonempty) :
    (r, t, s) ∈ freyKeys n X Y isY q ell j := by
  rcases hne with ⟨a, ha⟩
  unfold freyLayer at ha
  unfold freyKeys
  split_ifs at ha ⊢
  · simp only [Finset.mem_filter] at ha
    rw [Finset.mem_image]
    exact ⟨a, ha.1, Prod.ext ha.2.2.2.1 (Prod.ext ha.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2)⟩
  · simp only [Finset.mem_filter] at ha
    rw [Finset.mem_image]
    exact ⟨a, ha.1, Prod.ext ha.2.2.2.1 (Prod.ext ha.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2)⟩

/-- For fixed `(isY, q, ell, j, e)`, full dyadic blocks of `freyLayer` across all realized `(r, t, s)`
    and `m` are pairwise disjoint subsets of `X` of size `2 ^ e`. -/
def freyGroup (n : ℕ) (X Y : Finset ℕ) (isY : Bool) (q ell j e : ℕ) : Finset (Finset ℕ) :=
  ((freyKeys n X Y isY q ell j).product (Finset.range (X.card + 1))).biUnion
    (fun p =>
      let W := freyLayer n X Y isY q ell j p.1.1 p.1.2.1 p.1.2.2
      if (p.2 + 1) * 2 ^ e ≤ W.card then {blk W e p.2} else ∅)

lemma freyGroup_mem_info (hD : DyadicProp) (n : ℕ) (X Y : Finset ℕ) (hYX : Y ⊆ X)
    (isY : Bool) (q ell j e : ℕ) {S : Finset ℕ}
    (hS : S ∈ freyGroup n X Y isY q ell j e) :
    S ⊆ X ∧ S.card = 2 ^ e := by
  unfold freyGroup at hS
  simp only [Finset.mem_biUnion] at hS
  rcases hS with ⟨⟨key, m⟩, _, hmem⟩
  split_ifs at hmem with hfull
  · simp only [Finset.mem_singleton] at hmem
    subst hmem
    refine ⟨?_, hD.1 _ e m hfull⟩
    unfold blk
    exact (Finset.filter_subset _ _).trans (freyLayer_subset n X Y hYX isY q ell j key.1 key.2.1 key.2.2)
  · simp at hmem

lemma freyGroup_card_mul_le (hD : DyadicProp) (n : ℕ) (X Y : Finset ℕ) (hYX : Y ⊆ X)
    (isY : Bool) (q ell j e : ℕ) :
    (freyGroup n X Y isY q ell j e).card * 2 ^ e ≤ X.card := by
  have hdisj : Set.PairwiseDisjoint (freyGroup n X Y isY q ell j e : Set (Finset ℕ)) id := by
    intro S1 hS1 S2 hS2 hne
    rw [Finset.mem_coe] at hS1 hS2
    unfold freyGroup at hS1 hS2
    simp only [Finset.mem_biUnion] at hS1 hS2
    rcases hS1 with ⟨⟨k1, m1⟩, _, hm1⟩
    rcases hS2 with ⟨⟨k2, m2⟩, _, hm2⟩
    split_ifs at hm1 with hf1
    · split_ifs at hm2 with hf2
      · simp only [Finset.mem_singleton] at hm1 hm2
        subst hm1; subst hm2
        by_cases hk : k1 = k2
        · subst hk
          have hmne : m1 ≠ m2 := fun h => hne (by subst h; rfl)
          exact blk_disjoint_of_ne _ e hmne
        · have hd := freyLayer_disjoint n X Y isY q ell j hk
          exact hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      · simp at hm2
    · simp at hm1
  have hsub : (freyGroup n X Y isY q ell j e).biUnion id ⊆ X := by
    intro x hx
    simp only [Finset.mem_biUnion, id_eq] at hx
    rcases hx with ⟨S, hS, hxS⟩
    exact (freyGroup_mem_info hD n X Y hYX isY q ell j e hS).1 hxS
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj] at hcard
  simp only [id_eq] at hcard
  have hsum : ∑ S ∈ freyGroup n X Y isY q ell j e, S.card =
      (freyGroup n X Y isY q ell j e).card * 2 ^ e := by
    rw [Finset.sum_congr rfl (fun S hS => (freyGroup_mem_info hD n X Y hYX isY q ell j e hS).2)]
    simp
  omega

/-- All Frey trace dyadic blocks at level `e`. -/
noncomputable def freyLevel (n : ℕ) (X Y : Finset ℕ) (e : ℕ) : Finset (Finset ℕ) :=
  let Q := Nat.log 2 n
  let P := ⌊(n : ℝ) ^ (1 / 100 : ℝ)⌋₊
  ((((Finset.univ : Finset Bool).product (Finset.Icc 1 Q)).product
      (Finset.Icc 1 P)).product (Finset.Icc 1 P)).biUnion
    (fun p => freyGroup n X Y p.1.1.1 p.1.1.2 p.1.2 p.2 e)

lemma freyLevel_mem_info (hD : DyadicProp) (n : ℕ) (X Y : Finset ℕ) (hYX : Y ⊆ X)
    (e : ℕ) {S : Finset ℕ} (hS : S ∈ freyLevel n X Y e) :
    S ⊆ X ∧ S.card = 2 ^ e := by
  unfold freyLevel at hS
  simp only [Finset.mem_biUnion] at hS
  rcases hS with ⟨⟨⟨⟨isY, q⟩, ell⟩, j⟩, _, hmem⟩
  exact freyGroup_mem_info hD n X Y hYX isY q ell j e hmem

lemma freyLevel_card_le (hD : DyadicProp) (n : ℕ) (X Y : Finset ℕ) (hYX : Y ⊆ X) (e : ℕ) :
    ((freyLevel n X Y e).card : ℝ) * (2 : ℝ) ^ e ≤
      2 * (Nat.log 2 n : ℝ) * (⌊(n : ℝ) ^ (1 / 100 : ℝ)⌋₊ : ℝ) ^ 2 * (X.card : ℝ) := by
  let Q := Nat.log 2 n
  let P := ⌊(n : ℝ) ^ (1 / 100 : ℝ)⌋₊
  let I := (((Finset.univ : Finset Bool).product (Finset.Icc 1 Q)).product
      (Finset.Icc 1 P)).product (Finset.Icc 1 P)
  have h1 : (freyLevel n X Y e).card ≤ ∑ p ∈ I, (freyGroup n X Y p.1.1.1 p.1.1.2 p.1.2 p.2 e).card :=
    Finset.card_biUnion_le
  have h2 : (freyLevel n X Y e).card * 2 ^ e ≤
      ∑ p ∈ I, (freyGroup n X Y p.1.1.1 p.1.1.2 p.1.2 p.2 e).card * 2 ^ e := by
    rw [← Finset.sum_mul]
    exact Nat.mul_le_mul_right _ h1
  have h3 : ∑ p ∈ I, (freyGroup n X Y p.1.1.1 p.1.1.2 p.1.2 p.2 e).card * 2 ^ e ≤
      ∑ _p ∈ I, X.card :=
    Finset.sum_le_sum (fun p _ => freyGroup_card_mul_le hD n X Y hYX p.1.1.1 p.1.1.2 p.1.2 p.2 e)
  have hI : I.card = 2 * Q * P ^ 2 := by
    simp [I, Finset.card_product, Nat.card_Icc]
    ring
  have hnat : (freyLevel n X Y e).card * 2 ^ e ≤ 2 * Q * P ^ 2 * X.card := by
    calc (freyLevel n X Y e).card * 2 ^ e
        ≤ ∑ _p ∈ I, X.card := h2.trans h3
      _ = I.card * X.card := by simp
      _ = 2 * Q * P ^ 2 * X.card := by rw [hI]
  have hreal : ((freyLevel n X Y e).card : ℝ) * (2 : ℝ) ^ e ≤
      2 * (Q : ℝ) * (P : ℝ) ^ 2 * (X.card : ℝ) := by
    exact_mod_cast hnat
  exact hreal

/-- All Frey trace dyadic blocks across all levels `e ≤ Nat.log 2 n + 1`. -/
noncomputable def freyFamily (n : ℕ) (X Y : Finset ℕ) : Finset (Finset ℕ) :=
  (Finset.range (Nat.log 2 n + 2)).biUnion (fun e => freyLevel n X Y e)

lemma freyFamily_mem_info (hD : DyadicProp) (n : ℕ) (X Y : Finset ℕ) (hYX : Y ⊆ X)
    {S : Finset ℕ} (hS : S ∈ freyFamily n X Y) :
    S ⊆ X ∧ ∃ e ∈ Finset.range (Nat.log 2 n + 2), S.card = 2 ^ e := by
  unfold freyFamily at hS
  simp only [Finset.mem_biUnion] at hS
  rcases hS with ⟨e, he, hmem⟩
  obtain ⟨hsub, hcard⟩ := freyLevel_mem_info hD n X Y hYX e hmem
  exact ⟨hsub, e, he, hcard⟩

lemma mem_freyFamily_of_blk (n : ℕ) (X Y : Finset ℕ) (hYX : Y ⊆ X)
    (isY : Bool) {q ell j r e m : ℕ} {t s : ℤ}
    (hq1 : 1 ≤ q) (hqQ : q ≤ Nat.log 2 n)
    (hell1 : 1 ≤ ell) (hellP : ell ≤ ⌊(n : ℝ) ^ (1 / 100 : ℝ)⌋₊)
    (hj1 : 1 ≤ j) (hjP : j ≤ ⌊(n : ℝ) ^ (1 / 100 : ℝ)⌋₊)
    (he : e < Nat.log 2 n + 2)
    (hfull : (m + 1) * 2 ^ e ≤ (freyLayer n X Y isY q ell j r t s).card) :
    blk (freyLayer n X Y isY q ell j r t s) e m ∈ freyFamily n X Y := by
  unfold freyFamily
  rw [Finset.mem_biUnion]
  refine ⟨e, Finset.mem_range.mpr he, ?_⟩
  unfold freyLevel
  rw [Finset.mem_biUnion]
  refine ⟨(((isY, q), ell), j), ?_, ?_⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_Icc.mpr ⟨hq1, hqQ⟩⟩, Finset.mem_Icc.mpr ⟨hell1, hellP⟩⟩, Finset.mem_Icc.mpr ⟨hj1, hjP⟩⟩
  · unfold freyGroup
    rw [Finset.mem_biUnion]
    have hne : (freyLayer n X Y isY q ell j r t s).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      rw [h0, Finset.card_empty] at hfull
      have : 0 < (m + 1) * 2 ^ e := by positivity
      omega
    have hkey : (r, t, s) ∈ freyKeys n X Y isY q ell j := mem_freyKeys_of_nonempty hne
    have hmle : m < X.card + 1 := by
      have h1 : m + 1 ≤ (m + 1) * 2 ^ e := Nat.le_mul_of_pos_right _ (by positivity)
      have h2 : (freyLayer n X Y isY q ell j r t s).card ≤ X.card :=
        Finset.card_le_card (freyLayer_subset n X Y hYX isY q ell j r t s)
      omega
    refine ⟨((r, t, s), m), Finset.mem_product.mpr ⟨hkey, Finset.mem_range.mpr hmle⟩, ?_⟩
    simp [hfull]

/-- Per-round budget for every block in `freyFamily`. -/
noncomputable def freyBudget (n : ℕ) (X : Finset ℕ) : ℝ :=
  (n : ℝ) ^ (3 / 16 : ℝ) * (X.card : ℝ) ^ (1 / 16 : ℝ) / (Real.log (n : ℝ)) ^ 2

lemma freyBudget_pos {n : ℕ} {X : Finset ℕ} (hn : 4 ≤ n) (hX : X.Nonempty) :
    0 < freyBudget n X := by
  unfold freyBudget
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hXpos : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hX
  positivity

/-- Asymptotic tail lemma: for large `n`, the total entropy cost of `freyFamily` is at most `|X| / 10`. -/
lemma frey_cost_asymptotic (K : ℝ) (hK : 0 < K) :
    ∃ N : ℕ, 256 ≤ N ∧ ∀ n ≥ N,
      let L := Real.log (n : ℝ)
      let M := 2 * (L / Real.log 2) * (n : ℝ) ^ (1 / 50 : ℝ) * (L / Real.log 2 + 2)
      2 ≤ L ∧
      M * K * Real.exp (-(L ^ 2) / 9) ≤ 1 / 20 ∧
      M * (L ^ 6 / (n : ℝ) ^ (3 / 8 : ℝ)) * (K * (2 * L + 10)) ≤ 1 / 20 := by
  have h1 : Filter.Tendsto (fun x : ℝ => Real.log x) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop
  have h2 : Filter.Tendsto (fun x : ℝ =>
      (2 * (Real.log x / Real.log 2) * x ^ (1 / 50 : ℝ) * (Real.log x / Real.log 2 + 2)) * K *
        Real.exp (-(Real.log x ^ 2) / 9)) Filter.atTop (nhds 0) := by
    have hbase : Filter.Tendsto (fun u : ℝ =>
        (2 * (u / Real.log 2) * Real.exp (u / 50) * (u / Real.log 2 + 2)) * K *
          Real.exp (-(u ^ 2) / 9)) Filter.atTop (nhds 0) := by
      have hexp : Filter.Tendsto (fun u : ℝ => u ^ 2 * Real.exp (-u / 18)) Filter.atTop (nhds 0) := by
        have ht := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
        have h18 : Filter.Tendsto (fun u : ℝ => u / 18) Filter.atTop Filter.atTop :=
          Filter.Tendsto.atTop_div_const (by norm_num) Filter.tendsto_id
        have hcomp := (ht.comp h18).const_mul (18 ^ 2 : ℝ)
        rw [mul_zero] at hcomp
        refine hcomp.congr' ?_
        filter_upwards with u
        simp only [Function.comp_apply]
        ring_nf
      refine squeeze_zero_norm' ?_ (by simpa using hexp.const_mul (20 * K))
      filter_upwards [Filter.eventually_ge_atTop (4 : ℝ)] with u hu
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
      have hdiv : u / Real.log 2 ≤ 2 * u := by rw [div_le_iff₀ (by linarith)]; nlinarith
      have hpos : 0 ≤ (2 * (u / Real.log 2) * Real.exp (u / 50) * (u / Real.log 2 + 2)) * K *
          Real.exp (-(u ^ 2) / 9) := by
        have : 0 ≤ u / Real.log 2 := by positivity
        positivity
      rw [Real.norm_of_nonneg hpos]
      have hpoly : 2 * (u / Real.log 2) * (u / Real.log 2 + 2) ≤ 20 * u ^ 2 := by
        have h2' : u / Real.log 2 + 2 ≤ 3 * u := by linarith
        have h0 : 0 ≤ u / Real.log 2 := by positivity
        have hmul : (u / Real.log 2) * (u / Real.log 2 + 2) ≤ (2 * u) * (3 * u) :=
          mul_le_mul hdiv h2' (by positivity) (by positivity)
        nlinarith [sq_nonneg u]
      have hexp_comb : Real.exp (u / 50) * Real.exp (-(u ^ 2) / 9) ≤ Real.exp (-u / 18) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith
      have hrew : (2 * (u / Real.log 2) * Real.exp (u / 50) * (u / Real.log 2 + 2)) * K *
            Real.exp (-(u ^ 2) / 9) =
          (2 * (u / Real.log 2) * (u / Real.log 2 + 2)) * K *
            (Real.exp (u / 50) * Real.exp (-(u ^ 2) / 9)) := by ring
      rw [hrew]
      calc (2 * (u / Real.log 2) * (u / Real.log 2 + 2)) * K *
            (Real.exp (u / 50) * Real.exp (-(u ^ 2) / 9))
          ≤ (20 * u ^ 2) * K * Real.exp (-u / 18) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_right hpoly hK.le) hexp_comb (by positivity) (by positivity)
        _ = 20 * K * (u ^ 2 * Real.exp (-u / 18)) := by ring
    refine (hbase.comp h1).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    simp only [Function.comp_apply]
    have hrpow : x ^ (1 / 50 : ℝ) = Real.exp (Real.log x / 50) := by
      rw [Real.rpow_def_of_pos hx]; ring_nf
    rw [hrpow]
  have h3 : Filter.Tendsto (fun x : ℝ =>
      (2 * (Real.log x / Real.log 2) * x ^ (1 / 50 : ℝ) * (Real.log x / Real.log 2 + 2)) *
        (Real.log x ^ 6 / x ^ (3 / 8 : ℝ)) * (K * (2 * Real.log x + 10)))
      Filter.atTop (nhds 0) := by
    have hlogpow : Filter.Tendsto (fun x : ℝ => Real.log x ^ 9 / x ^ (71 / 200 : ℝ))
        Filter.atTop (nhds 0) := by
      have hsmall := isLittleO_log_rpow_atTop (show (0 : ℝ) < 71 / 1800 by norm_num)
      have hlim : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ (71 / 1800 : ℝ))
          Filter.atTop (nhds 0) := hsmall.tendsto_div_nhds_zero
      have hp := hlim.pow 9
      rw [zero_pow (by norm_num)] at hp
      refine hp.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      rw [div_pow, ← Real.rpow_natCast (x ^ (71 / 1800 : ℝ)) 9, ← Real.rpow_mul hx.le]
      norm_num
    refine squeeze_zero_norm' ?_ (by simpa using hlogpow.const_mul (100 * K))
    filter_upwards [Filter.eventually_ge_atTop (Real.exp 10)] with x hx
    have hx0 : 0 < x := (Real.exp_pos 10).trans_le hx
    have hL : 10 ≤ Real.log x := by
      rw [← Real.log_exp 10]; exact Real.log_le_log (Real.exp_pos 10) hx
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hdiv : Real.log x / Real.log 2 ≤ 2 * Real.log x := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have hpos : 0 ≤ (2 * (Real.log x / Real.log 2) * x ^ (1 / 50 : ℝ) * (Real.log x / Real.log 2 + 2)) *
        (Real.log x ^ 6 / x ^ (3 / 8 : ℝ)) * (K * (2 * Real.log x + 10)) := by
      have : 0 ≤ Real.log x / Real.log 2 := by positivity
      positivity
    rw [Real.norm_of_nonneg hpos]
    have hpoly : 2 * (Real.log x / Real.log 2) * (Real.log x / Real.log 2 + 2) * (2 * Real.log x + 10) ≤
        100 * Real.log x ^ 3 := by
      have h2' : Real.log x / Real.log 2 + 2 ≤ 3 * Real.log x := by linarith
      have h3' : 2 * Real.log x + 10 ≤ 3 * Real.log x := by linarith
      have hA : (Real.log x / Real.log 2) * (Real.log x / Real.log 2 + 2) ≤ (2 * Real.log x) * (3 * Real.log x) :=
        mul_le_mul hdiv h2' (by positivity) (by positivity)
      have hA2 : 2 * (Real.log x / Real.log 2) * (Real.log x / Real.log 2 + 2) ≤ 12 * Real.log x ^ 2 := by
        nlinarith [sq_nonneg (Real.log x)]
      have hB : 2 * (Real.log x / Real.log 2) * (Real.log x / Real.log 2 + 2) * (2 * Real.log x + 10) ≤
          (12 * Real.log x ^ 2) * (3 * Real.log x) :=
        mul_le_mul hA2 h3' (by positivity) (by positivity)
      nlinarith [sq_nonneg (Real.log x)]
    have hpow_div : x ^ (1 / 50 : ℝ) / x ^ (3 / 8 : ℝ) = 1 / x ^ (71 / 200 : ℝ) := by
      rw [← Real.rpow_sub hx0, show (1 / 50 : ℝ) - 3 / 8 = -(71 / 200 : ℝ) by norm_num,
        Real.rpow_neg hx0.le, one_div]
    have hrew : (2 * (Real.log x / Real.log 2) * x ^ (1 / 50 : ℝ) * (Real.log x / Real.log 2 + 2)) *
        (Real.log x ^ 6 / x ^ (3 / 8 : ℝ)) * (K * (2 * Real.log x + 10)) =
        (2 * (Real.log x / Real.log 2) * (Real.log x / Real.log 2 + 2) * (2 * Real.log x + 10)) *
          (K * Real.log x ^ 6 * (x ^ (1 / 50 : ℝ) / x ^ (3 / 8 : ℝ))) := by ring
    rw [hrew, hpow_div]
    calc _ ≤ (100 * Real.log x ^ 3) * (K * Real.log x ^ 6 * (1 / x ^ (71 / 200 : ℝ))) :=
          mul_le_mul_of_nonneg_right hpoly (by positivity)
      _ = 100 * K * (Real.log x ^ 9 / x ^ (71 / 200 : ℝ)) := by ring
  have hev1 : ∀ᶠ x : ℝ in Filter.atTop, 2 ≤ Real.log x :=
    h1.eventually (Filter.eventually_ge_atTop 2)
  have hev2 : ∀ᶠ x : ℝ in Filter.atTop,
      (2 * (Real.log x / Real.log 2) * x ^ (1 / 50 : ℝ) * (Real.log x / Real.log 2 + 2)) * K *
        Real.exp (-(Real.log x ^ 2) / 9) ≤ 1 / 20 :=
    h2.eventually (Iic_mem_nhds (by norm_num))
  have hev3 : ∀ᶠ x : ℝ in Filter.atTop,
      (2 * (Real.log x / Real.log 2) * x ^ (1 / 50 : ℝ) * (Real.log x / Real.log 2 + 2)) *
        (Real.log x ^ 6 / x ^ (3 / 8 : ℝ)) * (K * (2 * Real.log x + 10)) ≤ 1 / 20 :=
    h3.eventually (Iic_mem_nhds (by norm_num))
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (hev1.and (hev2.and hev3))
  refine ⟨max 256 ⌈R⌉₊, le_max_left _ _, fun n hn => ?_⟩
  have hRn : R ≤ (n : ℝ) := (Nat.le_ceil R).trans (by exact_mod_cast le_trans (le_max_right _ _) hn)
  exact hR n hRn

set_option maxHeartbeats 800000 in
/-- Total entropy cost of `freyFamily` is at most `|X| / 10` for all sufficiently large `n`. -/
lemma freyFamily_cost_le (hD : DyadicProp) {K : ℝ} (hK : 0 < K) :
    ∃ N : ℕ, 256 ≤ N ∧ ∀ n ≥ N, ∀ X Y : Finset ℕ, Y ⊆ X → X ⊆ Finset.range (n + 1) →
      X.Nonempty →
      ∑ S ∈ freyFamily n X Y, gcost K (freyBudget n X / Real.sqrt (S.card : ℝ))
        ≤ (X.card : ℝ) / 10 := by
  obtain ⟨N0, hN256, hN0⟩ := frey_cost_asymptotic K hK
  refine ⟨max N0 1000, le_trans hN256 (le_max_left _ _), fun n hn X Y hYX hXr hXne => ?_⟩
  have hn0 : N0 ≤ n := le_trans (le_max_left _ _) hn
  have hn1000 : 1000 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨hL2, hsmall_asymp, hbig_asymp⟩ := hN0 n hn0
  set L := Real.log (n : ℝ)
  have hLpos : 0 < L := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hXpos : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hXne
  have hX1 : (1 : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hXne
  have hbp : 0 < freyBudget n X := freyBudget_pos (n := n) (by omega) hXne
  have hQle : (Nat.log 2 n : ℝ) ≤ L / Real.log 2 := by
    rw [le_div_iff₀ (Real.log_pos (by norm_num))]
    have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow] at hlog
  have hL2le : ((Nat.log 2 n + 2 : ℕ) : ℝ) ≤ L / Real.log 2 + 2 := by
    push_cast; linarith
  have hP2le : (⌊(n : ℝ) ^ (1 / 100 : ℝ)⌋₊ : ℝ) ^ 2 ≤ (n : ℝ) ^ (1 / 50 : ℝ) := by
    have h1 : (⌊(n : ℝ) ^ (1 / 100 : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) ^ (1 / 100 : ℝ) :=
      Nat.floor_le (by positivity)
    have h2 : (⌊(n : ℝ) ^ (1 / 100 : ℝ)⌋₊ : ℝ) ^ 2 ≤ ((n : ℝ) ^ (1 / 100 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
    rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 100 : ℝ)) 2, ← Real.rpow_mul hn_pos.le] at h2
    norm_num at h2
    exact h2
  have hF_nonneg : ∀ e, ∀ S ∈ freyLevel n X Y e,
      0 ≤ gcost K (freyBudget n X / Real.sqrt (S.card : ℝ)) := by
    intro e S hS
    have hcard := (freyLevel_mem_info hD n X Y hYX e hS).2
    have hspos : 0 < Real.sqrt (S.card : ℝ) := by
      rw [hcard, Nat.cast_pow, Nat.cast_ofNat]; positivity
    exact gcost_nonneg hK (div_pos hbp hspos)
  have hbi : ∑ S ∈ freyFamily n X Y, gcost K (freyBudget n X / Real.sqrt (S.card : ℝ)) ≤
      ∑ e ∈ Finset.range (Nat.log 2 n + 2),
        ∑ S ∈ freyLevel n X Y e, gcost K (freyBudget n X / Real.sqrt (S.card : ℝ)) := by
    unfold freyFamily
    exact sum_biUnion_le_nonneg _ _ _ (fun e _ S hS => hF_nonneg e S hS)
  have hlevel : ∀ e ∈ Finset.range (Nat.log 2 n + 2),
      ∑ S ∈ freyLevel n X Y e, gcost K (freyBudget n X / Real.sqrt (S.card : ℝ)) ≤
        (2 * (L / Real.log 2) * (n : ℝ) ^ (1 / 50 : ℝ) * (X.card : ℝ)) *
          (K * Real.exp (-(L ^ 2) / 9) +
            (L ^ 6 / (n : ℝ) ^ (3 / 8 : ℝ)) * (K * (2 * L + 10))) := by
    intro e he
    have he_lt : e < Nat.log 2 n + 2 := Finset.mem_range.mp he
    have hsum_eq : ∑ S ∈ freyLevel n X Y e, gcost K (freyBudget n X / Real.sqrt (S.card : ℝ)) =
        ((freyLevel n X Y e).card : ℝ) * gcost K (freyBudget n X / Real.sqrt ((2 : ℝ) ^ e)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl (fun S hS => ?_)
      have hc := (freyLevel_mem_info hD n X Y hYX e hS).2
      rw [hc, Nat.cast_pow, Nat.cast_ofNat]
    rw [hsum_eq]
    have hcard_bd := freyLevel_card_le hD n X Y hYX e
    have hcard_bd2 : ((freyLevel n X Y e).card : ℝ) * (2 : ℝ) ^ e ≤
        2 * (L / Real.log 2) * (n : ℝ) ^ (1 / 50 : ℝ) * (X.card : ℝ) := by
      refine hcard_bd.trans ?_
      have hA : (Nat.log 2 n : ℝ) * (⌊(n : ℝ) ^ (1 / 100 : ℝ)⌋₊ : ℝ) ^ 2 ≤
          (L / Real.log 2) * (n : ℝ) ^ (1 / 50 : ℝ) :=
        mul_le_mul hQle hP2le (sq_nonneg _) (by positivity)
      nlinarith only [hA, hXpos]
    have h2e_pos : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
    have h2e_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ e := one_le_pow₀ (by norm_num)
    have hcard_triv : ((freyLevel n X Y e).card : ℝ) ≤
        2 * (L / Real.log 2) * (n : ℝ) ^ (1 / 50 : ℝ) * (X.card : ℝ) := by
      have : ((freyLevel n X Y e).card : ℝ) ≤ ((freyLevel n X Y e).card : ℝ) * (2 : ℝ) ^ e :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) h2e_ge1
      linarith
    by_cases hsmall : (2 : ℝ) ^ e ≤ (n : ℝ) ^ (3 / 8 : ℝ) * (X.card : ℝ) ^ (1 / 8 : ℝ) / L ^ 6
    · have ht_ge : L ≤ freyBudget n X / Real.sqrt ((2 : ℝ) ^ e) := by
        unfold freyBudget
        rw [div_div, le_div_iff₀ (by positivity)]
        have hsqrt : Real.sqrt ((2 : ℝ) ^ e) ≤
            (n : ℝ) ^ (3 / 16 : ℝ) * (X.card : ℝ) ^ (1 / 16 : ℝ) / L ^ 3 := by
          rw [Real.sqrt_le_iff]
          refine ⟨by positivity, ?_⟩
          rw [div_pow, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (3 / 16 : ℝ)) 2,
            ← Real.rpow_mul hn_pos.le, ← Real.rpow_natCast ((X.card : ℝ) ^ (1 / 16 : ℝ)) 2,
            ← Real.rpow_mul hXpos.le]
          norm_num
          simpa [show (L ^ 3) ^ 2 = L ^ 6 by ring] using hsmall
        have hmul : L * (L ^ 2 * Real.sqrt ((2 : ℝ) ^ e)) ≤
            L * (L ^ 2 * ((n : ℝ) ^ (3 / 16 : ℝ) * (X.card : ℝ) ^ (1 / 16 : ℝ) / L ^ 3)) := by
          apply mul_le_mul_of_nonneg_left _ hLpos.le
          exact mul_le_mul_of_nonneg_left hsqrt (by positivity)
        refine hmul.trans_eq ?_
        field_simp [hLpos.ne']
      have hgc : gcost K (freyBudget n X / Real.sqrt ((2 : ℝ) ^ e)) ≤ K * Real.exp (-(L ^ 2) / 9) := by
        have h1 := gcost_antitone hK hLpos ht_ge
        unfold gcost at h1
        rw [ite_eq_left hL2] at h1
        exact h1
      have hterm2 : 0 ≤ (L ^ 6 / (n : ℝ) ^ (3 / 8 : ℝ)) * (K * (2 * L + 10)) := by positivity
      calc ((freyLevel n X Y e).card : ℝ) * gcost K (freyBudget n X / Real.sqrt ((2 : ℝ) ^ e))
          ≤ (2 * (L / Real.log 2) * (n : ℝ) ^ (1 / 50 : ℝ) * (X.card : ℝ)) *
              (K * Real.exp (-(L ^ 2) / 9)) :=
            mul_le_mul hcard_triv hgc (gcost_nonneg hK (div_pos hbp (by positivity))) (by positivity)
        _ ≤ (2 * (L / Real.log 2) * (n : ℝ) ^ (1 / 50 : ℝ) * (X.card : ℝ)) *
              (K * Real.exp (-(L ^ 2) / 9) + (L ^ 6 / (n : ℝ) ^ (3 / 8 : ℝ)) * (K * (2 * L + 10))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
    · have hbig : (n : ℝ) ^ (3 / 8 : ℝ) * (X.card : ℝ) ^ (1 / 8 : ℝ) / L ^ 6 < (2 : ℝ) ^ e :=
        lt_of_not_ge hsmall
      have hX18 : (1 : ℝ) ≤ (X.card : ℝ) ^ (1 / 8 : ℝ) := Real.one_le_rpow hX1 (by norm_num)
      have h2e_lb : (n : ℝ) ^ (3 / 8 : ℝ) / L ^ 6 ≤ (2 : ℝ) ^ e := by
        have : (n : ℝ) ^ (3 / 8 : ℝ) / L ^ 6 ≤
            (n : ℝ) ^ (3 / 8 : ℝ) * (X.card : ℝ) ^ (1 / 8 : ℝ) / L ^ 6 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact le_mul_of_one_le_right (by positivity) hX18
        linarith
      have hcard_big : ((freyLevel n X Y e).card : ℝ) ≤
          (2 * (L / Real.log 2) * (n : ℝ) ^ (1 / 50 : ℝ) * (X.card : ℝ)) *
            (L ^ 6 / (n : ℝ) ^ (3 / 8 : ℝ)) := by
        rw [div_le_iff₀ (by positivity)] at h2e_lb
        have hdiv : ((freyLevel n X Y e).card : ℝ) ≤
            (2 * (L / Real.log 2) * (n : ℝ) ^ (1 / 50 : ℝ) * (X.card : ℝ)) / (2 : ℝ) ^ e := by
          rw [le_div_iff₀ h2e_pos]; exact hcard_bd2
        refine hdiv.trans ?_
        rw [div_le_iff₀ h2e_pos]
        have hpos1 : 0 ≤ 2 * (L / Real.log 2) * (n : ℝ) ^ (1 / 50 : ℝ) * (X.card : ℝ) := by positivity
        have h3 : (2 * (L / Real.log 2) * (n : ℝ) ^ (1 / 50 : ℝ) * (X.card : ℝ)) *
              (L ^ 6 / (n : ℝ) ^ (3 / 8 : ℝ)) * (2 : ℝ) ^ e =
            (2 * (L / Real.log 2) * (n : ℝ) ^ (1 / 50 : ℝ) * (X.card : ℝ)) *
              ((2 : ℝ) ^ e * L ^ 6 / (n : ℝ) ^ (3 / 8 : ℝ)) := by ring
        rw [h3]
        apply le_mul_of_one_le_right hpos1
        rw [one_le_div (by positivity)]
        exact h2e_lb
      have h2e_ub : (2 : ℝ) ^ e ≤ 2 * (n : ℝ) := by
        have h1 : 2 ^ e ≤ 2 ^ (Nat.log 2 n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : 2 ^ (Nat.log 2 n + 1) = 2 * 2 ^ Nat.log 2 n := by ring
        have h3 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
        exact_mod_cast (show 2 ^ e ≤ 2 * n by omega)
      have hsqrt_ub : Real.sqrt ((2 : ℝ) ^ e) ≤ (n : ℝ) := by
        rw [Real.sqrt_le_iff]
        refine ⟨hn_pos.le, ?_⟩
        nlinarith only [h2e_ub, show (1000 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1000]
      have ht_lb : 1 / (27 * (n : ℝ) ^ 2) ≤ freyBudget n X / Real.sqrt ((2 : ℝ) ^ e) := by
        unfold freyBudget
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hn316 : (1 : ℝ) ≤ (n : ℝ) ^ (3 / 16 : ℝ) := Real.one_le_rpow hn_ge1 (by norm_num)
        have hX116 : (1 : ℝ) ≤ (X.card : ℝ) ^ (1 / 16 : ℝ) := Real.one_le_rpow hX1 (by norm_num)
        have hnum_ge : (1 : ℝ) ≤ (n : ℝ) ^ (3 / 16 : ℝ) * (X.card : ℝ) ^ (1 / 16 : ℝ) :=
          one_le_mul_of_one_le_of_one_le hn316 hX116
        have hL2_ub : L ^ 2 ≤ 27 * (n : ℝ) := by
          have hln : Real.log ((n : ℝ) ^ (1 / 2 : ℝ)) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
            (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
          rw [Real.log_rpow hn_pos] at hln
          have h1 : L / 2 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by linarith only [hln]
          have h2 : (L / 2) ^ 2 ≤ ((n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1 2
          rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hn_pos.le] at h2
          norm_num at h2
          linarith only [h2, hn_pos]
        have hden : L ^ 2 * Real.sqrt ((2 : ℝ) ^ e) ≤ 27 * (n : ℝ) ^ 2 := by
          calc L ^ 2 * Real.sqrt ((2 : ℝ) ^ e)
              ≤ (27 * (n : ℝ)) * (n : ℝ) := mul_le_mul hL2_ub hsqrt_ub (Real.sqrt_nonneg _) (by positivity)
            _ = 27 * (n : ℝ) ^ 2 := by ring
        nlinarith only [hnum_ge, hden, hn_pos]
      have hgc_big : gcost K (freyBudget n X / Real.sqrt ((2 : ℝ) ^ e)) ≤ K * (2 * L + 10) := by
        have h1 := gcost_antitone hK (by positivity : (0 : ℝ) < 1 / (27 * (n : ℝ) ^ 2)) ht_lb
        refine h1.trans ?_
        have hlt2 : ¬ (2 : ℝ) ≤ 1 / (27 * (n : ℝ) ^ 2) := by
          push Not
          rw [div_lt_iff₀ (by positivity)]
          nlinarith only [show (1000 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1000]
        unfold gcost
        rw [ite_eq_right hlt2]
        apply mul_le_mul_of_nonneg_left _ hK.le
        have hinv : 2 + 1 / (1 / (27 * (n : ℝ) ^ 2)) = 2 + 27 * (n : ℝ) ^ 2 := by field_simp
        rw [hinv]
        have hbound : 2 + 27 * (n : ℝ) ^ 2 ≤ Real.exp 10 * (n : ℝ) ^ 2 := by
          have he10 : (29 : ℝ) ≤ Real.exp 10 := by
            have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
            have h2 : (2 : ℝ) ^ 10 ≤ Real.exp 1 ^ 10 := pow_le_pow_left₀ (by norm_num) h1 10
            rw [← Real.exp_nat_mul] at h2
            norm_num at h2
            linarith only [h2]
          nlinarith only [he10, show (1000 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1000]
        calc Real.log (2 + 27 * (n : ℝ) ^ 2)
            ≤ Real.log (Real.exp 10 * (n : ℝ) ^ 2) := Real.log_le_log (by positivity) hbound
          _ = Real.log (Real.exp 10) + Real.log ((n : ℝ) ^ 2) :=
              Real.log_mul (Real.exp_pos 10).ne' (by positivity)
          _ = 10 + 2 * L := by rw [Real.log_exp, Real.log_pow]; ring
          _ = 2 * L + 10 := by ring
      have hterm1 : 0 ≤ K * Real.exp (-(L ^ 2) / 9) := by positivity
      calc ((freyLevel n X Y e).card : ℝ) * gcost K (freyBudget n X / Real.sqrt ((2 : ℝ) ^ e))
          ≤ ((2 * (L / Real.log 2) * (n : ℝ) ^ (1 / 50 : ℝ) * (X.card : ℝ)) *
              (L ^ 6 / (n : ℝ) ^ (3 / 8 : ℝ))) * (K * (2 * L + 10)) :=
            mul_le_mul hcard_big hgc_big (gcost_nonneg hK (div_pos hbp (by positivity))) (by positivity)
        _ = (2 * (L / Real.log 2) * (n : ℝ) ^ (1 / 50 : ℝ) * (X.card : ℝ)) *
              ((L ^ 6 / (n : ℝ) ^ (3 / 8 : ℝ)) * (K * (2 * L + 10))) := by ring
        _ ≤ (2 * (L / Real.log 2) * (n : ℝ) ^ (1 / 50 : ℝ) * (X.card : ℝ)) *
              (K * Real.exp (-(L ^ 2) / 9) + (L ^ 6 / (n : ℝ) ^ (3 / 8 : ℝ)) * (K * (2 * L + 10))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
  have hsum_all := hbi.trans (Finset.sum_le_sum hlevel)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_all
  refine hsum_all.trans ?_
  have hfac_nonneg : 0 ≤ K * Real.exp (-(L ^ 2) / 9) +
      (L ^ 6 / (n : ℝ) ^ (3 / 8 : ℝ)) * (K * (2 * L + 10)) := by positivity
  calc ((Nat.log 2 n + 2 : ℕ) : ℝ) *
        ((2 * (L / Real.log 2) * (n : ℝ) ^ (1 / 50 : ℝ) * (X.card : ℝ)) *
          (K * Real.exp (-(L ^ 2) / 9) + (L ^ 6 / (n : ℝ) ^ (3 / 8 : ℝ)) * (K * (2 * L + 10))))
      ≤ (L / Real.log 2 + 2) *
        ((2 * (L / Real.log 2) * (n : ℝ) ^ (1 / 50 : ℝ) * (X.card : ℝ)) *
          (K * Real.exp (-(L ^ 2) / 9) + (L ^ 6 / (n : ℝ) ^ (3 / 8 : ℝ)) * (K * (2 * L + 10)))) :=
        mul_le_mul_of_nonneg_right hL2le (by positivity)
    _ = (X.card : ℝ) *
          ((2 * (L / Real.log 2) * (n : ℝ) ^ (1 / 50 : ℝ) * (L / Real.log 2 + 2)) * K *
              Real.exp (-(L ^ 2) / 9) +
           (2 * (L / Real.log 2) * (n : ℝ) ^ (1 / 50 : ℝ) * (L / Real.log 2 + 2)) *
              (L ^ 6 / (n : ℝ) ^ (3 / 8 : ℝ)) * (K * (2 * L + 10))) := by ring
    _ ≤ (X.card : ℝ) * (1 / 20 + 1 / 20) :=
        mul_le_mul_of_nonneg_left (add_le_add hsmall_asymp hbig_asymp) hXpos.le
    _ = (X.card : ℝ) / 10 := by ring

/-- One fractional coloring round controlling BOTH progression windows AND Frey trace windows. -/
theorem round_frey_main {K : ℝ} (hK : 0 < K) (hE : EntropyProp K) (hD : DyadicProp)
    (hW : CountProp) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∃ N_b : ℕ, 256 ≤ N_b ∧
      ∀ (n : ℕ) (X Y : Finset ℕ) (ε₀ : ℝ), N_b ≤ n → Y ⊆ X →
        X ⊆ Finset.range (n + 1) → X.Nonempty → 0 < ε₀ → ε₀ ≤ 1 →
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
          (∀ (isY : Bool) (q ell j r l h : ℕ) (t s : ℤ),
            1 ≤ q → q ≤ Nat.log 2 n →
            1 ≤ ell → ell ≤ ⌊(n : ℝ) ^ (1 / 100 : ℝ)⌋₊ →
            1 ≤ j → j ≤ ⌊(n : ℝ) ^ (1 / 100 : ℝ)⌋₊ →
            |((∑ k ∈ freyLayer n X Y isY q ell j r t s ∩ Finset.Icc l h, ψ k : ℤ) : ℝ)|
              ≤ 2 * ((Nat.log 2 n + 2 : ℕ) : ℝ) * freyBudget n X) := by
  classical
  obtain ⟨N_b, hNb256, hfrey_cost⟩ := freyFamily_cost_le hD hK
  obtain ⟨ρ, hρ4, hρlo, _⟩ := round_assembly_rho
  have hρ1 : 1 < ρ := by linarith
  have hgeom : 2 * (1 + ρ) / (ρ - 1) ≤ 25 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  let K2 : ℝ := 2 * K
  have hK2 : 0 < K2 := by positivity
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : ℝ, T₀ = 11000 * K2 + 1 := ⟨_, rfl⟩
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = 2750 * K2 + 3 := ⟨_, rfl⟩
  obtain ⟨cerr, hcerr⟩ : ∃ cerr : ℝ, cerr = 3 * (Real.log A + 16) := ⟨_, rfl⟩
  have hT0 : 0 < T₀ := by rw [hT₀]; linarith
  have hA3 : 3 ≤ A := by rw [hAdef]; linarith
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg (by linarith)
  have hcerr0 : 0 < cerr := by rw [hcerr]; linarith
  refine ⟨12 + 50 * cerr * Real.sqrt T₀, by positivity, N_b, hNb256, ?_⟩
  intro n X Y ε₀ hn hYX hXr hXne hε0 hε1 hocc
  have hn256 : 256 ≤ n := le_trans hNb256 hn
  have hlc := round_assembly_level_count hD hW n X Y ε₀ hn256 hYX hXr hε0 hε1 hocc
  have ha2 : 2 ≤ (n : ℝ) ^ (1 / 8 : ℝ) := round_assembly_two_le n hn256
  have hM0 : 0 ≤ ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 3 * (ε₀ ^ (1 / 8 : ℝ)) ^ 2
      * (X.card : ℝ) ^ (1 / 8 : ℝ) := by positivity
  set M := ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 3 * (ε₀ ^ (1 / 8 : ℝ)) ^ 2 * (X.card : ℝ) ^ (1 / 8 : ℝ)
  set a := (n : ℝ) ^ (1 / 8 : ℝ)
  have hcardX : X.card ≤ n + 1 := by
    have := Finset.card_le_card hXr
    rwa [Finset.card_range] at this
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℝ, μ = T₀ * (M + 1) := ⟨_, rfl⟩
  have hμ0 : 0 < μ := by rw [hμdef]; positivity
  obtain ⟨x, hx0, hx4⟩ := round_assembly_fourth μ hμ0
  have hu0 : ∀ e : ℕ, 0 < x * ρ ^ e := fun e => by positivity
  have hu4 : ∀ e : ℕ, (2 : ℝ) ^ e = μ * (x * ρ ^ e) ^ 4 := by
    intro e
    rw [mul_pow, hx4, ← pow_mul, mul_comm e 4, pow_mul, hρ4]
    field_simp
  obtain ⟨Dl, hDl⟩ : ∃ Dl : ℕ → ℝ, ∀ e, Dl e
      = round_assembly_lam A (x * ρ ^ e) * Real.sqrt ((2 : ℝ) ^ e) :=
    ⟨fun e => round_assembly_lam A (x * ρ ^ e) * Real.sqrt ((2 : ℝ) ^ e), fun e => rfl⟩
  have hDl_pos : ∀ e, 0 < Dl e := fun e => by
    rw [hDl]
    exact mul_pos (round_assembly_lam_pos A _ hA3 (hu0 e)) (Real.sqrt_pos.mpr (by positivity))
  have hDsum : ∑ e ∈ Finset.range (n + 2), Dl e ≤ 25 * (cerr * Real.sqrt μ) := by
    rw [Finset.sum_congr rfl (fun e _ => hDl e), hcerr]
    exact round_assembly_Dsum ρ x μ A hρ1 hgeom hx0 hμ0 hA3 hu4 (n + 2)
  obtain ⟨F1, hF1mem⟩ : ∃ F1 : Finset (Finset ℕ), ∀ S, S ∈ F1 ↔
      S ⊆ X ∧ (round_assembly_P a X S ∨ round_assembly_P a Y S) :=
    ⟨X.powerset.filter (fun S => round_assembly_P a X S ∨ round_assembly_P a Y S),
      fun S => by rw [Finset.mem_filter, Finset.mem_powerset]⟩
  have hF1 : ∀ S ∈ F1, round_assembly_P a X S ∨ round_assembly_P a Y S :=
    fun S hS => ((hF1mem S).mp hS).2
  have hF1info : ∀ S ∈ F1, ∃ e : ℕ, S.card = 2 ^ e ∧ Nat.log 2 S.card = e := by
    intro S hS
    rcases hF1 S hS with hP | hP
    · obtain ⟨e, _, _, _, _, _, _, _, h5, h6, _, _⟩ := round_assembly_P_unpack hD a _ S hP
      exact ⟨e, h5, h6⟩
    · obtain ⟨e, _, _, _, _, _, _, _, h5, h6, _, _⟩ := round_assembly_P_unpack hD a _ S hP
      exact ⟨e, h5, h6⟩
  let F2 := freyFamily n X Y
  let F := F1 ∪ F2
  let D1 : Finset ℕ → ℝ := fun S => Dl (Nat.log 2 S.card)
  let B2 : ℝ := freyBudget n X
  have hB2pos : 0 < B2 := freyBudget_pos (n := n) (by omega) hXne
  let D : Finset ℕ → ℝ := fun S =>
    if S ∈ F1 then (if S ∈ F2 then min (D1 S) B2 else D1 S) else B2
  have hD_pos : ∀ S ∈ F, S ⊆ X ∧ S.Nonempty ∧ 0 < D S := by
    intro S hS
    rcases Finset.mem_union.mp hS with h1 | h2
    · obtain ⟨e, h5, _⟩ := hF1info S h1
      refine ⟨((hF1mem S).mp h1).1, Finset.card_pos.mp (by rw [h5]; positivity), ?_⟩
      dsimp only [D]
      rw [ite_eq_left h1]
      split_ifs
      · exact lt_min (hDl_pos _) hB2pos
      · exact hDl_pos _
    · obtain ⟨hsub, e, _, hcard⟩ := freyFamily_mem_info hD n X Y hYX h2
      refine ⟨hsub, Finset.card_pos.mp (by rw [hcard]; positivity), ?_⟩
      dsimp only [D]
      by_cases h1 : S ∈ F1
      · rw [ite_eq_left h1, ite_eq_left h2]
        exact lt_min (hDl_pos _) hB2pos
      · rw [ite_eq_right h1]
        exact hB2pos
  have hcost1_K2 : ∑ S ∈ F1, gcost K2 (D1 S / Real.sqrt (S.card : ℝ)) ≤ (X.card : ℝ) / 5 := by
    have hcostS : ∀ S ∈ F1, gcost K2 (D1 S / Real.sqrt (S.card : ℝ))
        = gcost K2 (round_assembly_lam A (x * ρ ^ (Nat.log 2 S.card))) := by
      intro S hS
      obtain ⟨e, h5, h6⟩ := hF1info S hS
      dsimp only [D1]
      rw [h6, hDl]
      have hc : (S.card : ℝ) = (2 : ℝ) ^ e := by rw [h5, Nat.cast_pow, Nat.cast_ofNat]
      rw [hc, mul_div_assoc, div_self (Real.sqrt_pos.mpr (by positivity)).ne', mul_one]
    rw [Finset.sum_congr rfl hcostS]
    have hmaps : ∀ S ∈ F1, Nat.log 2 S.card ∈ Finset.range (n + 2) := by
      intro S hS
      rw [Finset.mem_range]
      have h1 : Nat.log 2 S.card ≤ S.card := Nat.log_le_self 2 _
      have h2 : S.card ≤ X.card := Finset.card_le_card ((hF1mem S).mp hS).1
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib : ∀ e ∈ Finset.range (n + 2),
        ∑ S ∈ F1.filter (fun S => Nat.log 2 S.card = e),
          gcost K2 (round_assembly_lam A (x * ρ ^ (Nat.log 2 S.card)))
        = ((F1.filter (fun S => Nat.log 2 S.card = e)).card : ℝ)
          * gcost K2 (round_assembly_lam A (x * ρ ^ e)) := by
      intro e _
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl (fun S hS => by rw [(Finset.mem_filter.mp hS).2])
    rw [Finset.sum_congr rfl hfib]
    exact round_assembly_costsum K2 A T₀ ρ x μ M (X.card) hK2 hAdef hT₀ hρ1 hgeom hx0 hM0 hμdef
      (Nat.cast_nonneg _) hu4 _ (fun e => Nat.cast_nonneg _) (hlc F1 hF1) (n + 2)
  have hcost1 : ∑ S ∈ F1, gcost K (D1 S / Real.sqrt (S.card : ℝ)) ≤ (X.card : ℝ) / 10 := by
    have h2 : ∑ S ∈ F1, gcost K2 (D1 S / Real.sqrt (S.card : ℝ)) =
        2 * ∑ S ∈ F1, gcost K (D1 S / Real.sqrt (S.card : ℝ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun S _ => gcost_mul_two K _)
    linarith
  have hcost2 : ∑ S ∈ F2, gcost K (B2 / Real.sqrt (S.card : ℝ)) ≤ (X.card : ℝ) / 10 :=
    hfrey_cost n hn X Y hYX hXr hXne
  have hcost_total : ∑ S ∈ F, gcost K (D S / Real.sqrt (S.card : ℝ)) ≤ (X.card : ℝ) / 5 := by
    have hpt : ∀ S ∈ F, gcost K (D S / Real.sqrt (S.card : ℝ)) ≤
        (if S ∈ F1 then gcost K (D1 S / Real.sqrt (S.card : ℝ)) else 0) +
        (if S ∈ F2 then gcost K (B2 / Real.sqrt (S.card : ℝ)) else 0) := by
      intro S hS
      have hSne := (hD_pos S hS).2.1
      have hspos : 0 < Real.sqrt (S.card : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast Finset.card_pos.mpr hSne)
      dsimp only [D]
      by_cases h1 : S ∈ F1
      · by_cases h2 : S ∈ F2
        · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h1, ite_eq_left h2]
          have hmindiv : min (D1 S) B2 / Real.sqrt (S.card : ℝ) =
              min (D1 S / Real.sqrt (S.card : ℝ)) (B2 / Real.sqrt (S.card : ℝ)) := by
            rcases le_total (D1 S) B2 with hle | hle
            · rw [min_eq_left hle, min_eq_left (div_le_div_of_nonneg_right hle hspos.le)]
            · rw [min_eq_right hle, min_eq_right (div_le_div_of_nonneg_right hle hspos.le)]
          rw [hmindiv]
          exact gcost_min_le hK (div_pos (hDl_pos _) hspos) (div_pos hB2pos hspos)
        · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h1, ite_eq_right h2, add_zero]
      · have h2 : S ∈ F2 := (Finset.mem_union.mp hS).resolve_left h1
        rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left h2, zero_add]
    have hsum1 : ∑ S ∈ F, (if S ∈ F1 then gcost K (D1 S / Real.sqrt (S.card : ℝ)) else 0) =
        ∑ S ∈ F1, gcost K (D1 S / Real.sqrt (S.card : ℝ)) := by
      rw [← Finset.sum_filter]; congr 1; ext S; simp [F]
    have hsum2 : ∑ S ∈ F, (if S ∈ F2 then gcost K (B2 / Real.sqrt (S.card : ℝ)) else 0) =
        ∑ S ∈ F2, gcost K (B2 / Real.sqrt (S.card : ℝ)) := by
      rw [← Finset.sum_filter]; congr 1; ext S; simp [F]
    calc ∑ S ∈ F, gcost K (D S / Real.sqrt (S.card : ℝ))
        ≤ ∑ S ∈ F, ((if S ∈ F1 then gcost K (D1 S / Real.sqrt (S.card : ℝ)) else 0) +
            (if S ∈ F2 then gcost K (B2 / Real.sqrt (S.card : ℝ)) else 0)) :=
          Finset.sum_le_sum hpt
      _ = ∑ S ∈ F1, gcost K (D1 S / Real.sqrt (S.card : ℝ)) +
          ∑ S ∈ F2, gcost K (B2 / Real.sqrt (S.card : ℝ)) := by
          rw [Finset.sum_add_distrib, hsum1, hsum2]
      _ ≤ (X.card : ℝ) / 10 + (X.card : ℝ) / 10 := add_le_add hcost1 hcost2
      _ = (X.card : ℝ) / 5 := by ring
  obtain ⟨ψ, hψ1, hψ2, hψ3, hψ4⟩ := hE X F D hD_pos hcost_total
  refine ⟨ψ, hψ1, hψ2, hψ3, ?_, ?_⟩
  · have hwin : ∀ V : Finset ℕ, V ⊆ X →
        (∀ S, round_assembly_P a V S → S ⊆ X → S ∈ F1) → ∀ l h q r : ℕ, 0 < q →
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
        have hmem1 := hVF _ hP hsubX
        have h1 := hψ4 _ (Finset.mem_union_left F2 hmem1)
        have hDle : D (blk (V.filter (fun k => k % q' = r')) e j) ≤
            D1 (blk (V.filter (fun k => k % q' = r')) e j) := by
          dsimp only [D]
          rw [ite_eq_left hmem1]
          split_ifs
          · exact min_le_left _ _
          · exact le_rfl
        refine h1.trans (hDle.trans_eq ?_)
        dsimp only [D1]
        rw [hD.1 _ e j hfull, Nat.log_pow (by norm_num)]
    intro l h q r hq
    exact ⟨hwin X (Finset.Subset.refl _) (fun S hP hs => (hF1mem S).mpr ⟨hs, Or.inl hP⟩)
        l h q r hq,
      hwin Y hYX (fun S hP hs => (hF1mem S).mpr ⟨hs, Or.inr hP⟩) l h q r hq⟩
  · intro isY q ell j r l h t s hq1 hqQ hell1 hellP hj1 hjP
    let W := freyLayer n X Y isY q ell j r t s
    obtain ⟨T, hTfull, hTcard, hTsum⟩ := hD.2 W l h
    have hsum_cast : ((∑ k ∈ W ∩ Finset.Icc l h, ψ k : ℤ) : ℝ) =
        ∑ p ∈ T, ((∑ k ∈ blk W p.1 p.2, ψ k : ℤ) : ℝ) := by
      rw [hTsum ψ, Int.cast_sum]
    rw [hsum_cast]
    have hTmaps : ∀ p ∈ T, p.1 ∈ Finset.range (Nat.log 2 n + 2) := by
      intro p hp
      rw [Finset.mem_range]
      have h1 := hTfull p hp
      have h2 : 2 ^ p.1 ≤ W.card := le_trans (Nat.le_mul_of_pos_left _ (by omega)) h1
      have h3 : W.card ≤ n + 1 := (Finset.card_le_card (freyLayer_subset n X Y hYX isY q ell j r t s)).trans hcardX
      have h4 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
      have h5 : 2 ^ p.1 < 2 ^ (Nat.log 2 n + 2) := by
        have : 2 ^ (Nat.log 2 n + 2) = 2 * 2 ^ (Nat.log 2 n + 1) := by ring
        omega
      exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h5
    have hTle : (T.card : ℝ) ≤ 2 * ((Nat.log 2 n + 2 : ℕ) : ℝ) := by
      have hnat : T.card ≤ 2 * (Nat.log 2 n + 2) := by
        have hfib : T.card = ∑ e ∈ Finset.range (Nat.log 2 n + 2), (T.filter (fun p => p.1 = e)).card := by
          rw [← Finset.card_biUnion]
          · congr 1
            ext p
            simp only [Finset.mem_biUnion, Finset.mem_filter]
            exact ⟨fun hp => ⟨p.1, hTmaps p hp, hp, rfl⟩, fun ⟨_, _, hp, _⟩ => hp⟩
          · intro e1 _ e2 _ hne
            show Disjoint (T.filter (fun p => p.1 = e1)) (T.filter (fun p => p.1 = e2))
            rw [Finset.disjoint_left]
            intro p hp1 hp2
            exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
        rw [hfib]
        calc ∑ e ∈ Finset.range (Nat.log 2 n + 2), (T.filter (fun p => p.1 = e)).card
            ≤ ∑ _e ∈ Finset.range (Nat.log 2 n + 2), 2 := Finset.sum_le_sum (fun e _ => hTcard e)
          _ = 2 * (Nat.log 2 n + 2) := by simp [mul_comm]
      exact_mod_cast hnat
    have hblk_bd : ∀ p ∈ T, |((∑ k ∈ blk W p.1 p.2, ψ k : ℤ) : ℝ)| ≤ B2 := by
      intro p hp
      have hmem2 : blk W p.1 p.2 ∈ F2 :=
        mem_freyFamily_of_blk n X Y hYX isY hq1 hqQ hell1 hellP hj1 hjP
          (Finset.mem_range.mp (hTmaps p hp)) (hTfull p hp)
      have h1 := hψ4 _ (Finset.mem_union_right F1 hmem2)
      have hDle : D (blk W p.1 p.2) ≤ B2 := by
        dsimp only [D]
        by_cases h1' : blk W p.1 p.2 ∈ F1
        · rw [ite_eq_left h1', ite_eq_left hmem2]
          exact min_le_right _ _
        · rw [ite_eq_right h1']
      exact h1.trans hDle
    calc |∑ p ∈ T, ((∑ k ∈ blk W p.1 p.2, ψ k : ℤ) : ℝ)|
        ≤ ∑ p ∈ T, |((∑ k ∈ blk W p.1 p.2, ψ k : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ T, B2 := Finset.sum_le_sum hblk_bd
      _ = (T.card : ℝ) * B2 := by simp
      _ ≤ (2 * ((Nat.log 2 n + 2 : ℕ) : ℝ)) * B2 :=
          mul_le_mul_of_nonneg_right hTle hB2pos.le

set_option maxHeartbeats 800000 in
/-- Full coloring of arbitrary `X` (and `Y ⊆ X`) by iterating `round_frey_main`. -/
theorem core_frey_all :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1000 ≤ N ∧
      ∀ n ≥ N, ∀ X Y : Finset ℕ, Y ⊆ X → X ⊆ Finset.range (n + 1) →
        ∃ ε : ℕ → ℤ, (∀ k ∈ X, ε k = 1 ∨ ε k = -1) ∧
          (∀ l h q r : ℕ, l ≤ h → h ≤ n → 0 < q → r < q →
            (|((∑ k ∈ X ∩ prog l h q r, ε k : ℤ) : ℝ)| ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) ∧
             |((∑ k ∈ Y ∩ prog l h q r, ε k : ℤ) : ℝ)| ≤ C * (n : ℝ) ^ (1 / 4 : ℝ)) ∧
            ((∀ p ∈ X, Nat.Prime p) →
              |((∑ k ∈ X ∩ prog l h q r, ε k : ℤ) : ℝ)|
                ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) ∧
              |((∑ k ∈ Y ∩ prog l h q r, ε k : ℤ) : ℝ)|
                ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ))) ∧
          (∀ (isY : Bool) (q ell j r l h : ℕ) (t s : ℤ),
            1 ≤ q → q ≤ Nat.log 2 n →
            1 ≤ ell → ell ≤ ⌊(n : ℝ) ^ (1 / 100 : ℝ)⌋₊ →
            1 ≤ j → j ≤ ⌊(n : ℝ) ^ (1 / 100 : ℝ)⌋₊ →
            |((∑ k ∈ freyLayer n X Y isY q ell j r t s ∩ Finset.Icc l h, ε k : ℤ) : ℝ)|
              ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) ∧
            ((∀ p ∈ X, Nat.Prime p) →
              |((∑ k ∈ freyLayer n X Y isY q ell j r t s ∩ Finset.Icc l h, ε k : ℤ) : ℝ)|
                ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ))) := by
  classical
  obtain ⟨K, hK, hE⟩ := entropy_coloring
  obtain ⟨C₁, N₁, hC₁, hS⟩ := sieve_occupancy
  obtain ⟨N₂, hCh⟩ := cheb_card
  obtain ⟨C₂, hC₂, N_b, hNb256, hmain⟩ := round_frey_main hK hE dyadic_blocks count_rich
  let ρ : ℝ := (9 / 10 : ℝ) ^ (1 / 16 : ℝ)
  have hρ1 : ρ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have h1ρ : 0 < 1 - ρ := by linarith
  let C_p : ℝ := C₂ * (2 + C₁ ^ (1 / 8 : ℝ)) * (4 : ℝ) ^ (1 / 16 : ℝ) / (1 - ρ)
  let C_f : ℝ := 6 * (4 : ℝ) ^ (1 / 16 : ℝ) / (1 - ρ)
  let C_all : ℝ := max C_p C_f
  have hC_all : 0 < C_all := lt_of_lt_of_le (by positivity : 0 < C_f) (le_max_right _ _)
  let N0 : ℕ := max (max N_b N₁) (max (max N₂ 1000) (Nat.ceil (Real.exp (C₁ ^ 2))))
  refine ⟨C_all, hC_all, N0, by omega, ?_⟩
  intro n hn X0 Y0 hY0X0 hX0r
  have hnNb : N_b ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn256 : 256 ≤ n := le_trans hNb256 hnNb
  have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnN₂ : N₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hn
  have hn1000 : 1000 ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hn
  have hnexp : Real.exp (C₁ ^ 2) ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _) |>.trans hn)
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hlogC : C₁ ^ 2 ≤ Real.log n := (Real.le_log_iff_exp_le hn0).mpr hnexp
  have hlog1 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]
    have : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1000
    linarith [Real.exp_one_lt_three]
  have hlog0 : 0 < Real.log n := by linarith
  have hlogn : Real.log n ≤ n := (Real.log_le_sub_one_of_pos hn0).trans (by linarith)
  have hsl : 0 < Real.sqrt (Real.log n) := Real.sqrt_pos.mpr hlog0
  -- One-round helper for arbitrary X ⊆ X0
  have hround : ∀ (X Y : Finset ℕ), Y ⊆ X → X ⊆ X0 → X.Nonempty →
      ∃ ψ : ℕ → ℤ, (∀ k, ψ k = 0 ∨ ψ k = 1 ∨ ψ k = -1) ∧ (∀ k, ψ k ≠ 0 → k ∈ X) ∧
        X.card ≤ 10 * (X.filter (fun k => ψ k ≠ 0)).card ∧
        (∀ l h q r : ℕ, 0 < q →
          (|((∑ k ∈ X ∩ prog l h q r, ψ k : ℤ) : ℝ)|
              ≤ C₂ * (2 + C₁ ^ (1 / 8 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ) * ((X.card : ℝ) / n) ^ (1 / 16 : ℝ) ∧
           |((∑ k ∈ Y ∩ prog l h q r, ψ k : ℤ) : ℝ)|
              ≤ C₂ * (2 + C₁ ^ (1 / 8 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ) * ((X.card : ℝ) / n) ^ (1 / 16 : ℝ)) ∧
          ((∀ p ∈ X, Nat.Prime p) →
            |((∑ k ∈ X ∩ prog l h q r, ψ k : ℤ) : ℝ)|
              ≤ C₂ * (2 + C₁ ^ (1 / 8 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
                  * ((X.card : ℝ) * Real.log n / n) ^ (1 / 16 : ℝ) ∧
            |((∑ k ∈ Y ∩ prog l h q r, ψ k : ℤ) : ℝ)|
              ≤ C₂ * (2 + C₁ ^ (1 / 8 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
                  * ((X.card : ℝ) * Real.log n / n) ^ (1 / 16 : ℝ))) ∧
        (∀ (isY : Bool) (q ell j r l h : ℕ) (t s : ℤ),
          1 ≤ q → q ≤ Nat.log 2 n →
          1 ≤ ell → ell ≤ ⌊(n : ℝ) ^ (1 / 100 : ℝ)⌋₊ →
          1 ≤ j → j ≤ ⌊(n : ℝ) ^ (1 / 100 : ℝ)⌋₊ →
          |((∑ k ∈ freyLayer n X Y isY q ell j r t s ∩ Finset.Icc l h, ψ k : ℤ) : ℝ)|
            ≤ 2 * ((Nat.log 2 n + 2 : ℕ) : ℝ) * freyBudget n X) := by
    intro X Y hYX hXX0 hXne
    have hXr : X ⊆ Finset.range (n + 1) := hXX0.trans hX0r
    have hs1 : (1 : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hXne
    have hG0 : 0 ≤ (n : ℝ) ^ (1 / 4 : ℝ) * ((X.card : ℝ) / n) ^ (1 / 16 : ℝ) := by positivity
    have hP0 : 0 ≤ (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
        * ((X.card : ℝ) * Real.log n / n) ^ (1 / 16 : ℝ) := by positivity
    by_cases hpr : ∀ p ∈ X, Nat.Prime p
    · have hε0 : 0 < C₁ / Real.sqrt (Real.log n) := by positivity
      have hε1 : C₁ / Real.sqrt (Real.log n) ≤ 1 := by
        rw [div_le_one hsl]; exact (Real.le_sqrt' hC₁).mpr hlogC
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
      obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := hmain n X Y _ hnNb hYX hXr hXne hε0 hε1 hocc
      obtain ⟨hf1, hf2⟩ := round_assembly_final_prime n X.card (Real.log n) C₁ hn1 hs1 hlog1 hlogn hC₁
      have key_p : ∀ z : ℝ, z ≤ C₂ * ((n : ℝ) ^ (1 / 8 : ℝ)
            + Real.sqrt (((n : ℝ) ^ (1 / 8 : ℝ)) ^ 3
              * ((C₁ / Real.sqrt (Real.log n)) ^ (1 / 8 : ℝ)) ^ 2 * (X.card : ℝ) ^ (1 / 8 : ℝ))) →
          z ≤ C₂ * (2 + C₁ ^ (1 / 8 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
            * ((X.card : ℝ) * Real.log n / n) ^ (1 / 16 : ℝ) := by
        intro z hz
        calc z ≤ C₂ * ((1 + C₁ ^ (1 / 8 : ℝ)) * ((n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
              * ((X.card : ℝ) * Real.log n / n) ^ (1 / 16 : ℝ))) :=
            hz.trans (mul_le_mul_of_nonneg_left hf1 hC₂.le)
          _ ≤ C₂ * ((2 + C₁ ^ (1 / 8 : ℝ)) * ((n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
              * ((X.card : ℝ) * Real.log n / n) ^ (1 / 16 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hP0) hC₂.le
          _ = _ := by ring
      have key_g : ∀ z : ℝ, z ≤ C₂ * (2 + C₁ ^ (1 / 8 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ)
            / (Real.log n) ^ (1 / 8 : ℝ) * ((X.card : ℝ) * Real.log n / n) ^ (1 / 16 : ℝ) →
          z ≤ C₂ * (2 + C₁ ^ (1 / 8 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ)
            * ((X.card : ℝ) / n) ^ (1 / 16 : ℝ) := by
        intro z hz
        calc z ≤ C₂ * (2 + C₁ ^ (1 / 8 : ℝ)) * ((n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
              * ((X.card : ℝ) * Real.log n / n) ^ (1 / 16 : ℝ)) := le_of_eq (by ring) |> hz.trans
          _ ≤ C₂ * (2 + C₁ ^ (1 / 8 : ℝ)) * ((n : ℝ) ^ (1 / 4 : ℝ)
              * ((X.card : ℝ) / n) ^ (1 / 16 : ℝ)) :=
            mul_le_mul_of_nonneg_left hf2 (by positivity)
          _ = _ := by ring
      refine ⟨ψ, h1, h2, h3, fun l h q r hq => ?_, h5⟩
      obtain ⟨hX', hY'⟩ := h4 l h q r hq
      exact ⟨⟨key_g _ (key_p _ hX'), key_g _ (key_p _ hY')⟩, fun _ => ⟨key_p _ hX', key_p _ hY'⟩⟩
    · have hocc : ∀ (q r : ℕ) (S : Finset ℕ), 0 < q → S ⊆ X → (∀ k ∈ S, k % q = r) →
          (n : ℝ) ^ (1 / 8 : ℝ) ≤ (S.card : ℝ) → (q : ℝ) * (S.card : ℝ) ≤ 2 * 1 * n := by
        intro q r S hq hSX hres _
        have hSsub : S ⊆ Finset.range (n + 1) := hSX.trans hXr
        have h2 : q * (S.card - 1) ≤ n := by
          rcases S.eq_empty_or_nonempty with rfl | hSne
          · simp
          · have hmin := Finset.min'_mem S hSne
            have hmax := Finset.max'_mem S hSne
            have hle : S.max' hSne ≤ n := by have := Finset.mem_range.mp (hSsub hmax); omega
            have hcard_le : S.card ≤ (S.max' hSne - S.min' hSne) / q + 1 := by
              have hinj : S.card ≤ (Finset.range ((S.max' hSne - S.min' hSne) / q + 1)).card := by
                apply Finset.card_le_card_of_injOn (fun x => (x - S.min' hSne) / q)
                · intro x hx
                  rw [Finset.mem_coe, Finset.mem_range]
                  have hx1 : S.min' hSne ≤ x := Finset.min'_le S x hx
                  have hx2 : x ≤ S.max' hSne := Finset.le_max' S x hx
                  exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
                · intro x hx y hy heq
                  rw [Finset.mem_coe] at hx hy
                  have hx1 := Finset.min'_le S x hx
                  have hy1 := Finset.min'_le S y hy
                  have hrx := hres x hx
                  have hry := hres y hy
                  have hrm := hres (S.min' hSne) hmin
                  have hdx : q ∣ x - S.min' hSne :=
                    Nat.dvd_iff_mod_eq_zero.mpr (Nat.sub_mod_eq_zero_of_mod_eq (hrx.trans hrm.symm))
                  have hdy : q ∣ y - S.min' hSne :=
                    Nat.dvd_iff_mod_eq_zero.mpr (Nat.sub_mod_eq_zero_of_mod_eq (hry.trans hrm.symm))
                  have hmul : q * ((x - S.min' hSne) / q) = q * ((y - S.min' hSne) / q) :=
                    congrArg (q * ·) heq
                  rw [Nat.mul_div_cancel' hdx, Nat.mul_div_cancel' hdy] at hmul
                  omega
              simpa using hinj
            have hmul : q * (S.card - 1) ≤ q * ((S.max' hSne - S.min' hSne) / q) :=
              Nat.mul_le_mul_left q (Nat.sub_le_of_le_add hcard_le)
            have hdiv : q * ((S.max' hSne - S.min' hSne) / q) ≤ S.max' hSne - S.min' hSne :=
              Nat.mul_div_le _ _
            have hsub : S.max' hSne - S.min' hSne ≤ n := by omega
            exact (hmul.trans hdiv).trans hsub
        have hSge2 : 2 ≤ S.card := by
          have : (2 : ℝ) ≤ (S.card : ℝ) := (round_assembly_two_le n hn256).trans (by assumption)
          exact_mod_cast this
        have hnat : q * S.card ≤ 2 * n := by
          have : S.card ≤ 2 * (S.card - 1) := by omega
          calc q * S.card ≤ q * (2 * (S.card - 1)) := Nat.mul_le_mul_left q this
            _ = 2 * (q * (S.card - 1)) := by ring
            _ ≤ 2 * n := Nat.mul_le_mul_left 2 h2
        have hreal : (q : ℝ) * (S.card : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hnat
        linarith
      obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := hmain n X Y 1 hnNb hYX hXr hXne (by norm_num) le_rfl hocc
      have hf := round_assembly_final_gen n X.card hn1 hs1
      have key_g : ∀ z : ℝ, z ≤ C₂ * ((n : ℝ) ^ (1 / 8 : ℝ)
            + Real.sqrt (((n : ℝ) ^ (1 / 8 : ℝ)) ^ 3
              * ((1 : ℝ) ^ (1 / 8 : ℝ)) ^ 2 * (X.card : ℝ) ^ (1 / 8 : ℝ))) →
          z ≤ C₂ * (2 + C₁ ^ (1 / 8 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ)
            * ((X.card : ℝ) / n) ^ (1 / 16 : ℝ) := by
        intro z hz
        have hC1pos : 0 < C₁ ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hC₁ _
        have h2le : (2 : ℝ) ≤ 2 + C₁ ^ (1 / 8 : ℝ) := by linarith
        calc z ≤ C₂ * (2 * ((n : ℝ) ^ (1 / 4 : ℝ) * ((X.card : ℝ) / n) ^ (1 / 16 : ℝ))) :=
            hz.trans (mul_le_mul_of_nonneg_left hf hC₂.le)
          _ ≤ C₂ * ((2 + C₁ ^ (1 / 8 : ℝ)) * ((n : ℝ) ^ (1 / 4 : ℝ) * ((X.card : ℝ) / n) ^ (1 / 16 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2le hG0) hC₂.le
          _ = _ := by ring
      refine ⟨ψ, h1, h2, h3, fun l h q r hq => ?_, h5⟩
      obtain ⟨hX', hY'⟩ := h4 l h q r hq
      exact ⟨⟨key_g _ hX', key_g _ hY'⟩, fun h => absurd h hpr⟩
  -- Strong induction on X.card
  have hind : ∀ (m : ℕ) (X Y : Finset ℕ), X.card = m → Y ⊆ X → X ⊆ X0 →
      ∃ ε : ℕ → ℤ, (∀ k ∈ X, ε k = 1 ∨ ε k = -1) ∧
        (∀ l h q r : ℕ, 0 < q →
          (|((∑ k ∈ X ∩ prog l h q r, ε k : ℤ) : ℝ)|
              ≤ (C₂ * (2 + C₁ ^ (1 / 8 : ℝ)) / (1 - ρ)) * (n : ℝ) ^ (1 / 4 : ℝ) * ((X.card : ℝ) / n) ^ (1 / 16 : ℝ) ∧
           |((∑ k ∈ Y ∩ prog l h q r, ε k : ℤ) : ℝ)|
              ≤ (C₂ * (2 + C₁ ^ (1 / 8 : ℝ)) / (1 - ρ)) * (n : ℝ) ^ (1 / 4 : ℝ) * ((X.card : ℝ) / n) ^ (1 / 16 : ℝ)) ∧
          ((∀ p ∈ X, Nat.Prime p) →
            |((∑ k ∈ X ∩ prog l h q r, ε k : ℤ) : ℝ)|
              ≤ (C₂ * (2 + C₁ ^ (1 / 8 : ℝ)) / (1 - ρ)) * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
                  * ((X.card : ℝ) * Real.log n / n) ^ (1 / 16 : ℝ) ∧
            |((∑ k ∈ Y ∩ prog l h q r, ε k : ℤ) : ℝ)|
              ≤ (C₂ * (2 + C₁ ^ (1 / 8 : ℝ)) / (1 - ρ)) * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
                  * ((X.card : ℝ) * Real.log n / n) ^ (1 / 16 : ℝ))) ∧
        (∀ (isY : Bool) (q ell j r l h : ℕ) (t s : ℤ),
          1 ≤ q → q ≤ Nat.log 2 n →
          1 ≤ ell → ell ≤ ⌊(n : ℝ) ^ (1 / 100 : ℝ)⌋₊ →
          1 ≤ j → j ≤ ⌊(n : ℝ) ^ (1 / 100 : ℝ)⌋₊ →
          |((∑ k ∈ freyLayer n X Y isY q ell j r t s ∩ Finset.Icc l h, ε k : ℤ) : ℝ)|
            ≤ (2 / (1 - ρ)) * ((Nat.log 2 n + 2 : ℕ) : ℝ) * freyBudget n X) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro X Y hXm hYX hXX0
      rcases X.eq_empty_or_nonempty with hX0 | hXne
      · subst hX0
        have hY0 : Y = ∅ := Finset.subset_empty.mp hYX
        subst hY0
        refine ⟨fun _ => 1, fun _ h => absurd h (Finset.notMem_empty _), ?_, ?_⟩
        · intro l h q r _
          simp only [Finset.empty_inter, Finset.sum_empty, Int.cast_zero, abs_zero]
          exact ⟨⟨by positivity, by positivity⟩, fun _ => ⟨by positivity, by positivity⟩⟩
        · intro isY q ell j r l h t s _ _ _ _ _ _
          have hl : freyLayer n ∅ ∅ isY q ell j r t s = ∅ :=
            Finset.subset_empty.mp (freyLayer_subset n ∅ ∅ (Finset.Subset.refl _) isY q ell j r t s)
          rw [hl]
          simp only [Finset.empty_inter, Finset.sum_empty, Int.cast_zero, abs_zero]
          unfold freyBudget; positivity
      · obtain ⟨ψ, hψ1, hψ2, hψ3, hψ_prog, hψ_frey⟩ := hround X Y hYX hXX0 hXne
        let X' := X.filter (fun k => ψ k = 0)
        let Y' := Y.filter (fun k => ψ k = 0)
        have hX'sub : X' ⊆ X := Finset.filter_subset _ _
        have hY'X' : Y' ⊆ X' := Finset.filter_subset_filter _ hYX
        have hadd_card : X'.card + (X.filter (fun k => ψ k ≠ 0)).card = X.card := by
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
          congr 1; ext k; simp only [Finset.mem_union, Finset.mem_filter]; tauto
        have hX'card_lt : X'.card < m := by
          have hpos : 0 < (X.filter (fun k => ψ k ≠ 0)).card := by
            have := Finset.card_pos.mpr hXne; omega
          omega
        have hX'le910 : (X'.card : ℝ) ≤ 9 / 10 * (X.card : ℝ) := by
          have hnat : 10 * X'.card ≤ 9 * X.card := by omega
          have hreal : (10 : ℝ) * (X'.card : ℝ) ≤ 9 * (X.card : ℝ) := by exact_mod_cast hnat
          linarith
        obtain ⟨ε', hε'pm, hε'_prog, hε'_frey⟩ :=
          ih X'.card hX'card_lt X' Y' rfl hY'X' (hX'sub.trans hXX0)
        let ε : ℕ → ℤ := fun k => if ψ k = 0 then ε' k else ψ k
        have hsplit : ∀ (V : Finset ℕ), V ⊆ X →
            ∑ k ∈ V, ε k = ∑ k ∈ V, ψ k + ∑ k ∈ V.filter (fun k => ψ k = 0), ε' k := by
          intro V _
          rw [← Finset.sum_filter_add_sum_filter_not V (fun k => ψ k = 0)]
          have h1 : ∑ k ∈ V.filter (fun k => ψ k = 0), ε k =
              ∑ k ∈ V.filter (fun k => ψ k = 0), ε' k :=
            Finset.sum_congr rfl (fun k hk => by dsimp only [ε]; rw [ite_eq_left (Finset.mem_filter.mp hk).2])
          have h2 : ∑ k ∈ V.filter (fun k => ¬ ψ k = 0), ε k = ∑ k ∈ V, ψ k := by
            rw [← Finset.sum_filter_add_sum_filter_not V (fun k => ψ k = 0)]
            have hz : ∑ k ∈ V.filter (fun k => ψ k = 0), ψ k = 0 :=
              Finset.sum_eq_zero (fun k hk => (Finset.mem_filter.mp hk).2)
            rw [hz, zero_add]
            exact Finset.sum_congr rfl (fun k hk => by dsimp only [ε]; rw [ite_eq_right (Finset.mem_filter.mp hk).2])
          rw [h1, h2, add_comm]
        have hpow_ratio : (X'.card : ℝ) ^ (1 / 16 : ℝ) ≤ ρ * (X.card : ℝ) ^ (1 / 16 : ℝ) :=
          pow_step (by norm_num) (Nat.cast_nonneg _) hX'le910
        have hpow_gen : ((X'.card : ℝ) / n) ^ (1 / 16 : ℝ) ≤ ρ * ((X.card : ℝ) / n) ^ (1 / 16 : ℝ) := by
          apply pow_step (by norm_num) (by positivity)
          have h1 : (X'.card : ℝ) / n ≤ (9 / 10 * (X.card : ℝ)) / n :=
            div_le_div_of_nonneg_right hX'le910 hn0.le
          have h2 : (9 / 10 * (X.card : ℝ)) / n = 9 / 10 * ((X.card : ℝ) / n) := by ring
          linarith
        have hpow_prog : ((X'.card : ℝ) * Real.log n / n) ^ (1 / 16 : ℝ) ≤
            ρ * ((X.card : ℝ) * Real.log n / n) ^ (1 / 16 : ℝ) := by
          apply pow_step (by norm_num) (by positivity)
          have : 0 ≤ Real.log n / n := by positivity
          calc (X'.card : ℝ) * Real.log n / n = (X'.card : ℝ) * (Real.log n / n) := by ring
            _ ≤ (9 / 10 * (X.card : ℝ)) * (Real.log n / n) := mul_le_mul_of_nonneg_right hX'le910 this
            _ = 9 / 10 * ((X.card : ℝ) * Real.log n / n) := by ring
        refine ⟨ε, ?_, ?_, ?_⟩
        · intro k hk
          dsimp only [ε]
          by_cases hz : ψ k = 0
          · rw [ite_eq_left hz]; exact hε'pm k (Finset.mem_filter.mpr ⟨hk, hz⟩)
          · rw [ite_eq_right hz]
            rcases hψ1 k with h0 | h1 | hm1
            · exact absurd h0 hz
            · exact Or.inl h1
            · exact Or.inr hm1
        · intro l h q r hq
          have hstep_gen : ∀ (V V' : Finset ℕ), V ⊆ X → V' = V.filter (fun k => ψ k = 0) →
              |((∑ k ∈ V ∩ prog l h q r, ψ k : ℤ) : ℝ)| ≤
                C₂ * (2 + C₁ ^ (1 / 8 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ) * ((X.card : ℝ) / n) ^ (1 / 16 : ℝ) →
              |((∑ k ∈ V' ∩ prog l h q r, ε' k : ℤ) : ℝ)| ≤
                (C₂ * (2 + C₁ ^ (1 / 8 : ℝ)) / (1 - ρ)) * (n : ℝ) ^ (1 / 4 : ℝ) * ((X'.card : ℝ) / n) ^ (1 / 16 : ℝ) →
              |((∑ k ∈ V ∩ prog l h q r, ε k : ℤ) : ℝ)| ≤
                (C₂ * (2 + C₁ ^ (1 / 8 : ℝ)) / (1 - ρ)) * (n : ℝ) ^ (1 / 4 : ℝ) * ((X.card : ℝ) / n) ^ (1 / 16 : ℝ) := by
            intro V V' hVX hV' h1 h2
            have heq : ∑ k ∈ V ∩ prog l h q r, ε k =
                ∑ k ∈ V ∩ prog l h q r, ψ k + ∑ k ∈ V' ∩ prog l h q r, ε' k := by
              rw [hsplit _ (Finset.inter_subset_left.trans hVX), hV', Finset.filter_inter]
            have hs := round_step hρ1 (by positivity : 0 ≤ C₂ * (2 + C₁ ^ (1 / 8 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ))
              hpow_gen h1 (by refine h2.trans_eq ?_; ring)
            rw [heq, Int.cast_add]; exact hs.trans_eq (by ring)
          have hstep_pr : ∀ (V V' : Finset ℕ), V ⊆ X → V' = V.filter (fun k => ψ k = 0) →
              |((∑ k ∈ V ∩ prog l h q r, ψ k : ℤ) : ℝ)| ≤
                C₂ * (2 + C₁ ^ (1 / 8 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
                  * ((X.card : ℝ) * Real.log n / n) ^ (1 / 16 : ℝ) →
              |((∑ k ∈ V' ∩ prog l h q r, ε' k : ℤ) : ℝ)| ≤
                (C₂ * (2 + C₁ ^ (1 / 8 : ℝ)) / (1 - ρ)) * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
                  * ((X'.card : ℝ) * Real.log n / n) ^ (1 / 16 : ℝ) →
              |((∑ k ∈ V ∩ prog l h q r, ε k : ℤ) : ℝ)| ≤
                (C₂ * (2 + C₁ ^ (1 / 8 : ℝ)) / (1 - ρ)) * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
                  * ((X.card : ℝ) * Real.log n / n) ^ (1 / 16 : ℝ) := by
            intro V V' hVX hV' h1 h2
            have heq : ∑ k ∈ V ∩ prog l h q r, ε k =
                ∑ k ∈ V ∩ prog l h q r, ψ k + ∑ k ∈ V' ∩ prog l h q r, ε' k := by
              rw [hsplit _ (Finset.inter_subset_left.trans hVX), hV', Finset.filter_inter]
            have hs := round_step hρ1 (by positivity : 0 ≤ C₂ * (2 + C₁ ^ (1 / 8 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ))
              hpow_prog h1 (by refine h2.trans_eq ?_; ring)
            rw [heq, Int.cast_add]; exact hs.trans_eq (by ring)
          refine ⟨⟨hstep_gen X X' (Finset.Subset.refl _) rfl (hψ_prog l h q r hq).1.1 (hε'_prog l h q r hq).1.1,
              hstep_gen Y Y' hYX rfl (hψ_prog l h q r hq).1.2 (hε'_prog l h q r hq).1.2⟩,
            fun hXp => ?_⟩
          have hX'p : ∀ p ∈ X', Nat.Prime p := fun p hp => hXp p (hX'sub hp)
          exact ⟨hstep_pr X X' (Finset.Subset.refl _) rfl ((hψ_prog l h q r hq).2 hXp).1 ((hε'_prog l h q r hq).2 hX'p).1,
            hstep_pr Y Y' hYX rfl ((hψ_prog l h q r hq).2 hXp).2 ((hε'_prog l h q r hq).2 hX'p).2⟩
        · intro isY q ell j r l h t s hq1 hqQ hell1 hellP hj1 hjP
          have hlayer_filt : (freyLayer n X Y isY q ell j r t s ∩ Finset.Icc l h).filter (fun k => ψ k = 0) =
              freyLayer n X' Y' isY q ell j r t s ∩ Finset.Icc l h := by
            ext k; unfold freyLayer; split_ifs <;> simp only [Finset.mem_filter, Finset.mem_inter, X', Y'] <;> tauto
          have heq : ∑ k ∈ freyLayer n X Y isY q ell j r t s ∩ Finset.Icc l h, ε k =
              ∑ k ∈ freyLayer n X Y isY q ell j r t s ∩ Finset.Icc l h, ψ k +
              ∑ k ∈ freyLayer n X' Y' isY q ell j r t s ∩ Finset.Icc l h, ε' k := by
            rw [hsplit _ (Finset.inter_subset_left.trans (freyLayer_subset n X Y hYX isY q ell j r t s)),
              hlayer_filt]
          have h1 := hψ_frey isY q ell j r l h t s hq1 hqQ hell1 hellP hj1 hjP
          have h2 := hε'_frey isY q ell j r l h t s hq1 hqQ hell1 hellP hj1 hjP
          unfold freyBudget at h1 h2 ⊢
          let A_b : ℝ := 2 * ((Nat.log 2 n + 2 : ℕ) : ℝ) * ((n : ℝ) ^ (3 / 16 : ℝ) / (Real.log n) ^ 2)
          have hstep := round_step hρ1 (by positivity : 0 ≤ A_b) hpow_ratio
            (by refine h1.trans_eq ?_; dsimp only [A_b]; ring)
            (by refine h2.trans_eq ?_; dsimp only [A_b]; ring)
          rw [heq, Int.cast_add]
          exact hstep.trans_eq (by dsimp only [A_b]; ring)
  obtain ⟨ε, hεpm, hε_prog, hε_frey⟩ := hind X0.card X0 Y0 rfl hY0X0 (Finset.Subset.refl _)
  have hX0_card_le : (X0.card : ℝ) ≤ 4 * (n : ℝ) := by
    have := Finset.card_le_card hX0r
    rw [Finset.card_range] at this
    have : (X0.card : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast this
    linarith
  have hratio_gen : ((X0.card : ℝ) / n) ^ (1 / 16 : ℝ) ≤ (4 : ℝ) ^ (1 / 16 : ℝ) := by
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    rw [div_le_iff₀ hn0]; exact hX0_card_le
  have hlog2_le : ((Nat.log 2 n + 2 : ℕ) : ℝ) ≤ 3 * Real.log (n : ℝ) := by
    push_cast
    have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlogp : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
      have := Real.log_le_log (by positivity) hpow; rwa [Real.log_pow] at this
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hlog_ge6 : (6 : ℝ) ≤ Real.log (n : ℝ) := by
      rw [Real.le_log_iff_exp_le hn0]
      have h1 : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
      have h6 : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
      have hlt : Real.exp 1 ^ 6 < (2.7182818286 : ℝ) ^ 6 :=
        pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
      have hnum : (2.7182818286 : ℝ) ^ 6 < (1000 : ℝ) := by norm_num
      have hn1000R : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1000
      linarith
    nlinarith
  have hn_comb : (n : ℝ) ^ (3 / 16 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hn0]; norm_num
  refine ⟨ε, hεpm, ?_, ?_⟩
  · intro l h q r _ _ hq _
    obtain ⟨⟨hXg, hYg⟩, hp⟩ := hε_prog l h q r hq
    have hbd_g : (C₂ * (2 + C₁ ^ (1 / 8 : ℝ)) / (1 - ρ)) * (n : ℝ) ^ (1 / 4 : ℝ) * ((X0.card : ℝ) / n) ^ (1 / 16 : ℝ)
        ≤ C_all * (n : ℝ) ^ (1 / 4 : ℝ) := by
      calc _ ≤ (C₂ * (2 + C₁ ^ (1 / 8 : ℝ)) / (1 - ρ)) * (n : ℝ) ^ (1 / 4 : ℝ) * (4 : ℝ) ^ (1 / 16 : ℝ) :=
            mul_le_mul_of_nonneg_left hratio_gen (by positivity)
        _ = C_p * (n : ℝ) ^ (1 / 4 : ℝ) := by dsimp only [C_p]; ring
        _ ≤ C_all * (n : ℝ) ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    refine ⟨⟨hXg.trans hbd_g, hYg.trans hbd_g⟩, fun hX0p => ?_⟩
    obtain ⟨hXp, hYp⟩ := hp hX0p
    have hcheb : (X0.card : ℝ) * Real.log n ≤ 4 * (n : ℝ) := hCh n hnN₂ X0 hX0r hX0p
    have hratio_p : ((X0.card : ℝ) * Real.log n / n) ^ (1 / 16 : ℝ) ≤ (4 : ℝ) ^ (1 / 16 : ℝ) := by
      apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
      rw [div_le_iff₀ hn0]; exact hcheb
    have hbd_p : (C₂ * (2 + C₁ ^ (1 / 8 : ℝ)) / (1 - ρ)) * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
        * ((X0.card : ℝ) * Real.log n / n) ^ (1 / 16 : ℝ) ≤
        C_all * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) := by
      calc _ ≤ (C₂ * (2 + C₁ ^ (1 / 8 : ℝ)) / (1 - ρ)) * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
              * (4 : ℝ) ^ (1 / 16 : ℝ) :=
            mul_le_mul_of_nonneg_left hratio_p (by positivity)
        _ = C_p * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) := by dsimp only [C_p]; ring
        _ ≤ C_all * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    exact ⟨hXp.trans hbd_p, hYp.trans hbd_p⟩
  · intro isY q ell j r l h t s hq1 hqQ hell1 hellP hj1 hjP
    have h1 := hε_frey isY q ell j r l h t s hq1 hqQ hell1 hellP hj1 hjP
    unfold freyBudget at h1
    have hX0_pow_gen : (X0.card : ℝ) ^ (1 / 16 : ℝ) ≤ (4 : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) := by
      calc (X0.card : ℝ) ^ (1 / 16 : ℝ) ≤ (4 * (n : ℝ)) ^ (1 / 16 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hX0_card_le (by norm_num)
        _ = (4 : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) := Real.mul_rpow (by norm_num) hn0.le
    have hstep_base : (2 / (1 - ρ)) * ((Nat.log 2 n + 2 : ℕ) : ℝ) *
        ((n : ℝ) ^ (3 / 16 : ℝ) * (X0.card : ℝ) ^ (1 / 16 : ℝ) / (Real.log n) ^ 2) ≤
        (6 / (1 - ρ)) * ((n : ℝ) ^ (3 / 16 : ℝ) * (X0.card : ℝ) ^ (1 / 16 : ℝ) / Real.log n) := by
      have hmul : (2 / (1 - ρ)) * ((Nat.log 2 n + 2 : ℕ) : ℝ) ≤ (2 / (1 - ρ)) * (3 * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog2_le (by positivity)
      calc _ ≤ ((2 / (1 - ρ)) * (3 * Real.log (n : ℝ))) *
            ((n : ℝ) ^ (3 / 16 : ℝ) * (X0.card : ℝ) ^ (1 / 16 : ℝ) / (Real.log n) ^ 2) :=
          mul_le_mul_of_nonneg_right hmul (by positivity)
        _ = (6 / (1 - ρ)) * ((n : ℝ) ^ (3 / 16 : ℝ) * (X0.card : ℝ) ^ (1 / 16 : ℝ) / Real.log n) := by
          field_simp [hlog0.ne']; ring
    have h1' := h1.trans hstep_base
    have hbd_f : (6 / (1 - ρ)) * ((n : ℝ) ^ (3 / 16 : ℝ) * (X0.card : ℝ) ^ (1 / 16 : ℝ) / Real.log n) ≤
        C_all * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) := by
      have hlog_ge : (Real.log (n : ℝ)) ^ (1 / 8 : ℝ) ≤ Real.log (n : ℝ) := by
        calc (Real.log (n : ℝ)) ^ (1 / 8 : ℝ) ≤ (Real.log (n : ℝ)) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hlog1 (by norm_num)
          _ = Real.log (n : ℝ) := Real.rpow_one _
      calc (6 / (1 - ρ)) * ((n : ℝ) ^ (3 / 16 : ℝ) * (X0.card : ℝ) ^ (1 / 16 : ℝ) / Real.log n)
          ≤ (6 / (1 - ρ)) * ((n : ℝ) ^ (3 / 16 : ℝ) * ((4 : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ)) / Real.log n) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply div_le_div_of_nonneg_right _ hlog0.le
            exact mul_le_mul_of_nonneg_left hX0_pow_gen (by positivity)
        _ = C_f * ((n : ℝ) ^ (3 / 16 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ)) / Real.log n := by dsimp only [C_f]; ring
        _ = C_f * (n : ℝ) ^ (1 / 4 : ℝ) / Real.log n := by rw [hn_comb]
        _ ≤ C_f * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hlog_ge
        _ ≤ C_all * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have hL18_ge1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ (1 / 8 : ℝ) := Real.one_le_rpow hlog1 (by norm_num)
    exact ⟨(h1'.trans hbd_f).trans (div_le_self (by positivity) hL18_ge1), fun _ => h1'.trans hbd_f⟩

set_option maxHeartbeats 800000 in
/-- Main theorem combining progression windows and Frey joint trace windows. -/
theorem result :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ N₀, Even n →
      ∀ E : Finset ℕ, E ⊆ Finset.range (n + 1) →
        ∃ U : Finset ℕ, U ⊆ E ∧ (∀ a ∈ U, n - a ∉ U) ∧
          (∀ l u q r : ℕ, l ≤ u → u ≤ n → 0 < q → r < q →
            let err := |2 * ((U ∩ prog l u q r).card : ℝ) - ((E ∩ prog l u q r).card : ℝ)|
            err ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) ∧
              ((∀ a ∈ E, a.Prime) → err ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ))) ∧
          (∀ l u q r ell j : ℕ, l ≤ u → u ≤ n → 0 < q → r < q → q ≤ Nat.log 2 n →
            ell.Prime → j.Prime → 2 < ell → 2 < j → ell ≠ j →
            (ell : ℝ) ≤ (n : ℝ) ^ (1 / 100 : ℝ) → (j : ℝ) ≤ (n : ℝ) ^ (1 / 100 : ℝ) →
            ∀ t s : ℤ,
              let F := (prog l u q r).filter (fun a => a < n ∧ 0 < a ∧
                ¬ ell ∣ n * a * (n - a) ∧ ¬ j ∣ n * a * (n - a) ∧
                trFrey n a ell = t ∧ trFrey n a j = s)
              |2 * ((U ∩ F).card : ℝ) - ((E ∩ F).card : ℝ)| ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) ∧
                ((∀ a ∈ E, a.Prime) →
                  |2 * ((U ∩ F).card : ℝ) - ((E ∩ F).card : ℝ)| ≤
                    C * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ))) := by
  classical
  obtain ⟨C1, hC1, N1, hN1_1000, hcore⟩ := core_frey_all
  refine ⟨2 * C1 + 1, by linarith, N1, by omega, ?_⟩
  intro n hn _ E hE
  have hn1000 : 1000 ≤ n := le_trans hN1_1000 hn
  have hEn : ∀ k ∈ E, k ≤ n := fun k hk => by have := Finset.mem_range.mp (hE hk); omega
  set X : Finset ℕ := E.filter (fun k => 2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)) with hX
  set Y : Finset ℕ := E.filter (fun k => 2 * k < n ∧ n - k ∈ E) with hY
  have hYX : Y ⊆ X := by
    intro k hk; simp only [hX, hY, Finset.mem_filter] at hk ⊢; exact ⟨hk.1, Or.inl hk.2.1⟩
  have hXr : X ⊆ Finset.range (n + 1) := (Finset.filter_subset _ _).trans hE
  obtain ⟨ε, hε, hb_prog, hb_frey⟩ := hcore n hn X Y hYX hXr
  let χ : ℕ → ℤ := fun k => if 2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E) then ε k
     else if n < 2 * k ∧ n - k ∈ E then - ε (n - k) else -1
  have hχ1 : ∀ k, (2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)) → χ k = ε k := by
    intro k h; simp only [χ]; exact ite_eq_left_of_eq_true _ _ (eq_true h)
  have hχ2 : ∀ k, ¬ (2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)) → (n < 2 * k ∧ n - k ∈ E) →
      χ k = - ε (n - k) := by
    intro k h h'; simp only [χ]; rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_left_of_eq_true _ _ (eq_true h')]
  have hχ3 : ∀ k, ¬ (2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)) → ¬ (n < 2 * k ∧ n - k ∈ E) →
      χ k = -1 := by
    intro k h h'; simp only [χ]; rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h')]
  have hεY : ∀ j, j ∈ E → 2 * j < n → ε j = 1 ∨ ε j = -1 := by
    intro j hj h2; exact hε j (by simp only [hX, Finset.mem_filter]; exact ⟨hj, Or.inl h2⟩)
  have hχpm : ∀ k ∈ E, χ k = 1 ∨ χ k = -1 := by
    intro k hk
    have hkn := hEn k hk
    by_cases c1 : 2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)
    · rw [hχ1 k c1]; exact hε k (by simp only [hX, Finset.mem_filter]; exact ⟨hk, c1⟩)
    · by_cases c2 : n < 2 * k ∧ n - k ∈ E
      · rw [hχ2 k c1 c2]; rcases hεY (n - k) c2.2 (by omega) with h | h <;> simp [h]
      · rw [hχ3 k c1 c2]; right; rfl
  let U := E.filter (fun k => χ k = 1)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1000
    linarith [Real.exp_one_lt_three]
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hL18_pos : 0 < (Real.log (n : ℝ)) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hlog_pos _
  have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hn_ge1 (by norm_num)
  have h1_le_budget : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log (n : ℝ)) ^ (1 / 8 : ℝ) := by
    rw [le_div_iff₀ hL18_pos, one_mul]
    calc (Real.log (n : ℝ)) ^ (1 / 8 : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) :=
          Real.rpow_le_rpow hlog_pos.le (Real.log_le_self (by linarith)) (by norm_num)
      _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
  -- Helper: reflection split for any subset `S`
  have hsplit_any : ∀ (S SX SY : Finset ℕ),
      (∀ k ∈ E, k ∈ S → (2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)) → k ∈ SX) →
      (∀ k ∈ SX, k ∈ E ∧ k ∈ S ∧ (2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E))) →
      (∀ k ∈ E, k ∈ S → n < 2 * k → n - k ∈ E → n - k ∈ SY) →
      (∀ j ∈ SY, j ∈ Y ∧ n - j ∈ S) →
      ∀ B : ℝ, |((∑ k ∈ SX, ε k : ℤ) : ℝ)| ≤ B → |((∑ k ∈ SY, ε k : ℤ) : ℝ)| ≤ B →
        |2 * ((U ∩ S).card : ℝ) - ((E ∩ S).card : ℝ)| ≤ 2 * B + 1 := by
    intro S SX SY hSX1 hSX2 hSY1 hSY2 B hB1 hB2
    set Tmid := ((E ∩ S).filter (fun k => ¬ (2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)))).filter
      (fun k => ¬ (n < 2 * k ∧ n - k ∈ E))
    have hTcard : Tmid.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Tmid, Finset.mem_filter, Finset.mem_inter] at ha hb
      have han := hEn a ha.1.1.1
      have hbn := hEn b hb.1.1.1
      have h1 : 2 * a = n := by
        by_contra h'; push Not at h'
        rcases lt_or_gt_of_ne h' with hlt | hgt
        · exact ha.1.2 (Or.inl hlt)
        · by_cases hmem : n - a ∈ E
          · exact ha.2 ⟨hgt, hmem⟩
          · exact ha.1.2 (Or.inr ⟨hgt, hmem⟩)
      have h2 : 2 * b = n := by
        by_contra h'; push Not at h'
        rcases lt_or_gt_of_ne h' with hlt | hgt
        · exact hb.1.2 (Or.inl hlt)
        · by_cases hmem : n - b ∈ E
          · exact hb.2 ⟨hgt, hmem⟩
          · exact hb.1.2 (Or.inr ⟨hgt, hmem⟩)
      omega
    have hsum : ∑ k ∈ E ∩ S, χ k = (∑ k ∈ SX, ε k) - (∑ k ∈ SY, ε k) - (Tmid.card : ℤ) := by
      rw [← Finset.sum_filter_add_sum_filter_not (E ∩ S) (fun k => 2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E))]
      rw [← Finset.sum_filter_add_sum_filter_not ((E ∩ S).filter (fun k => ¬ (2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E))))
        (fun k => n < 2 * k ∧ n - k ∈ E)]
      have s1 : ∑ k ∈ (E ∩ S).filter (fun k => 2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)), χ k = ∑ k ∈ SX, ε k := by
        have heq : (E ∩ S).filter (fun k => 2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)) = SX := by
          ext k; simp only [Finset.mem_filter, Finset.mem_inter]
          exact ⟨fun ⟨⟨hkE, hkS⟩, hc⟩ => hSX1 k hkE hkS hc,
            fun hk => let ⟨hkE, hkS, hc⟩ := hSX2 k hk; ⟨⟨hkE, hkS⟩, hc⟩⟩
        rw [heq]
        exact Finset.sum_congr rfl (fun k hk => hχ1 k (hSX2 k hk).2.2)
      have s2 : ∑ k ∈ ((E ∩ S).filter (fun k => ¬ (2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)))).filter
          (fun k => n < 2 * k ∧ n - k ∈ E), χ k = - ∑ k ∈ SY, ε k := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_nbij' (fun k => n - k) (fun k => n - k) ?_ ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_inter] at hk
          exact hSY1 k hk.1.1.1 hk.1.1.2 hk.2.1 hk.2.2
        · intro j hj
          obtain ⟨hjY, hnjS⟩ := hSY2 j hj
          simp only [hY, Finset.mem_filter] at hjY
          have hjn := hEn j hjY.1
          have hnj : n - (n - j) = j := by omega
          simp only [Finset.mem_filter, Finset.mem_inter]
          refine ⟨⟨⟨hjY.2.2, hnjS⟩, ?_⟩, ⟨by omega, by rw [hnj]; exact hjY.1⟩⟩
          rintro (h' | h')
          · omega
          · exact h'.2 (by rw [hnj]; exact hjY.1)
        · intro k hk; simp only [Finset.mem_filter, Finset.mem_inter] at hk; have := hEn k hk.1.1.1; omega
        · intro j hj; obtain ⟨hjY, _⟩ := hSY2 j hj; simp only [hY, Finset.mem_filter] at hjY; have := hEn j hjY.1; omega
        · intro k hk; simp only [Finset.mem_filter] at hk; exact hχ2 k hk.1.2 hk.2
      have s3 : ∑ k ∈ Tmid, χ k = - (Tmid.card : ℤ) := by
        rw [Finset.sum_congr rfl (fun k hk => by simp only [Tmid, Finset.mem_filter] at hk; exact hχ3 k hk.1.2 hk.2)]
        simp
      rw [s1, s2, s3]; ring
    have hcard : (2 * ((U ∩ S).card : ℤ) - ((E ∩ S).card : ℤ)) = ∑ k ∈ E ∩ S, χ k := by
      dsimp only [U]; rw [Finset.filter_inter]
      exact two_card_sub (E ∩ S) χ (fun k hk => hχpm k (Finset.mem_inter.mp hk).1)
    have hreal : (2 * ((U ∩ S).card : ℝ) - ((E ∩ S).card : ℝ)) =
        ((∑ k ∈ SX, ε k : ℤ) : ℝ) - ((∑ k ∈ SY, ε k : ℤ) : ℝ) - (Tmid.card : ℝ) := by
      have := congrArg (fun z : ℤ => (z : ℝ)) (hcard.trans hsum)
      push_cast at this ⊢; exact this
    rw [hreal, abs_le]
    have ha := abs_le.mp hB1
    have hb := abs_le.mp hB2
    have hT0 : (0 : ℝ) ≤ (Tmid.card : ℝ) := Nat.cast_nonneg _
    have hT1 : (Tmid.card : ℝ) ≤ 1 := by exact_mod_cast hTcard
    constructor <;> linarith
  refine ⟨U, Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · intro k hk hk'
    simp only [U, Finset.mem_filter] at hk hk'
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
      have e2 := hχ2 (n - k) c1 (by rw [hnk]; exact ⟨by omega, hkE⟩)
      rw [hnk] at e2; rw [e2, ← e1, hk1] at hk1'; omega
    · have c1 : ¬ (2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)) := by rintro (h' | h') <;> omega
      have c2 : ¬ (n < 2 * k ∧ n - k ∈ E) := by rintro ⟨h', _⟩; omega
      rw [hχ3 k c1 c2] at hk1; omega
    · have e1 : χ (n - k) = ε (n - k) := hχ1 (n - k) (Or.inl (by omega))
      have c1 : ¬ (2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)) := by
        rintro (h' | h')
        · omega
        · exact h'.2 hkE'
      have e2 := hχ2 k c1 ⟨h, hkE'⟩
      rw [e2, ← e1, hk1'] at hk1; omega
  · intro l u q r hlu hun hq hr
    obtain ⟨⟨hXg, _⟩, hp1⟩ := hb_prog l u q r hlu hun hq hr
    obtain ⟨⟨_, hYg⟩, hp2⟩ := hb_prog (n - u) (n - l) q ((n + (q - r)) % q) (by omega) (by omega) hq
      (Nat.mod_lt _ hq)
    set P := prog l u q r
    set P' := prog (n - u) (n - l) q ((n + (q - r)) % q)
    have hwrap : ∀ B : ℝ, |((∑ k ∈ X ∩ P, ε k : ℤ) : ℝ)| ≤ B → |((∑ k ∈ Y ∩ P', ε k : ℤ) : ℝ)| ≤ B →
        |2 * ((U ∩ P).card : ℝ) - ((E ∩ P).card : ℝ)| ≤ 2 * B + 1 := by
      apply hsplit_any P (X ∩ P) (Y ∩ P')
      · intro k hkE hkP hc; exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hkE, hc⟩, hkP⟩
      · intro k hk; simp only [hX, Finset.mem_inter, Finset.mem_filter] at hk; exact ⟨hk.1.1, hk.2, hk.1.2⟩
      · intro k hkE hkP h2 hnkE
        have hkn := hEn k hkE
        refine Finset.mem_inter.mpr ⟨?_, ?_⟩
        · simp only [hY, Finset.mem_filter]; exact ⟨hnkE, by omega, by rw [show n - (n - k) = k by omega]; exact hkE⟩
        · rw [mem_prog_refl hkn hlu hun hr]; exact hkP
      · intro j hj
        simp only [hY, Finset.mem_inter, Finset.mem_filter] at hj
        have hjn := hEn j hj.1.1
        have hnj : n - (n - j) = j := by omega
        refine ⟨by simp only [hY, Finset.mem_filter]; exact hj.1, ?_⟩
        exact (mem_prog_refl (k := n - j) (n := n) (l := l) (h := u) (q := q) (r := r)
          (by omega) hlu hun hr).mp (by rw [hnj]; exact hj.2)
    refine ⟨(hwrap _ hXg hYg).trans (by nlinarith), fun hpr => ?_⟩
    have hXp : ∀ p ∈ X, Nat.Prime p := fun p hp => hpr p (Finset.mem_filter.mp hp).1
    have h1 := hwrap _ (hp1 hXp).1 (hp2 hXp).2
    refine h1.trans ?_
    have heq : (2 * C1 + 1) * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) =
        2 * (C1 * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)) +
        (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) := by ring
    rw [heq]; linarith
  · intro l u q r ell j hlu hun hq hr hqQ _ _ hell2 hj2 _ hellR hjR t s
    have hellP : ell ≤ ⌊(n : ℝ) ^ (1 / 100 : ℝ)⌋₊ := Nat.le_floor hellR
    have hjP : j ≤ ⌊(n : ℝ) ^ (1 / 100 : ℝ)⌋₊ := Nat.le_floor hjR
    obtain ⟨hXg, hXp_bd⟩ := hb_frey false q ell j r l u t s (by omega) hqQ (by omega) hellP (by omega) hjP
    obtain ⟨hYg, hYp_bd⟩ := hb_frey true q ell j r (n - u) (n - l) t s (by omega) hqQ (by omega) hellP (by omega) hjP
    set F := (prog l u q r).filter (fun a => a < n ∧ 0 < a ∧
      ¬ ell ∣ n * a * (n - a) ∧ ¬ j ∣ n * a * (n - a) ∧ trFrey n a ell = t ∧ trFrey n a j = s)
    let FX := freyLayer n X Y false q ell j r t s ∩ Finset.Icc l u
    let FY := freyLayer n X Y true q ell j r t s ∩ Finset.Icc (n - u) (n - l)
    have hwrap : ∀ B : ℝ, |((∑ k ∈ FX, ε k : ℤ) : ℝ)| ≤ B → |((∑ k ∈ FY, ε k : ℤ) : ℝ)| ≤ B →
        |2 * ((U ∩ F).card : ℝ) - ((E ∩ F).card : ℝ)| ≤ 2 * B + 1 := by
      apply hsplit_any F FX FY
      · intro k hkE hkF hc
        simp only [F, prog, Finset.mem_filter, Finset.mem_Icc] at hkF
        simp only [FX, freyLayer, hX, Bool.false_eq_true, ↓reduceIte, Finset.mem_inter,
          Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨⟨hkE, hc⟩, hkF.2.1, hkF.2.2.1, hkF.1.2, hkF.2.2.2.1, hkF.2.2.2.2.1,
          hkF.2.2.2.2.2.1, hkF.2.2.2.2.2.2⟩, hkF.1.1.1, hkF.1.1.2⟩
      · intro k hk
        simp only [FX, freyLayer, hX, Bool.false_eq_true, ↓reduceIte, Finset.mem_inter,
          Finset.mem_filter, Finset.mem_Icc] at hk
        refine ⟨hk.1.1.1, ?_, hk.1.1.2⟩
        simp only [F, prog, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hk.2, hk.1.2.2.2.1⟩, hk.1.2.1, hk.1.2.2.1, hk.1.2.2.2.2.1,
          hk.1.2.2.2.2.2.1, hk.1.2.2.2.2.2.2.1, hk.1.2.2.2.2.2.2.2⟩
      · intro k hkE hkF h2 hnkE
        simp only [F, prog, Finset.mem_filter, Finset.mem_Icc] at hkF
        have hnk : n - (n - k) = k := by omega
        simp only [FY, freyLayer, hY, ↓reduceIte, Finset.mem_inter, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨⟨hnkE, by omega, by rw [hnk]; exact hkE⟩, by omega, by omega,
          by rw [hnk]; exact hkF.1.2, by rw [hnk]; exact hkF.2.2.2.1,
          by rw [hnk]; exact hkF.2.2.2.2.1, by rw [hnk]; exact hkF.2.2.2.2.2.1,
          by rw [hnk]; exact hkF.2.2.2.2.2.2⟩, by omega, by omega⟩
      · intro k hk
        simp only [FY, freyLayer, ↓reduceIte, Finset.mem_inter, Finset.mem_filter, Finset.mem_Icc] at hk
        have hnk : n - (n - k) = k := by omega
        refine ⟨hk.1.1, ?_⟩
        simp only [F, prog, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨⟨by omega, by omega⟩, hk.1.2.2.2.1⟩, by omega, by omega,
          by rw [hnk]; exact hk.1.2.2.2.2.1, by rw [hnk]; exact hk.1.2.2.2.2.2.1,
          hk.1.2.2.2.2.2.2.1, hk.1.2.2.2.2.2.2.2⟩
    refine ⟨(hwrap _ hXg hYg).trans (by nlinarith), fun hpr => ?_⟩
    have hXp : ∀ p ∈ X, Nat.Prime p := fun p hp => hpr p (Finset.mem_filter.mp hp).1
    have h1 := hwrap _ (hXp_bd hXp) (hYp_bd hXp)
    refine h1.trans ?_
    have heq : (2 * C1 + 1) * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) =
        2 * (C1 * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)) +
        (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) := by ring
    rw [heq]; linarith

end Conjectures.Goldbach.RedTeamAFreyJointTraceShadow_aux

theorem Conjectures.Goldbach.RedTeamAFreyJointTraceShadow : (by
  classical
  exact
    let J := fun (l u q r : ℕ) => (Finset.Icc l u).filter (fun a => a % q = r)
    let tr := fun (n a ell : ℕ) => -∑ x ∈ Finset.range ell,
      jacobiSym ((x:ℤ)*((x:ℤ)-a)*((x:ℤ)-n)) ell
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ N₀, Even n →
      ∀ E : Finset ℕ, E ⊆ Finset.range (n+1) →
        ∃ U : Finset ℕ, U ⊆ E ∧ (∀ a ∈ U, n-a ∉ U) ∧
          (∀ l u q r : ℕ, l ≤ u → u ≤ n → 0 < q → r < q →
            let err := |2*((U ∩ J l u q r).card:ℝ) - ((E ∩ J l u q r).card:ℝ)|
            err ≤ C*(n:ℝ)^(1/4:ℝ) ∧
              ((∀ a ∈ E, a.Prime) → err ≤ C*(n:ℝ)^(1/4:ℝ)/(Real.log n)^(1/8:ℝ))) ∧
          (∀ l u q r ell j : ℕ, l ≤ u → u ≤ n → 0 < q → r < q → q ≤ Nat.log 2 n →
            ell.Prime → j.Prime → 2 < ell → 2 < j → ell ≠ j →
            (ell:ℝ) ≤ (n:ℝ)^(1/100:ℝ) → (j:ℝ) ≤ (n:ℝ)^(1/100:ℝ) →
            ∀ t s : ℤ,
              let F := (J l u q r).filter (fun a => a < n ∧ 0 < a ∧
                ¬ ell ∣ n*a*(n-a) ∧ ¬ j ∣ n*a*(n-a) ∧ tr n a ell = t ∧ tr n a j = s)
              |2*((U ∩ F).card:ℝ) - ((E ∩ F).card:ℝ)| ≤ C*(n:ℝ)^(1/4:ℝ) ∧
                ((∀ a ∈ E, a.Prime) →
                  |2*((U ∩ F).card:ℝ) - ((E ∩ F).card:ℝ)| ≤
                    C*(n:ℝ)^(1/4:ℝ)/(Real.log n)^(1/8:ℝ)))) :=
  Conjectures.Goldbach.RedTeamAFreyJointTraceShadow_aux.result
