import Mathlib
import Main
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae
import Conjectures.Cuts.Taskc98e29c7c40440bfed306184

namespace T784.DeMoivreJensen

open scoped BigOperators

section Part1

def pbPMF : List ℝ → ℕ → ℝ
  | [], r => if r = 0 then 1 else 0
  | t :: ts, r => (1 - t) * pbPMF ts r + (if r = 0 then 0 else t * pbPMF ts (r - 1))

theorem pbPMF_nonneg (l : List ℝ) (hl : ∀ t ∈ l, 0 ≤ t ∧ t ≤ 1) (r : ℕ) :
    0 ≤ pbPMF l r := by
  induction l generalizing r with
  | nil =>
    simp only [pbPMF]
    split_ifs <;> norm_num
  | cons t ts ih =>
    have ht : 0 ≤ t ∧ t ≤ 1 := hl t List.mem_cons_self
    have hts : ∀ u ∈ ts, 0 ≤ u ∧ u ≤ 1 := fun u hu => hl u (List.mem_cons_of_mem _ hu)
    simp only [pbPMF]
    have h1 : 0 ≤ (1 - t) * pbPMF ts r := mul_nonneg (sub_nonneg.mpr ht.2) (ih hts r)
    have h2 : 0 ≤ (if r = 0 then (0 : ℝ) else t * pbPMF ts (r - 1)) := by
      split_ifs
      · exact le_refl 0
      · exact mul_nonneg ht.1 (ih hts (r - 1))
    exact add_nonneg h1 h2

theorem pbPMF_eq_zero_of_gt (l : List ℝ) (r : ℕ) (hr : l.length < r) :
    pbPMF l r = 0 := by
  induction l generalizing r with
  | nil =>
    simp only [List.length_nil] at hr
    simp only [pbPMF]
    simp only [Nat.ne_of_gt hr, ↓reduceIte]
  | cons t ts ih =>
    simp only [List.length_cons] at hr
    have hr0 : r ≠ 0 := by omega
    have h1 : pbPMF ts r = 0 := ih r (by omega)
    have h2 : pbPMF ts (r - 1) = 0 := ih (r - 1) (by omega)
    simp only [pbPMF, hr0, ↓reduceIte, h1, h2, mul_zero, add_zero]

theorem pbPMF_sum (l : List ℝ) :
    ∑ r ∈ Finset.range (l.length + 1), pbPMF l r = 1 := by
  induction l with
  | nil =>
    simp [pbPMF]
  | cons t ts ih =>
    simp only [List.length_cons, pbPMF]
    rw [Finset.sum_add_distrib]
    have h1 : ∑ r ∈ Finset.range (ts.length + 1 + 1), (1 - t) * pbPMF ts r = 1 - t := by
      rw [← Finset.mul_sum, Finset.sum_range_succ, pbPMF_eq_zero_of_gt ts (ts.length + 1) (Nat.lt_succ_self _), add_zero, ih, mul_one]
    have h2 : ∑ r ∈ Finset.range (ts.length + 1 + 1), (if r = 0 then (0 : ℝ) else t * pbPMF ts (r - 1)) = t := by
      rw [Finset.sum_range_succ']
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, add_zero]
      rw [← Finset.mul_sum, ih, mul_one]
    rw [h1, h2]
    ring

theorem pbPMF_mean (l : List ℝ) :
    ∑ r ∈ Finset.range (l.length + 1), (r : ℝ) * pbPMF l r = l.sum := by
  induction l with
  | nil =>
    simp [pbPMF]
  | cons t ts ih =>
    simp only [List.length_cons, List.sum_cons, pbPMF]
    have hsplit : ∑ r ∈ Finset.range (ts.length + 1 + 1),
        (r : ℝ) * ((1 - t) * pbPMF ts r + if r = 0 then 0 else t * pbPMF ts (r - 1)) =
        (∑ r ∈ Finset.range (ts.length + 1 + 1), (1 - t) * ((r : ℝ) * pbPMF ts r)) +
        (∑ r ∈ Finset.range (ts.length + 1 + 1), if r = 0 then 0 else t * ((r : ℝ) * pbPMF ts (r - 1))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> ring
    rw [hsplit]
    have h1 : ∑ r ∈ Finset.range (ts.length + 1 + 1), (1 - t) * ((r : ℝ) * pbPMF ts r) = (1 - t) * ts.sum := by
      rw [← Finset.mul_sum, Finset.sum_range_succ, pbPMF_eq_zero_of_gt ts (ts.length + 1) (Nat.lt_succ_self _), mul_zero, add_zero, ih]
    have h2 : ∑ r ∈ Finset.range (ts.length + 1 + 1), (if r = 0 then (0 : ℝ) else t * ((r : ℝ) * pbPMF ts (r - 1))) =
        t * (ts.sum + 1) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, add_zero, Nat.cast_add, Nat.cast_one]
      have hterm : ∑ x ∈ Finset.range (ts.length + 1), t * (((x : ℝ) + 1) * pbPMF ts x) =
          t * (∑ x ∈ Finset.range (ts.length + 1), (x : ℝ) * pbPMF ts x + ∑ x ∈ Finset.range (ts.length + 1), pbPMF ts x) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        ring
      rw [hterm, ih, pbPMF_sum]
    rw [h1, h2]
    ring

theorem pbPMF_var (l : List ℝ) :
    ∑ r ∈ Finset.range (l.length + 1), ((r : ℝ) - l.sum) ^ 2 * pbPMF l r =
      (l.map (fun t => t * (1 - t))).sum := by
  induction l with
  | nil =>
    simp [pbPMF]
  | cons t ts ih =>
    simp only [List.length_cons, List.sum_cons, List.map_cons, pbPMF]
    set m := ts.sum
    have hsplit : ∑ r ∈ Finset.range (ts.length + 1 + 1),
        ((r : ℝ) - (t + m)) ^ 2 * ((1 - t) * pbPMF ts r + if r = 0 then 0 else t * pbPMF ts (r - 1)) =
        (1 - t) * (∑ r ∈ Finset.range (ts.length + 1 + 1), ((r : ℝ) - (t + m)) ^ 2 * pbPMF ts r) +
        t * (∑ r ∈ Finset.range (ts.length + 1 + 1), if r = 0 then 0 else ((r : ℝ) - (t + m)) ^ 2 * pbPMF ts (r - 1)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> ring
    rw [hsplit]
    have hmean : ∑ r ∈ Finset.range (ts.length + 1), ((r : ℝ) - m) * pbPMF ts r = 0 := by
      have : ∑ r ∈ Finset.range (ts.length + 1), ((r : ℝ) - m) * pbPMF ts r =
          ∑ r ∈ Finset.range (ts.length + 1), (r : ℝ) * pbPMF ts r - m * ∑ r ∈ Finset.range (ts.length + 1), pbPMF ts r := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        ring
      rw [this, pbPMF_mean, pbPMF_sum]
      ring
    have h1 : ∑ r ∈ Finset.range (ts.length + 1 + 1), ((r : ℝ) - (t + m)) ^ 2 * pbPMF ts r =
        (ts.map (fun u => u * (1 - u))).sum + t ^ 2 := by
      rw [Finset.sum_range_succ, pbPMF_eq_zero_of_gt ts (ts.length + 1) (Nat.lt_succ_self _), mul_zero, add_zero]
      have hexp : ∑ r ∈ Finset.range (ts.length + 1), ((r : ℝ) - (t + m)) ^ 2 * pbPMF ts r =
          (∑ r ∈ Finset.range (ts.length + 1), ((r : ℝ) - m) ^ 2 * pbPMF ts r) -
          2 * t * (∑ r ∈ Finset.range (ts.length + 1), ((r : ℝ) - m) * pbPMF ts r) +
          t ^ 2 * (∑ r ∈ Finset.range (ts.length + 1), pbPMF ts r) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        ring
      rw [hexp, ih, hmean, pbPMF_sum]
      ring
    have h2 : ∑ r ∈ Finset.range (ts.length + 1 + 1),
        (if r = 0 then (0 : ℝ) else ((r : ℝ) - (t + m)) ^ 2 * pbPMF ts (r - 1)) =
        (ts.map (fun u => u * (1 - u))).sum + (1 - t) ^ 2 := by
      rw [Finset.sum_range_succ']
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, add_zero, Nat.cast_add, Nat.cast_one]
      have hexp : ∑ x ∈ Finset.range (ts.length + 1), ((x : ℝ) + 1 - (t + m)) ^ 2 * pbPMF ts x =
          (∑ x ∈ Finset.range (ts.length + 1), ((x : ℝ) - m) ^ 2 * pbPMF ts x) +
          2 * (1 - t) * (∑ x ∈ Finset.range (ts.length + 1), ((x : ℝ) - m) * pbPMF ts x) +
          (1 - t) ^ 2 * (∑ x ∈ Finset.range (ts.length + 1), pbPMF ts x) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        ring
      rw [hexp, ih, hmean, pbPMF_sum]
      ring
    rw [h1, h2]
    ring

theorem pbPMF_pos_between (l : List ℝ) (hl : ∀ t ∈ l, 0 ≤ t ∧ t ≤ 1)
    {a b c : ℕ} (ha : 0 < pbPMF l a) (hc : 0 < pbPMF l c) (hab : a ≤ b) (hbc : b ≤ c) :
    0 < pbPMF l b := by
  induction l generalizing a b c with
  | nil =>
    have ha0 : a = 0 := by
      by_contra h
      simp [pbPMF, h] at ha
    have hc0 : c = 0 := by
      by_contra h
      simp [pbPMF, h] at hc
    have hb0 : b = 0 := by omega
    subst hb0
    simp [pbPMF]
  | cons t ts ih =>
    have ht : 0 ≤ t ∧ t ≤ 1 := hl t List.mem_cons_self
    have hts : ∀ u ∈ ts, 0 ≤ u ∧ u ≤ 1 := fun u hu => hl u (List.mem_cons_of_mem _ hu)
    by_cases ht0 : t = 0
    · subst ht0
      simp only [pbPMF, sub_zero, one_mul, zero_mul, ite_self, add_zero] at ha hc ⊢
      exact ih hts ha hc hab hbc
    · by_cases ht1 : t = 1
      · subst ht1
        simp only [pbPMF, sub_self, zero_mul, one_mul, zero_add] at ha hc ⊢
        have ha_pos : a ≠ 0 := by
          intro h
          subst h
          simp at ha
        have hc_pos : c ≠ 0 := by
          intro h
          subst h
          simp at hc
        have hb_pos : b ≠ 0 := by omega
        simp only [ha_pos, ↓reduceIte] at ha
        simp only [hc_pos, ↓reduceIte] at hc
        simp only [hb_pos, ↓reduceIte]
        exact ih hts ha hc (by omega) (by omega)
      · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have h1t_pos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht.2 ht1)
        have ha_cases : 0 < pbPMF ts a ∨ (a ≠ 0 ∧ 0 < pbPMF ts (a - 1)) := by
          simp only [pbPMF] at ha
          by_cases hpa : 0 < pbPMF ts a
          · exact Or.inl hpa
          · right
            have hle : pbPMF ts a ≤ 0 := not_lt.mp hpa
            have hge : 0 ≤ pbPMF ts a := pbPMF_nonneg ts hts a
            have h0 : pbPMF ts a = 0 := le_antisymm hle hge
            rw [h0, mul_zero, zero_add] at ha
            split_ifs at ha with ha0
            · exfalso; exact (lt_irrefl (0 : ℝ)) ha
            · refine ⟨ha0, ?_⟩
              by_contra hle2
              have : t * pbPMF ts (a - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.1 (not_lt.mp hle2)
              linarith
        have hc_cases : 0 < pbPMF ts c ∨ (c ≠ 0 ∧ 0 < pbPMF ts (c - 1)) := by
          simp only [pbPMF] at hc
          by_cases hpc : 0 < pbPMF ts c
          · exact Or.inl hpc
          · right
            have hle : pbPMF ts c ≤ 0 := not_lt.mp hpc
            have hge : 0 ≤ pbPMF ts c := pbPMF_nonneg ts hts c
            have h0 : pbPMF ts c = 0 := le_antisymm hle hge
            rw [h0, mul_zero, zero_add] at hc
            split_ifs at hc with hc0
            · exfalso; exact (lt_irrefl (0 : ℝ)) hc
            · refine ⟨hc0, ?_⟩
              by_contra hle2
              have : t * pbPMF ts (c - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.1 (not_lt.mp hle2)
              linarith
        by_cases hba : b = a
        · subst hba; exact ha
        · by_cases hbc_eq : b = c
          · subst hbc_eq; exact hc
          · have hb_pos : b ≠ 0 := by omega
            have ha' : ∃ a', (a' = a ∨ a' = a - 1) ∧ 0 < pbPMF ts a' := by
              rcases ha_cases with h | ⟨_, h⟩
              · exact ⟨a, Or.inl rfl, h⟩
              · exact ⟨a - 1, Or.inr rfl, h⟩
            rcases ha' with ⟨a', ha'eq, ha'pos⟩
            have ha'_le : a' ≤ a := by rcases ha'eq with rfl | rfl <;> omega
            rcases hc_cases with hcc | ⟨hc0, hcc⟩
            · have hb_ts : 0 < pbPMF ts b := ih hts ha'pos hcc (by omega) hbc
              simp only [pbPMF]
              have h2_nn : 0 ≤ (if b = 0 then (0 : ℝ) else t * pbPMF ts (b - 1)) := by
                split_ifs
                · exact le_refl 0
                · exact mul_nonneg ht.1 (pbPMF_nonneg ts hts (b - 1))
              have h1_pos : 0 < (1 - t) * pbPMF ts b := mul_pos h1t_pos hb_ts
              linarith
            · have hb_ts : 0 < pbPMF ts (b - 1) := ih hts ha'pos hcc (by omega) (by omega)
              simp only [pbPMF, hb_pos, ↓reduceIte]
              have h1_nn : 0 ≤ (1 - t) * pbPMF ts b := mul_nonneg (sub_nonneg.mpr ht.2) (pbPMF_nonneg ts hts b)
              have h2_pos : 0 < t * pbPMF ts (b - 1) := mul_pos ht_pos hb_ts
              linarith

noncomputable def q (l : List ℝ) (r : ℕ) : ℝ :=
  pbPMF l r / (Nat.choose l.length r : ℝ)

theorem q_nonneg (l : List ℝ) (hl : ∀ t ∈ l, 0 ≤ t ∧ t ≤ 1) (r : ℕ) :
    0 ≤ q l r :=
  div_nonneg (pbPMF_nonneg l hl r) (Nat.cast_nonneg _)

theorem q_eq_zero_of_gt (l : List ℝ) (r : ℕ) (hr : l.length < r) :
    q l r = 0 := by
  simp only [q, pbPMF_eq_zero_of_gt l r hr, zero_div]

theorem choose_succ_mul_sub (k r : ℕ) (_hr : r ≤ k + 1) :
    ((k + 1 - r : ℕ) : ℝ) * (Nat.choose (k + 1) r : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.choose k r : ℝ) := by
  have hnat : (k + 1 - r) * Nat.choose (k + 1) r = (k + 1) * Nat.choose k r := by
    linarith [Nat.choose_mul_succ_eq k r]
  exact_mod_cast hnat

theorem choose_succ_mul_pos (k r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ k + 1) :
    (r : ℝ) * (Nat.choose (k + 1) r : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.choose k (r - 1) : ℝ) := by
  have hnat : r * Nat.choose (k + 1) r = (k + 1) * Nat.choose k (r - 1) := by
    have h1 := Nat.choose_mul_succ_eq k (k + 1 - r)
    have hsym1 : Nat.choose (k + 1) (k + 1 - r) = Nat.choose (k + 1) r :=
      Nat.choose_symm_of_eq_add (by omega)
    have hsym2 : Nat.choose k (k + 1 - r) = Nat.choose k (r - 1) :=
      Nat.choose_symm_of_eq_add (by omega)
    have hsub : k + 1 - (k + 1 - r) = r := by omega
    rw [hsym1, hsym2, hsub] at h1
    linarith
  exact_mod_cast hnat

theorem q_cons_eq (t : ℝ) (ts : List ℝ) (r : ℕ) (hr : r ≤ ts.length + 1) :
    q (t :: ts) r =
      (1 - t) * (((ts.length + 1 - r : ℕ) : ℝ) / ((ts.length + 1 : ℕ) : ℝ)) * q ts r +
      t * ((r : ℝ) / ((ts.length + 1 : ℕ) : ℝ)) * q ts (r - 1) := by
  set k := ts.length
  have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have hc_pos : (0 : ℝ) < (Nat.choose (k + 1) r : ℝ) := by
    exact_mod_cast Nat.choose_pos hr
  simp only [q, List.length_cons, pbPMF]
  rw [add_div]
  have hterm1 : (1 - t) * pbPMF ts r / (Nat.choose (k + 1) r : ℝ) =
      (1 - t) * (((k + 1 - r : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * (pbPMF ts r / (Nat.choose k r : ℝ)) := by
    by_cases hrk : r = k + 1
    · subst hrk
      have hz : pbPMF ts (k + 1) = 0 := pbPMF_eq_zero_of_gt ts (k + 1) (Nat.lt_succ_self k)
      simp [hz]
    · have hr_le : r ≤ k := by omega
      have hck_pos : (0 : ℝ) < (Nat.choose k r : ℝ) := by exact_mod_cast Nat.choose_pos hr_le
      have hrel := choose_succ_mul_sub k r hr
      field_simp [hk1_pos.ne', hc_pos.ne', hck_pos.ne']
      calc
        (1 - t) * pbPMF ts r * (k + 1 : ℕ) * (Nat.choose k r : ℝ)
            = (1 - t) * pbPMF ts r * (((k + 1 : ℕ) : ℝ) * (Nat.choose k r : ℝ)) := by ring
        _ = (1 - t) * pbPMF ts r * (((k + 1 - r : ℕ) : ℝ) * (Nat.choose (k + 1) r : ℝ)) := by rw [← hrel]
        _ = (1 - t) * (k + 1 - r : ℕ) * pbPMF ts r * (Nat.choose (k + 1) r : ℝ) := by ring
        _ = (1 - t) * pbPMF ts r * (Nat.choose (k + 1) r : ℝ) * (k + 1 - r : ℕ) := by ring
  have hterm2 : (if r = 0 then (0 : ℝ) else t * pbPMF ts (r - 1)) / (Nat.choose (k + 1) r : ℝ) =
      t * ((r : ℝ) / ((k + 1 : ℕ) : ℝ)) * (pbPMF ts (r - 1) / (Nat.choose k (r - 1) : ℝ)) := by
    by_cases hr0 : r = 0
    · subst hr0; simp
    · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
      have hr1_le : r - 1 ≤ k := by omega
      have hck_pos : (0 : ℝ) < (Nat.choose k (r - 1) : ℝ) := by exact_mod_cast Nat.choose_pos hr1_le
      have hrel := choose_succ_mul_pos k r hr1 hr
      simp only [hr0, ↓reduceIte]
      field_simp [hk1_pos.ne', hc_pos.ne', hck_pos.ne']
      calc
        t * pbPMF ts (r - 1) * (k + 1 : ℕ) * (Nat.choose k (r - 1) : ℝ)
            = t * pbPMF ts (r - 1) * (((k + 1 : ℕ) : ℝ) * (Nat.choose k (r - 1) : ℝ)) := by ring
        _ = t * pbPMF ts (r - 1) * ((r : ℝ) * (Nat.choose (k + 1) r : ℝ)) := by rw [← hrel]
        _ = t * r * pbPMF ts (r - 1) * (Nat.choose (k + 1) r : ℝ) := by ring
        _ = t * pbPMF ts (r - 1) * (Nat.choose (k + 1) r : ℝ) * r := by ring
  rw [hterm1, hterm2]

theorem newton_step_algebra (t A B u v w z : ℝ)
    (ht1 : 0 ≤ t) (ht2 : t ≤ 1) (hA : 1 ≤ A) (_hB : 1 ≤ B)
    (hwvz : 0 ≤ w ^ 2 - v * z)
    (hvuw : 0 ≤ (B ^ 2 - 1) * (v ^ 2 - u * w))
    (hvwuz : 0 ≤ (A - 1) * (B - 1) * (v * w - u * z)) :
    0 ≤ ((1 - t) * A * w + t * B * v) ^ 2 -
        ((1 - t) * (A + 1) * v + t * (B - 1) * u) * ((1 - t) * (A - 1) * z + t * (B + 1) * w) := by
  have hid : ((1 - t) * A * w + t * B * v) ^ 2 -
      ((1 - t) * (A + 1) * v + t * (B - 1) * u) * ((1 - t) * (A - 1) * z + t * (B + 1) * w) =
      ((1 - t) * w - t * v) ^ 2 +
      (1 - t) ^ 2 * (A ^ 2 - 1) * (w ^ 2 - v * z) +
      t ^ 2 * (B ^ 2 - 1) * (v ^ 2 - u * w) +
      t * (1 - t) * (A - 1) * (B - 1) * (v * w - u * z) := by
    ring
  rw [hid]
  have h1t_nn : 0 ≤ 1 - t := sub_nonneg.mpr ht2
  have hA2_nn : 0 ≤ A ^ 2 - 1 := by nlinarith only [hA]
  have p1 : 0 ≤ ((1 - t) * w - t * v) ^ 2 := sq_nonneg _
  have p2 : 0 ≤ (1 - t) ^ 2 * (A ^ 2 - 1) * (w ^ 2 - v * z) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hA2_nn) hwvz
  have p3 : 0 ≤ t ^ 2 * (B ^ 2 - 1) * (v ^ 2 - u * w) := by
    rw [mul_assoc]
    exact mul_nonneg (sq_nonneg _) hvuw
  have p4 : 0 ≤ t * (1 - t) * (A - 1) * (B - 1) * (v * w - u * z) := by
    have : t * (1 - t) * (A - 1) * (B - 1) * (v * w - u * z) =
        (t * (1 - t)) * ((A - 1) * (B - 1) * (v * w - u * z)) := by ring
    rw [this]
    exact mul_nonneg (mul_nonneg ht1 h1t_nn) hvwuz
  linarith

theorem pbPMF_newton_aux (l : List ℝ) (hl : ∀ t ∈ l, 0 ≤ t ∧ t ≤ 1) :
    ∀ r : ℕ, 1 ≤ r → q l (r - 1) * q l (r + 1) ≤ (q l r) ^ 2 := by
  induction l with
  | nil =>
    intro r hr1
    have h0 : q [] r = 0 := q_eq_zero_of_gt [] r (by simp; omega)
    have h1 : q [] (r + 1) = 0 := q_eq_zero_of_gt [] (r + 1) (by simp)
    rw [h0, h1]
    simp
  | cons t ts ih =>
    intro r hr1
    have ht : 0 ≤ t ∧ t ≤ 1 := hl t List.mem_cons_self
    have hts : ∀ u ∈ ts, 0 ≤ u ∧ u ≤ 1 := fun u hu => hl u (List.mem_cons_of_mem _ hu)
    set k := ts.length
    by_cases hr_gt : k + 1 ≤ r
    · have h1 : q (t :: ts) (r + 1) = 0 := q_eq_zero_of_gt (t :: ts) (r + 1) (by simp; omega)
      rw [h1, mul_zero]
      exact sq_nonneg _
    · have hr_le : r ≤ k := by omega
      cases r with
      | zero => omega
      | succ m =>
        have hm_le : m + 1 ≤ k := by omega
        have hqm : q (t :: ts) m =
            (1 - t) * (((k + 1 - m : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * q ts m +
            t * ((m : ℝ) / ((k + 1 : ℕ) : ℝ)) * q ts (m - 1) :=
          q_cons_eq t ts m (by omega)
        have hqm1 : q (t :: ts) (m + 1) =
            (1 - t) * (((k - m : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * q ts (m + 1) +
            t * (((m + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * q ts m := by
          have hksub : k + 1 - (m + 1) = k - m := by omega
          simpa [hksub, Nat.add_sub_cancel] using q_cons_eq t ts (m + 1) (by omega)
        have hqm2 : q (t :: ts) (m + 2) =
            (1 - t) * (((k - (m + 1) : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * q ts (m + 2) +
            t * (((m + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * q ts (m + 1) := by
          have hksub : k + 1 - (m + 2) = k - (m + 1) := by omega
          simpa [hksub, Nat.add_sub_cancel] using q_cons_eq t ts (m + 2) (by omega)
        have hadd1 : m + 1 - 1 = m := Nat.add_sub_cancel m 1
        have hadd2 : m + 1 + 1 = m + 2 := rfl
        rw [hadd1, hadd2]
        let u := q ts (m - 1)
        let v := q ts m
        let w := q ts (m + 1)
        let z := q ts (m + 2)
        let A : ℝ := (k : ℝ) - m
        let B : ℝ := (m : ℝ) + 1
        have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
        have hA_ge : 1 ≤ A := by
          have hm1_le : (m : ℝ) + 1 ≤ k := by exact_mod_cast hm_le
          dsimp [A]; linarith
        have hB_ge : 1 ≤ B := by
          have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          dsimp [B]; linarith
        have hcast1 : ((k + 1 - m : ℕ) : ℝ) = A + 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
          dsimp [A]; ring
        have hcast2 : ((k - m : ℕ) : ℝ) = A := by
          rw [Nat.cast_sub (by omega)]
        have hcast3 : ((k - (m + 1) : ℕ) : ℝ) = A - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
          dsimp [A]; ring
        have hcast4 : ((m + 1 : ℕ) : ℝ) = B := by
          push_cast; rfl
        have hcast5 : ((m + 2 : ℕ) : ℝ) = B + 1 := by
          push_cast; dsimp [B]; ring
        have hcast6 : (m : ℝ) = B - 1 := by
          dsimp [B]; ring
        have hmul_denom : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ 2 := sq_pos_of_pos hk1_pos
        rw [← sub_nonneg]
        have hscaled : ((k + 1 : ℕ) : ℝ) ^ 2 * (q (t :: ts) (m + 1) ^ 2 - q (t :: ts) m * q (t :: ts) (m + 2)) =
            ((1 - t) * A * w + t * B * v) ^ 2 -
            ((1 - t) * (A + 1) * v + t * (B - 1) * u) * ((1 - t) * (A - 1) * z + t * (B + 1) * w) := by
          rw [hqm, hqm1, hqm2, hcast1, hcast2, hcast3, hcast4, hcast5, hcast6]
          dsimp [u, v, w, z]
          field_simp [hk1_pos.ne']
        have hwvz : 0 ≤ w ^ 2 - v * z := by
          have h := ih hts (m + 1) (by omega)
          simpa [Nat.add_sub_cancel] using sub_nonneg.mpr h
        have hvuw : 0 ≤ (B ^ 2 - 1) * (v ^ 2 - u * w) := by
          by_cases hm0 : m = 0
          · have hB1 : B = 1 := by dsimp [B]; rw [hm0]; simp
            rw [hB1]
            norm_num
          · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
            have h := ih hts m hm1
            have hB2 : 0 ≤ B ^ 2 - 1 := by nlinarith only [hB_ge]
            exact mul_nonneg hB2 (sub_nonneg.mpr h)
        have hvwuz : 0 ≤ (A - 1) * (B - 1) * (v * w - u * z) := by
          by_cases hm0 : m = 0
          · have hB1 : B = 1 := by dsimp [B]; rw [hm0]; simp
            rw [hB1]
            norm_num
          · by_cases hmk : m + 1 = k
            · have hA1 : A = 1 := by
                have hk_eq : (m : ℝ) + 1 = k := by exact_mod_cast hmk
                dsimp [A]; linarith
              rw [hA1]
              norm_num
            · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
              have hA_ge2 : 1 ≤ A - 1 := by
                have hm2_le : (m : ℝ) + 2 ≤ k := by exact_mod_cast (by omega : m + 2 ≤ k)
                dsimp [A]; linarith
              have hB_ge1 : 0 ≤ B - 1 := by linarith
              have hu_nn : 0 ≤ u := q_nonneg ts hts (m - 1)
              have hv_nn : 0 ≤ v := q_nonneg ts hts m
              have hw_nn : 0 ≤ w := q_nonneg ts hts (m + 1)
              have hz_nn : 0 ≤ z := q_nonneg ts hts (m + 2)
              have hdiff_nn : 0 ≤ v * w - u * z := by
                by_cases huz : u = 0 ∨ z = 0
                · rcases huz with hu0 | hz0
                  · rw [hu0, zero_mul, sub_zero]; exact mul_nonneg hv_nn hw_nn
                  · rw [hz0, mul_zero, sub_zero]; exact mul_nonneg hv_nn hw_nn
                · push Not at huz
                  have hu_pos : 0 < u := lt_of_le_of_ne hu_nn (Ne.symm huz.1)
                  have hz_pos : 0 < z := lt_of_le_of_ne hz_nn (Ne.symm huz.2)
                  have hpm_u : 0 < pbPMF ts (m - 1) := by
                    by_contra hle
                    have h0 : pbPMF ts (m - 1) = 0 := le_antisymm (not_lt.mp hle) (pbPMF_nonneg ts hts (m - 1))
                    simp [u, q, h0] at hu_pos
                  have hpm_z : 0 < pbPMF ts (m + 2) := by
                    by_contra hle
                    have h0 : pbPMF ts (m + 2) = 0 := le_antisymm (not_lt.mp hle) (pbPMF_nonneg ts hts (m + 2))
                    simp [z, q, h0] at hz_pos
                  have hpm_v : 0 < pbPMF ts m := pbPMF_pos_between ts hts hpm_u hpm_z (by omega) (by omega)
                  have hpm_w : 0 < pbPMF ts (m + 1) := pbPMF_pos_between ts hts hpm_u hpm_z (by omega) (by omega)
                  have hcv : (0 : ℝ) < (Nat.choose k m : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
                  have hcw : (0 : ℝ) < (Nat.choose k (m + 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
                  have hv_pos : 0 < v := div_pos hpm_v hcv
                  have hw_pos : 0 < w := div_pos hpm_w hcw
                  have h1 : u * w ≤ v ^ 2 := ih hts m hm1
                  have h2 : v * z ≤ w ^ 2 := by simpa [Nat.add_sub_cancel] using ih hts (m + 1) (by omega)
                  have hprod : (u * z) * (v * w) ≤ (v * w) * (v * w) := by
                    calc
                      (u * z) * (v * w) = (u * w) * (v * z) := by ring
                      _ ≤ v ^ 2 * w ^ 2 := mul_le_mul h1 h2 (mul_nonneg hv_nn hz_nn) (sq_nonneg v)
                      _ = (v * w) * (v * w) := by ring
                  have hvw_pos : 0 < v * w := mul_pos hv_pos hw_pos
                  exact sub_nonneg.mpr (le_of_mul_le_mul_right hprod hvw_pos)
              exact mul_nonneg (mul_nonneg (by linarith) hB_ge1) hdiff_nn
        have hprod_nn : 0 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * (q (t :: ts) (m + 1) ^ 2 - q (t :: ts) m * q (t :: ts) (m + 2)) := by
          rw [hscaled]
          exact newton_step_algebra t A B u v w z ht.1 ht.2 hA_ge hB_ge hwvz hvuw hvwuz
        exact nonneg_of_mul_nonneg_right hprod_nn hmul_denom

theorem pbPMF_newton (l : List ℝ) (hl : ∀ t ∈ l, 0 ≤ t ∧ t ≤ 1)
    (r : ℕ) (hr1 : 1 ≤ r) (_hr2 : r < l.length) :
    (q l r) ^ 2 ≥ q l (r - 1) * q l (r + 1) :=
  pbPMF_newton_aux l hl r hr1

end Part1

section Part2

noncomputable def binomPMF (k d r : ℕ) : ℝ :=
  (Nat.choose k r : ℝ) * ((d : ℝ) / k) ^ r * (1 - (d : ℝ) / k) ^ (k - r)

theorem binomPMF_succ_rel (k d r : ℕ) (hk : 1 ≤ k) (hd2 : d ≤ k - 1) :
    (((k - d : ℕ) : ℝ) / (k : ℝ)) * ((r + 1 : ℝ) * binomPMF k d (r + 1)) =
      ((d : ℝ) / (k : ℝ)) * (((k : ℝ) - r) * binomPMF k d r) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  by_cases hrk : k ≤ r
  · have h1 : Nat.choose k (r + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rcases eq_or_lt_of_le hrk with rfl | hlt
    · simp [binomPMF]
    · have h2 : Nat.choose k r = 0 := Nat.choose_eq_zero_of_lt hlt
      simp [binomPMF, h1, h2]
  · have hr_lt : r < k := Nat.lt_of_not_le hrk
    have hcast_choose : ((r + 1 : ℝ) * (Nat.choose k (r + 1) : ℝ)) = ((k : ℝ) - r) * (Nat.choose k r : ℝ) := by
      have h1 := choose_succ_mul_pos (k - 1) (r + 1) (by omega) (by omega)
      have h2 := choose_succ_mul_sub (k - 1) r (by omega)
      have hk1 : k - 1 + 1 = k := by omega
      rw [hk1, Nat.add_sub_cancel] at h1
      rw [hk1] at h2
      have hsub_cast : ((k - r : ℕ) : ℝ) = (k : ℝ) - r := Nat.cast_sub hr_lt.le
      rw [← hsub_cast]
      push_cast at h1 ⊢
      linarith
    have hkd : ((k - d : ℕ) : ℝ) / (k : ℝ) = 1 - (d : ℝ) / (k : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      field_simp [hk_pos.ne']
    have hpow : k - r = (k - (r + 1)) + 1 := by omega
    simp only [binomPMF]
    rw [hkd, hpow, pow_succ, pow_succ]
    calc
      (1 - (d : ℝ) / k) * ((r + 1 : ℝ) * ((Nat.choose k (r + 1) : ℝ) * (((d : ℝ) / k) ^ r * ((d : ℝ) / k)) * (1 - (d : ℝ) / k) ^ (k - (r + 1))))
          = ((r + 1 : ℝ) * (Nat.choose k (r + 1) : ℝ)) * (((d : ℝ) / k) ^ r * ((d : ℝ) / k)) * ((1 - (d : ℝ) / k) ^ (k - (r + 1)) * (1 - (d : ℝ) / k)) := by ring
      _ = (((k : ℝ) - r) * (Nat.choose k r : ℝ)) * (((d : ℝ) / k) ^ r * ((d : ℝ) / k)) * ((1 - (d : ℝ) / k) ^ (k - (r + 1)) * (1 - (d : ℝ) / k)) := by rw [hcast_choose]
      _ = ((d : ℝ) / k) * (((k : ℝ) - r) * ((Nat.choose k r : ℝ) * ((d : ℝ) / k) ^ r * ((1 - (d : ℝ) / k) ^ (k - (r + 1)) * (1 - (d : ℝ) / k)))) := by ring

theorem deMoivre_left (k d : ℕ) (hk : 1 ≤ k) (_hd1 : 1 ≤ d) (hd2 : d ≤ k - 1) :
    ∑ r ∈ Finset.range d, ((d : ℝ) - r) * binomPMF k d r =
      ((d : ℝ) * ((k : ℝ) - d) / k) * binomPMF k d d := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hkd : ((k - d : ℕ) : ℝ) = (k : ℝ) - d := Nat.cast_sub (by omega)
  let F : ℕ → ℝ := fun r => (((k - d : ℕ) : ℝ) / (k : ℝ)) * ((r : ℝ) * binomPMF k d r)
  have hterm : ∀ r : ℕ, ((d : ℝ) - r) * binomPMF k d r = F (r + 1) - F r := by
    intro r
    dsimp [F]
    rw [Nat.cast_add, Nat.cast_one, binomPMF_succ_rel k d r hk hd2, hkd]
    field_simp [hk_pos.ne']
    ring
  simp_rw [hterm]
  rw [Finset.sum_range_sub F d]
  dsimp [F]
  rw [hkd]
  simp only [Nat.cast_zero, zero_mul, mul_zero, sub_zero]
  ring

theorem deMoivre_right (k d : ℕ) (hk : 1 ≤ k) (_hd1 : 1 ≤ d) (hd2 : d ≤ k - 1) :
    ∑ r ∈ Finset.Ico (d + 1) (k + 1), ((r : ℝ) - d) * binomPMF k d r =
      ((d : ℝ) * ((k : ℝ) - d) / k) * binomPMF k d d := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hkd : ((k - d : ℕ) : ℝ) = (k : ℝ) - d := Nat.cast_sub (by omega)
  let F : ℕ → ℝ := fun r => (((k - d : ℕ) : ℝ) / (k : ℝ)) * ((r : ℝ) * binomPMF k d r)
  have hterm : ∀ r : ℕ, ((r : ℝ) - d) * binomPMF k d r = F r - F (r + 1) := by
    intro r
    dsimp [F]
    rw [Nat.cast_add, Nat.cast_one, binomPMF_succ_rel k d r hk hd2, hkd]
    field_simp [hk_pos.ne']
    ring
  have hico : ∑ r ∈ Finset.Ico (d + 1) (k + 1), ((r : ℝ) - d) * binomPMF k d r =
      ∑ r ∈ Finset.Ico d (k + 1), ((r : ℝ) - d) * binomPMF k d r := by
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : d < k + 1)]
    simp
  rw [hico]
  simp_rw [hterm]
  have htel : ∑ x ∈ Finset.Ico d (k + 1), (F x - F (x + 1)) = F d - F (k + 1) := by
    rw [Finset.sum_Ico_eq_sum_range]
    have hsub := Finset.sum_range_sub' (fun x => F (d + x)) (k + 1 - d)
    have harg : ∀ x : ℕ, F (d + (x + 1)) = F (d + x + 1) := fun x => by
      rw [Nat.add_assoc]
    simp_rw [harg] at hsub
    rw [hsub, Nat.add_zero, show d + (k + 1 - d) = k + 1 by omega]
  rw [htel]
  have hk1_zero : binomPMF k d (k + 1) = 0 := by
    simp [binomPMF]
  dsimp [F]
  rw [hk1_zero, mul_zero, mul_zero, sub_zero, hkd]
  ring

theorem nat_prod_le_half_prod (k d : ℕ) (hd : d ≤ k) :
    d * (k - d) ≤ (k / 2) * ((k + 1) / 2) := by
  have hk_mod : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
  rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
  · set m := k / 2
    have hk : k = 2 * m := by omega
    have hq1 : (k + 1) / 2 = m := by omega
    rw [hq1]
    zify [hd]
    have : ((d : ℤ) - m) ^ 2 ≥ 0 := sq_nonneg _
    nlinarith [show (k : ℤ) = 2 * m by exact_mod_cast hk]
  · set m := k / 2
    have hk : k = 2 * m + 1 := by omega
    have hq1 : (k + 1) / 2 = m + 1 := by omega
    rw [hq1]
    zify [hd]
    by_cases hdm : (d : ℤ) ≤ m
    · nlinarith [show (k : ℤ) = 2 * m + 1 by exact_mod_cast hk,
        mul_nonneg (show 0 ≤ (m : ℤ) - d by linarith) (show 0 ≤ (m : ℤ) + 1 - d by linarith)]
    · nlinarith [show (k : ℤ) = 2 * m + 1 by exact_mod_cast hk,
        mul_nonneg (show 0 ≤ (d : ℤ) - m by linarith) (show 0 ≤ (d : ℤ) - m - 1 by linarith)]

theorem pb_jensen_single_bin_lower (l : List ℝ) (hl : ∀ t ∈ l, 0 ≤ t ∧ t ≤ 1) (S U : ℤ) :
    max 0 ((U : ℝ) - ((S : ℝ) + l.sum)) ≤
      ∑ r ∈ Finset.range (l.length + 1), max 0 ((U : ℝ) - ((S : ℝ) + r)) * pbPMF l r := by
  have h1 : 0 ≤ ∑ r ∈ Finset.range (l.length + 1), max 0 ((U : ℝ) - ((S : ℝ) + r)) * pbPMF l r :=
    Finset.sum_nonneg fun r _ => mul_nonneg (le_max_left _ _) (pbPMF_nonneg l hl r)
  have h2 : (U : ℝ) - ((S : ℝ) + l.sum) ≤
      ∑ r ∈ Finset.range (l.length + 1), max 0 ((U : ℝ) - ((S : ℝ) + r)) * pbPMF l r := by
    have heq : (U : ℝ) - ((S : ℝ) + l.sum) =
        ∑ r ∈ Finset.range (l.length + 1), ((U : ℝ) - ((S : ℝ) + r)) * pbPMF l r := by
      have hexp : ∑ r ∈ Finset.range (l.length + 1), ((U : ℝ) - ((S : ℝ) + r)) * pbPMF l r =
          ((U : ℝ) - S) * (∑ r ∈ Finset.range (l.length + 1), pbPMF l r) -
          (∑ r ∈ Finset.range (l.length + 1), (r : ℝ) * pbPMF l r) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        ring
      rw [hexp, pbPMF_sum, pbPMF_mean]
      ring
    rw [heq]
    refine Finset.sum_le_sum fun r _ => ?_
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pbPMF_nonneg l hl r)
  exact max_le h1 h2

theorem pb_jensen_single_bin_upper (l : List ℝ) (hk : 2 ≤ l.length) (hl : ∀ t ∈ l, 0 ≤ t ∧ t ≤ 1)
    (S U : ℤ) :
    ∑ r ∈ Finset.range (l.length + 1), max 0 ((U : ℝ) - ((S : ℝ) + r)) * pbPMF l r -
      max 0 ((U : ℝ) - ((S : ℝ) + l.sum)) ≤
      ((((l.length / 2 : ℕ) * ((l.length + 1) / 2 : ℕ) : ℕ) : ℝ) / (l.length : ℝ)) *
        (if 0 ≤ U - S ∧ U - S ≤ l.length then pbPMF l (U - S).toNat else 0) := by
  set k := l.length
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hrhs_nn : 0 ≤ ((((k / 2 : ℕ) * ((k + 1) / 2 : ℕ) : ℕ) : ℝ) / (k : ℝ)) *
      (if 0 ≤ U - S ∧ U - S ≤ k then pbPMF l (U - S).toNat else 0) := by
    refine mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
    split_ifs
    · exact pbPMF_nonneg l hl _
    · exact le_refl 0
  by_cases hlow : U - S ≤ 0
  · have hsum_zero : ∑ r ∈ Finset.range (k + 1), max 0 ((U : ℝ) - ((S : ℝ) + r)) * pbPMF l r = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      have hle : (U : ℝ) - ((S : ℝ) + r) ≤ 0 := by
        have hUS : (U : ℝ) ≤ (S : ℝ) := by exact_mod_cast show U ≤ S by omega
        have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        linarith
      rw [max_eq_left hle, zero_mul]
    rw [hsum_zero, zero_sub]
    have hmax_nn : 0 ≤ max 0 ((U : ℝ) - ((S : ℝ) + l.sum)) := le_max_left _ _
    linarith
  · by_cases hhigh : (k : ℤ) ≤ U - S
    · have hsum_eq : ∑ r ∈ Finset.range (k + 1), max 0 ((U : ℝ) - ((S : ℝ) + r)) * pbPMF l r =
          (U : ℝ) - ((S : ℝ) + l.sum) := by
        have hterm : ∑ r ∈ Finset.range (k + 1), max 0 ((U : ℝ) - ((S : ℝ) + r)) * pbPMF l r =
            ∑ r ∈ Finset.range (k + 1), ((U : ℝ) - ((S : ℝ) + r)) * pbPMF l r := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hge : 0 ≤ (U : ℝ) - ((S : ℝ) + r) := by
            have hUS : (S : ℝ) + k ≤ (U : ℝ) := by exact_mod_cast show S + (k : ℤ) ≤ U by omega
            have hr_le : (r : ℝ) ≤ k := Nat.cast_le.mpr hrk
            linarith
          rw [max_eq_right hge]
        rw [hterm]
        have hexp : ∑ r ∈ Finset.range (k + 1), ((U : ℝ) - ((S : ℝ) + r)) * pbPMF l r =
            ((U : ℝ) - S) * (∑ r ∈ Finset.range (k + 1), pbPMF l r) -
            (∑ r ∈ Finset.range (k + 1), (r : ℝ) * pbPMF l r) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          ring
        rw [hexp, pbPMF_sum, pbPMF_mean]
        ring
      rw [hsum_eq]
      have hle : (U : ℝ) - ((S : ℝ) + l.sum) ≤ max 0 ((U : ℝ) - ((S : ℝ) + l.sum)) := le_max_right _ _
      linarith
    · have hd_range : 0 ≤ U - S ∧ U - S ≤ k := by omega
      simp only [hd_range]
      set d : ℕ := (U - S).toNat
      have hd1 : 1 ≤ d := by omega
      have hd2 : d ≤ k - 1 := by omega
      have hd_cast : (U : ℝ) - S = (d : ℝ) := by
        have : (U - S : ℤ) = (d : ℤ) := by omega
        exact_mod_cast this
      have hcoef : ((d : ℝ) * ((k : ℝ) - d) / k) ≤
          ((((k / 2 : ℕ) * ((k + 1) / 2 : ℕ) : ℕ) : ℝ) / (k : ℝ)) := by
        have hnat := nat_prod_le_half_prod k d (by omega)
        have hcast : (d : ℝ) * ((k : ℝ) - d) = ((d * (k - d) : ℕ) : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_sub (by omega)]
        rw [hcast]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hnat) hk_pos.le
      suffices hmain :
          ∑ r ∈ Finset.range (k + 1), max 0 ((U : ℝ) - ((S : ℝ) + r)) * pbPMF l r -
            max 0 ((U : ℝ) - ((S : ℝ) + l.sum)) ≤
            ((d : ℝ) * ((k : ℝ) - d) / k) * pbPMF l d by
        exact hmain.trans (mul_le_mul_of_nonneg_right hcoef (pbPMF_nonneg l hl d))
      let L_sum : ℝ := ∑ r ∈ Finset.range d, ((d : ℝ) - r) * pbPMF l r
      let R_sum : ℝ := ∑ r ∈ Finset.Ico (d + 1) (k + 1), ((r : ℝ) - d) * pbPMF l r
      have hL_eq : ∑ r ∈ Finset.range (k + 1), max 0 ((U : ℝ) - ((S : ℝ) + r)) * pbPMF l r = L_sum := by
        have hsplit : Finset.range (k + 1) = Finset.range d ∪ Finset.Ico d (k + 1) := by
          ext r
          simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
          omega
        have hdisj : Disjoint (Finset.range d) (Finset.Ico d (k + 1)) :=
          Finset.disjoint_left.mpr fun r h1 h2 => by
            simp only [Finset.mem_range] at h1
            simp only [Finset.mem_Ico] at h2
            omega
        rw [hsplit, Finset.sum_union hdisj]
        have h1 : ∑ r ∈ Finset.range d, max 0 ((U : ℝ) - ((S : ℝ) + r)) * pbPMF l r = L_sum := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have hrd : r < d := Finset.mem_range.mp hr
          have hsub : (U : ℝ) - ((S : ℝ) + r) = (d : ℝ) - r := by linarith
          have hle : (r : ℝ) ≤ d := Nat.cast_le.mpr hrd.le
          rw [hsub, max_eq_right (by linarith)]
        have h2 : ∑ r ∈ Finset.Ico d (k + 1), max 0 ((U : ℝ) - ((S : ℝ) + r)) * pbPMF l r = 0 := by
          refine Finset.sum_eq_zero fun r hr => ?_
          have hrd : d ≤ r := (Finset.mem_Ico.mp hr).1
          have hsub : (U : ℝ) - ((S : ℝ) + r) = (d : ℝ) - r := by linarith
          have hle : (d : ℝ) ≤ r := Nat.cast_le.mpr hrd
          rw [hsub, max_eq_left (by linarith), zero_mul]
        rw [h1, h2, add_zero]
      have hdiff_eq : L_sum - R_sum = (U : ℝ) - ((S : ℝ) + l.sum) := by
        have htot : (U : ℝ) - ((S : ℝ) + l.sum) =
            ∑ r ∈ Finset.range (k + 1), ((d : ℝ) - r) * pbPMF l r := by
          have hexp : ∑ r ∈ Finset.range (k + 1), ((d : ℝ) - r) * pbPMF l r =
              (d : ℝ) * (∑ r ∈ Finset.range (k + 1), pbPMF l r) -
              (∑ r ∈ Finset.range (k + 1), (r : ℝ) * pbPMF l r) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun r _ => ?_
            ring
          rw [hexp, pbPMF_sum, pbPMF_mean]
          linarith
        rw [htot]
        have hsplit : Finset.range (k + 1) = Finset.range d ∪ Finset.Ico d (k + 1) := by
          ext r
          simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
          omega
        have hdisj : Disjoint (Finset.range d) (Finset.Ico d (k + 1)) :=
          Finset.disjoint_left.mpr fun r h1 h2 => by
            simp only [Finset.mem_range] at h1
            simp only [Finset.mem_Ico] at h2
            omega
        rw [hsplit, Finset.sum_union hdisj, Finset.sum_eq_sum_Ico_succ_bot (by omega : d < k + 1)]
        simp only [sub_self, zero_mul, zero_add]
        have hneg : ∑ r ∈ Finset.Ico (d + 1) (k + 1), ((d : ℝ) - r) * pbPMF l r = -R_sum := by
          dsimp [R_sum]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          ring
        rw [hneg]
        ring
      rw [hL_eq, ← hdiff_eq]
      have hlhs_min : L_sum - max 0 (L_sum - R_sum) = min L_sum R_sum := by
        rcases le_total R_sum L_sum with h | h
        · rw [max_eq_right (sub_nonneg.mpr h), min_eq_right h]; ring
        · rw [max_eq_left (sub_nonpos.mpr h), min_eq_left h]; ring
      rw [hlhs_min]
      have hL_nn : 0 ≤ L_sum := Finset.sum_nonneg fun r hr => by
        have hrd : r < d := Finset.mem_range.mp hr
        have hle : (r : ℝ) ≤ d := Nat.cast_le.mpr hrd.le
        exact mul_nonneg (by linarith) (pbPMF_nonneg l hl r)
      have hR_nn : 0 ≤ R_sum := Finset.sum_nonneg fun r hr => by
        have hrd : d + 1 ≤ r := (Finset.mem_Ico.mp hr).1
        have hle : (d : ℝ) ≤ r := Nat.cast_le.mpr (by omega)
        exact mul_nonneg (by linarith) (pbPMF_nonneg l hl r)
      by_cases hpd : pbPMF l d = 0
      · rw [hpd, mul_zero]
        by_cases hL0 : L_sum = 0
        · rw [hL0, min_eq_left hR_nn]
        · have hL_pos : 0 < L_sum := lt_of_le_of_ne hL_nn (Ne.symm hL0)
          have ha_ex : ∃ a ∈ Finset.range d, 0 < ((d : ℝ) - a) * pbPMF l a := by
            by_contra hnone
            push Not at hnone
            have : L_sum ≤ 0 := Finset.sum_nonpos hnone
            linarith
          rcases ha_ex with ⟨a, ha_mem, ha_pos⟩
          have ha_lt : a < d := Finset.mem_range.mp ha_mem
          have ha_pm : 0 < pbPMF l a := by
            by_contra hle
            have h0 : pbPMF l a = 0 := le_antisymm (not_lt.mp hle) (pbPMF_nonneg l hl a)
            rw [h0, mul_zero] at ha_pos
            exact lt_irrefl 0 ha_pos
          have hR0 : R_sum = 0 := by
            refine Finset.sum_eq_zero fun c hc => ?_
            have hcd : d + 1 ≤ c := (Finset.mem_Ico.mp hc).1
            have hc_pm : pbPMF l c = 0 := by
              by_contra hne
              have hc_pos : 0 < pbPMF l c := lt_of_le_of_ne (pbPMF_nonneg l hl c) (Ne.symm hne)
              have hd_pos := pbPMF_pos_between l hl ha_pm hc_pos ha_lt.le (by omega)
              linarith
            rw [hc_pm, mul_zero]
          rw [hR0, min_eq_right hL_nn]
      · have hpd_pos : 0 < pbPMF l d := lt_of_le_of_ne (pbPMF_nonneg l hl d) (Ne.symm hpd)
        let p : ℝ := (d : ℝ) / k
        let q0 : ℝ := 1 - p
        have hp_pos : 0 < p := div_pos (by exact_mod_cast hd1) hk_pos
        have hq0_pos : 0 < q0 := by
          dsimp [q0, p]
          rw [sub_pos, div_lt_one hk_pos]
          exact_mod_cast (by omega : d < k)
        let g : ℕ → ℝ := fun r => q l r / (p ^ r * q0 ^ (k - r))
        have hg_nn : ∀ r, 0 ≤ g r := fun r =>
          div_nonneg (q_nonneg l hl r) (mul_nonneg (pow_nonneg hp_pos.le r) (pow_nonneg hq0_pos.le _))
        have hg_rel : ∀ r ≤ k, pbPMF l r = g r * binomPMF k d r := by
          intro r hrk
          have hden_pos : 0 < p ^ r * q0 ^ (k - r) :=
            mul_pos (pow_pos hp_pos r) (pow_pos hq0_pos (k - r))
          have hch_pos : (0 : ℝ) < (Nat.choose k r : ℝ) := by exact_mod_cast Nat.choose_pos hrk
          have hk_len : l.length = k := rfl
          dsimp [g, q, binomPMF]
          rw [hk_len]
          change pbPMF l r = pbPMF l r / (Nat.choose k r : ℝ) / (p ^ r * q0 ^ (k - r)) *
            ((Nat.choose k r : ℝ) * p ^ r * q0 ^ (k - r))
          field_simp [hden_pos.ne', hch_pos.ne']
        have hg_lc : ∀ r, 1 ≤ r → r < k → g (r - 1) * g (r + 1) ≤ (g r) ^ 2 := by
          intro r hr1 hrk
          have hnewt := pbPMF_newton l hl r hr1 hrk
          have hpow1 : (r - 1) + (r + 1) = 2 * r := by omega
          have hpow2 : (k - (r - 1)) + (k - (r + 1)) = 2 * (k - r) := by omega
          have hden_pos : 0 < (p ^ r * q0 ^ (k - r)) ^ 2 :=
            sq_pos_of_pos (mul_pos (pow_pos hp_pos r) (pow_pos hq0_pos (k - r)))
          have hden_eq : (p ^ (r - 1) * q0 ^ (k - (r - 1))) * (p ^ (r + 1) * q0 ^ (k - (r + 1))) =
              (p ^ r * q0 ^ (k - r)) ^ 2 := by
            calc
              (p ^ (r - 1) * q0 ^ (k - (r - 1))) * (p ^ (r + 1) * q0 ^ (k - (r + 1)))
                  = (p ^ (r - 1) * p ^ (r + 1)) * (q0 ^ (k - (r - 1)) * q0 ^ (k - (r + 1))) := by ring
              _ = p ^ ((r - 1) + (r + 1)) * q0 ^ ((k - (r - 1)) + (k - (r + 1))) := by rw [← pow_add, ← pow_add]
              _ = p ^ (2 * r) * q0 ^ (2 * (k - r)) := by rw [hpow1, hpow2]
              _ = (p ^ r * q0 ^ (k - r)) ^ 2 := by ring
          have hlhs : g (r - 1) * g (r + 1) = (q l (r - 1) * q l (r + 1)) / (p ^ r * q0 ^ (k - r)) ^ 2 := by
            dsimp [g]
            rw [div_mul_div_comm, hden_eq]
          have hrhs : (g r) ^ 2 = (q l r) ^ 2 / (p ^ r * q0 ^ (k - r)) ^ 2 := by
            dsimp [g]
            rw [div_pow]
          rw [hlhs, hrhs]
          exact div_le_div_of_nonneg_right hnewt hden_pos.le
        have hgd_pos : 0 < g d := by
          have hcd_pos : (0 : ℝ) < (Nat.choose k d : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
          have hden_pos : 0 < p ^ d * q0 ^ (k - d) := mul_pos (pow_pos hp_pos d) (pow_pos hq0_pos (k - d))
          dsimp [g, q]
          exact div_pos (div_pos hpd_pos hcd_pos) hden_pos
        have hbd_pos : 0 < binomPMF k d d := by
          have hcd_pos : (0 : ℝ) < (Nat.choose k d : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
          dsimp [binomPMF]
          exact mul_pos (mul_pos hcd_pos (pow_pos hp_pos d)) (pow_pos hq0_pos (k - d))
        have hgd_eq : g d = pbPMF l d / binomPMF k d d := by
          have := hg_rel d (by omega)
          exact eq_div_of_mul_eq hbd_pos.ne' this.symm
        have hbranch : g (d - 1) ≤ g d ∨ g (d + 1) ≤ g d := by
          by_contra hboth
          push Not at hboth
          have h1 : (g d) ^ 2 < g (d - 1) * g (d + 1) := by
            have : (g d) * (g d) < g (d - 1) * g (d + 1) :=
              mul_lt_mul'' hboth.1 hboth.2 hgd_pos.le hgd_pos.le
            linarith [sq (g d)]
          have h2 := hg_lc d hd1 (by omega)
          linarith
        rcases hbranch with hleft | hright
        · have hmono_left : ∀ m : ℕ, m ≤ d - 1 → g (d - m - 1) ≤ g (d - m) ∧ g (d - m) ≤ g d := by
            intro m hm
            induction m with
            | zero =>
              simp only [Nat.sub_zero]
              exact ⟨hleft, le_refl _⟩
            | succ m ih =>
              rcases ih (by omega) with ⟨hstep, htop⟩
              set r := d - (m + 1)
              have hr_eq : d - m - 1 = r := by omega
              rw [hr_eq] at hstep
              have hr1 : 1 ≤ r := by omega
              have hrk : r < k := by omega
              refine ⟨?_, hstep.trans htop⟩
              by_cases hgr0 : g r = 0
              · have hpm_r : pbPMF l r = 0 := by
                  rw [hg_rel r (by omega), hgr0, zero_mul]
                have hpm_rm1 : pbPMF l (r - 1) = 0 := by
                  by_contra hne
                  have hpos1 : 0 < pbPMF l (r - 1) := lt_of_le_of_ne (pbPMF_nonneg l hl (r - 1)) (Ne.symm hne)
                  have hpos_r : 0 < pbPMF l r := pbPMF_pos_between l hl hpos1 hpd_pos (by omega) (by omega)
                  linarith
                have hg_rm1 : g (r - 1) = 0 := by
                  have hcb_pos : 0 < binomPMF k d (r - 1) := by
                    have hc : (0 : ℝ) < (Nat.choose k (r - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
                    dsimp [binomPMF]
                    exact mul_pos (mul_pos hc (pow_pos hp_pos _)) (pow_pos hq0_pos _)
                  have h := hg_rel (r - 1) (by omega)
                  rw [hpm_rm1] at h
                  exact (mul_eq_zero.mp h.symm).resolve_right hcb_pos.ne'
                rw [hg_rm1, hgr0]
              · have hgr_pos : 0 < g r := lt_of_le_of_ne (hg_nn r) (Ne.symm hgr0)
                have hgr1_pos : 0 < g (r + 1) := by
                  have : r + 1 = d - m := by omega
                  rw [this]
                  exact lt_of_lt_of_le hgr_pos hstep
                have hlc := hg_lc r hr1 hrk
                have hr_eq2 : r + 1 = d - m := by omega
                rw [hr_eq2] at hlc
                have hmul : g (r - 1) * g (d - m) ≤ g r * g (d - m) := by
                  calc
                    g (r - 1) * g (d - m) ≤ (g r) ^ 2 := hlc
                    _ = g r * g r := sq (g r)
                    _ ≤ g r * g (d - m) := mul_le_mul_of_nonneg_left hstep hgr_pos.le
                have hr_eq3 : d - (m + 1) - 1 = r - 1 := by omega
                rw [hr_eq3]
                have hdm_pos : 0 < g (d - m) := by rwa [← hr_eq2]
                exact le_of_mul_le_mul_right hmul hdm_pos
          have hg_le_d : ∀ r ≤ d, g r ≤ g d := by
            intro r hr
            rcases eq_or_lt_of_le hr with rfl | hlt
            · exact le_refl _
            · set m := d - 1 - r
              have hm : m ≤ d - 1 := by omega
              have h := (hmono_left m hm).1.trans (hmono_left m hm).2
              have hr_eq : d - m - 1 = r := by omega
              rwa [hr_eq] at h
          have hL_bound : L_sum ≤ ((d : ℝ) * ((k : ℝ) - d) / k) * pbPMF l d := by
            have hsum_le : L_sum ≤ ∑ r ∈ Finset.range d, ((d : ℝ) - r) * (g d * binomPMF k d r) := by
              refine Finset.sum_le_sum fun r hr => ?_
              have hrd : r < d := Finset.mem_range.mp hr
              have hrk : r ≤ k := by omega
              rw [hg_rel r hrk]
              have hdr_nn : 0 ≤ (d : ℝ) - r := by
                have : (r : ℝ) ≤ d := by exact_mod_cast hrd.le
                linarith
              have hb_nn : 0 ≤ binomPMF k d r := by
                dsimp [binomPMF]
                exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp_pos.le _)) (pow_nonneg hq0_pos.le _)
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hg_le_d r hrd.le) hb_nn) hdr_nn
            have hfact : ∑ r ∈ Finset.range d, ((d : ℝ) - r) * (g d * binomPMF k d r) =
                g d * ∑ r ∈ Finset.range d, ((d : ℝ) - r) * binomPMF k d r := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => ?_
              ring
            rw [hfact, deMoivre_left k d (by omega) hd1 hd2, hgd_eq] at hsum_le
            calc
              L_sum ≤ pbPMF l d / binomPMF k d d * ((d : ℝ) * ((k : ℝ) - d) / k * binomPMF k d d) := hsum_le
              _ = ((d : ℝ) * ((k : ℝ) - d) / k) * pbPMF l d := by
                field_simp [hbd_pos.ne']
          exact (min_le_left L_sum R_sum).trans hL_bound
        · have hmono_right : ∀ m : ℕ, d + m + 1 ≤ k → g (d + m + 1) ≤ g (d + m) ∧ g (d + m) ≤ g d := by
            intro m hm
            induction m with
            | zero =>
              simp only [Nat.add_zero]
              exact ⟨hright, le_refl _⟩
            | succ m ih =>
              rcases ih (by omega) with ⟨hstep, htop⟩
              set r := d + m + 1
              have hr1 : 1 ≤ r := by omega
              have hrk : r < k := by omega
              have hr_eq : d + (m + 1) = r := by omega
              rw [hr_eq]
              refine ⟨?_, hstep.trans htop⟩
              by_cases hgr0 : g r = 0
              · have hpm_r : pbPMF l r = 0 := by
                  rw [hg_rel r (by omega), hgr0, zero_mul]
                have hpm_rp1 : pbPMF l (r + 1) = 0 := by
                  by_contra hne
                  have hpos1 : 0 < pbPMF l (r + 1) := lt_of_le_of_ne (pbPMF_nonneg l hl (r + 1)) (Ne.symm hne)
                  have hpos_r : 0 < pbPMF l r := pbPMF_pos_between l hl hpd_pos hpos1 (by omega) (by omega)
                  linarith
                have hg_rp1 : g (r + 1) = 0 := by
                  have hcb_pos : 0 < binomPMF k d (r + 1) := by
                    have hc : (0 : ℝ) < (Nat.choose k (r + 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
                    dsimp [binomPMF]
                    exact mul_pos (mul_pos hc (pow_pos hp_pos _)) (pow_pos hq0_pos _)
                  have h := hg_rel (r + 1) (by omega)
                  rw [hpm_rp1] at h
                  exact (mul_eq_zero.mp h.symm).resolve_right hcb_pos.ne'
                rw [hg_rp1, hgr0]
              · have hgr_pos : 0 < g r := lt_of_le_of_ne (hg_nn r) (Ne.symm hgr0)
                have hgm_pos : 0 < g (d + m) := lt_of_lt_of_le hgr_pos hstep
                have hlc := hg_lc r hr1 hrk
                have hr_sub : r - 1 = d + m := by omega
                rw [hr_sub] at hlc
                have hmul : g (d + m) * g (r + 1) ≤ g (d + m) * g r := by
                  calc
                    g (d + m) * g (r + 1) ≤ (g r) ^ 2 := hlc
                    _ = g r * g r := sq (g r)
                    _ ≤ g (d + m) * g r := mul_le_mul_of_nonneg_right hstep hgr_pos.le
                exact le_of_mul_le_mul_left hmul hgm_pos
          have hg_le_d : ∀ r, d + 1 ≤ r → r ≤ k → g r ≤ g d := by
            intro r hr1 hr2
            set m := r - (d + 1)
            have hm : d + m + 1 ≤ k := by omega
            have h := (hmono_right m hm).1.trans (hmono_right m hm).2
            have hr_eq : d + m + 1 = r := by omega
            rwa [hr_eq] at h
          have hR_bound : R_sum ≤ ((d : ℝ) * ((k : ℝ) - d) / k) * pbPMF l d := by
            have hsum_le : R_sum ≤ ∑ r ∈ Finset.Ico (d + 1) (k + 1), ((r : ℝ) - d) * (g d * binomPMF k d r) := by
              refine Finset.sum_le_sum fun r hr => ?_
              have hr_bounds := Finset.mem_Ico.mp hr
              have hr1 : d + 1 ≤ r := hr_bounds.1
              have hrk : r ≤ k := Nat.lt_succ_iff.mp hr_bounds.2
              rw [hg_rel r hrk]
              have hrd_nn : 0 ≤ (r : ℝ) - d := by
                have : (d : ℝ) ≤ r := by exact_mod_cast (by omega : d ≤ r)
                linarith
              have hb_nn : 0 ≤ binomPMF k d r := by
                dsimp [binomPMF]
                exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp_pos.le _)) (pow_nonneg hq0_pos.le _)
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hg_le_d r hr1 hrk) hb_nn) hrd_nn
            have hfact : ∑ r ∈ Finset.Ico (d + 1) (k + 1), ((r : ℝ) - d) * (g d * binomPMF k d r) =
                g d * ∑ r ∈ Finset.Ico (d + 1) (k + 1), ((r : ℝ) - d) * binomPMF k d r := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => ?_
              ring
            rw [hfact, deMoivre_right k d (by omega) hd1 hd2, hgd_eq] at hsum_le
            calc
              R_sum ≤ pbPMF l d / binomPMF k d d * ((d : ℝ) * ((k : ℝ) - d) / k * binomPMF k d d) := hsum_le
              _ = ((d : ℝ) * ((k : ℝ) - d) / k) * pbPMF l d := by
                field_simp [hbd_pos.ne']
          exact (min_le_right L_sum R_sum).trans hR_bound

theorem pb_jensen_single_bin (l : List ℝ) (hk : 2 ≤ l.length) (hl : ∀ t ∈ l, 0 ≤ t ∧ t ≤ 1)
    (S U : ℤ) :
    max 0 ((U : ℝ) - ((S : ℝ) + l.sum)) ≤
        ∑ r ∈ Finset.range (l.length + 1), max 0 ((U : ℝ) - ((S : ℝ) + r)) * pbPMF l r ∧
      ∑ r ∈ Finset.range (l.length + 1), max 0 ((U : ℝ) - ((S : ℝ) + r)) * pbPMF l r -
          max 0 ((U : ℝ) - ((S : ℝ) + l.sum)) ≤
        ((((l.length / 2 : ℕ) * ((l.length + 1) / 2 : ℕ) : ℕ) : ℝ) / (l.length : ℝ)) *
          (if 0 ≤ U - S ∧ U - S ≤ l.length then pbPMF l (U - S).toNat else 0) :=
  ⟨pb_jensen_single_bin_lower l hl S U, pb_jensen_single_bin_upper l hk hl S U⟩

end Part2

section Part3

noncomputable def ramp (U h u : ℝ) : ℝ :=
  (max 0 (U - u) - max 0 (U - h - u)) / h

theorem ramp_bounds (U h u : ℝ) (hh : 0 < h) :
    0 ≤ ramp U h u ∧ ramp U h u ≤ if u ≤ U then 1 else 0 := by
  dsimp [ramp]
  constructor
  · refine div_nonneg ?_ hh.le
    rw [sub_nonneg]
    exact max_le_max (le_refl 0) (by linarith)
  · split_ifs with hu
    · rw [div_le_one hh]
      rw [max_eq_right (sub_nonneg.mpr hu)]
      have h2 : U - h - u ≤ max 0 (U - h - u) := le_max_right _ _
      linarith
    · have hu' : U < u := lt_of_not_ge hu
      rw [max_eq_left (by linarith), max_eq_left (by linarith), sub_self, zero_div]

theorem ramp_psi_lower_bound (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (N : ℕ) (M U h : ℝ)
    (hh : 0 < h) :
    ∑ n ∈ Finset.range (N + 1), f n * ramp U h (M * Real.log n) ≤
      ∑ n ∈ Finset.range (N + 1), if M * Real.log n ≤ U then f n else 0 := by
  refine Finset.sum_le_sum fun n _ => ?_
  have hrb := (ramp_bounds U h (M * Real.log n) hh).2
  have hmul := mul_le_mul_of_nonneg_left hrb (hf n)
  split_ifs at hmul ⊢
  · simpa using hmul
  · simpa using hmul

def Q_ramp (U L u : ℝ) : ℝ :=
  (max 0 (U - u)) ^ 2 - (max 0 (U - L - u)) ^ 2

theorem weighted_ramp_decomp (U L u : ℝ) :
    u * (max 0 (U - u) - max 0 (U - L - u)) =
      U * max 0 (U - u) - (U - L) * max 0 (U - L - u) - Q_ramp U L u := by
  have h1 : (U - u) * max 0 (U - u) = (max 0 (U - u)) ^ 2 := by
    rcases le_total (U - u) 0 with h | h
    · rw [max_eq_left h]; ring
    · rw [max_eq_right h]; ring
  have h2 : (U - L - u) * max 0 (U - L - u) = (max 0 (U - L - u)) ^ 2 := by
    rcases le_total (U - L - u) 0 with h | h
    · rw [max_eq_left h]; ring
    · rw [max_eq_right h]; ring
  dsimp [Q_ramp]
  linarith

theorem phi_taylor_bounds (L x y : ℝ) (hL : 0 ≤ L) :
    let phi : ℝ → ℝ := fun z => (max 0 z) ^ 2 - (max 0 (z - L)) ^ 2
    let dphi : ℝ → ℝ := fun z => 2 * (max 0 z - max 0 (z - L))
    0 ≤ phi y - phi x - dphi x * (y - x) ∧
      phi y - phi x - dphi x * (y - x) ≤ (y - x) ^ 2 := by
  intro phi dphi
  dsimp [phi, dphi]
  rcases le_total x 0 with hx0 | hx0
  · have hxL : x - L ≤ 0 := by linarith
    rw [max_eq_left hx0, max_eq_left hxL]
    rcases le_total y 0 with hy0 | hy0
    · have hyL : y - L ≤ 0 := by linarith
      rw [max_eq_left hy0, max_eq_left hyL]
      constructor <;> nlinarith
    · rcases le_total y L with hyL | hyL
      · have hyL' : y - L ≤ 0 := by linarith
        rw [max_eq_right hy0, max_eq_left hyL']
        constructor <;> nlinarith
      · have hyL' : 0 ≤ y - L := by linarith
        rw [max_eq_right hy0, max_eq_right hyL']
        constructor <;> nlinarith
  · rcases le_total x L with hxL | hxL
    · have hxL' : x - L ≤ 0 := by linarith
      rw [max_eq_right hx0, max_eq_left hxL']
      rcases le_total y 0 with hy0 | hy0
      · have hyL : y - L ≤ 0 := by linarith
        rw [max_eq_left hy0, max_eq_left hyL]
        constructor <;> nlinarith
      · rcases le_total y L with hyL | hyL
        · have hyL' : y - L ≤ 0 := by linarith
          rw [max_eq_right hy0, max_eq_left hyL']
          constructor <;> nlinarith [sq_nonneg (y - x)]
        · have hyL' : 0 ≤ y - L := by linarith
          rw [max_eq_right hy0, max_eq_right hyL']
          constructor <;> nlinarith
    · have hxL' : 0 ≤ x - L := by linarith
      rw [max_eq_right hx0, max_eq_right hxL']
      rcases le_total y 0 with hy0 | hy0
      · have hyL : y - L ≤ 0 := by linarith
        rw [max_eq_left hy0, max_eq_left hyL]
        constructor <;> nlinarith
      · rcases le_total y L with hyL | hyL
        · have hyL' : y - L ≤ 0 := by linarith
          rw [max_eq_right hy0, max_eq_left hyL']
          constructor <;> nlinarith [sq_nonneg (y - x)]
        · have hyL' : 0 ≤ y - L := by linarith
          rw [max_eq_right hy0, max_eq_right hyL']
          constructor <;> nlinarith

theorem Q_ramp_subgrad_bounds (U L u v : ℝ) (hL : 0 ≤ L) :
    let s : ℝ := -2 * (max 0 (U - u) - max 0 (U - L - u))
    0 ≤ Q_ramp U L v - Q_ramp U L u - s * (v - u) ∧
      Q_ramp U L v - Q_ramp U L u - s * (v - u) ≤ (v - u) ^ 2 := by
  intro s
  have h := phi_taylor_bounds L (U - u) (U - v) hL
  have hdiff : Q_ramp U L v - Q_ramp U L u - s * (v - u) =
      ((max 0 (U - v)) ^ 2 - (max 0 (U - v - L)) ^ 2) -
      ((max 0 (U - u)) ^ 2 - (max 0 (U - u - L)) ^ 2) -
      2 * (max 0 (U - u) - max 0 (U - u - L)) * ((U - v) - (U - u)) := by
    dsimp [Q_ramp, s]
    have hL1 : U - L - v = U - v - L := by ring
    have hL2 : U - L - u = U - u - L := by ring
    rw [hL1, hL2]
    ring
  have hsq : ((U - v) - (U - u)) ^ 2 = (v - u) ^ 2 := by ring
  rw [hdiff, ← hsq]
  simpa using h

theorem Q_ramp_convex (U L : ℝ) (hL : 0 ≤ L) :
    ConvexOn ℝ Set.univ (Q_ramp U L) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  set w := a * x + b * y
  have hx := (Q_ramp_subgrad_bounds U L w x hL).1
  have hy := (Q_ramp_subgrad_bounds U L w y hL).1
  set s := -2 * (max 0 (U - w) - max 0 (U - L - w))
  have hax : a * (Q_ramp U L w + s * (x - w)) ≤ a * Q_ramp U L x :=
    mul_le_mul_of_nonneg_left (by linarith) ha
  have hby : b * (Q_ramp U L w + s * (y - w)) ≤ b * Q_ramp U L y :=
    mul_le_mul_of_nonneg_left (by linarith) hb
  have hcomb : a * (Q_ramp U L w + s * (x - w)) + b * (Q_ramp U L w + s * (y - w)) = Q_ramp U L w := by
    have hzw : a * (x - w) + b * (y - w) = 0 := by
      dsimp [w]
      calc
        a * (x - (a * x + b * y)) + b * (y - (a * x + b * y))
            = (1 - (a + b)) * (a * x + b * y) := by ring
        _ = 0 := by rw [hab]; ring
    calc
      a * (Q_ramp U L w + s * (x - w)) + b * (Q_ramp U L w + s * (y - w))
          = (a + b) * Q_ramp U L w + s * (a * (x - w) + b * (y - w)) := by ring
      _ = Q_ramp U L w := by rw [hab, hzw]; ring
  dsimp [smul_eq_mul]
  linarith

theorem Q_ramp_jensen_bounds (U L : ℝ) (hL : 0 ≤ L) (l : List ℝ)
    (hl : ∀ t ∈ l, 0 ≤ t ∧ t ≤ 1) (S : ℤ) :
    0 ≤ ∑ r ∈ Finset.range (l.length + 1), Q_ramp U L ((S : ℝ) + r) * pbPMF l r -
          Q_ramp U L ((S : ℝ) + l.sum) ∧
      ∑ r ∈ Finset.range (l.length + 1), Q_ramp U L ((S : ℝ) + r) * pbPMF l r -
          Q_ramp U L ((S : ℝ) + l.sum) ≤ (l.length : ℝ) / 4 := by
  set k := l.length
  set mu : ℝ := (S : ℝ) + l.sum
  set s : ℝ := -2 * (max 0 (U - mu) - max 0 (U - L - mu))
  have hgap_eq : ∑ r ∈ Finset.range (k + 1), Q_ramp U L ((S : ℝ) + r) * pbPMF l r - Q_ramp U L mu =
      ∑ r ∈ Finset.range (k + 1),
        (Q_ramp U L ((S : ℝ) + r) - Q_ramp U L mu - s * (((S : ℝ) + r) - mu)) * pbPMF l r := by
    have h1 : ∑ r ∈ Finset.range (k + 1), Q_ramp U L mu * pbPMF l r = Q_ramp U L mu := by
      rw [← Finset.mul_sum, pbPMF_sum, mul_one]
    have h2 : ∑ r ∈ Finset.range (k + 1), s * (((S : ℝ) + r) - mu) * pbPMF l r = 0 := by
      have hexp : ∑ r ∈ Finset.range (k + 1), s * (((S : ℝ) + r) - mu) * pbPMF l r =
          s * (∑ r ∈ Finset.range (k + 1), (r : ℝ) * pbPMF l r -
            l.sum * ∑ r ∈ Finset.range (k + 1), pbPMF l r) := by
        calc
          ∑ r ∈ Finset.range (k + 1), s * (((S : ℝ) + r) - mu) * pbPMF l r
              = ∑ r ∈ Finset.range (k + 1), (s * ((r : ℝ) * pbPMF l r) - s * (l.sum * pbPMF l r)) := by
                refine Finset.sum_congr rfl fun r _ => ?_
                dsimp [mu]
                ring
          _ = (∑ r ∈ Finset.range (k + 1), s * ((r : ℝ) * pbPMF l r)) -
                (∑ r ∈ Finset.range (k + 1), s * (l.sum * pbPMF l r)) := by
                rw [Finset.sum_sub_distrib]
          _ = s * (∑ r ∈ Finset.range (k + 1), (r : ℝ) * pbPMF l r) -
                s * (∑ r ∈ Finset.range (k + 1), l.sum * pbPMF l r) := by
                rw [← Finset.mul_sum, ← Finset.mul_sum]
          _ = s * (∑ r ∈ Finset.range (k + 1), (r : ℝ) * pbPMF l r -
                l.sum * ∑ r ∈ Finset.range (k + 1), pbPMF l r) := by
                rw [← Finset.mul_sum, ← mul_sub]
      rw [hexp, pbPMF_mean, pbPMF_sum]
      ring
    have hexp : ∑ r ∈ Finset.range (k + 1),
        (Q_ramp U L ((S : ℝ) + r) - Q_ramp U L mu - s * (((S : ℝ) + r) - mu)) * pbPMF l r =
        (∑ r ∈ Finset.range (k + 1), Q_ramp U L ((S : ℝ) + r) * pbPMF l r) -
        (∑ r ∈ Finset.range (k + 1), Q_ramp U L mu * pbPMF l r) -
        (∑ r ∈ Finset.range (k + 1), s * (((S : ℝ) + r) - mu) * pbPMF l r) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    rw [hexp, h1, h2, sub_zero]
  rw [hgap_eq]
  constructor
  · refine Finset.sum_nonneg fun r _ => ?_
    exact mul_nonneg (Q_ramp_subgrad_bounds U L mu ((S : ℝ) + r) hL).1 (pbPMF_nonneg l hl r)
  · have hvar_le : ∑ r ∈ Finset.range (k + 1),
        (Q_ramp U L ((S : ℝ) + r) - Q_ramp U L mu - s * (((S : ℝ) + r) - mu)) * pbPMF l r ≤
        ∑ r ∈ Finset.range (k + 1), (((S : ℝ) + r) - mu) ^ 2 * pbPMF l r := by
      refine Finset.sum_le_sum fun r _ => ?_
      exact mul_le_mul_of_nonneg_right (Q_ramp_subgrad_bounds U L mu ((S : ℝ) + r) hL).2 (pbPMF_nonneg l hl r)
    have hvar_eq : ∑ r ∈ Finset.range (k + 1), (((S : ℝ) + r) - mu) ^ 2 * pbPMF l r =
        (l.map (fun t => t * (1 - t))).sum := by
      have hsub : ∀ r : ℕ, ((S : ℝ) + r) - mu = (r : ℝ) - l.sum := fun r => by dsimp [mu]; ring
      simp_rw [hsub]
      exact pbPMF_var l
    have hlist_le : (l.map (fun t => t * (1 - t))).sum ≤ (k : ℝ) / 4 := by
      dsimp [k]
      clear hvar_le hvar_eq hgap_eq
      induction l with
      | nil => simp
      | cons t ts ih =>
        have ht : 0 ≤ t ∧ t ≤ 1 := hl t List.mem_cons_self
        have hts : ∀ u ∈ ts, 0 ≤ u ∧ u ≤ 1 := fun u hu => hl u (List.mem_cons_of_mem _ hu)
        have hquad : t * (1 - t) ≤ 1 / 4 := by
          have : (t - 1 / 2) ^ 2 ≥ 0 := sq_nonneg _
          nlinarith
        have ih' := ih hts
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one] at ih' ⊢
        linarith
    exact hvar_le.trans (hvar_eq ▸ hlist_le)

theorem Q_ramp_jensen_eq_zero_of_disjoint (U L : ℝ) (hL : 0 ≤ L) (l : List ℝ)
    (hl : ∀ t ∈ l, 0 ≤ t ∧ t ≤ 1) (S : ℤ)
    (hdisj : U ≤ (S : ℝ) ∨ (S : ℝ) + l.length ≤ U - L) :
    ∑ r ∈ Finset.range (l.length + 1), Q_ramp U L ((S : ℝ) + r) * pbPMF l r -
      Q_ramp U L ((S : ℝ) + l.sum) = 0 := by
  have hsum_bounds : 0 ≤ l.sum ∧ l.sum ≤ l.length := by
    clear hdisj
    induction l with
    | nil => simp
    | cons t ts ih =>
      have ht := hl t List.mem_cons_self
      have hts : ∀ u ∈ ts, 0 ≤ u ∧ u ≤ 1 := fun u hu => hl u (List.mem_cons_of_mem _ hu)
      have ih' := ih hts
      simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      constructor <;> linarith
  rcases hdisj with hU | hL_side
  · have hQmu : Q_ramp U L ((S : ℝ) + l.sum) = 0 := by
      dsimp [Q_ramp]
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      ring
    have hQsum : ∑ r ∈ Finset.range (l.length + 1), Q_ramp U L ((S : ℝ) + r) * pbPMF l r = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      have hQr : Q_ramp U L ((S : ℝ) + r) = 0 := by
        dsimp [Q_ramp]
        rw [max_eq_left (by linarith), max_eq_left (by linarith)]
        ring
      rw [hQr, zero_mul]
    rw [hQsum, hQmu, sub_self]
  · have hQ_lin : ∀ u : ℝ, u ≤ U - L → Q_ramp U L u = L * (2 * U - L - 2 * u) := by
      intro u hu
      dsimp [Q_ramp]
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      ring
    have hQmu : Q_ramp U L ((S : ℝ) + l.sum) = L * (2 * U - L - 2 * ((S : ℝ) + l.sum)) :=
      hQ_lin _ (by linarith)
    have hQsum : ∑ r ∈ Finset.range (l.length + 1), Q_ramp U L ((S : ℝ) + r) * pbPMF l r =
        L * (2 * U - L - 2 * ((S : ℝ) + l.sum)) := by
      have hcongr : ∑ r ∈ Finset.range (l.length + 1), Q_ramp U L ((S : ℝ) + r) * pbPMF l r =
          ∑ r ∈ Finset.range (l.length + 1),
            (L * (2 * U - L - 2 * S) * pbPMF l r - (2 * L) * ((r : ℝ) * pbPMF l r)) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrk : (r : ℝ) ≤ l.length := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
        rw [hQ_lin _ (by linarith)]
        ring
      rw [hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, pbPMF_sum, pbPMF_mean]
      ring
    rw [hQsum, hQmu, sub_self]

theorem log_chord_aux (u : ℝ) (hu : 0 < u) :
    Real.log ((Real.exp u - 1) / u) + u / (Real.exp u - 1) - 1 ≤ u ^ 2 / 8 := by
  let G : ℝ → ℝ := fun x =>
    x ^ 2 / 8 - (Real.log ((Real.exp x - 1) / x) + x / (Real.exp x - 1) - 1)
  suffices hG : 0 ≤ G u by
    dsimp [G] at hG
    linarith
  have hderiv_nonneg : ∀ x : ℝ, 0 < x →
      0 ≤ ((x - 2) * Real.exp x + (x + 2)) ^ 2 / (4 * x * (Real.exp x - 1) ^ 2) := by
    intro x hx
    positivity
  have hhasDeriv : ∀ x : ℝ, 0 < x →
      HasDerivAt G (((x - 2) * Real.exp x + (x + 2)) ^ 2 / (4 * x * (Real.exp x - 1) ^ 2)) x := by
    intro x hx
    have hE_gt : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
    have hE1_pos : 0 < Real.exp x - 1 := sub_pos.mpr hE_gt
    have hA_pos : 0 < (Real.exp x - 1) / x := div_pos hE1_pos hx
    have hd1 : HasDerivAt (fun y : ℝ => y ^ 2 / 8) (x / 4) x := by
      convert (hasDerivAt_pow 2 x).div_const 8 using 1
      ring
    have hd2 : HasDerivAt (fun y : ℝ => Real.exp y - 1) (Real.exp x) x :=
      (Real.hasDerivAt_exp x).sub_const 1
    have hd3 : HasDerivAt (fun y : ℝ => (Real.exp y - 1) / y)
        ((Real.exp x * x - (Real.exp x - 1) * 1) / x ^ 2) x :=
      hd2.div (hasDerivAt_id x) hx.ne'
    have hd4 : HasDerivAt (fun y : ℝ => Real.log ((Real.exp y - 1) / y))
        (((Real.exp x * x - (Real.exp x - 1) * 1) / x ^ 2) / ((Real.exp x - 1) / x)) x :=
      hd3.log hA_pos.ne'
    have hd5 : HasDerivAt (fun y : ℝ => y / (Real.exp y - 1))
        ((1 * (Real.exp x - 1) - x * Real.exp x) / (Real.exp x - 1) ^ 2) x :=
      (hasDerivAt_id x).div hd2 hE1_pos.ne'
    have hdG : HasDerivAt G
        (x / 4 - (((Real.exp x * x - (Real.exp x - 1) * 1) / x ^ 2) / ((Real.exp x - 1) / x) +
          (1 * (Real.exp x - 1) - x * Real.exp x) / (Real.exp x - 1) ^ 2 - 0)) x :=
      hd1.sub ((hd4.add hd5).sub (hasDerivAt_const x 1))
    convert hdG using 1
    field_simp [hx.ne', hE1_pos.ne']
    ring
  have hmono : ∀ a b : ℝ, 0 < a → a ≤ b → G a ≤ G b := by
    intro a b ha hab
    have hcont : ContinuousOn G (Set.Icc a b) := by
      intro x hx
      exact (hhasDeriv x (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ interior (Set.Icc a b),
        0 ≤ deriv G x := by
      intro x hx
      rw [interior_Icc] at hx
      have hxpos : 0 < x := lt_trans ha hx.1
      rw [(hhasDeriv x hxpos).deriv]
      exact hderiv_nonneg x hxpos
    exact monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont
      (fun x hx => by
        rw [interior_Icc] at hx
        exact (hhasDeriv x (lt_trans ha hx.1)).differentiableAt.differentiableWithinAt)
      hdiff (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  have hsmall : ∀ eps : ℝ, 0 < eps → eps ≤ 1 / 2 → -2 * eps ≤ G eps := by
    intro eps heps1 heps2
    have h1me_pos : 0 < 1 - eps := by linarith
    have hexp_neg : 1 - eps ≤ Real.exp (-eps) := by
      linarith [Real.add_one_le_exp (-eps)]
    have hexp_ub : Real.exp eps ≤ 1 / (1 - eps) := by
      rw [Real.exp_neg] at hexp_neg
      have hmul : (1 - eps) * Real.exp eps ≤ 1 := by
        calc
          (1 - eps) * Real.exp eps ≤ (Real.exp eps)⁻¹ * Real.exp eps :=
            mul_le_mul_of_nonneg_right hexp_neg (Real.exp_pos eps).le
          _ = 1 := inv_mul_cancel₀ (Real.exp_pos eps).ne'
      exact (le_div_iff₀' h1me_pos).mpr hmul
    have hE1_pos : 0 < Real.exp eps - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr heps1)
    have hA_pos : 0 < (Real.exp eps - 1) / eps := div_pos hE1_pos heps1
    have hA_ub : (Real.exp eps - 1) / eps ≤ 1 / (1 - eps) := by
      rw [div_le_iff₀ heps1]
      have : 1 / (1 - eps) - 1 = eps / (1 - eps) := by
        field_simp [h1me_pos.ne']
        ring
      have hsub : Real.exp eps - 1 ≤ eps / (1 - eps) := by linarith
      linarith [show (1 / (1 - eps)) * eps = eps / (1 - eps) by ring]
    have hlog_le : Real.log ((Real.exp eps - 1) / eps) ≤ (Real.exp eps - 1) / eps - 1 :=
      Real.log_le_sub_one_of_pos hA_pos
    have h1ltA : 1 < (Real.exp eps - 1) / eps := by
      rw [one_lt_div heps1]
      linarith [Real.add_one_lt_exp heps1.ne']
    have hinv_le : eps / (Real.exp eps - 1) - 1 ≤ 0 := by
      have : eps / (Real.exp eps - 1) = 1 / ((Real.exp eps - 1) / eps) := by
        field_simp [heps1.ne', hE1_pos.ne']
      rw [this]
      have hdiv1 : 1 / ((Real.exp eps - 1) / eps) ≤ 1 := (div_le_one hA_pos).mpr h1ltA.le
      linarith
    have hA1_ub : (Real.exp eps - 1) / eps - 1 ≤ 2 * eps := by
      have h1 : 1 / (1 - eps) - 1 = eps / (1 - eps) := by
        field_simp [h1me_pos.ne']
        ring
      have h2 : eps / (1 - eps) ≤ 2 * eps := by
        rw [div_le_iff₀ h1me_pos]
        nlinarith
      linarith
    have hsq_nn : 0 ≤ eps ^ 2 / 8 := by positivity
    dsimp [G]
    linarith
  by_contra hlt
  push Not at hlt
  set eps := min (u / 2) (min (1 / 4 : ℝ) (-G u / 4))
  have heps_pos : 0 < eps := lt_min (by linarith) (lt_min (by norm_num) (by linarith))
  have heps_u : eps ≤ u := (min_le_left _ _).trans (by linarith)
  have heps_half : eps ≤ 1 / 2 := (min_le_right _ _).trans ((min_le_left _ _).trans (by norm_num))
  have h1 : G eps ≤ G u := hmono eps u heps_pos heps_u
  have h2 : -2 * eps ≤ G eps := hsmall eps heps_pos heps_half
  have h3 : G u / 2 ≤ -2 * eps := by
    have : eps ≤ -G u / 4 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  linarith

theorem log_chord_bounds (M j x : ℝ) (hM : 0 < M)
    (hx0 : Real.exp (j / M) ≤ x) (hx1 : x ≤ Real.exp ((j + 1) / M)) :
    (x - Real.exp (j / M)) / (Real.exp ((j + 1) / M) - Real.exp (j / M)) ≤ M * Real.log x - j ∧
      M * Real.log x - j ≤
        (x - Real.exp (j / M)) / (Real.exp ((j + 1) / M) - Real.exp (j / M)) + 1 / (8 * M) := by
  set x0 := Real.exp (j / M)
  set x1 := Real.exp ((j + 1) / M)
  have hx0_pos : 0 < x0 := Real.exp_pos _
  have hx_pos : 0 < x := lt_of_lt_of_le hx0_pos hx0
  set d : ℝ := 1 / M
  have hd_pos : 0 < d := one_div_pos.mpr hM
  set t : ℝ := M * Real.log x - j
  have ht_bounds : 0 ≤ t ∧ t ≤ 1 := by
    have hlog0 : j / M ≤ Real.log x := by
      rw [← Real.log_exp (j / M)]
      exact Real.log_le_log hx0_pos hx0
    have hlog1 : Real.log x ≤ (j + 1) / M := by
      rw [← Real.log_exp ((j + 1) / M)]
      exact Real.log_le_log hx_pos hx1
    have h1 : j ≤ M * Real.log x := (div_le_iff₀' hM).mp hlog0 |>.trans_eq (by ring)
    have h2 : M * Real.log x ≤ j + 1 := by
      have := (le_div_iff₀' hM).mp hlog1
      linarith
    dsimp [t]
    constructor <;> linarith
  have hx_eq : x = x0 * Real.exp (t * d) := by
    dsimp [x0, t, d]
    rw [← Real.exp_add]
    have harg : j / M + (M * Real.log x - j) * (1 / M) = Real.log x := by
      field_simp [hM.ne']
      ring
    rw [harg, Real.exp_log hx_pos]
  have hx1_eq : x1 = x0 * Real.exp d := by
    dsimp [x1, x0, d]
    rw [← Real.exp_add]
    have harg : j / M + 1 / M = (j + 1) / M := by ring
    rw [harg]
  have hE_gt : 1 < Real.exp d := Real.one_lt_exp_iff.mpr hd_pos
  have hE1_pos : 0 < Real.exp d - 1 := sub_pos.mpr hE_gt
  have hchord_eq : (x - x0) / (x1 - x0) = (Real.exp (t * d) - 1) / (Real.exp d - 1) := by
    rw [hx_eq, hx1_eq]
    have hnum : x0 * Real.exp (t * d) - x0 = x0 * (Real.exp (t * d) - 1) := by ring
    have hden : x0 * Real.exp d - x0 = x0 * (Real.exp d - 1) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ hx0_pos.ne']
  rw [hchord_eq]
  constructor
  · rw [div_le_iff₀ hE1_pos]
    have hconv := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ d)
      (sub_nonneg.mpr ht_bounds.2) ht_bounds.1 (by ring : (1 - t) + t = 1)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
    linarith
  · set A : ℝ := (Real.exp d - 1) / d
    have hA_gt : 1 < A := by
      dsimp [A]
      rw [one_lt_div hd_pos]
      linarith [Real.add_one_lt_exp hd_pos.ne']
    have hA_pos : 0 < A := lt_trans zero_lt_one hA_gt
    set tStar : ℝ := Real.log A / d
    have hexp_tStar : Real.exp (tStar * d) = A := by
      dsimp [tStar]
      rw [div_mul_cancel₀ _ hd_pos.ne', Real.exp_log hA_pos]
    have htan : A + (Real.exp d - 1) * (t - tStar) ≤ Real.exp (t * d) := by
      have h1 := Real.add_one_le_exp ((t - tStar) * d)
      have hmul := mul_le_mul_of_nonneg_left h1 hA_pos.le
      have hexp_prod : A * Real.exp ((t - tStar) * d) = Real.exp (t * d) := by
        rw [← hexp_tStar, ← Real.exp_add]
        congr 1
        ring
      have hAd : A * d = Real.exp d - 1 := by
        dsimp [A]
        exact div_mul_cancel₀ _ hd_pos.ne'
      calc
        A + (Real.exp d - 1) * (t - tStar) = A * ((t - tStar) * d + 1) := by
          rw [← hAd]
          ring
        _ ≤ A * Real.exp ((t - tStar) * d) := hmul
        _ = Real.exp (t * d) := hexp_prod
    have hdiff_le : t - (Real.exp (t * d) - 1) / (Real.exp d - 1) ≤
        tStar - (A - 1) / (Real.exp d - 1) := by
      rw [sub_le_sub_iff]
      have h1 : t * (Real.exp d - 1) - (Real.exp (t * d) - 1) ≤
          tStar * (Real.exp d - 1) - (A - 1) := by linarith
      rw [← sub_le_sub_iff]
      have h2 : (t * (Real.exp d - 1) - (Real.exp (t * d) - 1)) / (Real.exp d - 1) ≤
          (tStar * (Real.exp d - 1) - (A - 1)) / (Real.exp d - 1) :=
        div_le_div_of_nonneg_right h1 hE1_pos.le
      convert h2 using 1 <;> field_simp [hE1_pos.ne']
    have hstar_eq : tStar - (A - 1) / (Real.exp d - 1) =
        (Real.log A + d / (Real.exp d - 1) - 1) / d := by
      dsimp [tStar, A]
      field_simp [hd_pos.ne', hE1_pos.ne']
      ring
    have haux := log_chord_aux d hd_pos
    have hbound : (Real.log A + d / (Real.exp d - 1) - 1) / d ≤ d / 8 := by
      rw [div_le_iff₀ hd_pos]
      dsimp [A] at haux ⊢
      linarith [show d / 8 * d = d ^ 2 / 8 by ring]
    have hd8 : d / 8 = 1 / (8 * M) := by
      dsimp [d]
      ring
    linarith

end Part3

end T784.DeMoivreJensen
