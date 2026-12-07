import Mathlib
import Conjectures.SieveParity.KloostermanGeneralWeilBound

open scoped BigOperators
open Real

namespace Conjectures.SieveParity.KuznetsovGeometricSecondMoment_aux

lemma divisors_mul_card_le (a b : ℕ) :
    (Nat.divisors (a * b)).card ≤ (Nat.divisors a).card * (Nat.divisors b).card := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  have hsub : Nat.divisors (a * b) ⊆
      (Nat.divisors a ×ˢ Nat.divisors b).image (fun p => p.1 * p.2) := by
    intro d hd
    have hdvd : d ∣ a * b := (Nat.mem_divisors.mp hd).1
    rcases Nat.dvd_mul.mp hdvd with ⟨u, v, hu, hv, rfl⟩
    exact Finset.mem_image.mpr ⟨(u, v),
      Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hu, ha⟩, Nat.mem_divisors.mpr ⟨hv, hb⟩⟩, rfl⟩
  calc (Nat.divisors (a * b)).card
      ≤ ((Nat.divisors a ×ˢ Nat.divisors b).image (fun p => p.1 * p.2)).card :=
        Finset.card_le_card hsub
    _ ≤ (Nat.divisors a ×ˢ Nat.divisors b).card := Finset.card_image_le
    _ = (Nat.divisors a).card * (Nat.divisors b).card := Finset.card_product _ _

lemma divisors_card_le_two_sqrt (d : ℕ) (hd : 1 ≤ d) :
    ((Nat.divisors d).card : ℝ) ≤ 2 * Real.sqrt (d : ℝ) := by
  set s := Nat.sqrt d
  have hsub : Nat.divisors d ⊆
      Finset.Icc 1 s ∪ (Finset.Icc 1 s).image (fun b => d / b) := by
    intro a ha
    have had : a ∣ d := (Nat.mem_divisors.mp ha).1
    have ha1 : 1 ≤ a := Nat.pos_of_dvd_of_pos had (by omega)
    by_cases hle : a ≤ s
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨ha1, hle⟩)
    · push Not at hle
      have hq_le : d / a ≤ s := by
        by_contra hq
        push Not at hq
        have hmul : (s + 1) * (s + 1) ≤ a * (d / a) :=
          Nat.mul_le_mul (by omega) (by omega)
        rw [Nat.mul_div_cancel' had] at hmul
        have hlt : d < (s + 1) * (s + 1) := Nat.lt_succ_sqrt d
        omega
      have hq1 : 1 ≤ d / a := Nat.div_pos (Nat.le_of_dvd (by omega) had) (by omega)
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨d / a, Finset.mem_Icc.mpr ⟨hq1, hq_le⟩, ?_⟩)
      exact Nat.div_div_self had (by omega)
  have hcard : (Nat.divisors d).card ≤ 2 * s := by
    calc (Nat.divisors d).card
        ≤ (Finset.Icc 1 s ∪ (Finset.Icc 1 s).image (fun b => d / b)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 s).card + ((Finset.Icc 1 s).image (fun b => d / b)).card :=
          Finset.card_union_le _ _
      _ ≤ (Finset.Icc 1 s).card + (Finset.Icc 1 s).card :=
          Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * s := by simp [Nat.card_Icc]; omega
  have hs_le : (s : ℝ) ≤ Real.sqrt (d : ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have hsq : s * s ≤ d := Nat.sqrt_le d
    have hreal : (s * s : ℕ) ≤ (d : ℝ) := by exact_mod_cast hsq
    push_cast at hreal
    nlinarith
  have hcard_r : ((Nat.divisors d).card : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast hcard
  linarith

lemma harmonic_le_one_add_log (K : ℕ) (hK : 1 ≤ K) :
    ∑ a ∈ Finset.Icc 1 K, (1 : ℝ) / (a : ℝ) ≤ 1 + Real.log (K : ℝ) := by
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hlog : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hn_pos hn1_pos)
      rw [Real.log_div (ne_of_gt hn_pos) (ne_of_gt hn1_pos)] at h1
      have h2 : (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp; ring
      linarith
    linarith

lemma sum_divisors_le (K : ℕ) (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K, ((Nat.divisors k).card : ℝ) ≤
      (K : ℝ) * (1 + Real.log (K : ℝ)) := by
  have hswap : ∑ k ∈ Finset.Icc 1 K, ((Nat.divisors k).card : ℝ) =
      ∑ a ∈ Finset.Icc 1 K, ((K / a : ℕ) : ℝ) := by
    have h1 : ∀ k ∈ Finset.Icc 1 K,
        ((Nat.divisors k).card : ℝ) = ∑ a ∈ Nat.divisors k, (1 : ℝ) := by
      intro k _; simp
    rw [Finset.sum_congr rfl h1, Finset.sum_sigma']
    have h2 : ∑ a ∈ Finset.Icc 1 K, ((K / a : ℕ) : ℝ) =
        ∑ q ∈ (Finset.Icc 1 K).sigma (fun a => Finset.Icc 1 (K / a)), (1 : ℝ) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl ?_
      intro a _; simp [Nat.card_Icc]
    rw [h2]
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨k, a⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
      rcases hp with ⟨⟨hk1, hkK⟩, ⟨had, _⟩⟩
      have ha1 : 1 ≤ a := Nat.pos_of_dvd_of_pos had (by omega)
      have hale : a ≤ k := Nat.le_of_dvd (by omega) had
      exact ⟨⟨ha1, by omega⟩, ⟨Nat.div_pos hale (by omega), Nat.div_le_div_right hkK⟩⟩
    · intro ⟨k₁, a₁⟩ hp₁ ⟨k₂, a₂⟩ hp₂ heq
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp₁ hp₂
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨rfl, hdiv⟩
      have hk : k₁ = k₂ := by
        rw [← Nat.mul_div_cancel' hp₁.2.1, ← Nat.mul_div_cancel' hp₂.2.1, hdiv]
      subst hk; rfl
    · intro ⟨a, b⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
      rcases hq with ⟨⟨ha1, haK⟩, ⟨hb1, hbKa⟩⟩
      have hab1 : 1 ≤ a * b := Nat.mul_pos (by omega) (by omega)
      have habK : a * b ≤ K := le_trans (Nat.mul_le_mul_left a hbKa) (Nat.mul_div_le K a)
      refine ⟨⟨a * b, a⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
        exact ⟨⟨hab1, habK⟩, ⟨dvd_mul_right a b, by omega⟩⟩
      · simp only [Sigma.mk.inj_iff, heq_eq_eq]
        exact ⟨trivial, Nat.mul_div_cancel_left b (by omega)⟩
    · intro _ _; rfl
  rw [hswap]
  calc ∑ a ∈ Finset.Icc 1 K, ((K / a : ℕ) : ℝ)
      ≤ ∑ a ∈ Finset.Icc 1 K, (K : ℝ) / (a : ℝ) :=
        Finset.sum_le_sum (fun _ _ => Nat.cast_div_le)
    _ = (K : ℝ) * ∑ a ∈ Finset.Icc 1 K, (1 : ℝ) / (a : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro a _; ring
    _ ≤ (K : ℝ) * (1 + Real.log (K : ℝ)) :=
        mul_le_mul_of_nonneg_left (harmonic_le_one_add_log K hK) (by positivity)

lemma rpow_step_bound {p : ℝ} (hp : 1 < p) (n : ℕ) (hn : 1 ≤ n) :
    ((n + 1 : ℕ) : ℝ) ^ (-p) ≤
      (1 / (p - 1)) * ((n : ℝ) ^ (-(p - 1)) - ((n + 1 : ℕ) : ℝ) ^ (-(p - 1))) := by
  set q : ℝ := p - 1 with hq_def
  have hq : 0 < q := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlt : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hcont : ContinuousOn (fun x : ℝ => x ^ (-q)) (Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
    intro x hx
    exact (Real.continuousAt_rpow_const x (-q) (Or.inl (ne_of_gt (lt_of_lt_of_le hn_pos hx.1)))).continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioo (n : ℝ) ((n + 1 : ℕ) : ℝ),
      HasDerivAt (fun t : ℝ => t ^ (-q)) ((-q) * x ^ (-q - 1)) x := by
    intro x hx
    exact Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (lt_trans hn_pos hx.1)))
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (-q))
    (fun t => (-q) * t ^ (-q - 1)) hlt hcont hderiv
  have hden : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
  rw [hden, div_one] at hslope
  have hc_pos : 0 < c := lt_trans hn_pos hc.1
  have hmono : ((n + 1 : ℕ) : ℝ) ^ (-p) ≤ c ^ (-p) := by
    have hc_le : c ≤ ((n + 1 : ℕ) : ℝ) := le_of_lt hc.2
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (le_of_lt hc_pos)]
    exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos p)
      (Real.rpow_le_rpow (le_of_lt hc_pos) hc_le (by linarith))
  have hexp : -q - 1 = -p := by linarith
  rw [hexp] at hslope
  have hmul : q * ((n + 1 : ℕ) : ℝ) ^ (-p) ≤ (n : ℝ) ^ (-q) - ((n + 1 : ℕ) : ℝ) ^ (-q) := by
    nlinarith
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hq]
  linarith

lemma tsum_tail_rpow_le {p : ℝ} (hp : 1 < p) (M : ℕ) (hM : 1 ≤ M) :
    Summable (fun b : ℕ => if b ≤ M then (0 : ℝ) else (b : ℝ) ^ (-p)) ∧
    ∑' b : ℕ, (if b ≤ M then (0 : ℝ) else (b : ℝ) ^ (-p)) ≤
      (1 / (p - 1)) * (M : ℝ) ^ (-(p - 1)) := by
  have hq : 0 < p - 1 := by linarith
  have hnonneg : ∀ b : ℕ, 0 ≤ (if b ≤ M then (0 : ℝ) else (b : ℝ) ^ (-p)) := by
    intro b; split_ifs <;> positivity
  have hpartial : ∀ N : ℕ,
      ∑ b ∈ Finset.range N, (if b ≤ M then (0 : ℝ) else (b : ℝ) ^ (-p)) ≤
        (1 / (p - 1)) * (M : ℝ) ^ (-(p - 1)) := by
    intro N
    by_cases hN : N ≤ M + 1
    · have hzero : ∑ b ∈ Finset.range N, (if b ≤ M then (0 : ℝ) else (b : ℝ) ^ (-p)) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro b hb
        have : b ≤ M := by have := Finset.mem_range.mp hb; omega
        simp [this]
      rw [hzero]; positivity
    · push Not at hN
      set L := N - (M + 1)
      have hsplit : ∑ b ∈ Finset.range N, (if b ≤ M then (0 : ℝ) else (b : ℝ) ^ (-p)) =
          ∑ k ∈ Finset.range L, ((M + k + 1 : ℕ) : ℝ) ^ (-p) := by
        have hN_eq : N = (M + 1) + L := by omega
        rw [hN_eq, Finset.sum_range_add]
        have hzero : ∑ b ∈ Finset.range (M + 1), (if b ≤ M then (0 : ℝ) else (b : ℝ) ^ (-p)) = 0 := by
          refine Finset.sum_eq_zero ?_
          intro b hb
          have : b ≤ M := by have := Finset.mem_range.mp hb; omega
          simp [this]
        rw [hzero, zero_add]
        refine Finset.sum_congr rfl ?_
        intro k _
        have hgt : ¬(M + 1 + k ≤ M) := by omega
        simp only [hgt, ↓reduceIte]
        congr 1; exact_mod_cast (show M + 1 + k = M + k + 1 by omega)
      rw [hsplit]
      have htele : ∑ k ∈ Finset.range L, ((M + k + 1 : ℕ) : ℝ) ^ (-p) ≤
          (1 / (p - 1)) * ∑ k ∈ Finset.range L,
            (((M + k : ℕ) : ℝ) ^ (-(p - 1)) - ((M + k + 1 : ℕ) : ℝ) ^ (-(p - 1))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum ?_
        intro k _
        exact rpow_step_bound hp (M + k) (by omega)
      have hsum_tele : ∑ k ∈ Finset.range L,
            (((M + k : ℕ) : ℝ) ^ (-(p - 1)) - ((M + k + 1 : ℕ) : ℝ) ^ (-(p - 1))) =
          (M : ℝ) ^ (-(p - 1)) - ((M + L : ℕ) : ℝ) ^ (-(p - 1)) := by
        induction L with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, ihm]
          have : M + m + 1 = M + (m + 1) := by omega
          rw [this]; ring
      rw [hsum_tele] at htele
      have hnonneg2 : 0 ≤ ((M + L : ℕ) : ℝ) ^ (-(p - 1)) := by positivity
      calc ∑ k ∈ Finset.range L, ((M + k + 1 : ℕ) : ℝ) ^ (-p)
          ≤ (1 / (p - 1)) * ((M : ℝ) ^ (-(p - 1)) - ((M + L : ℕ) : ℝ) ^ (-(p - 1))) := htele
        _ ≤ (1 / (p - 1)) * (M : ℝ) ^ (-(p - 1)) := by
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  exact ⟨summable_of_sum_range_le hnonneg hpartial, Real.tsum_le_of_sum_range_le hnonneg hpartial⟩

lemma tsum_pos_rpow_le {p : ℝ} (hp : 1 < p) :
    Summable (fun b : ℕ => if b = 0 then (0 : ℝ) else (b : ℝ) ^ (-p)) ∧
    ∑' b : ℕ, (if b = 0 then (0 : ℝ) else (b : ℝ) ^ (-p)) ≤ 1 + 1 / (p - 1) := by
  have htail := tsum_tail_rpow_le hp 1 le_rfl
  have hdiff : (fun b : ℕ => if b = 0 then (0 : ℝ) else (b : ℝ) ^ (-p)) =
      (fun b : ℕ => (if b = 1 then (1 : ℝ) else 0) + (if b ≤ 1 then (0 : ℝ) else (b : ℝ) ^ (-p))) := by
    ext b
    rcases b with _ | _ | k
    · simp
    · simp
    · simp [show ¬(k + 2 ≤ 1) by omega]
  rw [hdiff]
  have hs1 : Summable (fun b : ℕ => if b = 1 then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {1}) (fun b hb => by simp_all)
  refine ⟨hs1.add htail.1, ?_⟩
  rw [hs1.tsum_add htail.1, tsum_ite_eq]
  have htail' : ∑' b : ℕ, (if b ≤ 1 then (0 : ℝ) else (b : ℝ) ^ (-p)) ≤ 1 / (p - 1) := by
    simpa using htail.2
  linarith

lemma tsum_divisors_rpow_all_le {p : ℝ} (hp : 1 < p) :
    Summable (fun r : ℕ => if r = 0 then (0 : ℝ) else ((Nat.divisors r).card : ℝ) * (r : ℝ) ^ (-p)) ∧
    ∑' r : ℕ, (if r = 0 then (0 : ℝ) else ((Nat.divisors r).card : ℝ) * (r : ℝ) ^ (-p)) ≤
      (1 + 1 / (p - 1)) ^ 2 := by
  have hpos := tsum_pos_rpow_le hp
  have hnonneg : ∀ r : ℕ, 0 ≤ (if r = 0 then (0 : ℝ) else ((Nat.divisors r).card : ℝ) * (r : ℝ) ^ (-p)) := by
    intro r; split_ifs <;> positivity
  have hpartial : ∀ N : ℕ,
      ∑ r ∈ Finset.range N, (if r = 0 then (0 : ℝ) else ((Nat.divisors r).card : ℝ) * (r : ℝ) ^ (-p)) ≤
        (1 + 1 / (p - 1)) ^ 2 := by
    intro N
    let f : ℕ → ℝ := fun b => if b = 0 then 0 else (b : ℝ) ^ (-p)
    have hf_nn : ∀ b, 0 ≤ f b := fun b => by dsimp [f]; split_ifs <;> positivity
    set S := ((Finset.range N).filter (· ≠ 0)).sigma (fun r => Nat.divisors r)
    let φ : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun q => (q.2, q.1 / q.2)
    have h1 : ∑ r ∈ Finset.range N, (if r = 0 then (0 : ℝ) else ((Nat.divisors r).card : ℝ) * (r : ℝ) ^ (-p)) =
        ∑ q ∈ S, f (φ q).1 * f (φ q).2 := by
      rw [Finset.sum_sigma, Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro r _
      by_cases hr : r = 0
      · simp [hr]
      · simp only [hr, ↓reduceIte, ne_eq, not_false_eq_true]
        have hterm : ∀ a ∈ Nat.divisors r, f a * f (r / a) = (r : ℝ) ^ (-p) := by
          intro a ha
          have had := (Nat.mem_divisors.mp ha).1
          have ha0 : a ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos had (Nat.pos_of_ne_zero hr))
          have hq0 : r / a ≠ 0 := by
            have hle' := Nat.le_of_dvd (Nat.pos_of_ne_zero hr) had
            exact ne_of_gt (Nat.div_pos hle' (Nat.pos_of_ne_zero ha0))
          dsimp [f]
          simp only [ha0, hq0, ↓reduceIte]
          rw [← Real.mul_rpow (by positivity) (by positivity)]
          congr 1; exact_mod_cast Nat.mul_div_cancel' had
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hinj : Set.InjOn φ S := by
      intro ⟨r₁, a₁⟩ hp₁ ⟨r₂, a₂⟩ hp₂ heq
      simp only [S, Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hp₁ hp₂
      simp only [φ, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, hdiv⟩
      have hr : r₁ = r₂ := by
        rw [← Nat.mul_div_cancel' hp₁.2.1, ← Nat.mul_div_cancel' hp₂.2.1, hdiv]
      subst hr; rfl
    have hsub : S.image φ ⊆ Finset.range N ×ˢ Finset.range N := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨⟨r, a⟩, hp, rfl⟩
      simp only [S, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, Nat.mem_divisors] at hp
      have ha_le : a ≤ r := Nat.le_of_dvd (Nat.pos_of_ne_zero hp.1.2) hp.2.1
      have hq_le : r / a ≤ r := Nat.div_le_self r a
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (lt_of_le_of_lt ha_le hp.1.1),
        Finset.mem_range.mpr (lt_of_le_of_lt hq_le hp.1.1)⟩
    have h2 : ∑ q ∈ S, f (φ q).1 * f (φ q).2 = ∑ x ∈ S.image φ, f x.1 * f x.2 :=
      (Finset.sum_image (f := fun x : ℕ × ℕ => f x.1 * f x.2) hinj).symm
    have h3 : ∑ x ∈ S.image φ, f x.1 * f x.2 ≤
        ∑ x ∈ Finset.range N ×ˢ Finset.range N, f x.1 * f x.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => mul_nonneg (hf_nn x.1) (hf_nn x.2))
    have h4 : ∑ x ∈ Finset.range N ×ˢ Finset.range N, f x.1 * f x.2 =
        (∑ a ∈ Finset.range N, f a) * (∑ b ∈ Finset.range N, f b) := by
      rw [Finset.sum_product, ← Finset.sum_mul_sum]
    have hsum_le : ∑ a ∈ Finset.range N, f a ≤ 1 + 1 / (p - 1) :=
      le_trans (hpos.1.sum_le_tsum (Finset.range N) (fun b _ => hf_nn b)) hpos.2
    have hsum_nn : 0 ≤ ∑ a ∈ Finset.range N, f a := Finset.sum_nonneg (fun b _ => hf_nn b)
    calc ∑ r ∈ Finset.range N, (if r = 0 then (0 : ℝ) else ((Nat.divisors r).card : ℝ) * (r : ℝ) ^ (-p))
        = ∑ x ∈ S.image φ, f x.1 * f x.2 := by rw [h1, h2]
      _ ≤ (∑ a ∈ Finset.range N, f a) * (∑ b ∈ Finset.range N, f b) := by rw [← h4]; exact h3
      _ ≤ (1 + 1 / (p - 1)) * (1 + 1 / (p - 1)) :=
          mul_le_mul hsum_le hsum_le hsum_nn (by linarith [hp, div_nonneg (zero_le_one : (0:ℝ) ≤ 1) (show (0:ℝ) ≤ p - 1 by linarith)])
      _ = (1 + 1 / (p - 1)) ^ 2 := by ring
  exact ⟨summable_of_sum_range_le hnonneg hpartial, Real.tsum_le_of_sum_range_le hnonneg hpartial⟩

lemma tsum_divisors_rpow_tail_le {p : ℝ} (hp : 2 < p) (R : ℕ) (hR : 1 ≤ R) :
    Summable (fun r : ℕ => if r ≤ R then (0 : ℝ) else ((Nat.divisors r).card : ℝ) * (r : ℝ) ^ (-p)) ∧
    ∑' r : ℕ, (if r ≤ R then (0 : ℝ) else ((Nat.divisors r).card : ℝ) * (r : ℝ) ^ (-p)) ≤
      ((2 ^ (p - 1) + 1 + 1 / (p - 1)) / (p - 1)) * (R : ℝ) ^ (-(p - 1)) * (1 + Real.log (R : ℝ)) := by
  have hp1 : 1 < p := by linarith
  have hq : 0 < p - 1 := by linarith
  have hpos := tsum_pos_rpow_le hp1
  have htailR := tsum_tail_rpow_le hp1 R hR
  have hnonneg : ∀ r : ℕ, 0 ≤ (if r ≤ R then (0 : ℝ) else ((Nat.divisors r).card : ℝ) * (r : ℝ) ^ (-p)) := by
    intro r; split_ifs <;> positivity
  have hpartial : ∀ N : ℕ,
      ∑ r ∈ Finset.range N, (if r ≤ R then (0 : ℝ) else ((Nat.divisors r).card : ℝ) * (r : ℝ) ^ (-p)) ≤
        ((2 ^ (p - 1) + 1 + 1 / (p - 1)) / (p - 1)) * (R : ℝ) ^ (-(p - 1)) * (1 + Real.log (R : ℝ)) := by
    intro N
    set F := (Finset.range N).filter (R < ·)
    have hfilt : ∑ r ∈ Finset.range N, (if r ≤ R then (0 : ℝ) else ((Nat.divisors r).card : ℝ) * (r : ℝ) ^ (-p)) =
        ∑ r ∈ F, ∑ a ∈ Nat.divisors r, (a : ℝ) ^ (-p) * ((r / a : ℕ) : ℝ) ^ (-p) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro r _
      by_cases hr : r ≤ R
      · have hnot : ¬(R < r) := by omega
        simp [hr, hnot]
      · have hgt : R < r := by omega
        simp only [hr, hgt, ↓reduceIte]
        have hterm : ∀ a ∈ Nat.divisors r, (a : ℝ) ^ (-p) * ((r / a : ℕ) : ℝ) ^ (-p) = (r : ℝ) ^ (-p) := by
          intro a ha
          have had := (Nat.mem_divisors.mp ha).1
          rw [← Real.mul_rpow (by positivity) (by positivity)]
          congr 1; exact_mod_cast Nat.mul_div_cancel' had
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    rw [hfilt]
    have hsplit_inner : ∀ r ∈ F,
        ∑ a ∈ Nat.divisors r, (a : ℝ) ^ (-p) * ((r / a : ℕ) : ℝ) ^ (-p) =
          (∑ a ∈ (Nat.divisors r).filter (· ≤ R), (a : ℝ) ^ (-p) * ((r / a : ℕ) : ℝ) ^ (-p)) +
          (∑ a ∈ (Nat.divisors r).filter (R < ·), (a : ℝ) ^ (-p) * ((r / a : ℕ) : ℝ) ^ (-p)) := by
      intro r _
      have := Finset.sum_filter_add_sum_filter_not (Nat.divisors r) (· ≤ R)
        (fun a => (a : ℝ) ^ (-p) * ((r / a : ℕ) : ℝ) ^ (-p))
      rw [← this]
      congr 1
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext a; simp only [Finset.mem_filter]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
    rw [Finset.sum_congr rfl hsplit_inner, Finset.sum_add_distrib]
    set SA := F.sigma (fun r => (Nat.divisors r).filter (· ≤ R))
    let φ : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun q => (q.2, q.1 / q.2)
    let φs : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun q => ⟨q.2, q.1 / q.2⟩
    have hA_eq : ∑ r ∈ F, ∑ a ∈ (Nat.divisors r).filter (· ≤ R), (a : ℝ) ^ (-p) * ((r / a : ℕ) : ℝ) ^ (-p) =
        ∑ q ∈ SA, ((φs q).1 : ℝ) ^ (-p) * ((φs q).2 : ℝ) ^ (-p) := by
      rw [Finset.sum_sigma]
    have hA_inj : Set.InjOn φs SA := by
      intro ⟨r₁, a₁⟩ hp₁ ⟨r₂, a₂⟩ hp₂ heq
      simp only [SA, Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hp₁ hp₂
      simp only [φs, Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨rfl, hdiv⟩
      have hr : r₁ = r₂ := by
        rw [← Nat.mul_div_cancel' hp₁.2.1.1, ← Nat.mul_div_cancel' hp₂.2.1.1, hdiv]
      subst hr; rfl
    set TA := (Finset.Icc 1 R).sigma (fun a => (Finset.range N).filter (R / a < ·))
    have hA_sub : SA.image φs ⊆ TA := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨⟨r, a⟩, hp, rfl⟩
      simp only [SA, F, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, Nat.mem_divisors] at hp
      rcases hp with ⟨⟨hrN, hRr⟩, ⟨⟨had, hr0⟩, haR⟩⟩
      have ha1 : 1 ≤ a := Nat.pos_of_dvd_of_pos had (by omega)
      have hqN : r / a < N := lt_of_le_of_lt (Nat.div_le_self r a) hrN
      have hqgt : R / a < r / a := by
        by_contra hle
        push Not at hle
        have : r ≤ R := by
          calc r = a * (r / a) := (Nat.mul_div_cancel' had).symm
            _ ≤ a * (R / a) := Nat.mul_le_mul_left a hle
            _ ≤ R := Nat.mul_div_le R a
        omega
      exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haR⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqN, hqgt⟩⟩
    have hA_le_TA : ∑ q ∈ SA, ((φs q).1 : ℝ) ^ (-p) * ((φs q).2 : ℝ) ^ (-p) ≤
        ∑ a ∈ Finset.Icc 1 R, (a : ℝ) ^ (-p) *
          ∑ b ∈ (Finset.range N).filter (R / a < ·), (b : ℝ) ^ (-p) := by
      rw [← Finset.sum_image (f := fun x : Σ _ : ℕ, ℕ => (x.1 : ℝ) ^ (-p) * (x.2 : ℝ) ^ (-p)) hA_inj]
      calc ∑ x ∈ SA.image φs, (x.1 : ℝ) ^ (-p) * (x.2 : ℝ) ^ (-p)
          ≤ ∑ x ∈ TA, (x.1 : ℝ) ^ (-p) * (x.2 : ℝ) ^ (-p) :=
            Finset.sum_le_sum_of_subset_of_nonneg hA_sub (fun _ _ _ => by positivity)
        _ = ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ (Finset.range N).filter (R / a < ·),
              (a : ℝ) ^ (-p) * (b : ℝ) ^ (-p) := Finset.sum_sigma _ _ _
        _ = ∑ a ∈ Finset.Icc 1 R, (a : ℝ) ^ (-p) *
              ∑ b ∈ (Finset.range N).filter (R / a < ·), (b : ℝ) ^ (-p) := by
            refine Finset.sum_congr rfl (fun _ _ => (Finset.mul_sum _ _ _).symm)
    have hA_bound : ∑ a ∈ Finset.Icc 1 R, (a : ℝ) ^ (-p) *
          ∑ b ∈ (Finset.range N).filter (R / a < ·), (b : ℝ) ^ (-p) ≤
        (2 ^ (p - 1) / (p - 1)) * (R : ℝ) ^ (-(p - 1)) * (1 + Real.log (R : ℝ)) := by
      have hstep : ∀ a ∈ Finset.Icc 1 R,
          (a : ℝ) ^ (-p) * ∑ b ∈ (Finset.range N).filter (R / a < ·), (b : ℝ) ^ (-p) ≤
            (2 ^ (p - 1) / (p - 1)) * (R : ℝ) ^ (-(p - 1)) * ((1 : ℝ) / (a : ℝ)) := by
        intro a ha
        rcases Finset.mem_Icc.mp ha with ⟨ha1, haR⟩
        have hMa : 1 ≤ R / a := Nat.div_pos haR (by omega)
        have ht := tsum_tail_rpow_le hp1 (R / a) hMa
        have hsum_le_tsum : ∑ b ∈ (Finset.range N).filter (R / a < ·), (b : ℝ) ^ (-p) ≤
            ∑' b : ℕ, (if b ≤ R / a then (0 : ℝ) else (b : ℝ) ^ (-p)) := by
          have hfeq : ∑ b ∈ (Finset.range N).filter (R / a < ·), (b : ℝ) ^ (-p) =
              ∑ b ∈ (Finset.range N).filter (R / a < ·), (if b ≤ R / a then (0 : ℝ) else (b : ℝ) ^ (-p)) := by
            refine Finset.sum_congr rfl ?_
            intro b hb
            have hlt := (Finset.mem_filter.mp hb).2
            simp [show ¬(b ≤ R / a) by omega]
          rw [hfeq]
          exact ht.1.sum_le_tsum _ (fun b _ => by split_ifs <;> positivity)
        have hM_lower : (R : ℝ) / (2 * (a : ℝ)) ≤ ((R / a : ℕ) : ℝ) := by
          rw [div_le_iff₀ (by positivity)]
          have hnat : R < a * (R / a + 1) := by
            have := Nat.lt_div_mul_add (a := R) (b := a) (by omega)
            linarith [mul_comm (R / a) a]
          have hnat2 : R ≤ 2 * a * (R / a) := by
            have : R / a + 1 ≤ 2 * (R / a) := by omega
            calc R ≤ a * (R / a + 1) := le_of_lt hnat
              _ ≤ a * (2 * (R / a)) := Nat.mul_le_mul_left a this
              _ = 2 * a * (R / a) := by ring
          have hreal : (R : ℝ) ≤ (2 * a * (R / a) : ℕ) := by exact_mod_cast hnat2
          push_cast at hreal
          linarith
        have hM_rpow : ((R / a : ℕ) : ℝ) ^ (-(p - 1)) ≤
            2 ^ (p - 1) * (a : ℝ) ^ (p - 1) * (R : ℝ) ^ (-(p - 1)) := by
          have hpos_lhs : (0 : ℝ) < (R : ℝ) / (2 * (a : ℝ)) := by positivity
          have hanti : ((R / a : ℕ) : ℝ) ^ (-(p - 1)) ≤ ((R : ℝ) / (2 * (a : ℝ))) ^ (-(p - 1)) := by
            rw [Real.rpow_neg (by positivity), Real.rpow_neg (le_of_lt hpos_lhs)]
            exact inv_anti₀ (Real.rpow_pos_of_pos hpos_lhs _)
              (Real.rpow_le_rpow (le_of_lt hpos_lhs) hM_lower (le_of_lt hq))
          have hrhs_eq : ((R : ℝ) / (2 * (a : ℝ))) ^ (-(p - 1)) =
              2 ^ (p - 1) * (a : ℝ) ^ (p - 1) * (R : ℝ) ^ (-(p - 1)) := by
            rw [Real.div_rpow (by positivity) (by positivity),
              Real.mul_rpow (by norm_num) (by positivity),
              Real.rpow_neg (by positivity), Real.rpow_neg (by norm_num),
              Real.rpow_neg (by positivity)]
            field_simp
          linarith
        have ha_comb : (a : ℝ) ^ (-p) * (a : ℝ) ^ (p - 1) = (1 : ℝ) / (a : ℝ) := by
          rw [← Real.rpow_add (by positivity : (0 : ℝ) < (a : ℝ))]
          have : -p + (p - 1) = (-1 : ℝ) := by ring
          rw [this, Real.rpow_neg_one, one_div]
        calc (a : ℝ) ^ (-p) * ∑ b ∈ (Finset.range N).filter (R / a < ·), (b : ℝ) ^ (-p)
            ≤ (a : ℝ) ^ (-p) * ((1 / (p - 1)) * ((R / a : ℕ) : ℝ) ^ (-(p - 1))) :=
              mul_le_mul_of_nonneg_left (le_trans hsum_le_tsum ht.2) (by positivity)
          _ ≤ (a : ℝ) ^ (-p) * ((1 / (p - 1)) * (2 ^ (p - 1) * (a : ℝ) ^ (p - 1) * (R : ℝ) ^ (-(p - 1)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM_rpow (by positivity)) (by positivity)
          _ = (2 ^ (p - 1) / (p - 1)) * (R : ℝ) ^ (-(p - 1)) * ((a : ℝ) ^ (-p) * (a : ℝ) ^ (p - 1)) := by ring
          _ = (2 ^ (p - 1) / (p - 1)) * (R : ℝ) ^ (-(p - 1)) * ((1 : ℝ) / (a : ℝ)) := by rw [ha_comb]
      calc ∑ a ∈ Finset.Icc 1 R, (a : ℝ) ^ (-p) * ∑ b ∈ (Finset.range N).filter (R / a < ·), (b : ℝ) ^ (-p)
          ≤ ∑ a ∈ Finset.Icc 1 R, (2 ^ (p - 1) / (p - 1)) * (R : ℝ) ^ (-(p - 1)) * ((1 : ℝ) / (a : ℝ)) :=
            Finset.sum_le_sum hstep
        _ = (2 ^ (p - 1) / (p - 1)) * (R : ℝ) ^ (-(p - 1)) * ∑ a ∈ Finset.Icc 1 R, (1 : ℝ) / (a : ℝ) := by
            rw [Finset.mul_sum]
        _ ≤ (2 ^ (p - 1) / (p - 1)) * (R : ℝ) ^ (-(p - 1)) * (1 + Real.log (R : ℝ)) :=
            mul_le_mul_of_nonneg_left (harmonic_le_one_add_log R hR) (by positivity)
    set SB := F.sigma (fun r => (Nat.divisors r).filter (R < ·))
    have hB_eq : ∑ r ∈ F, ∑ a ∈ (Nat.divisors r).filter (R < ·), (a : ℝ) ^ (-p) * ((r / a : ℕ) : ℝ) ^ (-p) =
        ∑ q ∈ SB, ((φ q).1 : ℝ) ^ (-p) * ((φ q).2 : ℝ) ^ (-p) := by
      rw [Finset.sum_sigma]
    have hB_inj : Set.InjOn φ SB := by
      intro ⟨r₁, a₁⟩ hp₁ ⟨r₂, a₂⟩ hp₂ heq
      simp only [SB, Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hp₁ hp₂
      simp only [φ, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, hdiv⟩
      have hr : r₁ = r₂ := by
        rw [← Nat.mul_div_cancel' hp₁.2.1.1, ← Nat.mul_div_cancel' hp₂.2.1.1, hdiv]
      subst hr; rfl
    have hB_sub : SB.image φ ⊆ F ×ˢ ((Finset.range N).filter (· ≠ 0)) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨⟨r, a⟩, hp, rfl⟩
      simp only [SB, F, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, Nat.mem_divisors] at hp
      rcases hp with ⟨⟨hrN, hRr⟩, ⟨⟨had, hr0⟩, haR⟩⟩
      have ha_le : a ≤ r := Nat.le_of_dvd (by omega) had
      have hq_pos : 0 < r / a := Nat.div_pos ha_le (by omega)
      have hqN : r / a < N := lt_of_le_of_lt (Nat.div_le_self r a) hrN
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_le_of_lt ha_le hrN), haR⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqN, ne_of_gt hq_pos⟩⟩
    have hB_bound : ∑ r ∈ F, ∑ a ∈ (Nat.divisors r).filter (R < ·), (a : ℝ) ^ (-p) * ((r / a : ℕ) : ℝ) ^ (-p) ≤
        ((1 / (p - 1)) * (R : ℝ) ^ (-(p - 1))) * (1 + 1 / (p - 1)) := by
      rw [hB_eq, ← Finset.sum_image (f := fun x : ℕ × ℕ => (x.1 : ℝ) ^ (-p) * (x.2 : ℝ) ^ (-p)) hB_inj]
      have hle_prod : ∑ x ∈ SB.image φ, (x.1 : ℝ) ^ (-p) * (x.2 : ℝ) ^ (-p) ≤
          (∑ a ∈ F, (a : ℝ) ^ (-p)) * (∑ b ∈ (Finset.range N).filter (· ≠ 0), (b : ℝ) ^ (-p)) := by
        calc ∑ x ∈ SB.image φ, (x.1 : ℝ) ^ (-p) * (x.2 : ℝ) ^ (-p)
            ≤ ∑ x ∈ F ×ˢ ((Finset.range N).filter (· ≠ 0)), (x.1 : ℝ) ^ (-p) * (x.2 : ℝ) ^ (-p) :=
              Finset.sum_le_sum_of_subset_of_nonneg hB_sub (fun _ _ _ => by positivity)
          _ = (∑ a ∈ F, (a : ℝ) ^ (-p)) * (∑ b ∈ (Finset.range N).filter (· ≠ 0), (b : ℝ) ^ (-p)) := by
              rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum]
      have hF_le : ∑ a ∈ F, (a : ℝ) ^ (-p) ≤ (1 / (p - 1)) * (R : ℝ) ^ (-(p - 1)) := by
        have hfeq : ∑ a ∈ F, (a : ℝ) ^ (-p) = ∑ a ∈ F, (if a ≤ R then (0 : ℝ) else (a : ℝ) ^ (-p)) := by
          refine Finset.sum_congr rfl ?_
          intro a ha
          have hgt := (Finset.mem_filter.mp ha).2
          simp [show ¬(a ≤ R) by omega]
        rw [hfeq]
        exact le_trans (htailR.1.sum_le_tsum F (fun a _ => by split_ifs <;> positivity)) htailR.2
      have hP_le : ∑ b ∈ (Finset.range N).filter (· ≠ 0), (b : ℝ) ^ (-p) ≤ 1 + 1 / (p - 1) := by
        have hfeq : ∑ b ∈ (Finset.range N).filter (· ≠ 0), (b : ℝ) ^ (-p) =
            ∑ b ∈ (Finset.range N).filter (· ≠ 0), (if b = 0 then (0 : ℝ) else (b : ℝ) ^ (-p)) := by
          refine Finset.sum_congr rfl ?_
          intro b hb
          have hne := (Finset.mem_filter.mp hb).2
          simp [hne]
        rw [hfeq]
        exact le_trans (hpos.1.sum_le_tsum _ (fun b _ => by split_ifs <;> positivity)) hpos.2
      exact le_trans hle_prod (mul_le_mul hF_le hP_le
        (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity))
    have hlog_ge : (1 : ℝ) ≤ 1 + Real.log (R : ℝ) := by
      have : (0 : ℝ) ≤ Real.log (R : ℝ) := Real.log_nonneg (by exact_mod_cast hR)
      linarith
    have hB_bound' : ∑ r ∈ F, ∑ a ∈ (Nat.divisors r).filter (R < ·), (a : ℝ) ^ (-p) * ((r / a : ℕ) : ℝ) ^ (-p) ≤
        ((1 + 1 / (p - 1)) / (p - 1)) * (R : ℝ) ^ (-(p - 1)) * (1 + Real.log (R : ℝ)) := by
      have h1 : ((1 / (p - 1)) * (R : ℝ) ^ (-(p - 1))) * (1 + 1 / (p - 1)) =
          ((1 + 1 / (p - 1)) / (p - 1)) * (R : ℝ) ^ (-(p - 1)) * 1 := by ring
      calc _ ≤ ((1 + 1 / (p - 1)) / (p - 1)) * (R : ℝ) ^ (-(p - 1)) * 1 := by linarith [hB_bound, h1]
        _ ≤ ((1 + 1 / (p - 1)) / (p - 1)) * (R : ℝ) ^ (-(p - 1)) * (1 + Real.log (R : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_ge (by positivity)
    have hA_total : ∑ r ∈ F, ∑ a ∈ (Nat.divisors r).filter (· ≤ R), (a : ℝ) ^ (-p) * ((r / a : ℕ) : ℝ) ^ (-p) ≤
        (2 ^ (p - 1) / (p - 1)) * (R : ℝ) ^ (-(p - 1)) * (1 + Real.log (R : ℝ)) :=
      le_trans (by rw [hA_eq]; exact hA_le_TA) hA_bound
    have hcomb : (2 ^ (p - 1) / (p - 1)) * (R : ℝ) ^ (-(p - 1)) * (1 + Real.log (R : ℝ)) +
        ((1 + 1 / (p - 1)) / (p - 1)) * (R : ℝ) ^ (-(p - 1)) * (1 + Real.log (R : ℝ)) =
        ((2 ^ (p - 1) + 1 + 1 / (p - 1)) / (p - 1)) * (R : ℝ) ^ (-(p - 1)) * (1 + Real.log (R : ℝ)) := by
      ring
    linarith
  exact ⟨summable_of_sum_range_le hnonneg hpartial, Real.tsum_le_of_sum_range_le hnonneg hpartial⟩

lemma tsum_kuznetsov_kernel_le (Φ : ℝ → ℝ) (C₁ C₂ : ℝ) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hsmall : ∀ y : ℝ, 0 < y → y ≤ 1 → |Φ y| ≤ C₁ * y ^ 2)
    (hlarge : ∀ y : ℝ, 1 ≤ y → |Φ y| ≤ C₂ * y ^ (-(1 / 2 : ℝ)))
    (Y : ℝ) (hY : 0 < Y) :
    Summable (fun k : ℕ => if k = 0 then (0 : ℝ) else
      (((Nat.divisors k).card : ℝ) / Real.sqrt (k : ℝ)) * |Φ (Y / (k : ℝ))|) ∧
    ∑' k : ℕ, (if k = 0 then (0 : ℝ) else
      (((Nat.divisors k).card : ℝ) / Real.sqrt (k : ℝ)) * |Φ (Y / (k : ℝ))|) ≤
      (20 * C₁ + C₂) * Real.sqrt Y * (1 + Real.log (max 1 Y)) := by
  let g : ℕ → ℝ := fun k => if k = 0 then 0 else
    (((Nat.divisors k).card : ℝ) / Real.sqrt (k : ℝ)) * |Φ (Y / (k : ℝ))|
  have hg_nn : ∀ k, 0 ≤ g k := by
    intro k; dsimp [g]; split_ifs
    · exact le_rfl
    · positivity
  have hterm_tail : ∀ k : ℕ, k ≠ 0 → (Y / (k : ℝ)) ≤ 1 →
      (((Nat.divisors k).card : ℝ) / Real.sqrt (k : ℝ)) * |Φ (Y / (k : ℝ))| ≤
        C₁ * Y ^ 2 * (((Nat.divisors k).card : ℝ) * (k : ℝ) ^ (-(5 / 2 : ℝ))) := by
    intro k hk hle1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have hphi := hsmall (Y / (k : ℝ)) (div_pos hY hk_pos) hle1
    have hsqrt : Real.sqrt (k : ℝ) = (k : ℝ) ^ ((1 / 2 : ℝ)) := Real.sqrt_eq_rpow (k : ℝ)
    have hrpow : (k : ℝ) ^ (-(5 / 2 : ℝ)) = ((k : ℝ) ^ ((1 / 2 : ℝ)))⁻¹ * ((k : ℝ) ^ 2)⁻¹ := by
      rw [← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_neg (le_of_lt hk_pos),
        ← Real.rpow_neg (le_of_lt hk_pos), ← Real.rpow_add hk_pos]
      norm_num
    calc (((Nat.divisors k).card : ℝ) / Real.sqrt (k : ℝ)) * |Φ (Y / (k : ℝ))|
        ≤ (((Nat.divisors k).card : ℝ) / Real.sqrt (k : ℝ)) * (C₁ * (Y / (k : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hphi (by positivity)
      _ = C₁ * Y ^ 2 * (((Nat.divisors k).card : ℝ) * (k : ℝ) ^ (-(5 / 2 : ℝ))) := by
          rw [div_pow, hsqrt, hrpow]; ring
  have hterm_bulk : ∀ k : ℕ, k ≠ 0 → 1 ≤ (Y / (k : ℝ)) →
      (((Nat.divisors k).card : ℝ) / Real.sqrt (k : ℝ)) * |Φ (Y / (k : ℝ))| ≤
        (C₂ / Real.sqrt Y) * ((Nat.divisors k).card : ℝ) := by
    intro k hk hge1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have hphi := hlarge (Y / (k : ℝ)) hge1
    have hpow : (Y / (k : ℝ)) ^ (-(1 / 2 : ℝ)) = Real.sqrt (k : ℝ) / Real.sqrt Y := by
      rw [Real.rpow_neg (by positivity), Real.div_rpow (le_of_lt hY) (le_of_lt hk_pos),
        inv_div, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    calc (((Nat.divisors k).card : ℝ) / Real.sqrt (k : ℝ)) * |Φ (Y / (k : ℝ))|
        ≤ (((Nat.divisors k).card : ℝ) / Real.sqrt (k : ℝ)) * (C₂ * (Y / (k : ℝ)) ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hphi (by positivity)
      _ = (((Nat.divisors k).card : ℝ) / Real.sqrt (k : ℝ)) * (C₂ * (Real.sqrt (k : ℝ) / Real.sqrt Y)) := by
          rw [hpow]
      _ = (C₂ / Real.sqrt Y) * ((Nat.divisors k).card : ℝ) := by
          have hsk : Real.sqrt (k : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hk_pos)
          field_simp
  by_cases hY1 : Y < 1
  · have hall := tsum_divisors_rpow_all_le (p := (5 / 2 : ℝ)) (by norm_num)
    have hdom : ∀ k, g k ≤ (C₁ * Y ^ 2) * (if k = 0 then (0 : ℝ) else ((Nat.divisors k).card : ℝ) * (k : ℝ) ^ (-(5 / 2 : ℝ))) := by
      intro k
      dsimp [g]
      by_cases hk : k = 0
      · simp [hk]
      · simp only [hk, ↓reduceIte]
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
        have hle1 : Y / (k : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        exact hterm_tail k hk hle1
    have hsumm : Summable g := Summable.of_nonneg_of_le hg_nn hdom (hall.1.mul_left _)
    refine ⟨hsumm, ?_⟩
    have hY2 : Y ^ 2 ≤ Real.sqrt Y := by
      have hsq : Real.sqrt Y ^ 2 = Y := Real.sq_sqrt (le_of_lt hY)
      have hle1 : Real.sqrt Y ≤ 1 := by rw [Real.sqrt_le_one]; exact le_of_lt hY1
      have hspos : 0 ≤ Real.sqrt Y := Real.sqrt_nonneg Y
      nlinarith [sq_nonneg (Real.sqrt Y)]
    have hmax : max 1 Y = 1 := max_eq_left (le_of_lt hY1)
    have hts : ∑' k, g k ≤ (C₁ * Y ^ 2) * (1 + 1 / ((5 / 2 : ℝ) - 1)) ^ 2 := by
      calc ∑' k, g k
          ≤ ∑' k, (C₁ * Y ^ 2) * (if k = 0 then (0 : ℝ) else ((Nat.divisors k).card : ℝ) * (k : ℝ) ^ (-(5 / 2 : ℝ))) :=
            hsumm.tsum_le_tsum hdom (hall.1.mul_left _)
        _ = (C₁ * Y ^ 2) * ∑' k, (if k = 0 then (0 : ℝ) else ((Nat.divisors k).card : ℝ) * (k : ℝ) ^ (-(5 / 2 : ℝ))) :=
            tsum_mul_left
        _ ≤ (C₁ * Y ^ 2) * (1 + 1 / ((5 / 2 : ℝ) - 1)) ^ 2 :=
            mul_le_mul_of_nonneg_left hall.2 (by positivity)
    rw [hmax, Real.log_one]
    have hconst : (1 + 1 / ((5 / 2 : ℝ) - 1)) ^ 2 ≤ 20 := by norm_num
    nlinarith [Real.sqrt_nonneg Y]
  · push Not at hY1
    set K := Nat.floor Y
    have hK1 : 1 ≤ K := Nat.le_floor (by exact_mod_cast hY1)
    have hK_le_Y : (K : ℝ) ≤ Y := Nat.floor_le (le_of_lt hY)
    have hY_lt_K1 : Y < (K : ℝ) + 1 := Nat.lt_floor_add_one Y
    have hY_le_2K : Y ≤ 2 * (K : ℝ) := by
      have h1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
      linarith
    have htail := tsum_divisors_rpow_tail_le (p := (5 / 2 : ℝ)) (by norm_num) K hK1
    let g_bulk : ℕ → ℝ := fun k => if k ∈ Finset.Icc 1 K then (C₂ / Real.sqrt Y) * ((Nat.divisors k).card : ℝ) else 0
    let g_tail : ℕ → ℝ := fun k => (C₁ * Y ^ 2) * (if k ≤ K then (0 : ℝ) else ((Nat.divisors k).card : ℝ) * (k : ℝ) ^ (-(5 / 2 : ℝ)))
    have hs_bulk : Summable g_bulk :=
      summable_of_ne_finset_zero (s := Finset.Icc 1 K) (fun k hk => by dsimp [g_bulk]; simp [hk])
    have hs_tail : Summable g_tail := htail.1.mul_left _
    have hdom : ∀ k, g k ≤ g_bulk k + g_tail k := by
      intro k
      dsimp [g, g_bulk, g_tail]
      by_cases hk0 : k = 0
      · simp [hk0]
      · by_cases hkK : k ≤ K
        · have hmem : k ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hk0, hkK⟩
          simp only [hk0, hkK, hmem, ↓reduceIte, mul_zero, add_zero]
          have hk_le_Y : (k : ℝ) ≤ Y := le_trans (by exact_mod_cast hkK) hK_le_Y
          have hge1 : 1 ≤ Y / (k : ℝ) := by
            rw [one_le_div (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0))]; exact hk_le_Y
          exact hterm_bulk k hk0 hge1
        · have hnot : k ∉ Finset.Icc 1 K := by simp [hkK]
          simp only [hk0, hkK, hnot, ↓reduceIte, zero_add]
          have hY_le_k : Y ≤ (k : ℝ) := by
            have hkge : K + 1 ≤ k := by omega
            have hreal : ((K + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkge
            push_cast at hreal
            linarith
          have hle1 : Y / (k : ℝ) ≤ 1 := by
            rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0))]; exact hY_le_k
          exact hterm_tail k hk0 hle1
    have hsumm : Summable g := Summable.of_nonneg_of_le hg_nn hdom (hs_bulk.add hs_tail)
    refine ⟨hsumm, ?_⟩
    have hts : ∑' k, g k ≤ (∑' k, g_bulk k) + (∑' k, g_tail k) := by
      rw [← hs_bulk.tsum_add hs_tail]
      exact hsumm.tsum_le_tsum hdom (hs_bulk.add hs_tail)
    have hbulk_val : ∑' k, g_bulk k = (C₂ / Real.sqrt Y) * ∑ k ∈ Finset.Icc 1 K, ((Nat.divisors k).card : ℝ) := by
      rw [tsum_eq_sum (s := Finset.Icc 1 K) (fun k hk => by dsimp [g_bulk]; simp [hk])]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro k hk; dsimp [g_bulk]; simp [hk]
    have hbulk_bound : ∑' k, g_bulk k ≤ C₂ * Real.sqrt Y * (1 + Real.log Y) := by
      rw [hbulk_val]
      have hsum_K := sum_divisors_le K hK1
      have hlg : Real.log (K : ℝ) ≤ Real.log Y := Real.log_le_log (by positivity) hK_le_Y
      have hlogK_nn : 0 ≤ 1 + Real.log (K : ℝ) := by
        have : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast hK1)
        linarith
      have hK_prod : (K : ℝ) * (1 + Real.log (K : ℝ)) ≤ Y * (1 + Real.log Y) :=
        mul_le_mul hK_le_Y (by linarith) hlogK_nn (le_of_lt hY)
      have hdiv_sq : (C₂ / Real.sqrt Y) * (Y * (1 + Real.log Y)) = C₂ * Real.sqrt Y * (1 + Real.log Y) := by
        have hsq := Real.mul_self_sqrt (le_of_lt hY)
        have hsp : Real.sqrt Y ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hY)
        field_simp
        nlinarith [hsq]
      calc (C₂ / Real.sqrt Y) * ∑ k ∈ Finset.Icc 1 K, ((Nat.divisors k).card : ℝ)
          ≤ (C₂ / Real.sqrt Y) * ((K : ℝ) * (1 + Real.log (K : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum_K (by positivity)
        _ ≤ (C₂ / Real.sqrt Y) * (Y * (1 + Real.log Y)) :=
            mul_le_mul_of_nonneg_left hK_prod (by positivity)
        _ = C₂ * Real.sqrt Y * (1 + Real.log Y) := hdiv_sq
    have htail_bound : ∑' k, g_tail k ≤ 20 * C₁ * Real.sqrt Y * (1 + Real.log Y) := by
      have ht1 : ∑' k, g_tail k ≤
          (C₁ * Y ^ 2) * (((2 ^ ((5 / 2 : ℝ) - 1) + 1 + 1 / ((5 / 2 : ℝ) - 1)) / ((5 / 2 : ℝ) - 1)) *
            (K : ℝ) ^ (-((5 / 2 : ℝ) - 1)) * (1 + Real.log (K : ℝ))) := by
        dsimp [g_tail]
        rw [tsum_mul_left]
        exact mul_le_mul_of_nonneg_left htail.2 (by positivity)
      have hY2K : Y ^ 2 * (K : ℝ) ^ (-((5 / 2 : ℝ) - 1)) ≤ 4 * Real.sqrt Y := by
        have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
        have hY2_le : Y ^ 2 ≤ 4 * (K : ℝ) ^ 2 := by
          have : Y ^ 2 ≤ (2 * (K : ℝ)) ^ 2 := pow_le_pow_left₀ (le_of_lt hY) hY_le_2K 2
          linarith
        have hcomb : (K : ℝ) ^ 2 * (K : ℝ) ^ (-((5 / 2 : ℝ) - 1)) = Real.sqrt (K : ℝ) := by
          rw [← Real.rpow_natCast (K : ℝ) 2, ← Real.rpow_add hK_pos, Real.sqrt_eq_rpow]
          congr 1; norm_num
        have hsq : Real.sqrt (K : ℝ) ≤ Real.sqrt Y := Real.sqrt_le_sqrt hK_le_Y
        calc Y ^ 2 * (K : ℝ) ^ (-((5 / 2 : ℝ) - 1))
            ≤ (4 * (K : ℝ) ^ 2) * (K : ℝ) ^ (-((5 / 2 : ℝ) - 1)) :=
              mul_le_mul_of_nonneg_right hY2_le (by positivity)
          _ = 4 * ((K : ℝ) ^ 2 * (K : ℝ) ^ (-((5 / 2 : ℝ) - 1))) := by ring
          _ = 4 * Real.sqrt (K : ℝ) := by rw [hcomb]
          _ ≤ 4 * Real.sqrt Y := by linarith
      have h2pow : (2 : ℝ) ^ ((5 / 2 : ℝ) - 1) ≤ 3 := by
        have hsq2 : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]
          norm_num
        have hnn : 0 ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := by positivity
        have : (5 / 2 : ℝ) - 1 = 3 / 2 := by norm_num
        rw [this]
        nlinarith
      have hcoeff : ((2 ^ ((5 / 2 : ℝ) - 1) + 1 + 1 / ((5 / 2 : ℝ) - 1)) / ((5 / 2 : ℝ) - 1)) * 4 ≤ 20 := by
        have h32 : (5 / 2 : ℝ) - 1 = 3 / 2 := by norm_num
        rw [h32] at h2pow ⊢
        linarith
      have hlg : 1 + Real.log (K : ℝ) ≤ 1 + Real.log Y := by
        linarith [Real.log_le_log (by positivity : (0 : ℝ) < (K : ℝ)) hK_le_Y]
      have hlogK_nn : 0 ≤ 1 + Real.log (K : ℝ) := by
        have : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast hK1)
        linarith
      have hbase_nn : 0 ≤ (2 ^ ((5 / 2 : ℝ) - 1) + 1 + 1 / ((5 / 2 : ℝ) - 1)) / ((5 / 2 : ℝ) - 1) := by
        have h32 : (5 / 2 : ℝ) - 1 = 3 / 2 := by norm_num
        rw [h32]; positivity
      calc ∑' k, g_tail k
          ≤ C₁ * (((2 ^ ((5 / 2 : ℝ) - 1) + 1 + 1 / ((5 / 2 : ℝ) - 1)) / ((5 / 2 : ℝ) - 1)) *
              (Y ^ 2 * (K : ℝ) ^ (-((5 / 2 : ℝ) - 1))) * (1 + Real.log (K : ℝ))) := by linarith
        _ ≤ C₁ * (((2 ^ ((5 / 2 : ℝ) - 1) + 1 + 1 / ((5 / 2 : ℝ) - 1)) / ((5 / 2 : ℝ) - 1)) *
              (4 * Real.sqrt Y) * (1 + Real.log Y)) := by
            refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hC₁)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hY2K hbase_nn) hlg hlogK_nn (by positivity)
        _ = (((2 ^ ((5 / 2 : ℝ) - 1) + 1 + 1 / ((5 / 2 : ℝ) - 1)) / ((5 / 2 : ℝ) - 1)) * 4) *
              (C₁ * Real.sqrt Y * (1 + Real.log Y)) := by ring
        _ ≤ 20 * (C₁ * Real.sqrt Y * (1 + Real.log Y)) := by
            have hlogY_nn : 0 ≤ 1 + Real.log Y := by linarith [Real.log_nonneg hY1]
            exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
        _ = 20 * C₁ * Real.sqrt Y * (1 + Real.log Y) := by ring
    have hmax : max 1 Y = Y := max_eq_right hY1
    rw [hmax]
    linarith

lemma one_le_log_two_add (N : ℕ) (hN : 1 ≤ N) :
    (1 : ℝ) ≤ Real.log (2 + (N : ℝ)) := by
  have he : Real.exp 1 ≤ 2 + (N : ℝ) := by
    have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h2 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (2 + (N : ℝ)) := Real.log_le_log (Real.exp_pos 1) he

theorem kuznetsov_from_general_weil
    (hweil : ∀ (c m n : ℕ), 1 ≤ c →
      let kl (a b q : ℕ) : ℂ := if hq : q = 0 then 0 else let _ : NeZero q := ⟨hq⟩; ∑ x : (ZMod q)ˣ, Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) * (((a * (x : ZMod q).val + b * ((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℂ) / (q : ℂ)));
      ‖kl m n c‖ ≤ ((Nat.divisors c).card : ℝ) * Real.sqrt ((Nat.gcd (Nat.gcd m n) c : ℝ) * (c : ℝ))) :
    ∀ (Φ : ℝ → ℝ) (C₁ C₂ : ℝ), 0 < C₁ → 0 < C₂ →
      (∀ y : ℝ, 0 < y → y ≤ 1 → |Φ y| ≤ C₁ * y ^ 2) →
      (∀ y : ℝ, 1 ≤ y → |Φ y| ≤ C₂ * y ^ (-(1 / 2 : ℝ))) →
      ∃ C : ℝ, 0 < C ∧ ∀ (q m : ℕ), 1 ≤ q → 1 ≤ m → Nat.Coprime m q →
        let kl (a b q : ℕ) : ℂ := if hq : q = 0 then 0 else let _ : NeZero q := ⟨hq⟩; ∑ x : (ZMod q)ˣ, Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) * (((a * (x : ZMod q).val + b * ((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℂ) / (q : ℂ)));
        ∑' r : ℕ, (if r = 0 then (0 : ℝ) else (‖kl m m (r * q)‖ / ((r * q : ℕ) : ℝ)) * |Φ (4 * Real.pi * (m : ℝ) / ((r * q : ℕ) : ℝ))|) ≤
          C * ((Nat.divisors q).card : ℝ) * ((Nat.divisors m).card : ℝ) * (1 + Real.sqrt (m : ℝ) / (q : ℝ)) * (Real.log (2 + ((q * m : ℕ) : ℝ))) ^ 2 := by
  intro Φ C₁ C₂ hC₁ hC₂ hsmall hlarge
  refine ⟨48 * (20 * C₁ + C₂), by positivity, ?_⟩
  intro q m hq hm hcop
  dsimp only
  set kl : ℕ → ℕ → ℕ → ℂ := fun a b c => if hc : c = 0 then 0 else let _ : NeZero c := ⟨hc⟩; ∑ x : (ZMod c)ˣ, Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) * (((a * (x : ZMod c).val + b * ((x⁻¹ : (ZMod c)ˣ) : ZMod c).val : ℕ) : ℂ) / (c : ℂ)))
  let F : ℕ → ℝ := fun r => if r = 0 then 0 else
    (‖kl m m (r * q)‖ / ((r * q : ℕ) : ℝ)) * |Φ (4 * Real.pi * (m : ℝ) / ((r * q : ℕ) : ℝ))|
  have hF_nn : ∀ r, 0 ≤ F r := by
    intro r; dsimp [F]; split_ifs
    · exact le_rfl
    · positivity
  have hqm1 : 1 ≤ q * m := Nat.mul_pos hq hm
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (2 + ((q * m : ℕ) : ℝ)) := one_le_log_two_add (q * m) hqm1
  have hlog16 : Real.log 16 ≤ 4 := by
    have h1 : (16 : ℝ) ≤ Real.exp 4 := by
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2 : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he 4
      rw [← Real.exp_nat_mul] at h2
      norm_num at h2
      linarith
    calc Real.log 16 ≤ Real.log (Real.exp 4) := Real.log_le_log (by norm_num) h1
      _ = 4 := Real.log_exp 4
  -- Bound finite range sums of F by grouping r by d = Nat.gcd m r ∈ Nat.divisors m
  have hpartial : ∀ N : ℕ, ∑ r ∈ Finset.range N, F r ≤
      48 * (20 * C₁ + C₂) * ((Nat.divisors q).card : ℝ) * ((Nat.divisors m).card : ℝ) *
        (1 + Real.sqrt (m : ℝ) / (q : ℝ)) * (Real.log (2 + ((q * m : ℕ) : ℝ))) ^ 2 := by
    intro N
    set S := (Finset.range N).filter (· ≠ 0)
    have hS_eq : ∑ r ∈ Finset.range N, F r = ∑ r ∈ S, F r := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro r _
      by_cases hr : r = 0
      · simp [hr, F]
      · simp [hr]
    rw [hS_eq]
    have hmaps : ∀ r ∈ S, Nat.gcd m r ∈ Nat.divisors m := by
      intro r _
      exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left m r, by omega⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    -- Bound each fiber d ∈ Nat.divisors m
    have hfiber : ∀ d ∈ Nat.divisors m,
        ∑ r ∈ S.filter (fun r => Nat.gcd m r = d), F r ≤
          48 * (20 * C₁ + C₂) * ((Nat.divisors q).card : ℝ) *
            (Real.sqrt (m : ℝ) / (q : ℝ)) * (Real.log (2 + ((q * m : ℕ) : ℝ))) ^ 2 := by
      intro d hd
      have hdm : d ∣ m := (Nat.mem_divisors.mp hd).1
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdm hm
      set Y : ℝ := 4 * Real.pi * (m : ℝ) / ((d * q : ℕ) : ℝ)
      have hY_pos : 0 < Y := by
        dsimp [Y]
        have hdq : 1 ≤ d * q := Nat.mul_pos hd1 hq
        exact div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) (by positivity)) (by positivity)
      have hkern := tsum_kuznetsov_kernel_le Φ C₁ C₂ hC₁ hC₂ hsmall hlarge Y hY_pos
      set coeff : ℝ := ((Nat.divisors q).card : ℝ) * ((Nat.divisors d).card : ℝ) / Real.sqrt (q : ℝ)
      have hcoeff_nn : 0 ≤ coeff := by dsimp [coeff]; positivity
      let gk : ℕ → ℝ := fun k => if k = 0 then 0 else
        (((Nat.divisors k).card : ℝ) / Real.sqrt (k : ℝ)) * |Φ (Y / (k : ℝ))|
      have hgk_nn : ∀ k, 0 ≤ gk k := fun k => by dsimp [gk]; split_ifs <;> positivity
      have hterm_le : ∀ r ∈ S.filter (fun r => Nat.gcd m r = d), F r ≤ coeff * gk (r / d) := by
        intro r hr
        rcases Finset.mem_filter.mp hr with ⟨hrS, hgcd⟩
        have hr0 : r ≠ 0 := (Finset.mem_filter.mp hrS).2
        have hdr : d ∣ r := by rw [← hgcd]; exact Nat.gcd_dvd_right m r
        set k := r / d
        have hr_eq : d * k = r := Nat.mul_div_cancel' hdr
        have hk1 : 1 ≤ k := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) hdr) hd1
        have hk0 : k ≠ 0 := by omega
        have hrq1 : 1 ≤ r * q := Nat.mul_pos (Nat.pos_of_ne_zero hr0) hq
        have hw := hweil (r * q) m m hrq1
        have hgcd_rq : Nat.gcd (Nat.gcd m m) (r * q) = d := by
          rw [Nat.gcd_self]
          have hmg : Nat.gcd m (r * q) = Nat.gcd m r := by
            refine Nat.dvd_antisymm ?_ ?_
            · refine Nat.dvd_gcd (Nat.gcd_dvd_left m (r * q)) ?_
              have hcop1 : Nat.Coprime (Nat.gcd m (r * q)) q :=
                hcop.coprime_dvd_left (Nat.gcd_dvd_left m (r * q))
              exact hcop1.dvd_of_dvd_mul_right (Nat.gcd_dvd_right m (r * q))
            · exact Nat.dvd_gcd (Nat.gcd_dvd_left m r) (dvd_mul_of_dvd_left (Nat.gcd_dvd_right m r) q)
          rw [hmg, hgcd]
        rw [hgcd_rq] at hw
        have hdiv_le : ((Nat.divisors (r * q)).card : ℝ) ≤
            ((Nat.divisors q).card : ℝ) * ((Nat.divisors d).card : ℝ) * ((Nat.divisors k).card : ℝ) := by
          have h1 : (Nat.divisors (r * q)).card ≤ (Nat.divisors r).card * (Nat.divisors q).card :=
            divisors_mul_card_le r q
          have h2 : (Nat.divisors r).card ≤ (Nat.divisors d).card * (Nat.divisors k).card := by
            rw [← hr_eq]; exact divisors_mul_card_le d k
          have h3 : (Nat.divisors (r * q)).card ≤
              (Nat.divisors q).card * (Nat.divisors d).card * (Nat.divisors k).card := by
            calc (Nat.divisors (r * q)).card
                ≤ (Nat.divisors r).card * (Nat.divisors q).card := h1
              _ ≤ ((Nat.divisors d).card * (Nat.divisors k).card) * (Nat.divisors q).card :=
                  Nat.mul_le_mul_right _ h2
              _ = (Nat.divisors q).card * (Nat.divisors d).card * (Nat.divisors k).card := by ring
          exact_mod_cast h3
        have hrq_pos : (0 : ℝ) < ((r * q : ℕ) : ℝ) := by positivity
        have hsq_rq : Real.sqrt ((r * q : ℕ) : ℝ) =
            Real.sqrt (d : ℝ) * Real.sqrt (k : ℝ) * Real.sqrt (q : ℝ) := by
          rw [← hr_eq, Nat.cast_mul, Nat.cast_mul, Real.sqrt_mul (by positivity),
            Real.sqrt_mul (by positivity)]
        have hsq_cancel : Real.sqrt ((d : ℝ) * ((r * q : ℕ) : ℝ)) / ((r * q : ℕ) : ℝ) =
            1 / (Real.sqrt (k : ℝ) * Real.sqrt (q : ℝ)) := by
          rw [Real.sqrt_mul (by positivity)]
          have hsq1 : Real.sqrt ((r * q : ℕ) : ℝ) * Real.sqrt ((r * q : ℕ) : ℝ) = ((r * q : ℕ) : ℝ) :=
            Real.mul_self_sqrt (le_of_lt hrq_pos)
          have hrq_sne : Real.sqrt ((r * q : ℕ) : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hrq_pos)
          have h1 : Real.sqrt (d : ℝ) * Real.sqrt ((r * q : ℕ) : ℝ) / ((r * q : ℕ) : ℝ) =
              Real.sqrt (d : ℝ) / Real.sqrt ((r * q : ℕ) : ℝ) := by
            rw [div_eq_div_iff (ne_of_gt hrq_pos) hrq_sne, mul_assoc, hsq1]
          rw [h1, hsq_rq]
          have hd_ne : Real.sqrt (d : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
          have hk_ne : Real.sqrt (k : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
          have hq_ne : Real.sqrt (q : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
          field_simp
        have hkl_div : ‖kl m m (r * q)‖ / ((r * q : ℕ) : ℝ) ≤
            coeff * (((Nat.divisors k).card : ℝ) / Real.sqrt (k : ℝ)) := by
          calc ‖kl m m (r * q)‖ / ((r * q : ℕ) : ℝ)
              ≤ (((Nat.divisors (r * q)).card : ℝ) *
                  Real.sqrt ((d : ℝ) * ((r * q : ℕ) : ℝ))) / ((r * q : ℕ) : ℝ) :=
                div_le_div_of_nonneg_right hw (le_of_lt hrq_pos)
            _ = ((Nat.divisors (r * q)).card : ℝ) *
                  (Real.sqrt ((d : ℝ) * ((r * q : ℕ) : ℝ)) / ((r * q : ℕ) : ℝ)) := by ring
            _ = ((Nat.divisors (r * q)).card : ℝ) * (1 / (Real.sqrt (k : ℝ) * Real.sqrt (q : ℝ))) := by
                rw [hsq_cancel]
            _ ≤ (((Nat.divisors q).card : ℝ) * ((Nat.divisors d).card : ℝ) * ((Nat.divisors k).card : ℝ)) *
                  (1 / (Real.sqrt (k : ℝ) * Real.sqrt (q : ℝ))) :=
                mul_le_mul_of_nonneg_right hdiv_le (by positivity)
            _ = coeff * (((Nat.divisors k).card : ℝ) / Real.sqrt (k : ℝ)) := by
                dsimp [coeff]; ring
        have harg : 4 * Real.pi * (m : ℝ) / ((r * q : ℕ) : ℝ) = Y / (k : ℝ) := by
          dsimp [Y]
          rw [← hr_eq]
          push_cast
          ring
        dsimp [F, gk]
        simp only [hr0, hk0, ↓reduceIte]
        rw [harg]
        calc (‖kl m m (r * q)‖ / ((r * q : ℕ) : ℝ)) * |Φ (Y / (k : ℝ))|
            ≤ (coeff * (((Nat.divisors k).card : ℝ) / Real.sqrt (k : ℝ))) * |Φ (Y / (k : ℝ))| :=
              mul_le_mul_of_nonneg_right hkl_div (abs_nonneg _)
          _ = coeff * ((((Nat.divisors k).card : ℝ) / Real.sqrt (k : ℝ)) * |Φ (Y / (k : ℝ))|) := by ring
      have hinj : Set.InjOn (fun r => r / d) (S.filter (fun r => Nat.gcd m r = d)) := by
        intro r₁ hr₁ r₂ hr₂ heq
        have h1 : d ∣ r₁ := by
          rw [← (Finset.mem_filter.mp hr₁).2]; exact Nat.gcd_dvd_right m r₁
        have h2 : d ∣ r₂ := by
          rw [← (Finset.mem_filter.mp hr₂).2]; exact Nat.gcd_dvd_right m r₂
        dsimp only at heq
        rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
      have hsum_fiber : ∑ r ∈ S.filter (fun r => Nat.gcd m r = d), F r ≤
          coeff * ((20 * C₁ + C₂) * Real.sqrt Y * (1 + Real.log (max 1 Y))) := by
        calc ∑ r ∈ S.filter (fun r => Nat.gcd m r = d), F r
            ≤ ∑ r ∈ S.filter (fun r => Nat.gcd m r = d), coeff * gk (r / d) :=
              Finset.sum_le_sum hterm_le
          _ = coeff * ∑ r ∈ S.filter (fun r => Nat.gcd m r = d), gk (r / d) := by
              rw [Finset.mul_sum]
          _ = coeff * ∑ k ∈ (S.filter (fun r => Nat.gcd m r = d)).image (fun r => r / d), gk k := by
              rw [Finset.sum_image hinj]
          _ ≤ coeff * ∑' k, gk k :=
              mul_le_mul_of_nonneg_left (hkern.1.sum_le_tsum _ (fun k _ => hgk_nn k)) hcoeff_nn
          _ ≤ coeff * ((20 * C₁ + C₂) * Real.sqrt Y * (1 + Real.log (max 1 Y))) :=
              mul_le_mul_of_nonneg_left hkern.2 hcoeff_nn
      -- Simplify coeff * sqrt Y using tau(d) ≤ 2 sqrt d
      have hsqrtY : Real.sqrt Y ≤ 4 * Real.sqrt (m : ℝ) / (Real.sqrt (d : ℝ) * Real.sqrt (q : ℝ)) := by
        have h4pi : 4 * Real.pi ≤ 16 := by linarith [Real.pi_lt_four]
        have hY_le : Y ≤ 16 * (m : ℝ) / ((d * q : ℕ) : ℝ) := by
          dsimp [Y]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h4pi (by positivity)) (by positivity)
        calc Real.sqrt Y
            ≤ Real.sqrt (16 * (m : ℝ) / ((d * q : ℕ) : ℝ)) := Real.sqrt_le_sqrt hY_le
          _ = 4 * Real.sqrt (m : ℝ) / (Real.sqrt (d : ℝ) * Real.sqrt (q : ℝ)) := by
              rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
                show Real.sqrt 16 = 4 by norm_num, Nat.cast_mul, Real.sqrt_mul (by positivity)]
      have hcoeff_sqY : coeff * Real.sqrt Y ≤
          8 * ((Nat.divisors q).card : ℝ) * (Real.sqrt (m : ℝ) / (q : ℝ)) := by
        have htd := divisors_card_le_two_sqrt d hd1
        have hsqq : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) := Real.mul_self_sqrt (by positivity)
        have hsd_pos : (0 : ℝ) < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by positivity)
        have hsq_pos : (0 : ℝ) < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr (by positivity)
        calc coeff * Real.sqrt Y
            ≤ coeff * (4 * Real.sqrt (m : ℝ) / (Real.sqrt (d : ℝ) * Real.sqrt (q : ℝ))) :=
              mul_le_mul_of_nonneg_left hsqrtY hcoeff_nn
          _ = ((Nat.divisors q).card : ℝ) * (((Nat.divisors d).card : ℝ) / Real.sqrt (d : ℝ)) *
                (4 * Real.sqrt (m : ℝ) / (Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ))) := by
              dsimp [coeff]; ring
          _ ≤ ((Nat.divisors q).card : ℝ) * 2 * (4 * Real.sqrt (m : ℝ) / (q : ℝ)) := by
              rw [hsqq]
              have htd' : ((Nat.divisors d).card : ℝ) / Real.sqrt (d : ℝ) ≤ 2 := by
                rw [div_le_iff₀ hsd_pos]; linarith
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul_of_nonneg_left htd' (by positivity)
          _ = 8 * ((Nat.divisors q).card : ℝ) * (Real.sqrt (m : ℝ) / (q : ℝ)) := by ring
      have hlog_Y : 1 + Real.log (max 1 Y) ≤ 6 * (Real.log (2 + ((q * m : ℕ) : ℝ))) ^ 2 := by
        have hmax_le : max 1 Y ≤ 16 * (2 + ((q * m : ℕ) : ℝ)) := by
          refine max_le (by linarith [show (0 : ℝ) ≤ ((q * m : ℕ) : ℝ) by positivity]) ?_
          have h4pi : 4 * Real.pi ≤ 16 := by linarith [Real.pi_lt_four]
          have hdq1 : (1 : ℝ) ≤ ((d * q : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hd1 hq
          have hm_le : (m : ℝ) ≤ ((q * m : ℕ) : ℝ) := by
            have : m ≤ q * m := by
              calc m = 1 * m := (one_mul _).symm
                _ ≤ q * m := Nat.mul_le_mul_right m hq
            exact_mod_cast this
          dsimp [Y]
          calc 4 * Real.pi * (m : ℝ) / ((d * q : ℕ) : ℝ)
              ≤ 4 * Real.pi * (m : ℝ) := div_le_self (by positivity) hdq1
            _ ≤ 16 * (2 + ((q * m : ℕ) : ℝ)) := by nlinarith
        have hlog_max : Real.log (max 1 Y) ≤ 4 + Real.log (2 + ((q * m : ℕ) : ℝ)) := by
          calc Real.log (max 1 Y) ≤ Real.log (16 * (2 + ((q * m : ℕ) : ℝ))) :=
                Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 Y)) hmax_le
            _ = Real.log 16 + Real.log (2 + ((q * m : ℕ) : ℝ)) :=
                Real.log_mul (by norm_num) (by positivity)
            _ ≤ 4 + Real.log (2 + ((q * m : ℕ) : ℝ)) := by linarith
        nlinarith
      have hlogY_nn : 0 ≤ 1 + Real.log (max 1 Y) := by linarith [Real.log_nonneg (le_max_left 1 Y)]
      calc ∑ r ∈ S.filter (fun r => Nat.gcd m r = d), F r
          ≤ (20 * C₁ + C₂) * (coeff * Real.sqrt Y) * (1 + Real.log (max 1 Y)) := by linarith [hsum_fiber]
        _ ≤ (20 * C₁ + C₂) * (8 * ((Nat.divisors q).card : ℝ) * (Real.sqrt (m : ℝ) / (q : ℝ))) *
              (6 * (Real.log (2 + ((q * m : ℕ) : ℝ))) ^ 2) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hcoeff_sqY (by positivity)) hlog_Y hlogY_nn (by positivity)
        _ = 48 * (20 * C₁ + C₂) * ((Nat.divisors q).card : ℝ) *
              (Real.sqrt (m : ℝ) / (q : ℝ)) * (Real.log (2 + ((q * m : ℕ) : ℝ))) ^ 2 := by ring
    calc ∑ d ∈ Nat.divisors m, ∑ r ∈ S.filter (fun r => Nat.gcd m r = d), F r
        ≤ ∑ _d ∈ Nat.divisors m,
            (48 * (20 * C₁ + C₂) * ((Nat.divisors q).card : ℝ) *
              (Real.sqrt (m : ℝ) / (q : ℝ)) * (Real.log (2 + ((q * m : ℕ) : ℝ))) ^ 2) :=
          Finset.sum_le_sum hfiber
      _ = ((Nat.divisors m).card : ℝ) *
            (48 * (20 * C₁ + C₂) * ((Nat.divisors q).card : ℝ) *
              (Real.sqrt (m : ℝ) / (q : ℝ)) * (Real.log (2 + ((q * m : ℕ) : ℝ))) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 48 * (20 * C₁ + C₂) * ((Nat.divisors q).card : ℝ) * ((Nat.divisors m).card : ℝ) *
            (1 + Real.sqrt (m : ℝ) / (q : ℝ)) * (Real.log (2 + ((q * m : ℕ) : ℝ))) ^ 2 := by
          have h1 : Real.sqrt (m : ℝ) / (q : ℝ) ≤ 1 + Real.sqrt (m : ℝ) / (q : ℝ) := by linarith
          have hpre_nn : 0 ≤ 48 * (20 * C₁ + C₂) * ((Nat.divisors q).card : ℝ) *
              ((Nat.divisors m).card : ℝ) * (Real.log (2 + ((q * m : ℕ) : ℝ))) ^ 2 := by positivity
          calc ((Nat.divisors m).card : ℝ) *
                (48 * (20 * C₁ + C₂) * ((Nat.divisors q).card : ℝ) *
                  (Real.sqrt (m : ℝ) / (q : ℝ)) * (Real.log (2 + ((q * m : ℕ) : ℝ))) ^ 2)
              = (48 * (20 * C₁ + C₂) * ((Nat.divisors q).card : ℝ) *
                  ((Nat.divisors m).card : ℝ) * (Real.log (2 + ((q * m : ℕ) : ℝ))) ^ 2) *
                  (Real.sqrt (m : ℝ) / (q : ℝ)) := by ring
            _ ≤ (48 * (20 * C₁ + C₂) * ((Nat.divisors q).card : ℝ) *
                  ((Nat.divisors m).card : ℝ) * (Real.log (2 + ((q * m : ℕ) : ℝ))) ^ 2) *
                  (1 + Real.sqrt (m : ℝ) / (q : ℝ)) :=
                mul_le_mul_of_nonneg_left h1 hpre_nn
            _ = 48 * (20 * C₁ + C₂) * ((Nat.divisors q).card : ℝ) * ((Nat.divisors m).card : ℝ) *
                  (1 + Real.sqrt (m : ℝ) / (q : ℝ)) * (Real.log (2 + ((q * m : ℕ) : ℝ))) ^ 2 := by ring
  exact Real.tsum_le_of_sum_range_le hF_nn hpartial

end Conjectures.SieveParity.KuznetsovGeometricSecondMoment_aux

theorem Conjectures.SieveParity.KuznetsovGeometricSecondMoment :
    ∀ (Φ : ℝ → ℝ) (C₁ C₂ : ℝ), 0 < C₁ → 0 < C₂ → (∀ y : ℝ, 0 < y → y ≤ 1 → |Φ y| ≤ C₁ * y ^ 2) → (∀ y : ℝ, 1 ≤ y → |Φ y| ≤ C₂ * y ^ (-(1 / 2 : ℝ))) → ∃ C : ℝ, 0 < C ∧ ∀ (q m : ℕ), 1 ≤ q → 1 ≤ m → Nat.Coprime m q → let kl (a b q : ℕ) : ℂ := if hq : q = 0 then 0 else let _ : NeZero q := ⟨hq⟩; ∑ x : (ZMod q)ˣ, Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) * (((a * (x : ZMod q).val + b * ((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℂ) / (q : ℂ))); ∑' r : ℕ, (if r = 0 then (0 : ℝ) else (‖kl m m (r * q)‖ / ((r * q : ℕ) : ℝ)) * |Φ (4 * Real.pi * (m : ℝ) / ((r * q : ℕ) : ℝ))|) ≤ C * ((Nat.divisors q).card : ℝ) * ((Nat.divisors m).card : ℝ) * (1 + Real.sqrt (m : ℝ) / (q : ℝ)) * (Real.log (2 + ((q * m : ℕ) : ℝ))) ^ 2 :=
  Conjectures.SieveParity.KuznetsovGeometricSecondMoment_aux.kuznetsov_from_general_weil Conjectures.SieveParity.KloostermanGeneralWeilBound
