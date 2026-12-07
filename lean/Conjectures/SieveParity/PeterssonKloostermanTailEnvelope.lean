import Mathlib
import Conjectures.SieveParity.KloostermanGeneralWeilBound

namespace Conjectures.SieveParity.PeterssonKloostermanTailEnvelope_aux

open scoped BigOperators

private lemma card_divisors_mul_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (((a * b).divisors).card : ℝ) ≤ ((a.divisors).card : ℝ) * ((b.divisors).card : ℝ) := by
  let f : ℕ → ℕ × ℕ := fun d => (Nat.gcd d a, d / Nat.gcd d a)
  have hmaps : Set.MapsTo f ((a * b).divisors : Set ℕ) ((a.divisors ×ˢ b.divisors : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro d hd
    simp only [Finset.mem_coe, Nat.mem_divisors] at hd
    rcases hd with ⟨hd_ab, hab_ne⟩
    have hd_pos : 0 < d := Nat.pos_of_ne_zero (fun h0 => by
      rw [h0, zero_dvd_iff] at hd_ab
      exact hab_ne hd_ab)
    set g := Nat.gcd d a
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left a hd_pos
    have hg_dvd_d : g ∣ d := Nat.gcd_dvd_left d a
    have hg_dvd_a : g ∣ a := Nat.gcd_dvd_right d a
    have hcop : Nat.Coprime (d / g) (a / g) := Nat.coprime_div_gcd_div_gcd hg_pos
    have hd_eq : g * (d / g) = d := Nat.mul_div_cancel' hg_dvd_d
    have ha_eq : g * (a / g) = a := Nat.mul_div_cancel' hg_dvd_a
    have hmul_dvd : g * (d / g) ∣ g * ((a / g) * b) := by
      rw [hd_eq, ← mul_assoc, ha_eq]
      exact hd_ab
    have hdiv_dvd : d / g ∣ (a / g) * b := Nat.dvd_of_mul_dvd_mul_left hg_pos hmul_dvd
    have hdiv_b : d / g ∣ b := hcop.dvd_of_dvd_mul_left hdiv_dvd
    simp only [f, Finset.mem_coe, Finset.mem_product, Nat.mem_divisors]
    exact ⟨⟨hg_dvd_a, by omega⟩, ⟨hdiv_b, by omega⟩⟩
  have hinj : Set.InjOn f ((a * b).divisors : Set ℕ) := by
    intro d1 _ d2 _ heq
    simp only [f, Prod.mk.injEq] at heq
    have h1 : Nat.gcd d1 a * (d1 / Nat.gcd d1 a) = d1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left d1 a)
    have h2 : Nat.gcd d2 a * (d2 / Nat.gcd d2 a) = d2 := Nat.mul_div_cancel' (Nat.gcd_dvd_left d2 a)
    calc
      d1 = Nat.gcd d1 a * (d1 / Nat.gcd d1 a) := h1.symm
      _ = Nat.gcd d2 a * (d2 / Nat.gcd d2 a) := congrArg₂ (· * ·) heq.1 heq.2
      _ = d2 := h2
  have hcard : ((a * b).divisors).card ≤ (a.divisors ×ˢ b.divisors).card :=
    Finset.card_le_card_of_injOn f hmaps hinj
  rw [Finset.card_product] at hcard
  exact_mod_cast hcard

private lemma sum_Icc_divisors_mul_le (N : ℕ) (w : ℕ → ℝ) (hw : ∀ r, 0 ≤ w r) :
    ∑ r ∈ Finset.Icc 1 N, (((r.divisors).card : ℝ) * w r) ≤
      ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N, w (a * b) := by
  classical
  let S : Finset (Σ _r : ℕ, ℕ) := (Finset.Icc 1 N).sigma (fun r => r.divisors)
  let Φ : (Σ _r : ℕ, ℕ) → ℕ × ℕ := fun x => (x.2, x.1 / x.2)
  have hLHS : ∑ r ∈ Finset.Icc 1 N, (((r.divisors).card : ℝ) * w r) = ∑ x ∈ S, w x.1 := by
    dsimp only [S]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [Finset.sum_const, nsmul_eq_mul]
  have hinj : Set.InjOn Φ (S : Set (Σ _r : ℕ, ℕ)) := by
    intro x hx y hy heq
    simp only [S, Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisors] at hx hy
    rcases x with ⟨r1, a1⟩
    rcases y with ⟨r2, a2⟩
    simp only [Φ, Prod.mk.injEq] at heq
    rcases heq with ⟨ha, hdiv⟩
    have hx1 : a1 * (r1 / a1) = r1 := Nat.mul_div_cancel' hx.2.1
    have hy1 : a2 * (r2 / a2) = r2 := Nat.mul_div_cancel' hy.2.1
    have hr : r1 = r2 := by
      calc
        r1 = a1 * (r1 / a1) := hx1.symm
        _ = a2 * (r2 / a2) := congrArg₂ (· * ·) ha hdiv
        _ = r2 := hy1
    subst hr
    subst ha
    rfl
  have hsub : S.image Φ ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
    simp only [S, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hx
    rcases hx with ⟨⟨hr1, hrN⟩, ⟨ha_dvd, _hr_ne⟩⟩
    have ha_pos : 0 < x.2 := Nat.pos_of_dvd_of_pos ha_dvd hr1
    have ha_le : x.2 ≤ x.1 := Nat.le_of_dvd hr1 ha_dvd
    have hmul : x.2 * (x.1 / x.2) = x.1 := Nat.mul_div_cancel' ha_dvd
    have hb_pos : 0 < x.1 / x.2 := Nat.pos_of_ne_zero fun hb0 => by
      rw [hb0, mul_zero] at hmul
      omega
    have hb_le : x.1 / x.2 ≤ x.1 := Nat.div_le_self x.1 x.2
    simp only [Φ, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨ha_pos, ha_le.trans hrN⟩, ⟨hb_pos, hb_le.trans hrN⟩⟩
  have himg : ∑ x ∈ S, w x.1 = ∑ p ∈ S.image Φ, w (p.1 * p.2) := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [S, Finset.mem_sigma, Nat.mem_divisors] at hx
    simp only [Φ]
    rw [Nat.mul_div_cancel' hx.2.1]
  rw [hLHS, himg, ← Finset.sum_product']
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hw (p.1 * p.2))

private lemma sum_inv_sqrt_Icc_le (M : ℕ) :
    ∑ b ∈ Finset.Icc 1 M, (1 : ℝ) / Real.sqrt (b : ℝ) ≤ 2 * Real.sqrt (M : ℝ) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hs_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hm1_pos
    have hstep : (1 : ℝ) / Real.sqrt ((m + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((m + 1 : ℕ) : ℝ) - 2 * Real.sqrt (m : ℝ) := by
      rw [div_le_iff₀ hs_pos]
      have hsq1 : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg m)
      have hsq2 : Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by
        simpa [Nat.cast_add, Nat.cast_one] using Real.mul_self_sqrt hm1_pos.le
      have hprod_sq : (2 * (Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ))) ^ 2 ≤ (2 * (m : ℝ) + 1) ^ 2 := by
        calc
          (2 * (Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ))) ^ 2
            = 4 * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) * (Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) := by ring
          _ = 4 * (m : ℝ) * ((m : ℝ) + 1) := by rw [hsq1, hsq2]
          _ ≤ (2 * (m : ℝ) + 1) ^ 2 := by nlinarith
      have hprod_le : 2 * (Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) ≤ 2 * (m : ℝ) + 1 := by
        nlinarith [sq_nonneg (2 * (m : ℝ) + 1 - 2 * (Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ))),
          Real.sqrt_nonneg (m : ℝ), hs_pos.le, Nat.cast_nonneg (α := ℝ) m]
      nlinarith only [hsq2, hprod_le]
    linarith

private lemma term_five_halves_step {b : ℕ} (hb : 2 ≤ b) :
    (1 : ℝ) / ((b : ℝ) ^ 2 * Real.sqrt (b : ℝ)) ≤
      2 / (((b - 1 : ℕ) : ℝ) * Real.sqrt ((b - 1 : ℕ) : ℝ)) -
        2 / ((b : ℝ) * Real.sqrt (b : ℝ)) := by
  set x : ℝ := Real.sqrt ((b - 1 : ℕ) : ℝ)
  set y : ℝ := Real.sqrt (b : ℝ)
  have hx_pos : 0 < x := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < b - 1 by omega))
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < b by omega))
  have hx_sq : x ^ 2 = ((b - 1 : ℕ) : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hy_sq : y ^ 2 = (b : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hdiff : y ^ 2 - x ^ 2 = 1 := by
    rw [hy_sq, hx_sq, Nat.cast_sub (by omega : 1 ≤ b)]
    ring
  have hx_le_y : x ≤ y := Real.sqrt_le_sqrt (by exact_mod_cast (show b - 1 ≤ b by omega))
  have hdenom1 : ((b - 1 : ℕ) : ℝ) * Real.sqrt ((b - 1 : ℕ) : ℝ) = x ^ 3 := by
    calc ((b - 1 : ℕ) : ℝ) * x = x ^ 2 * x := by rw [hx_sq]
    _ = x ^ 3 := by ring
  have hdenom2 : (b : ℝ) * Real.sqrt (b : ℝ) = y ^ 3 := by
    calc (b : ℝ) * y = y ^ 2 * y := by rw [hy_sq]
    _ = y ^ 3 := by ring
  have hdenom3 : (b : ℝ) ^ 2 * Real.sqrt (b : ℝ) = y ^ 5 := by
    calc (b : ℝ) ^ 2 * y = (y ^ 2) ^ 2 * y := by rw [hy_sq]
    _ = y ^ 5 := by ring
  rw [hdenom1, hdenom2, hdenom3]
  have hxy_pos : 0 < x ^ 3 * y ^ 5 := by positivity
  rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  have hpoly : (x + y) * (2 * y ^ 3 - x ^ 3 * 2) = 2 * (y ^ 2 - x ^ 2) * (y ^ 2 + x * y + x ^ 2) := by ring
  rw [hdiff] at hpoly
  have hcore : x ^ 3 ≤ (2 * y ^ 3 - x ^ 3 * 2) * y ^ 2 := by
    have hpos_sum : 0 < x + y := by positivity
    have hmul_le : (x + y) * x ^ 3 ≤ (x + y) * ((2 * y ^ 3 - x ^ 3 * 2) * y ^ 2) := by
      have hid1 : (x + y) * x ^ 3 = x ^ 4 + x ^ 3 * y := by ring
      have hid2 : (x + y) * ((2 * y ^ 3 - x ^ 3 * 2) * y ^ 2) =
          2 * y ^ 4 + 2 * x * y ^ 3 + 2 * x ^ 2 * y ^ 2 := by
        calc
          (x + y) * ((2 * y ^ 3 - x ^ 3 * 2) * y ^ 2)
            = ((x + y) * (2 * y ^ 3 - x ^ 3 * 2)) * y ^ 2 := by ring
          _ = (2 * 1 * (y ^ 2 + x * y + x ^ 2)) * y ^ 2 := by rw [hpoly]
          _ = 2 * y ^ 4 + 2 * x * y ^ 3 + 2 * x ^ 2 * y ^ 2 := by ring
      rw [hid1, hid2]
      have hx4 : x ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ hx_pos.le hx_le_y 4
      have hx3y : x ^ 3 * y ≤ y ^ 4 := by
        calc
          x ^ 3 * y ≤ y ^ 3 * y := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx_pos.le hx_le_y 3) hy_pos.le
          _ = y ^ 4 := by ring
      have hxy3 : 0 ≤ x * y ^ 3 := by positivity
      have hx2y2 : 0 ≤ x ^ 2 * y ^ 2 := by positivity
      linarith
    exact le_of_mul_le_mul_left hmul_le hpos_sum
  have hy3_pos : 0 < y ^ 3 := by positivity
  calc
    1 * (x ^ 3 * y ^ 3) = x ^ 3 * y ^ 3 := by ring
    _ ≤ ((2 * y ^ 3 - x ^ 3 * 2) * y ^ 2) * y ^ 3 := mul_le_mul_of_nonneg_right hcore hy3_pos.le
    _ = (2 * y ^ 3 - x ^ 3 * 2) * y ^ 5 := by ring

private lemma sum_five_halves_Icc_sub {K N : ℕ} (hK : 1 ≤ K) (hKN : K ≤ N) :
    ∑ b ∈ Finset.Icc (K + 1) N, (1 : ℝ) / ((b : ℝ) ^ 2 * Real.sqrt (b : ℝ)) ≤
      2 / ((K : ℝ) * Real.sqrt (K : ℝ)) - 2 / ((N : ℝ) * Real.sqrt (N : ℝ)) := by
  induction N with
  | zero => omega
  | succ m ih =>
    by_cases hKm : K ≤ m
    · rw [Finset.sum_Icc_succ_top (by omega : K + 1 ≤ m + 1)]
      have hstep := term_five_halves_step (b := m + 1) (by omega)
      have hih := ih hKm
      have hsub : (m + 1 - 1 : ℕ) = m := by omega
      rw [hsub] at hstep
      linarith
    · have hmK : K = m + 1 := by omega
      subst hmK
      simp

private lemma sum_five_halves_tail_nat {K : ℕ} (hK : 1 ≤ K) (N : ℕ) :
    ∑ b ∈ Finset.Icc (K + 1) N, (1 : ℝ) / ((b : ℝ) ^ 2 * Real.sqrt (b : ℝ)) ≤
      2 / ((K : ℝ) * Real.sqrt (K : ℝ)) := by
  by_cases hKN : K ≤ N
  · have h := sum_five_halves_Icc_sub hK hKN
    have hpos : 0 ≤ 2 / ((N : ℝ) * Real.sqrt (N : ℝ)) := by positivity
    linarith
  · have hemp : Finset.Icc (K + 1) N = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity

private lemma sum_five_halves_all (N : ℕ) :
    ∑ b ∈ Finset.Icc 1 N, (1 : ℝ) / ((b : ℝ) ^ 2 * Real.sqrt (b : ℝ)) ≤ 3 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext b
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have htail := sum_five_halves_tail_nat (K := 1) (le_refl 1) N
    norm_num at htail ⊢
    linarith

private lemma sum_five_halves_gt_real {u : ℝ} (hu : 1 ≤ u) (N : ℕ) :
    ∑ b ∈ (Finset.Icc 1 N).filter (fun b : ℕ => u < (b : ℝ)),
        (1 : ℝ) / ((b : ℝ) ^ 2 * Real.sqrt (b : ℝ)) ≤
      8 / (u * Real.sqrt u) := by
  set K : ℕ := ⌊u⌋₊
  have hK1 : 1 ≤ K := Nat.le_floor (by exact_mod_cast hu)
  have hu_lt : u < (K : ℝ) + 1 := Nat.lt_floor_add_one u
  have hu_le_2K : u ≤ 2 * (K : ℝ) := by
    have hK_real : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    linarith
  have hsub : (Finset.Icc 1 N).filter (fun b : ℕ => u < (b : ℝ)) ⊆ Finset.Icc (K + 1) N := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_Icc] at hb ⊢
    refine ⟨?_, hb.1.2⟩
    by_contra hle
    have hbK : b ≤ K := by omega
    have hcast : (b : ℝ) ≤ (K : ℝ) := by exact_mod_cast hbK
    have hK_le_u : (K : ℝ) ≤ u := Nat.floor_le (by linarith)
    linarith
  have hle1 : ∑ b ∈ (Finset.Icc 1 N).filter (fun b : ℕ => u < (b : ℝ)),
        (1 : ℝ) / ((b : ℝ) ^ 2 * Real.sqrt (b : ℝ)) ≤
      ∑ b ∈ Finset.Icc (K + 1) N, (1 : ℝ) / ((b : ℝ) ^ 2 * Real.sqrt (b : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun b _ _ => by positivity)
  have hle2 := sum_five_halves_tail_nat hK1 N
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hsK_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hK_pos
  have hsu_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr (by linarith)
  have hsu_le : Real.sqrt u ≤ 2 * Real.sqrt (K : ℝ) := by
    have h1 : Real.sqrt u ≤ Real.sqrt (2 * (K : ℝ)) := Real.sqrt_le_sqrt hu_le_2K
    have h2 : Real.sqrt (2 * (K : ℝ)) ≤ Real.sqrt (4 * (K : ℝ)) :=
      Real.sqrt_le_sqrt (by linarith)
    have h3 : Real.sqrt (4 * (K : ℝ)) = 2 * Real.sqrt (K : ℝ) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    linarith
  have hprod_le : u * Real.sqrt u ≤ 4 * ((K : ℝ) * Real.sqrt (K : ℝ)) := by
    have hm := mul_le_mul hu_le_2K hsu_le hsu_pos.le (by positivity)
    linarith
  have hdiv_le : 2 / ((K : ℝ) * Real.sqrt (K : ℝ)) ≤ 8 / (u * Real.sqrt u) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  linarith

private lemma inner_sum_bound_ge_one {u : ℝ} (hu : 1 ≤ u) (N : ℕ) :
    ∑ b ∈ Finset.Icc 1 N, ((1 : ℝ) / Real.sqrt (b : ℝ)) * min (1 : ℝ) ((u / (b : ℝ)) ^ 2) ≤
      10 * Real.sqrt u := by
  classical
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun b : ℕ => (b : ℝ) ≤ u)
    (fun b : ℕ => ((1 : ℝ) / Real.sqrt (b : ℝ)) * min (1 : ℝ) ((u / (b : ℝ)) ^ 2))).symm
  rw [hsplit]
  set K : ℕ := ⌊u⌋₊
  have hsub_lo : (Finset.Icc 1 N).filter (fun b : ℕ => (b : ℝ) ≤ u) ⊆ Finset.Icc 1 K := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_Icc] at hb ⊢
    exact ⟨hb.1.1, Nat.le_floor hb.2⟩
  have hlo : ∑ b ∈ (Finset.Icc 1 N).filter (fun b : ℕ => (b : ℝ) ≤ u),
        ((1 : ℝ) / Real.sqrt (b : ℝ)) * min (1 : ℝ) ((u / (b : ℝ)) ^ 2) ≤
      2 * Real.sqrt u := by
    calc
      ∑ b ∈ (Finset.Icc 1 N).filter (fun b : ℕ => (b : ℝ) ≤ u),
          ((1 : ℝ) / Real.sqrt (b : ℝ)) * min (1 : ℝ) ((u / (b : ℝ)) ^ 2)
        ≤ ∑ b ∈ (Finset.Icc 1 N).filter (fun b : ℕ => (b : ℝ) ≤ u), (1 : ℝ) / Real.sqrt (b : ℝ) := by
          refine Finset.sum_le_sum fun b _ => ?_
          exact mul_le_of_le_one_right (by positivity) (min_le_left _ _)
      _ ≤ ∑ b ∈ Finset.Icc 1 K, (1 : ℝ) / Real.sqrt (b : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_lo (fun b _ _ => by positivity)
      _ ≤ 2 * Real.sqrt (K : ℝ) := sum_inv_sqrt_Icc_le K
      _ ≤ 2 * Real.sqrt u := by
          gcongr
          exact Nat.floor_le (by linarith)
  have hfilt_eq : (Finset.Icc 1 N).filter (fun b : ℕ => ¬(b : ℝ) ≤ u) =
      (Finset.Icc 1 N).filter (fun b : ℕ => u < (b : ℝ)) := by
    ext b; simp [not_le]
  have hhi : ∑ b ∈ (Finset.Icc 1 N).filter (fun b : ℕ => ¬(b : ℝ) ≤ u),
        ((1 : ℝ) / Real.sqrt (b : ℝ)) * min (1 : ℝ) ((u / (b : ℝ)) ^ 2) ≤
      8 * Real.sqrt u := by
    rw [hfilt_eq]
    calc
      ∑ b ∈ (Finset.Icc 1 N).filter (fun b : ℕ => u < (b : ℝ)),
          ((1 : ℝ) / Real.sqrt (b : ℝ)) * min (1 : ℝ) ((u / (b : ℝ)) ^ 2)
        ≤ ∑ b ∈ (Finset.Icc 1 N).filter (fun b : ℕ => u < (b : ℝ)),
            u ^ 2 * ((1 : ℝ) / ((b : ℝ) ^ 2 * Real.sqrt (b : ℝ))) := by
          refine Finset.sum_le_sum fun b hb => ?_
          have hmin : min (1 : ℝ) ((u / (b : ℝ)) ^ 2) ≤ (u / (b : ℝ)) ^ 2 := min_le_right _ _
          have h1 := mul_le_mul_of_nonneg_left hmin (show 0 ≤ (1 : ℝ) / Real.sqrt (b : ℝ) by positivity)
          have heq : ((1 : ℝ) / Real.sqrt (b : ℝ)) * ((u / (b : ℝ)) ^ 2) =
              u ^ 2 * ((1 : ℝ) / ((b : ℝ) ^ 2 * Real.sqrt (b : ℝ))) := by ring
          linarith
      _ = u ^ 2 * ∑ b ∈ (Finset.Icc 1 N).filter (fun b : ℕ => u < (b : ℝ)),
            (1 : ℝ) / ((b : ℝ) ^ 2 * Real.sqrt (b : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ ≤ u ^ 2 * (8 / (u * Real.sqrt u)) :=
          mul_le_mul_of_nonneg_left (sum_five_halves_gt_real hu N) (sq_nonneg u)
      _ = 8 * Real.sqrt u := by
          have hu_pos : 0 < u := by linarith
          have hsu_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
          have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu_pos.le
          field_simp [hu_pos.ne', hsu_pos.ne']
          rw [hsq]
  linarith

private lemma inner_sum_bound_lt_one (u : ℝ) (N : ℕ) :
    ∑ b ∈ Finset.Icc 1 N, ((1 : ℝ) / Real.sqrt (b : ℝ)) * min (1 : ℝ) ((u / (b : ℝ)) ^ 2) ≤
      3 * u ^ 2 := by
  calc
    ∑ b ∈ Finset.Icc 1 N, ((1 : ℝ) / Real.sqrt (b : ℝ)) * min (1 : ℝ) ((u / (b : ℝ)) ^ 2)
      ≤ ∑ b ∈ Finset.Icc 1 N, u ^ 2 * ((1 : ℝ) / ((b : ℝ) ^ 2 * Real.sqrt (b : ℝ))) := by
        refine Finset.sum_le_sum fun b _ => ?_
        have hmin : min (1 : ℝ) ((u / (b : ℝ)) ^ 2) ≤ (u / (b : ℝ)) ^ 2 := min_le_right _ _
        have h1 := mul_le_mul_of_nonneg_left hmin (show 0 ≤ (1 : ℝ) / Real.sqrt (b : ℝ) by positivity)
        have heq : ((1 : ℝ) / Real.sqrt (b : ℝ)) * ((u / (b : ℝ)) ^ 2) =
            u ^ 2 * ((1 : ℝ) / ((b : ℝ) ^ 2 * Real.sqrt (b : ℝ))) := by ring
        linarith
    _ = u ^ 2 * ∑ b ∈ Finset.Icc 1 N, (1 : ℝ) / ((b : ℝ) ^ 2 * Real.sqrt (b : ℝ)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ u ^ 2 * 3 := mul_le_mul_of_nonneg_left (sum_five_halves_all N) (sq_nonneg u)
    _ = 3 * u ^ 2 := by ring

private lemma harmonic_Icc_le {K : ℕ} (hK : 1 ≤ K) :
    ∑ a ∈ Finset.Icc 1 K, (1 : ℝ) / (a : ℝ) ≤ 1 + Real.log (K : ℝ) := by
  induction K with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      have hih := ih hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
      rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at hlog
      have hdiff : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
        simp only [Nat.cast_add, Nat.cast_one]
        field_simp [hm1_pos.ne']
        ring
      linarith

private lemma divisor_envelope_partial_sum {Y : ℝ} (hY : 0 < Y) (N : ℕ) :
    ∑ r ∈ Finset.Icc 1 N,
        (((r.divisors).card : ℝ) / Real.sqrt (r : ℝ)) * min (1 : ℝ) ((Y / (r : ℝ)) ^ 2) ≤
      (if 1 ≤ Y then (34 + 10 * Real.log Y) * Real.sqrt Y else 9 * Real.sqrt Y) := by
  classical
  let w : ℕ → ℝ := fun r => ((1 : ℝ) / Real.sqrt (r : ℝ)) * min (1 : ℝ) ((Y / (r : ℝ)) ^ 2)
  have hw_nn : ∀ r, 0 ≤ w r := fun r => mul_nonneg (by positivity) (le_min zero_le_one (sq_nonneg _))
  have h1 : ∑ r ∈ Finset.Icc 1 N,
        (((r.divisors).card : ℝ) / Real.sqrt (r : ℝ)) * min (1 : ℝ) ((Y / (r : ℝ)) ^ 2) =
      ∑ r ∈ Finset.Icc 1 N, ((r.divisors).card : ℝ) * w r := by
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [w]
    ring
  rw [h1]
  have h2 := sum_Icc_divisors_mul_le N w hw_nn
  have hfact : ∀ a b : ℕ, w (a * b) =
      ((1 : ℝ) / Real.sqrt (a : ℝ)) *
        (((1 : ℝ) / Real.sqrt (b : ℝ)) * min (1 : ℝ) (((Y / (a : ℝ)) / (b : ℝ)) ^ 2)) := by
    intro a b
    dsimp only [w]
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg a), div_div]
    ring
  have h3 : ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N, w (a * b) =
      ∑ a ∈ Finset.Icc 1 N, ((1 : ℝ) / Real.sqrt (a : ℝ)) *
        ∑ b ∈ Finset.Icc 1 N, ((1 : ℝ) / Real.sqrt (b : ℝ)) * min (1 : ℝ) (((Y / (a : ℝ)) / (b : ℝ)) ^ 2) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => hfact a b
  split_ifs with hY1
  · have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun a : ℕ => (a : ℝ) ≤ Y)
      (fun a : ℕ => ((1 : ℝ) / Real.sqrt (a : ℝ)) *
        ∑ b ∈ Finset.Icc 1 N, ((1 : ℝ) / Real.sqrt (b : ℝ)) * min (1 : ℝ) (((Y / (a : ℝ)) / (b : ℝ)) ^ 2))).symm
    set K : ℕ := ⌊Y⌋₊
    have hK1 : 1 ≤ K := Nat.le_floor (by exact_mod_cast hY1)
    have hsub_lo : (Finset.Icc 1 N).filter (fun a : ℕ => (a : ℝ) ≤ Y) ⊆ Finset.Icc 1 K := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_Icc] at ha ⊢
      exact ⟨ha.1.1, Nat.le_floor ha.2⟩
    have hlo : ∑ a ∈ (Finset.Icc 1 N).filter (fun a : ℕ => (a : ℝ) ≤ Y),
          ((1 : ℝ) / Real.sqrt (a : ℝ)) *
            ∑ b ∈ Finset.Icc 1 N, ((1 : ℝ) / Real.sqrt (b : ℝ)) * min (1 : ℝ) (((Y / (a : ℝ)) / (b : ℝ)) ^ 2) ≤
        (10 + 10 * Real.log Y) * Real.sqrt Y := by
      calc
        ∑ a ∈ (Finset.Icc 1 N).filter (fun a : ℕ => (a : ℝ) ≤ Y),
            ((1 : ℝ) / Real.sqrt (a : ℝ)) *
              ∑ b ∈ Finset.Icc 1 N, ((1 : ℝ) / Real.sqrt (b : ℝ)) * min (1 : ℝ) (((Y / (a : ℝ)) / (b : ℝ)) ^ 2)
          ≤ ∑ a ∈ (Finset.Icc 1 N).filter (fun a : ℕ => (a : ℝ) ≤ Y),
              (10 * Real.sqrt Y) * ((1 : ℝ) / (a : ℝ)) := by
            refine Finset.sum_le_sum fun a ha => ?_
            simp only [Finset.mem_filter, Finset.mem_Icc] at ha
            have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha.1.1
            have hsa_pos : 0 < Real.sqrt (a : ℝ) := Real.sqrt_pos.mpr ha_pos
            have hu1 : 1 ≤ Y / (a : ℝ) := (one_le_div ha_pos).mpr ha.2
            have hin := inner_sum_bound_ge_one hu1 N
            have hmul := mul_le_mul_of_nonneg_left hin (show 0 ≤ (1 : ℝ) / Real.sqrt (a : ℝ) by positivity)
            have heq : ((1 : ℝ) / Real.sqrt (a : ℝ)) * (10 * Real.sqrt (Y / (a : ℝ))) =
                (10 * Real.sqrt Y) * ((1 : ℝ) / (a : ℝ)) := by
              rw [Real.sqrt_div hY.le]
              have hsq : Real.sqrt (a : ℝ) ^ 2 = (a : ℝ) := Real.sq_sqrt ha_pos.le
              field_simp [ha_pos.ne', hsa_pos.ne']
              rw [hsq]
            linarith
        _ ≤ ∑ a ∈ Finset.Icc 1 K, (10 * Real.sqrt Y) * ((1 : ℝ) / (a : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_lo (fun a _ _ => by positivity)
        _ = (10 * Real.sqrt Y) * ∑ a ∈ Finset.Icc 1 K, (1 : ℝ) / (a : ℝ) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (10 * Real.sqrt Y) * (1 + Real.log (K : ℝ)) :=
            mul_le_mul_of_nonneg_left (harmonic_Icc_le hK1) (by positivity)
        _ ≤ (10 * Real.sqrt Y) * (1 + Real.log Y) := by
            have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
            have hlog_le : Real.log (K : ℝ) ≤ Real.log Y := Real.log_le_log hK_pos (Nat.floor_le hY.le)
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (10 + 10 * Real.log Y) * Real.sqrt Y := by ring
    have hfilt_eq : (Finset.Icc 1 N).filter (fun a : ℕ => ¬(a : ℝ) ≤ Y) =
        (Finset.Icc 1 N).filter (fun a : ℕ => Y < (a : ℝ)) := by
      ext a; simp [not_le]
    have hhi : ∑ a ∈ (Finset.Icc 1 N).filter (fun a : ℕ => ¬(a : ℝ) ≤ Y),
          ((1 : ℝ) / Real.sqrt (a : ℝ)) *
            ∑ b ∈ Finset.Icc 1 N, ((1 : ℝ) / Real.sqrt (b : ℝ)) * min (1 : ℝ) (((Y / (a : ℝ)) / (b : ℝ)) ^ 2) ≤
        24 * Real.sqrt Y := by
      rw [hfilt_eq]
      calc
        ∑ a ∈ (Finset.Icc 1 N).filter (fun a : ℕ => Y < (a : ℝ)),
            ((1 : ℝ) / Real.sqrt (a : ℝ)) *
              ∑ b ∈ Finset.Icc 1 N, ((1 : ℝ) / Real.sqrt (b : ℝ)) * min (1 : ℝ) (((Y / (a : ℝ)) / (b : ℝ)) ^ 2)
          ≤ ∑ a ∈ (Finset.Icc 1 N).filter (fun a : ℕ => Y < (a : ℝ)),
              (3 * Y ^ 2) * ((1 : ℝ) / ((a : ℝ) ^ 2 * Real.sqrt (a : ℝ))) := by
            refine Finset.sum_le_sum fun a _ => ?_
            have hin := inner_sum_bound_lt_one (Y / (a : ℝ)) N
            have hmul := mul_le_mul_of_nonneg_left hin (show 0 ≤ (1 : ℝ) / Real.sqrt (a : ℝ) by positivity)
            have heq : ((1 : ℝ) / Real.sqrt (a : ℝ)) * (3 * (Y / (a : ℝ)) ^ 2) =
                (3 * Y ^ 2) * ((1 : ℝ) / ((a : ℝ) ^ 2 * Real.sqrt (a : ℝ))) := by ring
            linarith
        _ = (3 * Y ^ 2) * ∑ a ∈ (Finset.Icc 1 N).filter (fun a : ℕ => Y < (a : ℝ)),
              (1 : ℝ) / ((a : ℝ) ^ 2 * Real.sqrt (a : ℝ)) := (Finset.mul_sum _ _ _).symm
        _ ≤ (3 * Y ^ 2) * (8 / (Y * Real.sqrt Y)) :=
            mul_le_mul_of_nonneg_left (sum_five_halves_gt_real hY1 N) (by positivity)
        _ = 24 * Real.sqrt Y := by
            have hsY_pos : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY
            have hsq : Real.sqrt Y ^ 2 = Y := Real.sq_sqrt hY.le
            field_simp [hY.ne', hsY_pos.ne']
            rw [hsq]
            ring
    linarith [h2, h3, hsplit, hlo, hhi]
  · have hY_lt : Y < 1 := lt_of_not_ge hY1
    have hsmall : ∑ a ∈ Finset.Icc 1 N,
          ((1 : ℝ) / Real.sqrt (a : ℝ)) *
            ∑ b ∈ Finset.Icc 1 N, ((1 : ℝ) / Real.sqrt (b : ℝ)) * min (1 : ℝ) (((Y / (a : ℝ)) / (b : ℝ)) ^ 2) ≤
        9 * Y ^ 2 := by
      calc
        ∑ a ∈ Finset.Icc 1 N,
            ((1 : ℝ) / Real.sqrt (a : ℝ)) *
              ∑ b ∈ Finset.Icc 1 N, ((1 : ℝ) / Real.sqrt (b : ℝ)) * min (1 : ℝ) (((Y / (a : ℝ)) / (b : ℝ)) ^ 2)
          ≤ ∑ a ∈ Finset.Icc 1 N, (3 * Y ^ 2) * ((1 : ℝ) / ((a : ℝ) ^ 2 * Real.sqrt (a : ℝ))) := by
            refine Finset.sum_le_sum fun a _ => ?_
            have hin := inner_sum_bound_lt_one (Y / (a : ℝ)) N
            have hmul := mul_le_mul_of_nonneg_left hin (show 0 ≤ (1 : ℝ) / Real.sqrt (a : ℝ) by positivity)
            have heq : ((1 : ℝ) / Real.sqrt (a : ℝ)) * (3 * (Y / (a : ℝ)) ^ 2) =
                (3 * Y ^ 2) * ((1 : ℝ) / ((a : ℝ) ^ 2 * Real.sqrt (a : ℝ))) := by ring
            linarith
        _ = (3 * Y ^ 2) * ∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / ((a : ℝ) ^ 2 * Real.sqrt (a : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (3 * Y ^ 2) * 3 := mul_le_mul_of_nonneg_left (sum_five_halves_all N) (by positivity)
        _ = 9 * Y ^ 2 := by ring
    have hsY_pos : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY
    have hsY_le : Real.sqrt Y ≤ 1 := by
      calc
        Real.sqrt Y ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hY_lt.le
        _ = 1 := Real.sqrt_one
    have hY_sq : Real.sqrt Y * Real.sqrt Y = Y := Real.mul_self_sqrt hY.le
    have hY_le_sY : Y ≤ Real.sqrt Y := by nlinarith
    have hY2_le_sY : Y ^ 2 ≤ Real.sqrt Y := by nlinarith
    linarith [h2, h3, hsmall]

private lemma log_sixteen_le_three : Real.log 16 ≤ 3 := by
  have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he3_eq : Real.exp 3 = (Real.exp 1) ^ 3 := by
    calc
      Real.exp 3 = Real.exp ((3 : ℕ) * (1 : ℝ)) := by norm_num
      _ = (Real.exp 1) ^ 3 := Real.exp_nat_mul 1 3
  have he3 : (16 : ℝ) ≤ Real.exp 3 := by
    rw [he3_eq]
    nlinarith [sq_nonneg (Real.exp 1 - 2.7)]
  calc
    Real.log 16 ≤ Real.log (Real.exp 3) := Real.log_le_log (by norm_num) he3
    _ = 3 := Real.log_exp 3

private lemma one_le_log_three : (1 : ℝ) ≤ Real.log 3 := by
  have he1 : Real.exp 1 ≤ (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
  calc
    (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log 3 := Real.log_le_log (Real.exp_pos 1) he1

end Conjectures.SieveParity.PeterssonKloostermanTailEnvelope_aux

theorem Conjectures.SieveParity.PeterssonKloostermanTailEnvelope :
    ∀ (k : ℕ), 4 ≤ k → ∃ C : ℝ, 0 < C ∧ ∀ (q m n : ℕ), 1 ≤ q → 1 ≤ m → 1 ≤ n → Nat.Coprime m q → Nat.Coprime n q →
      let kl (a b q : ℕ) : ℂ := if hq : q = 0 then 0 else let _ : NeZero q := ⟨hq⟩; ∑ x : (ZMod q)ˣ, Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) * (((a * (x : ZMod q).val + b * ((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℂ) / (q : ℂ)));
      ∑' r : ℕ, (if r = 0 then (0 : ℝ) else (‖kl m n (r * q)‖ / ((r * q : ℕ) : ℝ)) * min (1 : ℝ) ((4 * Real.pi * Real.sqrt ((m * n : ℕ) : ℝ) / ((r * q : ℕ) : ℝ)) ^ (k - 1))) ≤
        C * ((Nat.divisors q).card : ℝ) * ((Nat.divisors (Nat.gcd m n)).card : ℝ) * Real.sqrt (Nat.gcd m n : ℝ) * ((m * n : ℕ) : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (q : ℝ) * (Real.log (2 + ((q * m * n : ℕ) : ℝ))) ^ 2 := by
  open Conjectures.SieveParity.PeterssonKloostermanTailEnvelope_aux in
  intro k hk
  refine ⟨296, by norm_num, ?_⟩
  intro q m n hq hm hn _hmq _hnq kl
  set g : ℕ := Nat.gcd m n
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left n hm
  have hmn_pos : 1 ≤ m * n := Nat.mul_le_mul hm hn
  have hqmn_pos : 1 ≤ q * m * n := Nat.mul_le_mul (Nat.mul_le_mul hq hm) hn
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hsq_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hq_pos
  have hmn_real_pos : (0 : ℝ) < ((m * n : ℕ) : ℝ) := by exact_mod_cast hmn_pos
  set Y : ℝ := 4 * Real.pi * Real.sqrt ((m * n : ℕ) : ℝ) / (q : ℝ)
  have hY_pos : 0 < Y := by
    dsimp only [Y]
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  set A : ℝ := ((Nat.divisors q).card : ℝ) * Real.sqrt (g : ℝ) / Real.sqrt (q : ℝ)
  have hA_nn : 0 ≤ A := by dsimp only [A]; positivity
  set L : ℝ := Real.log (2 + ((q * m * n : ℕ) : ℝ))
  have hL_ge1 : 1 ≤ L := by
    have h3 : (3 : ℝ) ≤ 2 + ((q * m * n : ℕ) : ℝ) := by
      have h1 : (1 : ℝ) ≤ ((q * m * n : ℕ) : ℝ) := by exact_mod_cast hqmn_pos
      linarith
    exact one_le_log_three.trans (Real.log_le_log (by norm_num) h3)
  have hL_le_sq : L ≤ L ^ 2 := by nlinarith
  have h1_le_sq : 1 ≤ L ^ 2 := by nlinarith
  let F : ℕ → ℝ := fun r =>
    if r = 0 then (0 : ℝ)
    else (‖kl m n (r * q)‖ / ((r * q : ℕ) : ℝ)) *
      min (1 : ℝ) ((4 * Real.pi * Real.sqrt ((m * n : ℕ) : ℝ) / ((r * q : ℕ) : ℝ)) ^ (k - 1))
  have hF_nn : ∀ r : ℕ, 0 ≤ F r := by
    intro r
    dsimp only [F]
    split_ifs with hr0
    · exact le_refl 0
    · exact mul_nonneg (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))
        (le_min zero_le_one (pow_nonneg (by positivity) _))
  have hF_term : ∀ r : ℕ, 1 ≤ r →
      F r ≤ A * ((((r.divisors).card : ℝ) / Real.sqrt (r : ℝ)) * min (1 : ℝ) ((Y / (r : ℝ)) ^ 2)) := by
    intro r hr
    have hr0 : r ≠ 0 := by omega
    have hrq1 : 1 ≤ r * q := Nat.mul_le_mul hr hq
    have hweil : ‖kl m n (r * q)‖ ≤
        (((r * q).divisors).card : ℝ) * Real.sqrt ((Nat.gcd g (r * q) : ℝ) * ((r * q : ℕ) : ℝ)) := by
      exact Conjectures.SieveParity.KloostermanGeneralWeilBound (r * q) m n hrq1
    have hgcd_le : Nat.gcd g (r * q) ≤ g := Nat.le_of_dvd hg_pos (Nat.gcd_dvd_left g (r * q))
    have hdiv_le := card_divisors_mul_le hr hq
    have hsqrt_le : Real.sqrt ((Nat.gcd g (r * q) : ℝ) * ((r * q : ℕ) : ℝ)) ≤
        Real.sqrt (g : ℝ) * Real.sqrt (r : ℝ) * Real.sqrt (q : ℝ) := by
      calc
        Real.sqrt ((Nat.gcd g (r * q) : ℝ) * ((r * q : ℕ) : ℝ))
          ≤ Real.sqrt ((g : ℝ) * ((r * q : ℕ) : ℝ)) := by
            apply Real.sqrt_le_sqrt
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hgcd_le) (Nat.cast_nonneg _)
        _ = Real.sqrt (g : ℝ) * Real.sqrt (r : ℝ) * Real.sqrt (q : ℝ) := by
            rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg g), Real.sqrt_mul (Nat.cast_nonneg r)]
            ring
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hsr_pos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hr_pos
    have hkl_div : ‖kl m n (r * q)‖ / ((r * q : ℕ) : ℝ) ≤
        A * (((r.divisors).card : ℝ) / Real.sqrt (r : ℝ)) := by
      have hnum : ‖kl m n (r * q)‖ ≤
          (((r.divisors).card : ℝ) * ((q.divisors).card : ℝ)) *
            (Real.sqrt (g : ℝ) * Real.sqrt (r : ℝ) * Real.sqrt (q : ℝ)) :=
        hweil.trans (mul_le_mul hdiv_le hsqrt_le (Real.sqrt_nonneg _) (by positivity))
      have hdiv := div_le_div_of_nonneg_right hnum (Nat.cast_nonneg (r * q))
      have hsr_sq : Real.sqrt (r : ℝ) ^ 2 = (r : ℝ) := Real.sq_sqrt hr_pos.le
      have hsq_sq : Real.sqrt (q : ℝ) ^ 2 = (q : ℝ) := Real.sq_sqrt hq_pos.le
      have hrhs_eq : (((r.divisors).card : ℝ) * ((q.divisors).card : ℝ)) *
            (Real.sqrt (g : ℝ) * Real.sqrt (r : ℝ) * Real.sqrt (q : ℝ)) / ((r * q : ℕ) : ℝ) =
          A * (((r.divisors).card : ℝ) / Real.sqrt (r : ℝ)) := by
        dsimp only [A]
        rw [Nat.cast_mul]
        field_simp [hr_pos.ne', hq_pos.ne', hsr_pos.ne', hsq_pos.ne']
        rw [hsr_sq, hsq_sq]
      linarith
    have hratio : 4 * Real.pi * Real.sqrt ((m * n : ℕ) : ℝ) / ((r * q : ℕ) : ℝ) = Y / (r : ℝ) := by
      have hcast_rq : ((r * q : ℕ) : ℝ) = (r : ℝ) * (q : ℝ) := Nat.cast_mul r q
      dsimp only [Y]
      rw [hcast_rq]
      ring
    have hmin_le : min (1 : ℝ) ((Y / (r : ℝ)) ^ (k - 1)) ≤ min (1 : ℝ) ((Y / (r : ℝ)) ^ 2) := by
      by_cases hu1 : 1 ≤ Y / (r : ℝ)
      · have hu2 : 1 ≤ (Y / (r : ℝ)) ^ 2 := one_le_pow₀ hu1
        rw [min_eq_left hu2]
        exact min_le_left _ _
      · have hu1_lt : Y / (r : ℝ) < 1 := lt_of_not_ge hu1
        have hpow : (Y / (r : ℝ)) ^ (k - 1) ≤ (Y / (r : ℝ)) ^ 2 :=
          pow_le_pow_of_le_one (by positivity) hu1_lt.le (by omega : 2 ≤ k - 1)
        exact le_min (min_le_left _ _) ((min_le_right _ _).trans hpow)
    dsimp only [F]
    simp only [hr0, ↓reduceIte, hratio]
    rw [← mul_assoc]
    exact mul_le_mul hkl_div hmin_le (le_min zero_le_one (pow_nonneg (by positivity) _))
      (mul_nonneg hA_nn (by positivity))
  have hY_env : (if 1 ≤ Y then (34 + 10 * Real.log Y) * Real.sqrt Y else 9 * Real.sqrt Y) ≤
      74 * L ^ 2 * Real.sqrt Y := by
    split_ifs with hY1
    · have hpi4 : 4 * Real.pi ≤ 16 := by linarith [Real.pi_lt_four]
      have hsqrt_mn_le : Real.sqrt ((m * n : ℕ) : ℝ) ≤ ((m * n : ℕ) : ℝ) := by
        have hmn1 : (1 : ℝ) ≤ ((m * n : ℕ) : ℝ) := by exact_mod_cast hmn_pos
        have hs1 : 1 ≤ Real.sqrt ((m * n : ℕ) : ℝ) := by
          calc
            (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ ≤ Real.sqrt ((m * n : ℕ) : ℝ) := Real.sqrt_le_sqrt hmn1
        have hsq : Real.sqrt ((m * n : ℕ) : ℝ) * Real.sqrt ((m * n : ℕ) : ℝ) = ((m * n : ℕ) : ℝ) :=
          Real.mul_self_sqrt hmn_real_pos.le
        nlinarith
      have hmn_le_qmn : ((m * n : ℕ) : ℝ) ≤ ((q * m * n : ℕ) : ℝ) := by
        have hnat : m * n ≤ q * m * n := by
          calc m * n = 1 * (m * n) := (one_mul _).symm
          _ ≤ q * (m * n) := Nat.mul_le_mul_right (m * n) hq
          _ = q * m * n := (mul_assoc q m n).symm
        exact_mod_cast hnat
      have hY_upper : Y ≤ 16 * (2 + ((q * m * n : ℕ) : ℝ)) := by
        dsimp only [Y]
        have hnum : 4 * Real.pi * Real.sqrt ((m * n : ℕ) : ℝ) ≤ 16 * ((m * n : ℕ) : ℝ) :=
          mul_le_mul hpi4 hsqrt_mn_le (Real.sqrt_nonneg _) (by norm_num)
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        have hdiv : 4 * Real.pi * Real.sqrt ((m * n : ℕ) : ℝ) / (q : ℝ) ≤ 16 * ((m * n : ℕ) : ℝ) := by
          rw [div_le_iff₀ hq_pos]
          nlinarith
        linarith
      have hlogY : Real.log Y ≤ 4 * L ^ 2 := by
        have harg_pos : (0 : ℝ) < 2 + ((q * m * n : ℕ) : ℝ) := by positivity
        have h1 : Real.log Y ≤ Real.log (16 * (2 + ((q * m * n : ℕ) : ℝ))) :=
          Real.log_le_log hY_pos hY_upper
        rw [Real.log_mul (by norm_num) harg_pos.ne'] at h1
        have hlog16 := log_sixteen_le_three
        dsimp only [L] at hL_le_sq h1_le_sq ⊢
        linarith
      have hsY_nn : 0 ≤ Real.sqrt Y := Real.sqrt_nonneg Y
      nlinarith
    · have hsY_nn : 0 ≤ Real.sqrt Y := Real.sqrt_nonneg Y
      nlinarith
  set R : ℝ := 296 * ((Nat.divisors q).card : ℝ) * ((Nat.divisors g).card : ℝ) *
      Real.sqrt (g : ℝ) * ((m * n : ℕ) : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (q : ℝ) * L ^ 2
  have hA_to_R : A * (74 * L ^ 2 * Real.sqrt Y) ≤ R := by
    have hsqrtY : Real.sqrt Y ≤ 4 * (((m * n : ℕ) : ℝ) ^ (1 / 4 : ℝ)) / Real.sqrt (q : ℝ) := by
      dsimp only [Y]
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
      have h4pi : Real.sqrt (4 * Real.pi) ≤ 4 := by
        calc Real.sqrt (4 * Real.pi) ≤ Real.sqrt 16 := Real.sqrt_le_sqrt (by linarith [Real.pi_lt_four])
        _ = 4 := by norm_num
      have hfourth : Real.sqrt (Real.sqrt ((m * n : ℕ) : ℝ)) = ((m * n : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg _)]
        norm_num
      rw [hfourth]
      gcongr
    have hg_div1 : (1 : ℝ) ≤ ((Nat.divisors g).card : ℝ) := by
      have hmem : 1 ∈ g.divisors := Nat.one_mem_divisors.mpr (by omega)
      have hpos_card : 1 ≤ (g.divisors).card := Finset.card_pos.mpr ⟨1, hmem⟩
      exact_mod_cast hpos_card
    have hq_inv : (1 : ℝ) / (q : ℝ) ≤ 1 / Real.sqrt (q : ℝ) := by
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have hsq1 : 1 ≤ Real.sqrt (q : ℝ) := by
        calc
          (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (q : ℝ) := Real.sqrt_le_sqrt hq1
      have hsq_le_q : Real.sqrt (q : ℝ) ≤ (q : ℝ) := by
        have hsq : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) := Real.mul_self_sqrt hq_pos.le
        nlinarith
      exact one_div_le_one_div_of_le hsq_pos hsq_le_q
    calc
      A * (74 * L ^ 2 * Real.sqrt Y)
        ≤ A * (74 * L ^ 2 * (4 * (((m * n : ℕ) : ℝ) ^ (1 / 4 : ℝ)) / Real.sqrt (q : ℝ))) := by
          gcongr
      _ = (296 * ((Nat.divisors q).card : ℝ) * Real.sqrt (g : ℝ) *
            (((m * n : ℕ) : ℝ) ^ (1 / 4 : ℝ)) * L ^ 2) *
            (1 * ((1 : ℝ) / (q : ℝ))) := by
          dsimp only [A]
          have hsq : Real.sqrt (q : ℝ) ^ 2 = (q : ℝ) := Real.sq_sqrt hq_pos.le
          field_simp [hq_pos.ne', hsq_pos.ne']
          rw [hsq]
          ring
      _ ≤ (296 * ((Nat.divisors q).card : ℝ) * Real.sqrt (g : ℝ) *
            (((m * n : ℕ) : ℝ) ^ (1 / 4 : ℝ)) * L ^ 2) *
            (((Nat.divisors g).card : ℝ) * (1 / Real.sqrt (q : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul hg_div1 hq_inv (by positivity) (by positivity)) ?_
          positivity
      _ = R := by
          dsimp only [R]
          ring
  have hrange_bound : ∀ N : ℕ, ∑ r ∈ Finset.range N, F r ≤ R := by
    intro N
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp only [Finset.range_zero, Finset.sum_empty]
      exact le_trans (by positivity : 0 ≤ A * (74 * L ^ 2 * Real.sqrt Y)) hA_to_R
    · have hrange_eq : Finset.range N = insert 0 (Finset.Icc 1 (N - 1)) := by
        ext r
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [hrange_eq, Finset.sum_insert (by simp)]
      have hF0 : F 0 = 0 := by simp [F]
      rw [hF0, zero_add]
      calc
        ∑ r ∈ Finset.Icc 1 (N - 1), F r
          ≤ ∑ r ∈ Finset.Icc 1 (N - 1),
              A * ((((r.divisors).card : ℝ) / Real.sqrt (r : ℝ)) * min (1 : ℝ) ((Y / (r : ℝ)) ^ 2)) :=
            Finset.sum_le_sum fun r hr => hF_term r (Finset.mem_Icc.mp hr).1
        _ = A * ∑ r ∈ Finset.Icc 1 (N - 1),
              (((r.divisors).card : ℝ) / Real.sqrt (r : ℝ)) * min (1 : ℝ) ((Y / (r : ℝ)) ^ 2) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ A * (if 1 ≤ Y then (34 + 10 * Real.log Y) * Real.sqrt Y else 9 * Real.sqrt Y) :=
            mul_le_mul_of_nonneg_left (divisor_envelope_partial_sum hY_pos (N - 1)) hA_nn
        _ ≤ A * (74 * L ^ 2 * Real.sqrt Y) := mul_le_mul_of_nonneg_left hY_env hA_nn
        _ ≤ R := hA_to_R
  have hsum : Summable F := summable_of_sum_range_le hF_nn hrange_bound
  exact le_of_tendsto' hsum.hasSum.tendsto_sum_nat hrange_bound
