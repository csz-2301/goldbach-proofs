import Mathlib
import Conjectures.NegMoments.FejerFourierHybridIdentity
import Conjectures.NegMoments.ZetaGuinandWeilInequality

/- Bandwidth, deficit, and integration estimates adapted from MertensRH,
by Anon, Visio-Vanitas/neg-moments-grh at 57f15d8. SPDX-License-Identifier: Apache-2.0.
https://www.apache.org/licenses/LICENSE-2.0 -/



namespace MertensRH

noncomputable def H (b : ℝ) : ℝ := -Real.log (1 - Real.exp (-b))

lemma exp_neg_mem {b : ℝ} (hb : 0 < b) :
    0 < Real.exp (-b) ∧ Real.exp (-b) < 1 :=
  ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_neg_of_pos hb)⟩

theorem H_pos {b : ℝ} (hb : 0 < b) : 0 < H b := by
  obtain ⟨hu, hu1⟩ := exp_neg_mem hb
  exact neg_pos.mpr (Real.log_neg (by linarith) (by linarith))

theorem H_strictAnti : StrictAntiOn H (Set.Ioi 0) := by
  intro b hb c hc hbc
  unfold H
  have hb0 := (exp_neg_mem hb).2
  have hc0 := (exp_neg_mem hc).2
  have he : Real.exp (-c) < Real.exp (-b) := Real.exp_lt_exp.mpr (neg_lt_neg hbc)
  have hl := Real.log_lt_log (by linarith : 0 < 1 - Real.exp (-b))
    (by linarith : 1 - Real.exp (-b) < 1 - Real.exp (-c))
  linarith only [hl]

lemma exp_neg_H {b : ℝ} (hb : 0 < b) :
    Real.exp (-H b) = 1 - Real.exp (-b) := by
  unfold H
  rw [neg_neg, Real.exp_log (sub_pos.mpr (exp_neg_mem hb).2)]

theorem H_involutive {b : ℝ} (hb : 0 < b) : H (H b) = b := by
  unfold H
  rw [show - -Real.log (1 - Real.exp (-b)) = -H b from rfl, exp_neg_H hb]
  simp only [sub_sub_cancel, Real.log_exp, neg_neg]

theorem H_le_exp_div {b : ℝ} (hb : 0 < b) :
    H b ≤ Real.exp (-b) / (1 - Real.exp (-b)) := by
  have hp : 0 < 1 - Real.exp (-b) := sub_pos.mpr (exp_neg_mem hb).2
  have h := Real.one_sub_inv_le_log_of_pos hp
  unfold H
  have heq : (1 - Real.exp (-b))⁻¹ - 1 =
      Real.exp (-b) / (1 - Real.exp (-b)) := by field_simp; ring
  linarith only [h, heq]

theorem exp_neg_lt_H {b : ℝ} (hb : 0 < b) : Real.exp (-b) < H b := by
  obtain ⟨hu, hu1⟩ := exp_neg_mem hb
  have h := Real.log_lt_sub_one_of_pos
    (by linarith : 0 < 1 - Real.exp (-b)) (by linarith : 1 - Real.exp (-b) ≠ 1)
  unfold H
  linarith only [h]

theorem H_four_lt : H 4 < (0.02 : ℝ) := by
  have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 9
  norm_num [Finset.sum_range_succ] at hs
  have he : 51 < Real.exp 4 := by linarith only [hs]
  have hp : 0 < Real.exp 4 - 1 := by linarith only [he]
  have hq : Real.exp (-4) / (1 - Real.exp (-4)) = 1 / (Real.exp 4 - 1) := by
    rw [Real.exp_neg]; field_simp
  calc
    H 4 ≤ Real.exp (-4) / (1 - Real.exp (-4)) := H_le_exp_div (by norm_num)
    _ = 1 / (Real.exp 4 - 1) := hq
    _ < 0.02 := (div_lt_iff₀ hp).mpr (by linarith only [he])

theorem four_sub_H_four : (3.98 : ℝ) < 4 - H 4 := by
  linarith only [H_four_lt]

end MertensRH




namespace MertensRH
open Filter

noncomputable def blockCriterion (a y V : ℝ) (J : ℕ) : Prop :=
  4 ≤ J ∧ 2 ≤ (J : ℝ) - H (Real.exp (-a) * y * J / V)

theorem exists_blockCriterion (a : ℝ) {y V : ℝ} (hy : 0 < y) (hV : 0 < V) :
    ∃ J : ℕ, blockCriterion a y V J := by
  obtain ⟨J, hJ⟩ := exists_nat_gt (max 4 (2 + H (Real.exp (-a) * y * 4 / V)))
  have h4 : (4 : ℝ) < J := lt_of_le_of_lt (le_max_left _ _) hJ
  have ht := lt_of_le_of_lt (le_max_right _ _) hJ
  have hp : 0 < Real.exp (-a) * y * 4 / V := by positivity
  have hb : Real.exp (-a) * y * 4 / V < Real.exp (-a) * y * J / V := by
    gcongr
  refine ⟨J, ?_, ?_⟩
  · exact_mod_cast h4.le
  · have hh : H (Real.exp (-a) * y * J / V) < H (Real.exp (-a) * y * 4 / V) :=
      H_strictAnti hp (lt_trans hp hb) hb
    linarith only [hh, ht]

noncomputable def leastJ (a y V : ℝ) (hy : 0 < y) (hV : 0 < V) : ℕ :=
  by
    classical
    exact Nat.find (exists_blockCriterion a hy hV)

theorem leastJ_spec (a : ℝ) {y V : ℝ} (hy : 0 < y) (hV : 0 < V) :
    blockCriterion a y V (leastJ a y V hy hV) :=
  by
    classical
    exact Nat.find_spec (exists_blockCriterion a hy hV)

theorem leastJ_min (a : ℝ) {y V : ℝ} (hy : 0 < y) (hV : 0 < V)
    {j : ℕ} (hj : j < leastJ a y V hy hV) : ¬blockCriterion a y V j :=
  by
    classical
    exact Nat.find_min (exists_blockCriterion a hy hV) hj

theorem leastJ_eq_four (a : ℝ) {y V : ℝ} (hy : 0 < y) (hV : 0 < V)
    (hsmall : V ≤ Real.exp (-a) * y) : leastJ a y V hy hV = 4 := by
  classical
  have harg : (4 : ℝ) ≤ Real.exp (-a) * y * 4 / V := by
    apply (le_div_iff₀ hV).mpr
    nlinarith only [hsmall]
  have hh : H (Real.exp (-a) * y * 4 / V) ≤ H 4 :=
    H_strictAnti.antitoneOn (by norm_num) (show 0 < Real.exp (-a) * y * 4 / V by linarith only [harg]) harg
  have hs : blockCriterion a y V 4 := ⟨le_rfl, by linarith only [hh, H_four_lt]⟩
  exact le_antisymm (Nat.find_min' (exists_blockCriterion a hy hV) hs)
    (leastJ_spec a hy hV).1

theorem dynamic_previous (a : ℝ) {y V : ℝ} (hy : 0 < y) (hV : 0 < V)
    (hJ : 4 < leastJ a y V hy hV) :
    Real.exp (-a) * y * ((leastJ a y V hy hV : ℝ) - 1) / V <
      H ((leastJ a y V hy hV : ℝ) - 3) := by
  let J := leastJ a y V hy hV
  have hprev : 4 ≤ J - 1 := by omega
  have hfail := leastJ_min a hy hV (j := J - 1) (by omega)
  have hcast : ((J - 1 : ℕ) : ℝ) = (J : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ J)]; norm_num
  have hf : (J : ℝ) - 3 < H (Real.exp (-a) * y * ((J : ℝ) - 1) / V) := by
    by_contra! hn
    apply hfail
    refine ⟨hprev, ?_⟩
    rw [hcast]
    linarith only [hn]
  have hJreal : (4 : ℝ) < J := by exact_mod_cast hJ
  have hJ1 : 0 < (J : ℝ) - 1 := by linarith only [hJreal]
  have hu : 0 < Real.exp (-a) * y * ((J : ℝ) - 1) / V := by positivity
  have hh : H (H (Real.exp (-a) * y * ((J : ℝ) - 1) / V)) < H ((J : ℝ) - 3) :=
    H_strictAnti (show 0 < (J : ℝ) - 3 by linarith only [hJreal]) (H_pos hu) hf
  rw [H_involutive hu] at hh
  exact hh

theorem dynamic_H_upper {J : ℕ} (hJ : 4 < J) :
    H ((J : ℝ) - 3) ≤ Real.exp (3 - J) / (1 - Real.exp (-2)) := by
  have hJ5 : (5 : ℝ) ≤ J := by exact_mod_cast hJ
  have hp : 0 < 1 - Real.exp (-2) := sub_pos.mpr (exp_neg_mem (by norm_num)).2
  have he : Real.exp (-((J : ℝ) - 3)) ≤ Real.exp (-2) :=
    Real.exp_le_exp.mpr (by linarith only [hJ5])
  calc
    H ((J : ℝ) - 3) ≤ Real.exp (-((J : ℝ) - 3)) /
        (1 - Real.exp (-((J : ℝ) - 3))) := H_le_exp_div (by linarith only [hJ5])
    _ ≤ Real.exp (-((J : ℝ) - 3)) / (1 - Real.exp (-2)) := by
      apply div_le_div_of_nonneg_left (Real.exp_nonneg _) hp
      linarith only [he]
    _ = Real.exp (3 - J) / (1 - Real.exp (-2)) := by congr 2; ring

noncomputable def bandwidthConstant (C0 : ℝ) : ℝ :=
  (5 / 4) * (Real.exp 3 / (1 - Real.exp (-2))) * (2 * C0)

theorem dynamic_bandwidth (a : ℝ) {y V C0 : ℝ} (hy : 0 < y) (hV : 0 < V)
    (hVmax : V ≤ 2 * C0 * y) (hJ : 4 < leastJ a y V hy hV) :
    (leastJ a y V hy hV : ℝ) * Real.exp (leastJ a y V hy hV) ≤
      bandwidthConstant C0 * Real.exp a := by
  let J := leastJ a y V hy hV
  have hJ5 : (5 : ℝ) ≤ J := by exact_mod_cast hJ
  have hd : 0 < 1 - Real.exp (-2) := sub_pos.mpr (exp_neg_mem (by norm_num)).2
  have hp := (dynamic_previous a hy hV hJ).le.trans (dynamic_H_upper hJ)
  have hp' := (div_le_div_iff₀ hV hd).mp hp
  have hm := mul_le_mul_of_nonneg_right hp' (Real.exp_nonneg (J : ℝ))
  have hex : Real.exp (3 - (J : ℝ)) * Real.exp J = Real.exp 3 := by
    rw [← Real.exp_add]; congr 1; ring
  have hmul : Real.exp (-a) * y * ((J : ℝ) - 1) *
      (1 - Real.exp (-2)) * Real.exp J ≤ Real.exp 3 * V := by
    calc
      _ ≤ Real.exp (3 - (J : ℝ)) * V * Real.exp J := hm
      _ = Real.exp 3 * V := by linear_combination V * hex
  have hmain : y * ((J : ℝ) - 1) * Real.exp J * (1 - Real.exp (-2)) ≤
      Real.exp 3 * V * Real.exp a :=
    (div_le_iff₀ (Real.exp_pos a)).mp (by
      simpa only [Real.exp_neg, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hmul)
  have hbase : ((J : ℝ) - 1) * Real.exp J ≤
      (Real.exp 3 / (1 - Real.exp (-2))) * (2 * C0) * Real.exp a := by
    apply (mul_le_mul_iff_of_pos_right (mul_pos hy hd)).mp
    calc
      ((J : ℝ) - 1) * Real.exp J * (y * (1 - Real.exp (-2))) ≤
          Real.exp 3 * V * Real.exp a := by convert hmain using 1; ring
      _ ≤ Real.exp 3 * (2 * C0 * y) * Real.exp a := by gcongr
      _ = ((Real.exp 3 / (1 - Real.exp (-2))) * (2 * C0) * Real.exp a) *
          (y * (1 - Real.exp (-2))) := by field_simp

  calc
    (J : ℝ) * Real.exp J ≤ (5 / 4) * (((J : ℝ) - 1) * Real.exp J) := by
      nlinarith only [mul_nonneg (by linarith only [hJ5] : 0 ≤ (J : ℝ) - 5)
        (Real.exp_nonneg (J : ℝ))]
    _ ≤ (5 / 4) * ((Real.exp 3 / (1 - Real.exp (-2))) * (2 * C0) * Real.exp a) := by
      gcongr
    _ = bandwidthConstant C0 * Real.exp a := by unfold bandwidthConstant; ring

/-- A reusable, proved threshold fact, rather than an assumed asymptotic interface. -/
theorem eventually_linear_log {c : ℝ} (hc : 0 < c) (d e : ℝ) :
    ∀ᶠ a : ℝ in atTop, d * Real.log a + e ≤ c * a := by
  have hl : Tendsto (fun a : ℝ => Real.log a / a) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have he : Tendsto (fun a : ℝ => e / a) atTop (nhds 0) :=
    tendsto_id.const_div_atTop e
  have ht : Tendsto (fun a : ℝ => d * (Real.log a / a) + e / a) atTop (nhds 0) := by
    simpa using (hl.const_mul d).add he
  filter_upwards [eventually_gt_atTop (0 : ℝ), ht.eventually (gt_mem_nhds hc)] with a ha h
  apply (div_le_iff₀ ha).mp
  convert h.le using 1; ring

theorem bandwidth_log_upper {a B t : ℝ} (ha : 0 < a) (hB : 0 < B)
    (_ht : 0 ≤ t) (hbound : t * Real.exp t ≤ B * Real.exp a)
    (hhalf : a / 2 ≤ a - Real.log a + Real.log (2 * B)) :
    t ≤ a - Real.log a + Real.log (2 * B) := by
  let u := a - Real.log a + Real.log (2 * B)
  have hu : 0 < u := lt_of_lt_of_le (by positivity : 0 < a / 2) hhalf
  have hex : Real.exp u = Real.exp a / a * (2 * B) := by
    dsimp [u]
    rw [Real.exp_add, Real.exp_sub, Real.exp_log ha, Real.exp_log (by positivity)]
  have hbase : B * Real.exp a ≤ u * Real.exp u := by
    rw [hex]
    have hm := mul_le_mul_of_nonneg_right hhalf
      (le_of_lt (mul_pos (div_pos (Real.exp_pos a) ha) (by positivity : 0 < 2 * B)))
    have hid : a / 2 * (Real.exp a / a * (2 * B)) = B * Real.exp a := by
      field_simp
    rw [hid] at hm
    exact hm

  by_contra! hn
  have hx := Real.exp_lt_exp.mpr hn
  have : u * Real.exp u < t * Real.exp t :=
    mul_lt_mul hn hx.le (Real.exp_pos _) (lt_of_lt_of_le hu hn.le).le
  linarith only [this, hbound, hbase]

theorem exists_bandwidth_threshold {B : ℝ} (hB : 0 < B) :
    ∃ a0 : ℝ, 0 < a0 ∧ ∀ a ≥ a0, ∀ t : ℝ, 0 ≤ t →
      t * Real.exp t ≤ B * Real.exp a → t ≤ a - Real.log a + Real.log (2 * B) := by
  obtain ⟨a0, h0⟩ := eventually_atTop.mp
    (eventually_linear_log (by norm_num : (0 : ℝ) < 1 / 2) 1 (-Real.log (2 * B)))
  refine ⟨max 1 a0, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro a ha t ht hb
  have ha1 : 1 ≤ a := (le_max_left _ _).trans ha
  have h := h0 a ((le_max_right _ _).trans ha)
  exact bandwidth_log_upper (by linarith only [ha1]) hB ht hb (by linarith only [h])

lemma bandwidthConstant_pos {C0 : ℝ} (hC0 : 0 < C0) : 0 < bandwidthConstant C0 := by
  have hd : 0 < 1 - Real.exp (-2) := sub_pos.mpr (exp_neg_mem (by norm_num)).2
  unfold bandwidthConstant
  positivity

theorem exists_dynamic_log_threshold {C0 : ℝ} (hC0 : 0 < C0) :
    ∃ a0 : ℝ, 0 < a0 ∧ ∀ a ≥ a0, ∀ y V : ℝ, ∀ hy : 0 < y, ∀ hV : 0 < V,
      V ≤ 2 * C0 * y → (leastJ a y V hy hV : ℝ) ≤
        a - Real.log a + Real.log (2 * bandwidthConstant C0) := by
  obtain ⟨a1, ha1, h1⟩ := exists_bandwidth_threshold (bandwidthConstant_pos hC0)
  obtain ⟨a2, h2⟩ := eventually_atTop.mp
    (eventually_linear_log (by norm_num : (0 : ℝ) < 1) 1
      (4 - Real.log (2 * bandwidthConstant C0)))
  refine ⟨max a1 a2, lt_of_lt_of_le ha1 (le_max_left _ _), ?_⟩
  intro a ha y V hy hV hmax
  have ha1' := (le_max_left _ _).trans ha
  have ha2' := (le_max_right _ _).trans ha
  by_cases hJ : 4 < leastJ a y V hy hV
  · exact h1 a ha1' _ (Nat.cast_nonneg _) (dynamic_bandwidth a hy hV hmax hJ)
  · have heq : leastJ a y V hy hV = 4 :=
      le_antisymm (by omega) (leastJ_spec a hy hV).1
    rw [heq]
    norm_num only [Nat.cast_ofNat]
    have hh := h2 a ha2'
    linarith only [hh]

theorem exists_uniform_slope_threshold {r : ℝ} (hr : 0 < r) (b C' : ℝ) :
    ∃ a0 : ℝ, 0 < a0 ∧ ∀ a ≥ a0, ∀ s : ℝ, ∀ J : ℕ, 0 < J →
      (J : ℝ) ≤ a - Real.log a + b → r * a - (r + 1) * Real.log a ≤ s →
      min (r / 2) (1 / 3) ≤ (s - C') / J := by
  let κ := min (r / 2) (1 / 3 : ℝ)
  have hk : 0 < κ := lt_min (by linarith only [hr]) (by norm_num)
  have hkr : 0 < r - κ := by
    have h := min_le_left (r / 2) (1 / 3 : ℝ)
    dsimp [κ]; linarith only [h, hr]
  obtain ⟨a0, h0⟩ := eventually_atTop.mp
    (eventually_linear_log hkr (r + 1 - κ) (C' + κ * b))
  refine ⟨max 1 a0, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro a ha s J hJ hupper hslow
  have hh := h0 a ((le_max_right _ _).trans ha)
  have hm := mul_le_mul_of_nonneg_left hupper hk.le
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  apply (le_div_iff₀ hJr).mpr
  dsimp [κ] at hh hm
  nlinarith only [hh, hm, hslow]

end MertensRH




namespace MertensRH

noncomputable def U (r a : ℝ) : ℝ := Real.exp (r * a - r * Real.log a)
noncomputable def E (r a : ℝ) : ℝ := Real.exp (r * a - (r + 1) * Real.log a)

lemma E_pos (r a : ℝ) : 0 < E r a := Real.exp_pos _
lemma U_pos (r a : ℝ) : 0 < U r a := Real.exp_pos _

theorem E_eq_U_div {r a : ℝ} (ha : 0 < a) : E r a = U r a / a := by
  unfold E U
  rw [← Real.exp_log ha, ← Real.exp_sub]
  congr 1
  rw [Real.log_exp]
  ring

theorem U_eq_exp_div_rpow {r a : ℝ} (ha : 0 < a) :
    U r a = Real.exp (r * a) / a ^ r := by
  unfold U
  rw [Real.rpow_def_of_pos ha, ← Real.exp_sub]
  congr 1; ring

theorem E_eq_exp_div_rpow {r a : ℝ} (ha : 0 < a) :
    E r a = Real.exp (r * a) / a ^ (r + 1) := by
  unfold E
  rw [Real.rpow_def_of_pos ha, ← Real.exp_sub]
  congr 1; ring

theorem log_E (r a : ℝ) : Real.log (E r a) = r * a - (r + 1) * Real.log a :=
  Real.log_exp _

theorem log_U (r a : ℝ) : Real.log (U r a) = r * a - r * Real.log a :=
  Real.log_exp _

theorem E_mono {r a b : ℝ} (hr : 0 < r) (ha : 0 < a) (hab : a ≤ b)
    (hthreshold : r + 1 ≤ r * a) : E r a ≤ E r b := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hl := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at hl
  have hmul := mul_le_mul_of_nonneg_left hl (by linarith only [hr] : 0 ≤ r + 1)
  have hcoef : (r + 1) / a ≤ r := (div_le_iff₀ ha).mpr hthreshold
  have hm := mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr hab)
  have hid : (r + 1) * (b / a - 1) = ((r + 1) / a) * (b - a) := by field_simp
  rw [hid] at hmul
  unfold E
  apply Real.exp_le_exp.mpr
  nlinarith only [hm, hmul]

end MertensRH




namespace MertensRH

noncomputable def kappa (r : ℝ) : ℝ := min (r / 2) (1 / 3)

lemma kappa_pos {r : ℝ} (hr : 0 < r) : 0 < kappa r := by
  exact lt_min (by linarith only [hr]) (by norm_num)

noncomputable def qBlock (V s : ℝ) (j : ℕ) : ℕ :=
  Nat.floor ((1 - 1 / s) * V / (j + 1 : ℝ))

noncomputable def blockLog (s C : ℝ) (J j : ℕ) : ℝ :=
  s - 6 * Real.log (J - j : ℕ) - Real.log C

theorem concave_log_bound {κ d : ℝ} (hκ : 0 < κ) (hd : 0 < d) :
    6 * Real.log d - κ * (d - 1) ≤ 6 * Real.log (6 / κ) - 6 + κ := by
  have ht : 0 < 6 / κ := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hd ht)
  rw [Real.log_div hd.ne' ht.ne'] at h
  have he : 6 * (d / (6 / κ)) = κ * d := by field_simp
  nlinarith only [h, he]

theorem logarithmic_block_bound {r s C C' : ℝ} {J j : ℕ}
    (hr : 0 < r) (hC : 1 ≤ C) (hJ : 0 < J) (hj : j < J)
    (hCp : Real.log C + 6 * Real.log (6 / kappa r) - 6 + kappa r ≤ C')
    (hslope : kappa r ≤ (s - C') / J) :
    0 < (j + 1 : ℝ) * (s - C') / J ∧
    (j + 1 : ℝ) * (s - C') / J ≤ blockLog s C J j ∧ blockLog s C J j ≤ s := by
  have hκ := kappa_pos hr
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hd : 1 ≤ J - j := by omega
  have hdr : (1 : ℝ) ≤ (J - j : ℕ) := by exact_mod_cast hd
  have heq : (j + 1 : ℝ) + ((J - j : ℕ) - 1 : ℝ) = J := by
    rw [Nat.cast_sub hj.le]; ring
  have hlog := concave_log_bound hκ (lt_of_lt_of_le zero_lt_one hdr)
  have hm := mul_le_mul_of_nonneg_left hslope (sub_nonneg.mpr hdr)
  have hid : (j + 1 : ℝ) * (s - C') / J =
      s - C' - ((J - j : ℕ) - 1 : ℝ) * ((s - C') / J) := by
    apply (div_eq_iff hJr.ne').mpr
    field_simp
    linear_combination (s - C') * heq
  have hsc : 0 < s - C' := (div_pos_iff.mp (lt_of_lt_of_le hκ hslope)).resolve_right
    (by intro h; linarith only [h.2, hJr]) |>.1
  refine ⟨by positivity, ?_, ?_⟩
  · unfold blockLog
    rw [hid]
    linarith only [hlog, hm, hCp]
  · have hlogd := Real.log_nonneg hdr
    have hlogC := Real.log_nonneg hC
    unfold blockLog
    linarith only [hlogd, hlogC]

theorem floor_block_inequality {V s C C' : ℝ} {J j : ℕ}
    (hV : 0 ≤ V) (hs : 1 < s) (hJ : 0 < J)
    (hL : 0 ≤ blockLog s C J j)
    (hlower : (j + 1 : ℝ) * (s - C') / J ≤ blockLog s C J j)
    (hupper : blockLog s C J j ≤ s) :
    (1 - 1 / s) * (V / J) * (s - C') - s ≤
      (qBlock V s j : ℝ) * blockLog s C J j := by
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hj1 : (0 : ℝ) < j + 1 := by positivity
  have hfactor : 0 ≤ 1 - 1 / s := by
    have := (div_le_one (by linarith only [hs] : 0 < s)).mpr hs.le
    linarith only [this]
  have hf := (Nat.sub_one_lt_floor ((1 - 1 / s) * V / (j + 1 : ℝ))).le
  have ht : 0 ≤ (1 - 1 / s) * V / (j + 1 : ℝ) := by positivity
  have hm := mul_le_mul_of_nonneg_right hf hL
  have hn := mul_le_mul_of_nonneg_left hlower ht
  have heq : (1 - 1 / s) * V / (j + 1 : ℝ) *
      ((j + 1 : ℝ) * (s - C') / J) = (1 - 1 / s) * (V / J) * (s - C') := by
    field_simp
  rw [heq] at hn
  change _ ≤ (qBlock V s j : ℝ) * _ at hm
  nlinarith only [hm, hn, hupper]

theorem high_tail_convergence {r V s C C' C1 : ℝ} {J j : ℕ}
    (hV : 0 < V) (hs : 1 < s) (hJ : 0 < J) (hCp : 0 ≤ C')
    (hC1 : C' + 12 ≤ C1) (hgap : C1 ≤ s - r * J)
    (hsmall : s * J / V ≤ 1)
    (hfloor : (1 - 1 / s) * (V / J) * (s - C') - s ≤
      (qBlock V s j : ℝ) * blockLog s C J j) :
    8 * (V / J) ≤ (qBlock V s j : ℝ) * blockLog s C J j - r * V := by
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hsp : 0 < s := by linarith only [hs]
  have hratio : s ≤ V / J := by
    have ht := (div_le_iff₀ hV).mp hsmall
    exact (le_div_iff₀ hJr).mpr (by nlinarith only [ht])
  have hid : (1 - 1 / s) * (s - C') = s - C' - 1 + C' / s := by
    field_simp; ring
  have hl : s - C' - 1 ≤ (1 - 1 / s) * (s - C') := by
    rw [hid]; exact le_add_of_nonneg_right (div_nonneg hCp hsp.le)
  have hm := mul_le_mul_of_nonneg_left hl (le_of_lt (div_pos hV hJr))
  have hrV : r * V = (V / J) * (r * J) := by field_simp
  rw [hrV]
  have hmargin : 10 ≤ s - C' - 1 - r * J := by linarith only [hC1, hgap]
  have hm2 := mul_le_mul_of_nonneg_left hmargin (le_of_lt (div_pos hV hJr))
  linear_combination hfloor + hm + hm2 + hratio + (div_nonneg hV.le hJr.le)

theorem z_one_add_log_inv_le_one {z : ℝ} (hz : 0 < z) (_hz1 : z ≤ 1) :
    z * (1 + Real.log (1 / z)) ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr hz)
  have hm := mul_le_mul_of_nonneg_left h hz.le
  have he : z * (1 / z) = 1 := by field_simp
  nlinarith only [hm, he]

/-- Explicit sufficient large-parameter conditions; all hold eventually. -/
structure MiddleParameters (r b C1 a : ℝ) : Prop where
  one_le : 1 ≤ a
  log_margin : (r + 1) * Real.log a + C1 ≤ r * a / 2
  scale_margin : (r + 2) * Real.log a ≤ r * a
  constant_margin : r * b + C1 ≤ r * a

theorem middle_parameters_eventually {r : ℝ} (hr : 0 < r) (b C1 : ℝ) :
    ∀ᶠ a : ℝ in Filter.atTop, MiddleParameters r b C1 a := by
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ),
    eventually_linear_log (by linarith only [hr] : 0 < r / 2) (r + 1) C1,
    eventually_linear_log hr (r + 2) 0, eventually_linear_log hr 0 (r * b + C1)]
    with a ha h1 h2 h3
  exact ⟨ha, by linarith only [h1], by linarith only [h2], by linarith only [h3]⟩

theorem middle_scale_controls {r a b C1 V s : ℝ} {J : ℕ}
    (hr : 0 < r) (hV : 0 < V) (hs : s = Real.log V)
    (hp : MiddleParameters r b C1 a) (hupper : (J : ℝ) ≤ a - Real.log a + b)
    (hlower : Real.log (E r a) ≤ s) (hmiddle : s - r * J < C1) :
    a ≤ 2 * J ∧ V ≤ Real.exp (C1 + r * b) * U r a ∧
      r * J - s ≤ Real.log (U r a / V) + r * b ∧ s ≤ 2 * r * E r a := by
  have ha : 0 < a := lt_of_lt_of_le zero_lt_one hp.one_le
  have hloga := Real.log_nonneg hp.one_le
  have hslow : r * a - (r + 1) * Real.log a ≤ s := by simpa only [log_E] using hlower
  have hJlow : a ≤ 2 * J := by nlinarith only [hslow, hmiddle, hp.log_margin, hr]
  have hJu := mul_le_mul_of_nonneg_left hupper hr.le
  have hgap : r * J - s ≤ Real.log (U r a / V) + r * b := by
    rw [Real.log_div (U_pos r a).ne' hV.ne', log_U, ← hs]
    linarith only [hJu]
  have hVbound : V ≤ Real.exp (C1 + r * b) * U r a := by
    rw [← Real.exp_log hV, U, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [← hs]
    linarith only [hJu, hmiddle]
  have haE : a ≤ E r a := by
    calc
      a = Real.exp (Real.log a) := (Real.exp_log ha).symm
      _ ≤ E r a := Real.exp_le_exp.mpr (by
        linarith only [hp.scale_margin])
  have hlognonneg := mul_nonneg hr.le hloga
  have hsbound : s ≤ 2 * r * a := by
    linarith only [hJu, hmiddle, hp.constant_margin, hlognonneg]
  have hm := mul_le_mul_of_nonneg_left haE (by linarith only [hr] : 0 ≤ 2 * r)
  exact ⟨hJlow, hVbound, hgap, hsbound.trans hm⟩

theorem scale_log_budget {V U0 K D : ℝ} (hV : 0 < V) (hU : 0 < U0)
    (hK : 1 ≤ K) (hD : 0 ≤ D) (hVK : V ≤ K * U0) :
    V * (Real.log (U0 / V) + D) ≤ K * (D + 1) * U0 := by
  have hK0 : 0 ≤ K := le_trans zero_le_one hK
  by_cases hVU : V ≤ U0
  · have hz : 0 < V / U0 := div_pos hV hU
    have hz1 : V / U0 ≤ 1 := (div_le_one hU).mpr hVU
    have hzlog := z_one_add_log_inv_le_one hz hz1
    have he : 1 / (V / U0) = U0 / V := by field_simp
    rw [he] at hzlog
    have hm := (div_le_iff₀ hU).mp (show V * (1 + Real.log (U0 / V)) / U0 ≤ 1 by
      convert hzlog using 1; ring)
    have hVD := mul_le_mul_of_nonneg_right hVU hD
    have hKU : (D + 1) * U0 ≤ K * (D + 1) * U0 := by
      have ht := mul_le_mul_of_nonneg_right hK
        (mul_nonneg (by linarith only [hD] : 0 ≤ D + 1) hU.le)
      nlinarith only [ht]
    nlinarith only [hm, hVD, hKU, hV]
  · have hlog : Real.log (U0 / V) ≤ 0 :=
      Real.log_nonpos (div_nonneg hU.le hV.le) ((div_le_one hV).mpr (le_of_not_ge hVU))
    have hm := mul_nonpos_of_nonneg_of_nonpos hV.le hlog
    have hVD := mul_le_mul_of_nonneg_right hVK hD
    have hKU : 0 ≤ K * U0 := mul_nonneg hK0 hU.le
    nlinarith only [hm, hVD, hKU, hV]

/-- Closed-form deficit constant, independent of a, y, V and j. -/
noncomputable def deficitConstant (r b C' C1 : ℝ) : ℝ :=
  2 * Real.exp (C1 + r * b) * (C' + 1 + r * b + 1) + 2 * r

theorem middle_band_deficit {r a b V s C C' C1 : ℝ} {J j : ℕ}
    (hr : 0 < r) (ha : 0 < a) (hV : 0 < V) (hs : 1 < s) (hJ : 0 < J)
    (hb : 0 ≤ b) (hCp : 0 ≤ C') (hC1 : 0 ≤ C1)
    (hJscale : a ≤ 2 * J) (hVscale : V ≤ Real.exp (C1 + r * b) * U r a)
    (hgap : r * J - s ≤ Real.log (U r a / V) + r * b)
    (hsscale : s ≤ 2 * r * E r a)
    (hfloor : (1 - 1 / s) * (V / J) * (s - C') - s ≤
      (qBlock V s j : ℝ) * blockLog s C J j) :
    r * V - (qBlock V s j : ℝ) * blockLog s C J j ≤ deficitConstant r b C' C1 * E r a := by
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hsp : 0 < s := by linarith only [hs]
  have hid : (1 - 1 / s) * (s - C') = s - C' - 1 + C' / s := by field_simp; ring
  have hl : s - C' - 1 ≤ (1 - 1 / s) * (s - C') := by
    rw [hid]; exact le_add_of_nonneg_right (div_nonneg hCp hsp.le)
  have hm := mul_le_mul_of_nonneg_left hl (div_nonneg hV.le hJr.le)
  have hf : r * V - (qBlock V s j : ℝ) * blockLog s C J j ≤
      (V / J) * (r * J - s + C' + 1) + s := by
    have he : (V / J) * (r * J) = r * V := by field_simp
    linear_combination hfloor + hm - he
  let Z := Real.log (U r a / V) + (C' + 1 + r * b)
  have hfg : r * V - (qBlock V s j : ℝ) * blockLog s C J j ≤ (V / J) * Z + s := by
    have ht := mul_le_mul_of_nonneg_left hgap (div_nonneg hV.le hJr.le)
    dsimp [Z]; nlinarith only [hf, ht]
  have hK : 1 ≤ Real.exp (C1 + r * b) := Real.one_le_exp_iff.mpr (by positivity)
  have hD : 0 ≤ C' + 1 + r * b := by positivity
  have hbudget := scale_log_budget hV (U_pos r a) hK hD hVscale
  by_cases hZ : 0 ≤ Z
  · have hratio : V / J ≤ 2 * V / a := by
      apply (div_le_div_iff₀ hJr ha).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hJscale hV.le]
    have ht := mul_le_mul_of_nonneg_right hratio hZ
    have hbud := mul_le_mul_of_nonneg_left hbudget (le_of_lt (div_pos (by norm_num : (0 : ℝ) < 2) ha))
    rw [E_eq_U_div ha] at hsscale ⊢
    unfold deficitConstant
    dsimp [Z] at ht hfg
    linear_combination hfg + ht + hbud + hsscale
  · have ht := mul_nonpos_of_nonneg_of_nonpos (div_nonneg hV.le hJr.le) (le_of_not_ge hZ)
    have hpos : 0 ≤ 2 * Real.exp (C1 + r * b) * (C' + 1 + r * b + 1) * E r a :=
      mul_nonneg (by positivity) (E_pos r a).le
    unfold deficitConstant
    nlinarith only [hfg, ht, hsscale, hpos]

end MertensRH




namespace MertensRH
open Finset

noncomputable def fejerEnvelope (r B V s C : ℝ) (J : ℕ) : ℝ :=
  B * Real.exp (-2 * V) + ∑ j ∈ Ico 1 J,
    B * Real.exp (r * V - (qBlock V s j : ℝ) * blockLog s C J j)

lemma fejerEnvelope_nonneg {r B V s C : ℝ} {J : ℕ} (hB : 0 ≤ B) :
    0 ≤ fejerEnvelope r B V s C J := by
  exact add_nonneg (mul_nonneg hB (Real.exp_nonneg _))
    (sum_nonneg (fun _ _ => mul_nonneg hB (Real.exp_nonneg _)))

theorem fejer_envelope_le {r B V s C M : ℝ} {J : ℕ} (hB : 0 ≤ B)
    (hfirst : -2 * V ≤ M)
    (hblocks : ∀ j ∈ Ico 1 J, r * V - (qBlock V s j : ℝ) * blockLog s C J j ≤ M) :
    fejerEnvelope r B V s C J ≤ B * ((J : ℝ) + 1) * Real.exp M := by
  have h0 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hfirst) hB
  have h1 := sum_le_sum (s := Ico 1 J) (fun j hj =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hblocks j hj)) hB)
  have hcard : ((Ico 1 J).card : ℝ) ≤ (J : ℝ) := by
    exact_mod_cast (show (Ico 1 J).card ≤ J by simp)
  simp only [sum_const, nsmul_eq_mul] at h1
  have hm := mul_le_mul_of_nonneg_right hcard (mul_nonneg hB (Real.exp_nonneg M))
  unfold fejerEnvelope
  nlinarith only [h0, h1, hm]

theorem high_fejer_envelope {r B V s C : ℝ} {J : ℕ} (hB : 0 ≤ B)
    (hV : 1 ≤ V) (hJ : 0 < J) (hJsqrt : (J : ℝ) ≤ Real.sqrt V)
    (hblocks : ∀ j ∈ Ico 1 J,
      8 * (V / J) ≤ (qBlock V s j : ℝ) * blockLog s C J j - r * V) :
    fejerEnvelope r B V s C J ≤ 2 * B * Real.exp (-Real.sqrt V) := by
  have hVp : 0 ≤ V := le_trans zero_le_one hV
  have hroot := Real.sqrt_nonneg V
  have hsquare := Real.sq_sqrt hVp
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hratio : Real.sqrt V ≤ V / J := by
    apply (le_div_iff₀ hJr).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hJsqrt hroot, hsquare]
  have hfirst : Real.exp (-2 * V) ≤ Real.exp (-Real.sqrt V) := by
    apply Real.exp_le_exp.mpr
    have hrootle : Real.sqrt V ≤ V := by
      nlinarith only [sq_nonneg (Real.sqrt V - 1), hsquare, hV]
    linarith only [hrootle, hV]
  have hexp : (J : ℝ) ≤ Real.exp (Real.sqrt V) := by
    have ht := Real.add_one_le_exp (Real.sqrt V)
    linarith only [hJsqrt, ht]
  have hb : ∑ j ∈ Ico 1 J, B * Real.exp (r * V - (qBlock V s j : ℝ) * blockLog s C J j) ≤
      (J : ℝ) * B * Real.exp (-8 * Real.sqrt V) := by
    have ht := sum_le_sum (s := Ico 1 J) fun j hj => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith only [hblocks j hj, hratio] :
        r * V - (qBlock V s j : ℝ) * blockLog s C J j ≤ -8 * Real.sqrt V)) hB
    have hcard : ((Ico 1 J).card : ℝ) ≤ (J : ℝ) := by
      exact_mod_cast (show (Ico 1 J).card ≤ J by simp)
    simp only [sum_const, nsmul_eq_mul] at ht
    have hm := mul_le_mul_of_nonneg_right hcard (mul_nonneg hB (Real.exp_nonneg (-8 * Real.sqrt V)))
    nlinarith only [ht, hm]
  have hprod : (J : ℝ) * Real.exp (-8 * Real.sqrt V) ≤ Real.exp (-Real.sqrt V) := by
    calc
      _ ≤ Real.exp (Real.sqrt V) * Real.exp (-8 * Real.sqrt V) :=
        mul_le_mul_of_nonneg_right hexp (Real.exp_nonneg _)
      _ = Real.exp (-7 * Real.sqrt V) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hroot])
  have hb' := mul_le_mul_of_nonneg_left hprod hB
  have hf := mul_le_mul_of_nonneg_left hfirst hB
  unfold fejerEnvelope
  nlinarith only [hb, hb', hf]

end MertensRH




namespace MertensRH
open Filter

structure MomentConstants (r : ℝ) where
  C0 : ℝ
  B : ℝ
  C : ℝ
  Cp : ℝ
  C1 : ℝ
  r_pos : 0 < r
  C0_pos : 0 < C0
  B_pos : 0 < B
  C_one_le : 1 ≤ C
  Cp_nonneg : 0 ≤ Cp
  Cp_bound : Real.log C + 6 * Real.log (6 / kappa r) - 6 + kappa r ≤ Cp
  C1_bound : Cp + 12 ≤ C1

noncomputable def momentBandwidth {r : ℝ} (c : MomentConstants r) : ℝ :=
  max 0 (Real.log (2 * bandwidthConstant c.C0))

structure GoodMomentParameter {r : ℝ} (c : MomentConstants r) (a : ℝ) : Prop where
  one_le : 1 ≤ a
  exp_two_le : Real.exp 2 ≤ a
  bandwidth_le : momentBandwidth c ≤ a
  le_scale : a ≤ E r a
  middle : MiddleParameters r (momentBandwidth c) c.C1 a
  dynamic : ∀ y V : ℝ, ∀ hy : 0 < y, ∀ hV : 0 < V, V ≤ 2 * c.C0 * y →
    (leastJ a y V hy hV : ℝ) ≤ a - Real.log a + momentBandwidth c
  slope : ∀ s : ℝ, ∀ J : ℕ, 0 < J → (J : ℝ) ≤ a - Real.log a + momentBandwidth c →
    Real.log (E r a) ≤ s → kappa r ≤ (s - c.Cp) / J
  log_sqrt : ∀ V ≥ E r a, Real.log V ≤ kappa r * Real.sqrt V

theorem exists_log_sqrt_threshold {κ : ℝ} (hκ : 0 < κ) :
    ∃ V0 : ℝ, ∀ V ≥ V0, 1 ≤ V → Real.log V ≤ κ * Real.sqrt V := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound hκ
  obtain ⟨V0, h0⟩ := eventually_atTop.mp h
  refine ⟨V0, ?_⟩
  intro V hV hV1
  have ht := h0 V hV
  have hVp : 0 < V := lt_of_lt_of_le zero_lt_one hV1
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hV1),
    abs_of_pos (Real.rpow_pos_of_pos hVp (1 / 2 : ℝ)), ← Real.sqrt_eq_rpow, abs_of_nonneg (Real.sqrt_nonneg V)] using ht

theorem good_moment_eventually {r : ℝ} (c : MomentConstants r) :
    ∀ᶠ a : ℝ in atTop, GoodMomentParameter c a := by
  obtain ⟨a1, _, h1⟩ := exists_dynamic_log_threshold c.C0_pos
  obtain ⟨a2, _, h2⟩ := exists_uniform_slope_threshold c.r_pos (momentBandwidth c) c.Cp
  obtain ⟨V0, hV0⟩ := exists_log_sqrt_threshold (kappa_pos c.r_pos)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (Real.exp 2),
    eventually_ge_atTop (momentBandwidth c), eventually_ge_atTop a1,
    eventually_ge_atTop a2, eventually_ge_atTop V0,
    middle_parameters_eventually c.r_pos (momentBandwidth c) c.C1,
    eventually_linear_log c.r_pos (r + 2) 0] with a ha haexp hab ha1 ha2 haV hm hl
  have hap : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have haE : a ≤ E r a := by
    calc
      a = Real.exp (Real.log a) := (Real.exp_log hap).symm
      _ ≤ E r a := Real.exp_le_exp.mpr (by linarith only [hl])
  refine ⟨ha, haexp, hab, haE, hm, ?_, ?_, ?_⟩
  · intro y V hy hV hmax
    exact (h1 a ha1 y V hy hV hmax).trans
      (by dsimp [momentBandwidth]; linarith only [le_max_right 0 (Real.log (2 * bandwidthConstant c.C0))])
  · intro s J hJ hu hs
    exact h2 a ha2 s J hJ hu (by simpa only [log_E] using hs)
  · intro V hV
    exact hV0 V (haV.trans (haE.trans hV)) (ha.trans (haE.trans hV))

noncomputable def goodThreshold {r : ℝ} (c : MomentConstants r) : ℝ :=
  Classical.choose (eventually_atTop.mp (good_moment_eventually c))

theorem goodThreshold_spec {r : ℝ} (c : MomentConstants r) {a : ℝ}
    (ha : goodThreshold c ≤ a) : GoodMomentParameter c a :=
  Classical.choose_spec (eventually_atTop.mp (good_moment_eventually c)) a ha

theorem good_parameter_witness {r : ℝ} (c : MomentConstants r) :
    ∃ a : ℝ, goodThreshold c < a ∧ GoodMomentParameter c a :=
  ⟨goodThreshold c + 1, by linarith, goodThreshold_spec c (by linarith)⟩

end MertensRH




namespace MertensRH
open MeasureTheory Set

noncomputable def highKernel : ℝ → ℝ :=
  (Ioi 0).indicator (fun V => Real.exp (-Real.sqrt V))
noncomputable def highTailMass : ℝ := ∫ V : ℝ, highKernel V

theorem highKernel_integrable : Integrable highKernel := by
  apply (integrable_indicator_iff measurableSet_Ioi).mpr
  simpa only [Real.rpow_zero, one_mul, Real.sqrt_eq_rpow] using
    (integrableOn_rpow_mul_exp_neg_rpow (by norm_num : (-1 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 1 / 2))

lemma highKernel_nonneg (V : ℝ) : 0 ≤ highKernel V := by
  exact indicator_nonneg (fun _ _ => (Real.exp_nonneg _)) _
lemma highTailMass_nonneg : 0 ≤ highTailMass :=
  integral_nonneg highKernel_nonneg

theorem layered_integral_bound {f : ℝ → ℝ} {A B M : ℝ}
    (hf : Integrable f) (hM : 0 ≤ M)
    (hdom : ∀ V, f V ≤ (Icc 0 M).indicator (fun _ => A) V + 2 * B * highKernel V) :
    (∫ V : ℝ, f V) ≤ A * M + 2 * B * highTailMass := by
  have hmid : Integrable ((Icc 0 M).indicator (fun _ : ℝ => A)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr continuous_const.integrableOn_Icc
  have hhigh := highKernel_integrable.const_mul (2 * B)
  have hm := integral_mono hf (hmid.add hhigh) hdom
  simp only [Pi.add_apply] at hm
  rw [integral_add hmid hhigh, integral_indicator_const _ measurableSet_Icc,
    integral_const_mul, Real.volume_real_Icc_of_le hM] at hm
  simpa only [sub_zero, smul_eq_mul, mul_comm M A, highTailMass] using hm

theorem absorb_layered_cost {r a B K D m : ℝ} (hr : 0 < r) (hB : 0 ≤ B)
    (hK : 0 ≤ K) (hD : 0 ≤ D) (ha : 1 ≤ a) (haE : a ≤ E r a)
    (hm : m ≤ Real.exp (r * E r a) + r *
      (B * (2 * a + 1) * Real.exp (D * E r a) * (K * U r a) + 2 * B * highTailMass)) :
    m ≤ Real.exp ((r + D + 6 + r * B * K + 2 * r * B * highTailMass) * E r a) := by
  let e := E r a
  let P := r * B * K
  let Q := 2 * r * B * highTailMass
  let W := r + D + 3 + P + Q
  have he : 1 ≤ e := ha.trans haE
  have hep : 0 ≤ e := zero_le_one.trans he
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; exact mul_nonneg (by positivity) highTailMass_nonneg
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hcoeff (v : ℝ) (hv : 0 ≤ v) : v ≤ Real.exp (v * e) := by
    have h0 := Real.add_one_le_exp v
    have h1 := Real.exp_le_exp.mpr (le_mul_of_one_le_right hv he)
    linarith only [h0, h1]
  have haexp : 2 * a + 1 ≤ Real.exp (2 * e) := by
    have h := Real.add_one_le_exp (2 * e)
    change a ≤ e at haE
    linarith only [haE, h]
  have hU : U r a ≤ Real.exp (r * e) := by
    unfold U
    apply Real.exp_le_exp.mpr
    have hlog := mul_nonneg hr.le (Real.log_nonneg ha)
    have hm' := mul_le_mul_of_nonneg_left haE hr.le
    linarith only [hlog, hm']
  have hproduct : P * (2 * a + 1) * U r a * Real.exp (D * e) ≤
      Real.exp ((P + 2 + r + D) * e) := by
    calc
      _ ≤ Real.exp (P * e) * Real.exp (2 * e) * Real.exp (r * e) * Real.exp (D * e) := by
        have h1 := mul_le_mul (hcoeff P hP) haexp
          (by linarith only [ha] : 0 ≤ 2 * a + 1) (Real.exp_nonneg _)
        have h2 := mul_le_mul h1 hU (U_pos r a).le
          (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
        exact mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hPexp : P * (2 * a + 1) * U r a * Real.exp (D * e) ≤ Real.exp (W * e) := by
    apply hproduct.trans
    apply Real.exp_le_exp.mpr
    dsimp [W]
    nlinarith only [mul_nonneg hQ hep, hep]
  have hQexp : Q ≤ Real.exp (W * e) := by
    apply (hcoeff Q hQ).trans
    apply Real.exp_le_exp.mpr
    dsimp [W]
    have hpos : 0 ≤ r + D + 3 + P := by positivity
    nlinarith only [mul_nonneg hpos hep]
  have hrExp : Real.exp (r * e) ≤ Real.exp (W * e) := by
    apply Real.exp_le_exp.mpr
    dsimp [W]
    have hpos : 0 ≤ D + 3 + P + Q := by positivity
    nlinarith only [mul_nonneg hpos hep]
  have hm' : m ≤ 3 * Real.exp (W * e) := by
    dsimp [P, Q] at hPexp hQexp
    change m ≤ Real.exp (r * e) + r *
      (B * (2 * a + 1) * Real.exp (D * e) * (K * U r a) + 2 * B * highTailMass) at hm
    nlinarith only [hm, hPexp, hQexp, hrExp]
  have hthree : (3 : ℝ) ≤ Real.exp (3 * e) := by
    have hh := Real.add_one_le_exp (3 * e)
    linarith only [hh, he]
  calc
    m ≤ 3 * Real.exp (W * e) := hm'
    _ ≤ Real.exp (3 * e) * Real.exp (W * e) :=
      mul_le_mul_of_nonneg_right hthree (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [W, P, Q, e]; ring

end MertensRH




namespace MertensRH
open Finset

noncomputable def middleK {r : ℝ} (c : MomentConstants r) : ℝ :=
  Real.exp (c.C1 + r * momentBandwidth c)
noncomputable def middleD {r : ℝ} (c : MomentConstants r) : ℝ :=
  deficitConstant r (momentBandwidth c) c.Cp c.C1

lemma middleD_nonneg {r : ℝ} (c : MomentConstants r) : 0 ≤ middleD c := by
  have hb : 0 ≤ momentBandwidth c := le_max_left _ _
  have hr := c.r_pos
  have hcp := c.Cp_nonneg
  unfold middleD deficitConstant
  positivity

theorem block_tail_controls {r a y V : ℝ} (c : MomentConstants r)
    (hp : GoodMomentParameter c a) (hy : 0 < y) (hV : 0 < V)
    (hEV : E r a ≤ V) (hVmax : V ≤ 2 * c.C0 * y) :
    fejerEnvelope r c.B V (Real.log V) c.C (leastJ a y V hy hV) ≤
      (if V ≤ middleK c * U r a then
        c.B * (2 * a + 1) * Real.exp (middleD c * E r a) else 0) +
      2 * c.B * Real.exp (-Real.sqrt V) := by
  have hB := c.B_pos
  have ha0 : 0 ≤ a := zero_le_one.trans hp.one_le
  let J := leastJ a y V hy hV
  let s := Real.log V
  have hJ4 : 4 ≤ J := (leastJ_spec a hy hV).1
  have hJ : 0 < J := by omega
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hJu := hp.dynamic y V hy hV hVmax
  have hslow : Real.log (E r a) ≤ s := Real.log_le_log (E_pos r a) hEV
  have hslope := hp.slope s J hJ hJu hslow
  have hV1 : 1 ≤ V := hp.one_le.trans (hp.le_scale.trans hEV)
  have hs2 : 2 ≤ s := by
    have hh := Real.log_le_log (Real.exp_pos 2) (hp.exp_two_le.trans (hp.le_scale.trans hEV))
    simpa only [Real.log_exp] using hh
  have hs : 1 < s := by linarith only [hs2]
  have hk := kappa_pos c.r_pos
  have hκJ := (le_div_iff₀ hJr).mp hslope
  have hlogroot := hp.log_sqrt V hEV
  have hJsqrt : (J : ℝ) ≤ Real.sqrt V := by
    apply (mul_le_mul_iff_of_pos_left hk).mp
    change kappa r * (J : ℝ) ≤ kappa r * Real.sqrt V
    dsimp [s] at hκJ
    linarith only [hκJ, hlogroot, c.Cp_nonneg]
  have hfloor (j : ℕ) (hj : j ∈ Ico 1 J) :
      (1 - 1 / s) * (V / J) * (s - c.Cp) - s ≤
        (qBlock V s j : ℝ) * blockLog s c.C J j := by
    have hh := logarithmic_block_bound c.r_pos c.C_one_le hJ (mem_Ico.mp hj).2 c.Cp_bound hslope
    exact floor_block_inequality hV.le hs hJ (hh.1.le.trans hh.2.1) hh.2.1 hh.2.2
  have hb : 0 ≤ momentBandwidth c := le_max_left _ _
  have hC1 : 0 ≤ c.C1 := by linarith only [c.C1_bound, c.Cp_nonneg]
  by_cases hhigh : c.C1 ≤ s - r * J
  · have hlogle : s ≤ Real.sqrt V := by
      have hκ1 : kappa r ≤ 1 := (min_le_right _ _).trans (by norm_num)
      have hm := mul_le_mul_of_nonneg_right hκ1 (Real.sqrt_nonneg V)
      linarith only [hlogroot, hm]
    have hsmall : s * J / V ≤ 1 := by
      apply (div_le_one hV).mpr
      have hm := mul_le_mul hlogle hJsqrt hJr.le (Real.sqrt_nonneg V)
      nlinarith only [hm, Real.sq_sqrt hV.le]
    have hh := high_fejer_envelope c.B_pos.le hV1 hJ hJsqrt (fun j hj =>
      high_tail_convergence hV hs hJ c.Cp_nonneg c.C1_bound hhigh hsmall (hfloor j hj))
    have hmid : 0 ≤ (if V ≤ middleK c * U r a then
        c.B * (2 * a + 1) * Real.exp (middleD c * E r a) else 0) := by
      split_ifs <;> positivity
    exact hh.trans (le_add_of_nonneg_left hmid)
  · have hm := middle_scale_controls c.r_pos hV rfl hp.middle hJu hslow (lt_of_not_ge hhigh)
    have hblocks (j : ℕ) (hj : j ∈ Ico 1 J) :
        r * V - (qBlock V s j : ℝ) * blockLog s c.C J j ≤ middleD c * E r a :=
      middle_band_deficit c.r_pos (lt_of_lt_of_le zero_lt_one hp.one_le) hV hs hJ hb
        c.Cp_nonneg hC1 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2 (hfloor j hj)
    have hJ2a : (J : ℝ) ≤ 2 * a := by
      have hlog := Real.log_nonneg hp.one_le
      linarith only [hJu, hp.bandwidth_le, hlog]
    have hh := fejer_envelope_le c.B_pos.le
      (show -2 * V ≤ middleD c * E r a by
        have ht := mul_nonneg (middleD_nonneg c) (E_pos r a).le
        linarith only [ht, hV]) hblocks
    have hscale : V ≤ middleK c * U r a := hm.2.1
    rw [ite_eq_left hscale]
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add_right hJ2a 1) c.B_pos.le)
      (Real.exp_nonneg (middleD c * E r a))
    have ht : 0 ≤ 2 * c.B * Real.exp (-Real.sqrt V) := by positivity
    linarith only [hh, hmul, ht]

end MertensRH




namespace MertensRH
open MeasureTheory Set

noncomputable def momentConstant {r : ℝ} (c : MomentConstants r) : ℝ :=
  r + middleD c + 6 + r * c.B * middleK c + 2 * r * c.B * highTailMass

lemma momentConstant_nonneg {r : ℝ} (c : MomentConstants r) : 0 ≤ momentConstant c := by
  have hr := c.r_pos
  have hB := c.B_pos
  have hD := middleD_nonneg c
  have hK : 0 ≤ middleK c := (Real.exp_nonneg _)
  have hH := highTailMass_nonneg
  unfold momentConstant
  positivity

end MertensRH

namespace SingleLinePrime
open Finset MeasureTheory Set Complex
open scoped BigOperators

noncomputable def freq (S : Finset ℕ) (k : ℕ → ℕ) := ∏ p ∈ S, p ^ k p
noncomputable def coeff (S : Finset ℕ) (c : ℕ → ℂ) (k : ℕ → ℕ) : ℂ :=
  Nat.multinomial S k * ∏ p ∈ S, c p ^ k p

theorem factor_freq {S : Finset ℕ} (hp : ∀ p ∈ S, Nat.Prime p) (k : ℕ → ℕ)
    (n : ℕ) (hn : n ∈ S) : (freq S k).factorization n = k n := by
  classical
  unfold freq
  rw [Nat.factorization_prod_apply (fun p h => pow_ne_zero _ (hp p h).ne_zero)]
  apply Eq.trans (Finset.sum_congr rfl (g := fun p => if p = n then k n else 0) ?_)
  · simp [hn]
  · intro p h
    rw [Nat.Prime.factorization_pow (hp p h)]
    by_cases e : p = n <;> simp [e]

theorem freq_inj {S : Finset ℕ} (hp : ∀ p ∈ S, Nat.Prime p) {q : ℕ} :
    Set.InjOn (freq S) (piAntidiag S q : Set (ℕ → ℕ)) := by
  intro k hk l hl e
  funext p
  by_cases h : p ∈ S
  · rw [← factor_freq hp k p h, e, factor_freq hp l p h]
  · rw [show k p = 0 from not_imp_comm.mp ((mem_piAntidiag.mp hk).2 p) h,
      show l p = 0 from not_imp_comm.mp ((mem_piAntidiag.mp hl).2 p) h]

theorem coeff_sq_sum (S : Finset ℕ) (c : ℕ → ℂ) (q : ℕ) :
    ∑ k ∈ piAntidiag S q, ‖coeff S c k‖ ^ 2 ≤
      q.factorial * (∑ p ∈ S, ‖c p‖ ^ 2) ^ q := by
  classical
  rw [Finset.sum_pow_eq_sum_piAntidiag, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hm : Nat.multinomial S k ≤ q.factorial := by
    unfold Nat.multinomial
    rw [(mem_piAntidiag.mp hk).1]
    apply Nat.div_le_self
  have hm' : (Nat.multinomial S k : ℝ) ≤ q.factorial := by exact_mod_cast hm
  have he : (∏ p ∈ S, ‖c p‖ ^ k p) ^ 2 = ∏ p ∈ S, (‖c p‖ ^ 2) ^ k p := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun p _ => by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  simp only [coeff, norm_mul, Complex.norm_natCast, norm_prod, norm_pow, mul_pow, he]
  rw [sq, mul_assoc]
  gcongr

noncomputable def phase (n : ℕ) (t : ℝ) : ℂ := (n : ℂ) ^ (-(t : ℂ) * I)

theorem phase_formula {n : ℕ} (hn : 0 < n) (t : ℝ) :
    phase n t = Complex.exp ((Real.log n : ℂ) * (-(t : ℂ) * I)) := by
  have he : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [phase, Complex.cpow_def_of_ne_zero he]
  congr 2
  exact (Complex.ofReal_log (by positivity : (0 : ℝ) ≤ n)).symm

theorem phase_freq {S : Finset ℕ} (hp : ∀ p ∈ S, Nat.Prime p) (k : ℕ → ℕ) (t : ℝ) :
    phase (freq S k) t = ∏ p ∈ S, (phase p t) ^ k p := by
  classical
  unfold freq
  rw [phase_formula (Finset.prod_pos (fun p h => pow_pos (hp p h).pos _))]
  push_cast
  rw [Real.log_prod (fun p h => pow_ne_zero _ (by exact_mod_cast (hp p h).ne_zero))]
  push_cast
  rw [Finset.sum_mul, Complex.exp_sum]
  refine Finset.prod_congr rfl (fun p h => ?_)
  rw [phase_formula (hp p h).pos, Real.log_pow, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

theorem block_expand {S : Finset ℕ} (hp : ∀ p ∈ S, Nat.Prime p) (c : ℕ → ℂ) (q : ℕ) (t : ℝ) :
    (∑ p ∈ S, c p * phase p t) ^ q =
      ∑ k ∈ piAntidiag S q, coeff S c k * phase (freq S k) t := by
  classical
  rw [Finset.sum_pow_eq_sum_piAntidiag]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [coeff, phase_freq hp, mul_pow, Finset.prod_mul_distrib, mul_assoc]

end SingleLinePrime

namespace SingleLinePrime
open Finset MeasureTheory Set Complex

private lemma spacing {n m : ℕ} {T : ℝ} (hn : 0 < n) (hm : 0 < m) (hnT : (n : ℝ) ≤ T)
    (hmT : (m : ℝ) ≤ T) (he : n ≠ m) : 1 ≤ 2*T*|Real.log ((n : ℝ)/m)| := by
  have aux (a b : ℕ) (hab : a < b) (ha : 0 < a) (hb : (b : ℝ) ≤ T) :
      1 ≤ 2*T*Real.log ((b : ℝ)/a) := by
    have ha' : (0 : ℝ) < a := by exact_mod_cast ha
    have hb' : (0 : ℝ) < b := by exact_mod_cast (ha.trans hab)
    have hd : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    have hl := Real.one_sub_inv_le_log_of_pos (div_pos hb' ha')
    rw [inv_div] at hl
    have hh : (1 : ℝ) ≤ b * (1 - a / b) := by
      field_simp
      nlinarith
    have hnon : 0 ≤ Real.log ((b : ℝ)/a) :=
      Real.log_nonneg ((one_le_div ha').2 (by linarith))
    exact hh.trans ((mul_le_mul_of_nonneg_left hl hb'.le).trans
      (mul_le_mul_of_nonneg_right (by linarith : (b : ℝ) ≤ 2*T) hnon))
  have hT : 0 ≤ 2*T := by linarith [show (0 : ℝ) ≤ n by positivity]
  rcases lt_or_gt_of_ne he with h|h
  · have heq : Real.log ((m : ℝ)/n) = -Real.log ((n : ℝ)/m) := by
      rw [← Real.log_inv, inv_div]
    exact (aux n m h hn hmT).trans (mul_le_mul_of_nonneg_left (heq ▸ neg_le_abs _) hT)
  · exact (aux m n h hm hnT).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hT)

noncomputable def window (u : ℝ) := Real.sinc (u/4)^2
noncomputable def wave (n : ℕ) (t : ℝ) : ℂ := (n : ℂ) ^ (-(t : ℂ) * I)
noncomputable def poly (S : Finset ℕ) (c : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ S, c n * wave n t

private lemma wave_norm (n : ℕ) (hn : 0 < n) (t : ℝ) : ‖wave n t‖ = 1 := by
  simp [wave, Complex.cpow_def_of_ne_zero (by exact_mod_cast hn.ne' : (n : ℂ) ≠ 0),
    ← Complex.natCast_log, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

theorem window_identity (T tc : ℝ) (hT : 1 ≤ T) (S : Finset ℕ) (c : ℕ → ℂ)
    (hS : ∀ n ∈ S, 0 < n ∧ (n : ℝ) ≤ T) :
    (1 / (4 * Real.pi * T)) * (∫ t : ℝ, window ((t-tc)/T) * ‖poly S c t‖^2) =
      ∑ n ∈ S, ‖c n‖^2 := by
  classical
  have hf := Conjectures.NegMoments.FejerFourierHybridIdentity 1 T tc S c (by decide) hT
    (fun n hn => ⟨(hS n hn).1, Nat.coprime_one_right _⟩)
  dsimp only at hf
  have hu : (univ : Finset (DirichletCharacter ℂ 1)).filter (·.IsPrimitive) = {1} := by
    ext χ
    have he : χ = 1 := Subsingleton.elim _ _
    rw [Finset.mem_filter, Finset.mem_singleton, he]
    simp only [Finset.mem_univ, DirichletCharacter.isPrimitive_one_level_one, and_self]
  have hc (n : ℕ) : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := by
    rw [Subsingleton.elim (n : ZMod 1) 1, map_one]
  have hw (u : ℝ) : (if u = 0 then 1 else (Real.sin (u/4)/(u/4))^2) = window u := by
    by_cases h : u = 0 <;> simp [h, window, Real.sinc]
  simp only [hu, sum_singleton, hc, mul_one, hw] at hf
  apply hf.trans
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.sum_eq_single m]
  · simp only [Nat.divisors_one, sum_singleton, one_dvd, ite_true, Nat.div_one,
      ArithmeticFunction.moebius_apply_one, Nat.totient_one, Nat.cast_one, Int.cast_one, one_mul,
      div_self (show (m : ℝ) ≠ 0 by exact_mod_cast (hS m hm).1.ne'), Real.log_one, abs_zero,
      mul_zero, sub_zero, max_eq_right zero_le_one]
    change ((c m * wave m tc) * star (c m * wave m tc)).re = _
    change ((c m * wave m tc) * (starRingEnd ℂ) (c m * wave m tc)).re = _
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, norm_mul, wave_norm m (hS m hm).1, mul_one]
  · intro n hn he
    rw [max_eq_left (by linarith only [spacing (hS n hn).1 (hS m hm).1 (hS n hn).2 (hS m hm).2 he] :
      1-2*T*|Real.log ((n : ℝ)/m)| ≤ 0)]
    simp
  · simp [hm]

private lemma window_lower {u : ℝ} (hu : |u| ≤ 1) : (1 / 4 : ℝ) ≤ window u := by
  have hb : |u/4| < Real.pi/2 := by rw [abs_div]; norm_num; linarith [Real.pi_gt_three]
  have hc := Real.cos_le_sinc hb
  have hh := Real.one_sub_sq_div_two_le_cos (x := u/4)
  have hs : u^2 ≤ 1 := by nlinarith [sq_abs u, abs_nonneg u, mul_nonneg (sub_nonneg.mpr hu) (by positivity : 0 ≤ 1+|u|)]
  unfold window
  nlinarith [sq_nonneg (Real.sinc (u/4) - 1/2)]

theorem hard_window (T : ℝ) (hT : 1 ≤ T) (S : Finset ℕ) (c : ℕ → ℂ)
    (hS : ∀ n ∈ S, 0 < n ∧ (n : ℝ) ≤ T) :
    (∫ t in Icc T (2*T), ‖poly S c t‖^2) ≤
      (16 * Real.pi * T) * ∑ n ∈ S, ‖c n‖^2 := by
  classical
  have hT' : 0 < T := by linarith
  have hf := window_identity T T hT S c hS
  let g := fun t : ℝ => window ((t-T)/T) * ‖poly S c t‖^2
  have hg (t : ℝ) : 0 ≤ g t := by dsimp [g,window]; positivity
  have hp : Continuous (poly S c) := by
    unfold poly wave
    apply continuous_finsetSum
    intro n hn
    apply continuous_const.mul
    exact Continuous.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast (hS n hn).1.ne'))
  by_cases hz : ∑ n ∈ S, ‖c n‖^2 = 0
  · have hc : ∀ n ∈ S, c n = 0 := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun n (_ : n ∈ S) => sq_nonneg ‖c n‖)).mp hz
      exact fun n hn => norm_eq_zero.mp (sq_eq_zero_iff.mp (h n hn))
    have hpoly (t : ℝ) : poly S c t = 0 := Finset.sum_eq_zero (fun n hn => by simp [hc n hn])
    simp [hpoly, hz]
  have hi : Integrable g := by
    by_contra h
    apply hz
    change _ * (∫ t, g t) = _ at hf
    simpa [integral_undef h] using hf.symm
  have hbound : (∫ t in Icc T (2*T), (1/4 : ℝ) * ‖poly S c t‖^2) ≤ ∫ t, g t := by
    refine le_trans ?_ (setIntegral_le_integral (s := Icc T (2*T)) hi (Filter.Eventually.of_forall hg))
    apply setIntegral_mono_on (Continuous.integrableOn_Icc (by fun_prop)) hi.integrableOn measurableSet_Icc
    intro t ht
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact window_lower (abs_le.mpr ⟨(le_div_iff₀ hT').mpr (by linarith [ht.1]),
      (div_le_iff₀ hT').mpr (by linarith [ht.2])⟩)
  rw [integral_const_mul] at hbound
  change _ * (∫ t, g t) = _ at hf
  field_simp at hf
  nlinarith only [hf, hbound]

end SingleLinePrime

namespace SingleLinePrime
open Finset MeasureTheory Set
theorem prime_block_moment (T X : ℝ) (q : ℕ) (S : Finset ℕ) (c : ℕ → ℂ) (hT : 1 ≤ T)
    (hP : ∀ p ∈ S, Nat.Prime p) (_hX : 0 ≤ X) (hPX : ∀ p ∈ S, (p : ℝ) ≤ X)
    (hlen : X^q ≤ T) :
    (∫ t in Icc T (2*T), ‖poly S c t‖^(2*q)) ≤
      (16*Real.pi*T) * q.factorial * (∑ p ∈ S, ‖c p‖^2)^q := by
  classical
  let A := piAntidiag S q
  let F := freq S
  let R := A.image F
  let g := Function.invFunOn F (A : Set (ℕ → ℕ))
  let b := fun n => coeff S c (g n)
  have hf : Set.InjOn F (A : Set (ℕ → ℕ)) := freq_inj hP
  have hk {k} (h : k ∈ A) : g (F k) = k := hf.leftInvOn_invFunOn h
  have hr : ∀ n ∈ R, 0 < n ∧ (n : ℝ) ≤ T := by
    intro n hn
    obtain ⟨k, h, rfl⟩ := Finset.mem_image.mp hn
    refine ⟨Finset.prod_pos fun p hp => pow_pos (hP p hp).pos _, le_trans ?_ hlen⟩
    change ((∏ p ∈ S, p ^ k p : ℕ) : ℝ) ≤ _
    push_cast
    calc
      _ ≤ ∏ p ∈ S, X^(k p) := Finset.prod_le_prod₀ (by intros; positivity)
        (fun p hp => pow_le_pow_left₀ (Nat.cast_nonneg _) (hPX p hp) _)
      _ = X^q := by rw [Finset.prod_pow_eq_pow_sum, (mem_piAntidiag.mp h).1]
  have he (t : ℝ) : poly R b t = (poly S c t)^q := by
    unfold poly
    change ∑ n ∈ A.image F, b n * phase n t = (∑ p ∈ S, c p * phase p t)^q
    rw [Finset.sum_image hf, block_expand hP]
    exact Finset.sum_congr rfl fun k h => by simp only [b, hk h, F]
  have hsq : ∑ n ∈ R, ‖b n‖^2 ≤ q.factorial * (∑ p ∈ S, ‖c p‖^2)^q := by
    apply le_trans _ (coeff_sq_sum S c q)
    apply le_of_eq
    change ∑ n ∈ A.image F, ‖b n‖^2 = _
    rw [Finset.sum_image hf]
    exact Finset.sum_congr rfl fun k h => by simp only [b, hk h]
  have hw := hard_window T hT R b hr
  simp_rw [he, norm_pow, ← pow_mul, Nat.mul_comm q 2] at hw
  rw [mul_assoc]
  exact hw.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
end SingleLinePrime

namespace SingleLineMass
open MeasureTheory Real Finset
noncomputable def primes (a b : ℝ) := (Finset.Ioc ⌊exp a⌋₊ ⌊exp b⌋₊).filter Nat.Prime

private lemma theta_int {A B : ℝ} (hA : 0 < A) :
    IntegrableOn (fun t => (t^2)⁻¹ * Chebyshev.theta t) (Set.Icc A B) := by
  let c := fun n : ℕ => if n.Prime then log (n : ℝ) else 0
  have he (t : ℝ) : Chebyshev.theta t = ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k := by
    rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  simp_rw [he]
  apply integrableOn_mul_sum_Icc
  · positivity
  · apply ContinuousOn.integrableOn_Icc
    intro t ht
    have hn : t ≠ 0 := (hA.trans_le ht.1).ne'
    fun_prop (disch := positivity)

theorem weighted {a b : ℝ} (hab : a ≤ b) :
    ∑ p ∈ primes a b, log (p : ℝ)/(p : ℝ) ≤ log 4 * (1+b-a) := by
  let A := exp a
  let B := exp b
  have hA : 0 < A := exp_pos _
  have hB : 0 < B := exp_pos _
  have hAB : A ≤ B := exp_le_exp.mpr hab
  let c := fun n : ℕ => if n.Prime then log (n : ℝ) else 0
  have he (t : ℝ) : (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) = Chebyshev.theta t := by
    rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  let f := fun t : ℝ => t⁻¹
  have hd (t : ℝ) (ht : t ∈ Set.Icc A B) : HasDerivAt f (-(t^2)⁻¹) t := by
    simpa [f] using hasDerivAt_inv (hA.trans_le ht.1).ne'
  have hi : ContinuousOn (fun t : ℝ => -(t^2)⁻¹) (Set.Icc A B) := by
    intro t ht
    have hn : t ≠ 0 := (hA.trans_le ht.1).ne'
    fun_prop (disch := positivity)
  have ha := sum_mul_eq_sub_sub_integral_mul c hA.le hAB (f := f)
    (fun t ht => (hd t ht).differentiableAt)
    ((hi.congr (fun t ht => (hd t ht).deriv)).integrableOn_Icc)
  simp_rw [he] at ha
  have ee : (∫ t in Set.Ioc A B, deriv f t * Chebyshev.theta t) =
      -(∫ t in Set.Ioc A B, (t^2)⁻¹ * Chebyshev.theta t) := by
    rw [← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [(hd t (Set.Ioc_subset_Icc_self ht)).deriv, neg_mul]
  rw [ee, sub_neg_eq_add] at ha
  have hsum : (∑ p ∈ primes a b, log (p : ℝ)/(p : ℝ)) = ∑ k ∈ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊, f k * c k := by
    unfold primes
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl (fun p _ => by by_cases hp : Nat.Prime p <;> simp [hp,c,f,div_eq_mul_inv,mul_comm])
  have hθ := Chebyshev.theta_le_log4_mul_x hB.le
  have hθB : f B * Chebyshev.theta B ≤ log 4 := by
    simpa [f, ← mul_assoc, hB.ne', mul_comm, mul_left_comm] using mul_le_mul_of_nonneg_left hθ (inv_nonneg.mpr hB.le)
  have hθA : 0 ≤ f A * Chebyshev.theta A := mul_nonneg (inv_nonneg.mpr hA.le) (Chebyshev.theta_nonneg _)
  have hir : ContinuousOn (fun t : ℝ => log 4 * t⁻¹) (Set.Icc A B) := by
    intro t ht
    have hn : t ≠ 0 := (hA.trans_le ht.1).ne'
    fun_prop (disch := positivity)
  have hcomp : (∫ t in Set.Ioc A B, (t^2)⁻¹ * Chebyshev.theta t) ≤ ∫ t in Set.Ioc A B, log 4 * t⁻¹ := by
    apply setIntegral_mono_on ((theta_int hA).mono_set Set.Ioc_subset_Icc_self)
      (hir.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc
    intro t ht
    have hp := hA.trans ht.1
    have hm := Chebyshev.theta_le_log4_mul_x hp.le
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hm hp.le]
  have ei : (∫ t in Set.Ioc A B, log 4 * t⁻¹) = log 4 * (b-a) := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hAB,
      integral_inv (by rw [Set.uIcc_of_le hAB]; exact fun h => (not_le.mpr hA) h.1),
      Real.log_div hB.ne' hA.ne']
    simp [A,B]
  rw [hsum, ha]
  linarith [ei]

theorem reciprocal {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∑ p ∈ primes a b, (p : ℝ)⁻¹ ≤ log 4 * (1+b-a)/a := by
  rw [le_div_iff₀ ha, Finset.sum_mul]
  apply le_trans _ (weighted hab)
  apply Finset.sum_le_sum
  intro p hp
  have he : exp a < p := (Nat.floor_lt (exp_pos a).le).mp (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
  have hl := Real.log_le_log (exp_pos a) he.le
  rw [Real.log_exp] at hl
  rw [mul_comm, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right hl (by positivity)

end SingleLineMass

namespace SingleLineMass
open Filter Real Complex ArithmeticFunction
open scoped Topology

theorem damped_mass {η : ℝ} (hη : 0 < η) (S : Finset ℕ) (hP : ∀ p ∈ S, Nat.Prime p) :
    ∑ p ∈ S, Real.exp (-(η*Real.log p))/(p : ℝ) ≤
      Real.log (riemannZeta ((1+η : ℝ) : ℂ)).re := by
  let s := 1+η
  have hs : 1 < s := by dsimp [s]; linarith
  let f := fun n : ℕ => (vonMangoldt n : ℝ) / ((n : ℝ)^s * Real.log n)
  have hf (n : ℕ) : 0 ≤ f n := by
    rcases n.eq_zero_or_pos with h|h
    · simp [h, f]
    apply div_nonneg vonMangoldt_nonneg
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Real.log_nonneg (by exact_mod_cast h))
  have hS : Summable f := by
    apply Summable.of_nonneg_of_le hf _ (Real.summable_one_div_nat_rpow.mpr hs)
    intro n
    by_cases hn : n ≤ 1
    · interval_cases n <;> simp [f]
      positivity
    · have hpn : (1:ℝ) < n := by exact_mod_cast lt_of_not_ge hn
      have hl := Real.log_pos hpn
      have hr : 0 < (n : ℝ)^s := Real.rpow_pos_of_pos (by linarith) _
      dsimp [f]
      rw [div_le_div_iff₀ (mul_pos hr hl) hr]
      nlinarith [mul_le_mul_of_nonneg_right (vonMangoldt_le_log (n := n)) hr.le]
  have he (p : ℕ) (hp : p.Prime) : Real.exp (-(η*Real.log p))/(p : ℝ) = f p := by
    have hpp : 0 < (p : ℝ) := by exact_mod_cast hp.pos
    have hl := Real.log_pos (by exact_mod_cast hp.one_lt : (1:ℝ) < p)
    dsimp [f,s]
    rw [vonMangoldt_apply_prime hp, Real.rpow_add hpp, Real.rpow_one,
      Real.rpow_def_of_pos hpp, mul_comm (Real.log p) η, Real.exp_neg]
    field_simp
  rw [log_riemannZeta_eq hs, Finset.sum_congr rfl (fun n hn => he n (hP n hn))]
  exact hS.sum_le_tsum S (fun n _ => hf n)

theorem eventually_damping :
    ∀ᶠ a : ℝ in atTop, ∀ (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p) →
      ∑ p ∈ S, Real.exp (-(Real.exp (-a)*Real.log p))/(p : ℝ) ≤ a+2 := by
  let z := fun a : ℝ => ((1+Real.exp (-a) : ℝ) : ℂ)
  have ht : Tendsto z atTop (𝓝[≠] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [z, add_zero, Complex.ofReal_one, Function.comp_def] using (Complex.continuous_ofReal.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := (1:ℝ))).add Real.tendsto_exp_neg_atTop_nhds_zero))
    · exact Eventually.of_forall fun a => by simp [z]
  have h := ((riemannZeta_residue_one.comp ht).norm).eventually (gt_mem_nhds (by norm_num : ‖(1:ℂ)‖ < 2))
  filter_upwards [h, eventually_ge_atTop (0:ℝ)] with a ha ha0
  intro S hP
  apply (damped_mass (Real.exp_pos _) S hP).trans
  change ‖(z a-1)*riemannZeta (z a)‖ < 2 at ha
  rw [norm_mul, show z a-1 = (Real.exp (-a) : ℝ) by push_cast [z]; ring, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_neg] at ha
  have hnorm : ‖riemannZeta (z a)‖ ≤ 2*Real.exp a := by
    rw [← div_eq_inv_mul] at ha
    exact ((div_lt_iff₀ (Real.exp_pos _)).mp ha).le
  change Real.log (riemannZeta (z a)).re ≤ _
  rw [← Real.log_abs]
  by_cases hz : (riemannZeta (z a)).re = 0
  · simp [hz]; linarith
  apply (Real.log_le_log (abs_pos.mpr hz) ((Complex.abs_re_le_norm _).trans hnorm)).trans
  rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp]
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

end SingleLineMass

namespace SingleLineWeight
open Real MeasureTheory Set

private lemma ratio_eq (z x : ℝ) :
    sinh (z-x) / (cosh z-1) =
      exp (-x) * (1-exp (-(2*(z-x)))) / (1-exp (-z))^2 := by
  have hc : cosh z-1 = exp z / 2 * (1-exp (-z))^2 := by
    rw [cosh_eq, exp_neg]; field_simp; ring
  have hs : sinh (z-x) = exp z / 2 * (exp (-x) * (1-exp (-(2*(z-x))))) := by
    rw [sinh_eq, show -(2*(z-x)) = -(z-x) + -(z-x) by ring]
    simp only [exp_add, exp_neg, exp_sub]
    field_simp
  rw [hc, hs, mul_div_mul_left _ _ (by positivity)]

private lemma ratio_bound {z v : ℝ} (hz : 0 < z) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    sinh (z-v*z) / (cosh z-1) ≤ 4 * exp (-(v*z)) + 18*(1-v)/(exp z-1) := by
  rw [ratio_eq]
  let A := exp z
  have hA : 1 < A := Real.one_lt_exp_iff.mpr hz
  have hzA : z ≤ A-1 := by linarith only [add_one_le_exp z]
  have ht : 0 ≤ z-v*z := by nlinarith [mul_nonneg (sub_nonneg.mpr hv1) hz.le]
  have hn : 0 ≤ 1-exp (-(2*(z-v*z))) := by
    apply sub_nonneg.mpr
    exact exp_le_one_iff.mpr (by linarith)
  have h1 : 1-exp (-(2*(z-v*z))) ≤ 1 := by linarith [exp_pos (-(2*(z-v*z)))]
  have h2 : 1-exp (-(2*(z-v*z))) ≤ 2*(z-v*z) := by linarith only [add_one_le_exp (-(2*(z-v*z)))]
  have h3 : exp (-(v*z)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [mul_nonneg hv hz.le])
  have hpos : 0 < exp z - 1 := sub_pos.mpr hA
  by_cases hz1 : 1 ≤ z
  · have hA2 : 2 ≤ A := by linarith
    have he : exp (-z) ≤ 1/2 := by
      rw [exp_neg, one_div]; exact inv_anti₀ (by norm_num) hA2
    have hd : 1/4 ≤ (1-exp (-z))^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr he) (by linarith [exp_pos (-z)] : 0 ≤ 3/2-exp (-z))]
    apply le_trans _ (le_add_of_nonneg_right (div_nonneg (by linarith) hpos.le))
    apply (div_le_iff₀ (by linarith : 0 < (1-exp (-z))^2)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left h1 (exp_pos (-(v*z))).le,
      mul_le_mul_of_nonneg_left hd (exp_pos (-(v*z))).le]
  · have hA3 : A ≤ 3 := (exp_le_exp.mpr (le_of_not_ge hz1)).trans Real.exp_one_lt_three.le
    have he : (1-exp (-z))^2 = (A-1)^2/A^2 := by
      rw [exp_neg]; dsimp [A]; field_simp
    rw [he, div_div_eq_mul_div]
    apply le_trans _ (le_add_of_nonneg_left (by positivity))
    change _ ≤ 18*(1-v)/(A-1)
    have hd : 0 < A-1 := by linarith
    rw [div_le_div_iff₀ (sq_pos_of_pos hd) hd]
    have hn2 := (mul_le_of_le_one_left hn h3).trans h2
    have hA9 : A^2 ≤ 9 := by nlinarith [mul_nonneg (sub_nonneg.mpr hA3) (by linarith : 0 ≤ 3+A)]
    have hh := mul_le_mul hn2 hA9 (sq_nonneg A) (by linarith : 0 ≤ 2*(z-v*z))
    have hy := mul_le_mul_of_nonneg_left hzA (by linarith : 0 ≤ 18*(1-v))
    nlinarith only [mul_le_mul_of_nonneg_right hh hd.le, mul_le_mul_of_nonneg_right hy hd.le]

noncomputable def H (x : ℝ) := -log (1-exp (-x))

private lemma deriv_negH (h u : ℝ) (hh : 0 < h) (hu : 0 < u) :
    HasDerivAt (fun u : ℝ => -H (h*u)/h) (1/(exp (h*u)-1)) u := by
  have hpos := mul_pos hh hu
  have hn := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos))
  have hex := one_lt_exp_iff.mpr hpos
  have hd := (((((hasDerivAt_id u).const_mul h).neg.exp).const_sub 1).log hn.ne' |>.div_const h)
  unfold H
  simp only [neg_neg]
  apply hd.congr_deriv
  dsimp
  rw [exp_neg]
  field_simp

noncomputable def weight (η h y : ℝ) :=
  y * ∫ u in Icc η 2, sinh ((h-y)*u)/(cosh (h*u)-1)

theorem weight_nonneg {η h y : ℝ} (hy : 0 ≤ y) (hyh : y ≤ h) (hη : 0 < η) :
    0 ≤ weight η h y := by
  apply mul_nonneg hy
  apply setIntegral_nonneg measurableSet_Icc
  intro u hu
  exact div_nonneg (sinh_nonneg_iff.mpr (mul_nonneg (sub_nonneg.mpr hyh) (hη.le.trans hu.1)))
    (sub_nonneg.mpr (one_le_cosh _))

set_option maxHeartbeats 800000 in
theorem weight_bound {η h y : ℝ} (hh : 0 < h) (hy : 0 < y) (hyh : y ≤ h)
    (hη : 0 < η) (hη2 : η ≤ 2) :
    weight η h y ≤ 4*exp (-(η*y)) + 18*(y/h)*(1-y/h)*H (η*h) := by
  let a := 18*(1-y/h)
  let A := fun u : ℝ => -4*exp (-(y*u))/y + a*(-H (h*u)/h)
  let f := fun u : ℝ => 4*exp (-(y*u)) + a/(exp (h*u)-1)
  have hA (u : ℝ) (hu : 0 < u) : HasDerivAt A (f u) u := by
    have hd := ((((((hasDerivAt_id u).const_mul y).neg.exp).const_mul (-4)).div_const y).add
      ((deriv_negH h u hh hu).const_mul a))
    apply hd.congr_deriv
    dsimp [f]
    field_simp
  have hd (u : ℝ) (hu : u ∈ Icc η 2) : 0 < cosh (h*u)-1 :=
    sub_pos.mpr (Real.one_lt_cosh.mpr (mul_pos hh (hη.trans_le hu.1)).ne')
  have hint : IntegrableOn (fun u : ℝ => sinh ((h-y)*u)/(cosh (h*u)-1)) (Icc η 2) :=
    (ContinuousOn.div (by fun_prop) (by fun_prop) (fun u hu => (hd u hu).ne')).integrableOn_Icc
  have hepos (u : ℝ) (hu : u ∈ Icc η 2) : 0 < exp (h*u)-1 :=
    sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos hh (hη.trans_le hu.1)))
  have hf : ContinuousOn f (Icc η 2) := by
    intro u hu
    have hn := (hepos u hu).ne'
    unfold f
    fun_prop
  have hm : (∫ u in Icc η 2, sinh ((h-y)*u)/(cosh (h*u)-1)) ≤ ∫ u in Icc η 2, f u := by
    apply setIntegral_mono_on hint hf.integrableOn_Icc measurableSet_Icc
    intro u hu
    have hh' := ratio_bound (mul_pos hh (hη.trans_le hu.1)) (div_nonneg hy.le hh.le)
      ((div_le_one hh).mpr hyh)
    rw [show y/h*(h*u) = y*u by field_simp] at hh'
    simpa [f, a, sub_mul] using hh'
  have hval : (∫ u in Icc η 2, f u) = A 2 - A η := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hη2,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => hA u (hη.trans_le ((uIcc_of_le hη2 ▸ hu).1)))
      (hf.intervalIntegrable_of_Icc hη2)]
  rw [hval] at hm
  have hposH : 0 ≤ H (h*2) := by
    unfold H
    apply neg_nonneg.mpr
    apply log_nonpos (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))) (by linarith [exp_pos (-(h*2))])
  have ha : 0 ≤ a := mul_nonneg (by norm_num) (sub_nonneg.mpr ((div_le_one hh).mpr hyh))
  unfold weight
  apply (mul_le_mul_of_nonneg_left hm hy.le).trans
  dsimp [A]
  rw [mul_comm η y, mul_comm η h]
  have ht := mul_nonneg (div_nonneg (mul_nonneg hy.le ha) hh.le) hposH
  dsimp [a] at *
  field_simp at ht ⊢
  nlinarith [exp_pos (-(y*2))]
end SingleLineWeight

namespace SingleLineMass
open MeasureTheory Real Finset SingleLineWeight

lemma mem_primes {a b : ℝ} {p : ℕ} : p ∈ primes a b ↔
    p.Prime ∧ a < log (p : ℝ) ∧ log (p : ℝ) ≤ b := by
  unfold primes
  rw [Finset.mem_filter, Finset.mem_Ioc, Nat.floor_lt (exp_pos _).le, Nat.le_floor_iff (exp_pos _).le]
  constructor
  · rintro ⟨⟨h1,h2⟩,hp⟩
    exact ⟨hp, (lt_log_iff_exp_lt (by exact_mod_cast hp.pos)).mpr h1,
      (log_le_iff_le_exp (by exact_mod_cast hp.pos)).mpr h2⟩
  · rintro ⟨hp,h1,h2⟩
    exact ⟨⟨(lt_log_iff_exp_lt (by exact_mod_cast hp.pos)).mp h1,
      (log_le_iff_le_exp (by exact_mod_cast hp.pos)).mp h2⟩, hp⟩

noncomputable def primeCoeff (η h : ℝ) (p : ℕ) : ℂ :=
  ((weight η h (log p) / sqrt p : ℝ) : ℂ)

theorem long_block_variance {η w J j : ℝ} (hη : 0 < η) (hη2 : η ≤ 2)
    (hw : 0 < w) (hj : 1 ≤ j) (hjJ : j+1 ≤ J) (hc : H (η*(J*w)) ≤ J) :
    ∑ p ∈ primes (j*w) ((j+1)*w), ‖primeCoeff η (J*w) p‖^2 ≤
      (968*log 4*(1+w⁻¹))*(j+1)*(J-j)^2/J^2 := by
  have hJ : 0 < J := by linarith
  have hjp : 0 < j := by linarith
  have hd : 0 < J-j := by linarith
  have hh : 0 < J*w := mul_pos hJ hw
  let K := 22*(j+1)*(J-j)/J
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hb {y : ℝ} (hyl : j*w < y) (hyu : y ≤ (j+1)*w) : weight η (J*w) y ≤ K := by
    have hy := (mul_pos hjp hw).trans hyl
    have hyh := hyu.trans (mul_le_mul_of_nonneg_right hjJ hw.le)
    have h1 : y/(J*w) ≤ (j+1)/J := by
      rw [div_le_div_iff₀ hh hJ]
      nlinarith [mul_le_mul_of_nonneg_right hyu hJ.le]
    have h2 : 1-y/(J*w) ≤ (J-j)/J := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left hyl.le hJ.le]
    have h2p : 0 ≤ 1-y/(J*w) := sub_nonneg.mpr ((div_le_one hh).mpr hyh)
    have he : exp (-(η*y)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [mul_nonneg hη.le hy.le])
    have hh' := (mul_le_mul h1 h2 h2p (by positivity)).trans_eq (by ring :
      (j+1)/J*((J-j)/J) = (j+1)*(J-j)/J^2)
    have hmul := (mul_le_mul_of_nonneg_left hc (mul_nonneg (div_nonneg hy.le hh.le) h2p)).trans
      (mul_le_mul_of_nonneg_right hh' hJ.le)
    have hcst : J ≤ (j+1)*(J-j) := by nlinarith [mul_nonneg hjp.le (sub_nonneg.mpr hjJ)]
    have ht := weight_bound hh hy hyh hη hη2
    let L := (j+1)*(J-j)/J
    have hL : 1 ≤ L := (one_le_div hJ).mpr hcst
    have eqL : (j+1)*(J-j)/J^2 * J = L := by dsimp [L]; field_simp
    rw [eqL] at hmul
    have eqK : K = 22*L := by dsimp [K,L]; ring
    rw [eqK]
    linarith only [ht, he, hL, hmul, (show 18*(y/(J*w))*(1-y/(J*w))*H (η*(J*w)) =
      18*(y/(J*w)*(1-y/(J*w))*H (η*(J*w))) by ring)]
  have hr := reciprocal (mul_pos hjp hw) (by nlinarith : j*w ≤ (j+1)*w)
  calc
    _ ≤ ∑ p ∈ primes (j*w) ((j+1)*w), K^2 * (p : ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hp,hyl,hyu⟩ := mem_primes.mp hp
      have hn := weight_nonneg (y := log (p : ℝ)) (log_nonneg (by exact_mod_cast hp.one_le))
        (hyu.trans (mul_le_mul_of_nonneg_right hjJ hw.le)) hη
      simp only [primeCoeff, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
        Real.sq_sqrt (by positivity : 0 ≤ (p : ℝ)), div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn (hb hyl hyu) 2) (by positivity)
    _ = K^2 * ∑ p ∈ primes (j*w) ((j+1)*w), (p : ℝ)⁻¹ := (Finset.mul_sum ..).symm
    _ ≤ K^2 * (log 4 * (1+(j+1)*w-j*w)/(j*w)) :=
      mul_le_mul_of_nonneg_left hr (sq_nonneg _)
    _ ≤ _ := by
      have hL : 0 ≤ log 4 := log_nonneg (by norm_num)
      dsimp [K]
      field_simp
      nlinarith only [mul_nonneg (sub_nonneg.mpr hj) (by positivity : 0 ≤ 1+w)]
end SingleLineMass

namespace SingleLineMass
open Real MeasureTheory Finset SingleLineWeight

theorem first_block_variance :
    ∀ᶠ a : ℝ in Filter.atTop, ∀ J w : ℝ, 1 ≤ J → 0 < w →
      H (exp (-a)*(J*w)) ≤ J →
      ∑ p ∈ primes 0 w, ‖primeCoeff (exp (-a)) (J*w) p‖^2 ≤
        32*(a+2) + 648*log 4*(1+w)/w := by
  filter_upwards [eventually_damping, Filter.eventually_ge_atTop (0:ℝ)] with a ha ha0
  intro J w hJ hw hH
  have hJp : 0 < J := by linarith
  have hh : 0 < J*w := mul_pos hJp hw
  let η := exp (-a)
  have hη : 0 < η := exp_pos _
  have hη2 : η ≤ 2 := by dsimp [η]; linarith [exp_le_one_iff.mpr (neg_nonpos.mpr ha0)]
  have hb {y : ℝ} (hy : 0 < y) (hyw : y ≤ w) :
      weight η (J*w) y ^ 2 ≤ 32*exp (-(η*y)) + 648*(y/w) := by
    have hyh : y ≤ J*w := hyw.trans (le_mul_of_one_le_left hw.le hJ)
    have hv : 0 ≤ y/(J*w) := by positivity
    have hz := weight_bound hh hy hyh hη hη2
    have hH' : 0 ≤ H (η*(J*w)) := by
      unfold H
      exact neg_nonneg.mpr (log_nonpos (by linarith [exp_le_one_iff.mpr (by nlinarith [mul_pos hη hh] : -(η*(J*w)) ≤ 0)])
        (by linarith [exp_pos (-(η*(J*w)))]))
    have hm : y/(J*w)*(1-y/(J*w))*H (η*(J*w)) ≤ y/w := calc
      _ ≤ y/(J*w)*1*J := mul_le_mul (mul_le_mul_of_nonneg_left (by linarith : 1-y/(J*w) ≤ 1) hv) hH hH' (by positivity)
      _ = y/w := by field_simp
    let d := exp (-(η*y))
    let v := y/w
    have hd : 0 ≤ d := (exp_pos _).le
    have hd1 : d ≤ 1 := exp_le_one_iff.mpr (by nlinarith [mul_pos hη hy])
    have hv' : 0 ≤ v := div_nonneg hy.le hw.le
    have hv1 : v ≤ 1 := (div_le_one hw).mpr hyw
    have hW : weight η (J*w) y ≤ 4*d+18*v := by
      dsimp [d,v]; linear_combination hz + 18*hm
    have hn := weight_nonneg hy.le hyh hη
    nlinarith only [pow_le_pow_left₀ hn hW 2, sq_nonneg (4*d-18*v),
      mul_nonneg hd (sub_nonneg.mpr hd1), mul_nonneg hv' (sub_nonneg.mpr hv1)]
  have hm := ha (primes 0 w) (fun p hp => (mem_primes.mp hp).1)
  have hlog := weighted (a := 0) hw.le
  simp only [sub_zero] at hlog
  calc
    _ ≤ ∑ p ∈ primes 0 w, (32*(exp (-(η*log p))/(p:ℝ)) + (648/w)*(log p/(p:ℝ))) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpp,hpl,hpu⟩ := mem_primes.mp hp
      have hn := hb hpl hpu
      simp only [primeCoeff, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
        Real.sq_sqrt (Nat.cast_nonneg _)]
      have hp' : (0:ℝ)<p := by exact_mod_cast hpp.pos
      convert div_le_div_of_nonneg_right hn hp'.le using 1
      ring
    _ = 32*(∑ p ∈ primes 0 w, exp (-(η*log p))/(p:ℝ)) +
        (648/w)*(∑ p ∈ primes 0 w, log p/(p:ℝ)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 32*(a+2) + 648*log 4*(1+w)/w := by
      calc
        _ ≤ 32*(a+2) + (648/w)*(log 4*(1+w)) := by gcongr
        _ = _ := by ring
end SingleLineMass

namespace SingleLineMass
open Finset MeasureTheory Real ArithmeticFunction SingleLineWeight

noncomputable def term (η h : ℝ) (n : ℕ) :=
  weight η h (Real.log n)*vonMangoldt n/(Real.log n*sqrt n)

private lemma powterm {η h : ℝ} {p k : ℕ} (hη : 0 < η) (hη2 : η ≤ 2) (hh : 0 < h)
    (hp : p.Prime) (hz : Real.log ((p:ℝ)^(k+2)) ≤ h) (hH : 0 ≤ H (η*h)) :
    term η h (p^(k+2)) ≤ ((4*exp (-(η*Real.log p)) + 18*(Real.log p/h)*H (η*h))/(p:ℝ)) * (3/4:ℝ)^k := by
  let l := Real.log (p:ℝ)
  have hl : 0 < l := log_pos (by exact_mod_cast hp.one_lt)
  let m := (k:ℝ)+2
  have hm : 1 ≤ m := by dsimp [m]; linarith [show 0 ≤ (k:ℝ) by positivity]
  have hm0 : 0 < m := by linarith
  have hpm : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : 0 < (p:ℝ) := by linarith
  have he : Real.log ((p:ℝ)^(k+2)) = m*l := by simp [log_pow,m,l]
  rw [he] at hz
  have hv := div_nonneg (mul_pos hm0 hl).le hh.le
  have hle : exp (-(η*(m*l))) ≤ exp (-(η*l)) := exp_le_exp.mpr (by
    nlinarith [mul_nonneg (sub_nonneg.mpr hm) (mul_nonneg hη.le hl.le)])
  have hcoef : weight η h (m*l) ≤ m*(4*exp (-(η*l))+18*(l/h)*H (η*h)) := by
    have hg := weight_bound hh (mul_pos hm0 hl) hz hη hη2
    have hsub : 1-m*l/h ≤ 1 := by linarith
    have hcor := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsub hv) hH
    have heb := mul_le_mul_of_nonneg_right hm (exp_pos (-(η*l))).le
    linear_combination hg + 18*hcor + 4*hle + 4*heb
  have hs : sqrt (p:ℝ) ≥ 4/3 := by nlinarith [sq_sqrt hp0.le, sqrt_nonneg (p:ℝ)]
  have hroot := sqrt_pos.mpr hp0
  have hr : (sqrt (p:ℝ))⁻¹ ≤ 3/4 := by rw [inv_le_comm₀ hroot (by norm_num)]; norm_num; linarith
  have hk := pow_le_pow_left₀ (inv_nonneg.mpr hroot.le) hr k
  let B := 4*exp (-(η*l)) + 18*(l/h)*H (η*h)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hsp : sqrt ((p:ℝ)^(k+2)) = (sqrt (p:ℝ))^(k+2) := by
    rw [sqrt_eq_rpow, sqrt_eq_rpow, ← rpow_natCast_mul hp0.le, ← rpow_mul_natCast hp0.le, mul_comm]
  calc
    term η h (p^(k+2)) = weight η h (m*l) / m / (sqrt p ^ (k+2)) := by
      unfold term
      rw [vonMangoldt_apply_pow (by omega),vonMangoldt_apply_prime hp, Nat.cast_pow, he,
        hsp]
      dsimp [l] at *
      field_simp
    _ ≤ B / (sqrt p ^ (k+2)) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (div_le_iff₀ hm0).mpr (by simpa [B,mul_comm] using hcoef)
    _ = B / (p:ℝ) * ((sqrt p)⁻¹)^k := by
      rw [pow_add, sq_sqrt hp0.le, inv_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hk (div_nonneg hB hp0.le)

set_option maxHeartbeats 800000 in
theorem powers_cost :
    ∀ᶠ a : ℝ in Filter.atTop, ∀ h : ℝ, 0 < h →
      let η := exp (-a)
      let S := (Finset.Icc 2 ⌊exp h⌋₊).filter (fun n => ¬ n.Prime)
      ∑ n ∈ S, term η h n ≤ 16*(a+2)+72*H (η*h)/h*Real.log 4*(1+h) := by
  classical
  filter_upwards [eventually_damping, Filter.eventually_ge_atTop (0:ℝ)] with a ha ha0
  intro h hh η S
  have hη : 0 < η := exp_pos _
  have hη2 : η ≤ 2 := by dsimp [η]; linarith [exp_le_one_iff.mpr (neg_nonpos.mpr ha0)]
  have hH : 0 ≤ H (η*h) := by
    unfold H
    exact neg_nonneg.mpr (log_nonpos (sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith [mul_pos hη hh]))) (by linarith [exp_pos (-(η*h))]))
  let A := S.filter IsPrimePow
  let P := primes 0 h
  let N := ⌊exp h⌋₊
  have hrepr (n : ℕ) (hn : n ∈ A) : ∃ z : ℕ × ℕ, z ∈ P ×ˢ Finset.range (N+1) ∧ z.1^(z.2+2)=n := by
    obtain ⟨hnS,hpp⟩ := mem_filter.mp hn
    obtain ⟨hnI,hnP⟩ := mem_filter.mp hnS
    obtain ⟨p,hpn,k,hkn,hp,hkp,hpk⟩ := (isPrimePow_nat_iff_bounded _).mp hpp
    have hk : 2 ≤ k := by
      by_contra! hh1
      have : k=1 := by omega
      simp [this] at hpk
      exact hnP (hpk ▸ hp)
    refine ⟨(p,k-2), Finset.mem_product.mpr ⟨?_,?_⟩, ?_⟩
    · apply mem_primes.mpr
      refine ⟨hp, log_pos (by exact_mod_cast hp.one_lt), (log_le_iff_le_exp (by exact_mod_cast hp.pos)).mpr ?_⟩
      exact (Nat.cast_le.mpr (hpn.trans (mem_Icc.mp hnI).2)).trans (Nat.floor_le (exp_pos _).le)
    · have hb : n ≤ N := (mem_Icc.mp hnI).2
      exact mem_range.mpr (by omega)
    · simpa [Nat.sub_add_cancel hk] using hpk
  choose g hg1 hg2 using hrepr
  let g' (n : ℕ) := if hn : n ∈ A then g n hn else (0,0)
  have hmem {n : ℕ} (hn : n ∈ A) : g' n ∈ P ×ˢ Finset.range (N+1) := by simpa [g',hn] using hg1 n hn
  have hid {n : ℕ} (hn : n ∈ A) : (g' n).1^((g' n).2+2)=n := by simpa [g',hn] using hg2 n hn
  let B (p : ℕ) := (4*exp (-(η*Real.log p))+18*(Real.log p/h)*H (η*h))/(p:ℝ)
  have hb {p : ℕ} (hp : p ∈ P) : 0 ≤ B p := by
    have hl := (mem_primes.mp hp).2.1
    dsimp [B]; positivity
  let G (z : ℕ × ℕ) := B z.1 * (3/4:ℝ)^z.2
  have hg {z : ℕ × ℕ} (hz : z ∈ P ×ˢ Finset.range (N+1)) : 0 ≤ G z :=
    mul_nonneg (hb (Finset.mem_product.mp hz).1) (by positivity)
  have hgeo : ∑ k ∈ Finset.range (N+1), (3/4:ℝ)^k ≤ 4 := by
    have H := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num : (3/4:ℝ)<1)).sum_le_tsum
      (Finset.range (N+1)) (fun i _ => by positivity)
    rwa [tsum_geometric_of_lt_one (by norm_num) (by norm_num),show (1-(3/4:ℝ))⁻¹=4 by norm_num] at H
  calc
    _ = ∑ n ∈ A, term η h n := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro n hn hnot
      have hp : ¬IsPrimePow n := by simpa [A,hn] using hnot
      simp [term, vonMangoldt_eq_zero_iff.mpr hp]
    _ ≤ ∑ n ∈ A, G (g' n) := by
      apply Finset.sum_le_sum
      intro n hn
      have hp := mem_primes.mp (Finset.mem_product.mp (hmem hn)).1
      have hn2 := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hn).1).1).1
      have hh' := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hn).1).1).2
      have hlog : Real.log (n:ℝ) ≤ h := (log_le_iff_le_exp (by exact_mod_cast (show 0<n by omega))).mpr
        ((Nat.cast_le.mpr hh').trans (Nat.floor_le (exp_pos _).le))
      have heq := hid hn
      rw [← heq, Nat.cast_pow] at hlog
      calc
        _ = term η h ((g' n).1^((g' n).2+2)) := congrArg (term η h) heq.symm
        _ ≤ _ := powterm hη hη2 hh hp.1 hlog hH
    _ = ∑ z ∈ A.image g', G z := (Finset.sum_image (fun n hn m hm eq =>
      by simpa only [Function.comp_apply, hid hn, hid hm] using congrArg (fun z : ℕ × ℕ => z.1^(z.2+2)) eq)).symm
    _ ≤ ∑ z ∈ P ×ˢ Finset.range (N+1), G z :=
      Finset.sum_le_sum_of_subset_of_nonneg (by intro z hz; obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hz; exact hmem hn)
        (fun z hz _ => hg hz)
    _ ≤ ∑ p ∈ P, B p * 4 := by
      rw [Finset.sum_product]
      apply Finset.sum_le_sum
      intro p hp
      change ∑ k ∈ _, B p * (3/4:ℝ)^k ≤ _
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hgeo (hb hp)
    _ = 16*(∑ p ∈ P, exp (-(η*Real.log p))/(p:ℝ)) + (72*H (η*h)/h)*(∑ p ∈ P, Real.log p/(p:ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun p _ => by dsimp [B]; ring)
    _ ≤ _ := by
      have hd := ha P (fun p hp => (mem_primes.mp hp).1)
      have hw := weighted (a := 0) hh.le
      simp only [sub_zero] at hw
      have hmult := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 72*H (η*h)/h)
      dsimp only [P,η] at hd hmult ⊢
      linarith only [hd,hmult]
end SingleLineMass

namespace SingleLineLayer
open Filter Set MeasureTheory Real
open scoped Topology
noncomputable def tail (μ : Measure ℝ) (F : ℝ → ℝ) (r T E V : ℝ) :=
  if E ≤ V then exp (r*V)/T * μ.real {t | V < F t} else 0

lemma measurable_tail (μ : Measure ℝ) [IsFiniteMeasure μ] (F : ℝ → ℝ) (r T E : ℝ) :
    Measurable (tail μ F r T E) := by
  have hm : Antitone (fun V : ℝ => μ.real {t | V < F t}) :=
    fun x y h => measureReal_mono (fun t ht => lt_of_le_of_lt h ht)
  exact Measurable.ite measurableSet_Ici (Measurable.mul (show Measurable (fun V : ℝ => exp (r*V)/T) by fun_prop) hm.measurable) measurable_const

lemma tail_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (F : ℝ → ℝ) {r T E M : ℝ}
    (hr : 0 < r) (hT : 0 < T) (hm : ∀ᵐ t ∂μ, F t ≤ M) :
    Integrable (tail μ F r T E) := by
  let K := exp (r*M)/T * μ.real univ
  have hdom : Integrable ((Icc E M).indicator fun _ : ℝ => K) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  apply hdom.mono' (measurable_tail μ F r T E).aestronglyMeasurable
  filter_upwards with V
  by_cases hv : E ≤ V
  · simp only [tail, ite_eq_left hv, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg (exp_pos _).le hT.le) measureReal_nonneg)]
    by_cases hm' : V ≤ M
    · rw [indicator_of_mem (show V ∈ Icc E M from ⟨hv,hm'⟩)]
      exact mul_le_mul (div_le_div_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm' hr.le)) hT.le)
        (measureReal_mono (subset_univ _)) measureReal_nonneg (by positivity)
    · have hz : μ {t | V < F t} = 0 := measure_eq_zero_iff_ae_notMem.mpr (by
        filter_upwards [hm] with t ht
        exact not_lt.mpr (ht.trans (le_of_not_ge hm')))
      simp [measureReal_def,hz,hv, hm']
  · simp [tail, hv]

theorem layer (μ : Measure ℝ) [IsFiniteMeasure μ] {F : ℝ → ℝ} {r T E M : ℝ}
    (hr : 0 < r) (hT : 0 < T) (hmass : μ.real univ = T)
    (hi : Integrable (fun t => exp (r*F t)) μ) (hmax : ∀ᵐ t ∂μ, F t ≤ M) :
    (∫ t, exp (r*F t) ∂μ)/T ≤ exp (r*E) + r * ∫ V, tail μ F r T E V := by
  let m := fun u : ℝ => μ.real {t | u < exp (r*F t)}
  let U := exp (r*E)
  have hm : Antitone m := fun x y h => measureReal_mono (fun t ht => lt_of_le_of_lt h ht)
  have hmi : IntegrableOn m (Ioi 0) := by
    let B := exp (r*M)
    have hc : Integrable ((Icc 0 B).indicator (fun _ : ℝ => T)) :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    apply hc.integrableOn.mono' hm.measurable.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (measureReal_nonneg : 0 ≤ m u)]
    by_cases hb : u ≤ B
    · rw [indicator_of_mem (show u ∈ Icc 0 B from ⟨le_of_lt hu,hb⟩), ← hmass]
      exact measureReal_mono (subset_univ _)
    · have hz : μ {t | u < exp (r*F t)} = 0 := measure_eq_zero_iff_ae_notMem.mpr (by
        filter_upwards [hmax] with t ht
        exact not_lt.mpr ((exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hr.le)).trans (le_of_not_ge hb)))
      simp [measureReal_def, hz, hb]
  have hlow := hmi.mono_set (Ioc_subset_Ioi_self : Ioc (0:ℝ) U ⊆ _)
  have hhigh := hmi.mono_set (Ioi_subset_Ioi (exp_pos _).le : Ioi U ⊆ _)
  have heq := hi.integral_eq_integral_meas_lt (Eventually.of_forall fun t => (exp_pos (r*F t)).le)
  change _ = ∫ x in Ioi 0, m x at heq
  rw [← Ioc_union_Ioi_eq_Ioi (exp_pos (r*E)).le,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hlow hhigh] at heq
  have hlo : (∫ x in Ioc 0 U, m x) ≤ U*T := by
    calc
      _ ≤ ∫ _ : ℝ in Ioc 0 U, T := setIntegral_mono_on hlow (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        measurableSet_Ioc (fun _ _ => hmass ▸ measureReal_mono (subset_univ _))
      _ = _ := by simp [U, smul_eq_mul, (exp_pos _).le]
  have htail : (∫ u in Ioi U, m u) = r*T * ∫ V, tail μ F r T E V := by
    rw [← integral_comp_exp_Ioi m (r*E), ← integral_comp_mul_left_Ioi'
      (fun x : ℝ => exp x • m (exp x)) E hr, smul_eq_mul]
    have ht (V : ℝ) (hV : V ∈ Ioi E) : exp (r*V) • m (exp (r*V)) = T * tail μ F r T E V := by
      simp only [m, exp_lt_exp, mul_lt_mul_iff_right₀ hr, tail, ite_eq_left (Set.mem_Ioi.mp hV).le, smul_eq_mul]
      field_simp
    rw [setIntegral_congr_fun measurableSet_Ioi ht, integral_const_mul, mul_assoc]
    congr 2
    rw [← integral_Ici_eq_integral_Ioi]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [tail, show ¬E ≤ x from hx]
  apply (div_le_iff₀ hT).mpr
  rw [heq,htail]
  dsimp only [U] at *
  linarith only [hlo]
end SingleLineLayer

namespace SingleLineMass
open MeasureTheory Real Finset SingleLineWeight SingleLinePrime
noncomputable def block (η h w : ℝ) (j : ℕ) (t : ℝ) :=
  poly (primes (j*w) ((j+1)*w)) (primeCoeff η h) t

private lemma split_sum {β : Type*} [AddCommMonoid β] (u : ℕ → β) {w : ℝ} (hw : 0 ≤ w)
    (J : ℕ) : ∑ p ∈ primes 0 (J*w), u p =
      ∑ j ∈ Finset.range J, ∑ p ∈ primes (j*w) ((j+1)*w), u p := by
  induction J with
  | zero => simp [primes]
  | succ J ih =>
    rw [Nat.cast_succ, sum_range_succ, ← ih]
    have he : primes 0 ((J+1)*w) = primes 0 (J*w) ∪ primes (J*w) ((J+1)*w) := by
      ext p
      rw [mem_union, mem_primes, mem_primes, mem_primes]
      have h0 : 0 ≤ (J:ℝ)*w := by positivity
      have h1 : (J:ℝ)*w ≤ (J+1)*w := by linarith
      grind
    rw [he, Finset.sum_union]
    rw [Finset.disjoint_left]
    intro p hp hp'
    exact not_lt_of_ge (mem_primes.mp hp).2.2 (mem_primes.mp hp').2.1

noncomputable def full (η h t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 2 ⌊exp h⌋₊, (term η h n : ℂ) * wave n t

theorem decompose {η h w : ℝ} (J : ℕ) (hw : 0 < w) (he : h=J*w)
    (hη : 0 < η) (t : ℝ) : -(full η h t).re ≤
    (∑ j ∈ Finset.range J, ‖block η h w j t‖) +
      ∑ n ∈ (Finset.Icc 2 ⌊exp h⌋₊).filter (fun n => ¬n.Prime), term η h n := by
  classical
  let S := Finset.Icc 2 ⌊exp h⌋₊
  have hsplit := Finset.sum_filter_add_sum_filter_not S Nat.Prime (fun n => (term η h n : ℂ)*wave n t)
  have hpS : S.filter Nat.Prime = primes 0 h := by
    ext p
    simp only [S, Finset.mem_filter, Finset.mem_Icc, primes, Real.exp_zero, Nat.floor_one, Finset.mem_Ioc]
    change (2 ≤ p ∧ p ≤ _) ∧ p.Prime ↔ (1 < p ∧ p ≤ _) ∧ p.Prime
    rfl
  have heq : ∑ n ∈ S.filter Nat.Prime, (term η h n : ℂ)*wave n t =
      ∑ j ∈ Finset.range J, block η h w j t := by
    rw [hpS]
    calc
      _ = ∑ n ∈ primes 0 h, primeCoeff η h n * wave n t := by
        apply Finset.sum_congr rfl
        intro n hn
        have hp := mem_primes.mp hn
        simp only [term, ArithmeticFunction.vonMangoldt_apply_prime hp.1, primeCoeff]
        rw [mul_comm (weight η h (log n)), mul_div_mul_left _ _ hp.2.1.ne']
      _ = _ := by
        conv_lhs => arg 1; rw [he]
        exact split_sum _ hw.le J
  rw [← show (∑ n ∈ S, (term η h n : ℂ)*wave n t) = full η h t from rfl, ← hsplit, heq, Complex.add_re]
  have h1 : -(∑ j ∈ Finset.range J, block η h w j t).re ≤ ∑ j ∈ Finset.range J, ‖block η h w j t‖ :=
    ((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans (norm_sum_le ..)
  have h2 : -(∑ n ∈ S.filter (fun n => ¬n.Prime), (term η h n : ℂ)*wave n t).re ≤
      ∑ n ∈ S.filter (fun n => ¬n.Prime), term η h n := by
    apply le_trans ((neg_le_abs _).trans (Complex.abs_re_le_norm _))
    apply le_trans (norm_sum_le ..)
    apply Finset.sum_le_sum
    intro n hn
    obtain ⟨hn2,hnH⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    have hn1 : (1:ℝ) < n := by exact_mod_cast (show 1<n by omega)
    have hnpos : (0:ℝ) < n := by linarith
    have hl := log_pos hn1
    have hyh := (log_le_iff_le_exp hnpos).mpr ((Nat.cast_le.mpr hnH).trans (Nat.floor_le (exp_pos _).le))
    have hpos : 0 ≤ term η h n := div_nonneg (mul_nonneg (weight_nonneg hl.le hyh hη)
      ArithmeticFunction.vonMangoldt_nonneg) (by positivity)
    have hphase : ‖wave n t‖ = 1 := by
      unfold wave
      rw [← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hnpos]
      simp
    rw [norm_mul, hphase, mul_one, Complex.norm_real, Real.norm_of_nonneg hpos]
  linarith only [h1,h2]
end SingleLineMass

namespace SingleLinePrime
open Finset Real MeasureTheory Set Filter

noncomputable def sample (T : ℝ) := (volume : Measure ℝ).restrict (Icc T (2*T))
instance (T : ℝ) : IsFiniteMeasure (sample T) :=
  isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne

theorem markov (T X : ℝ) (q : ℕ) (S : Finset ℕ) (c : ℕ → ℂ) {cut : ℝ}
    (hT : 1 ≤ T) (hP : ∀ p ∈ S, Nat.Prime p) (hX : 0 ≤ X) (hPX : ∀ p ∈ S, (p : ℝ) ≤ X)
    (hlen : X^q ≤ T) (hl : 0 < cut) :
    (sample T).real {t | cut < ‖poly S c t‖} ≤
      16*Real.pi*T*((q:ℝ)*(∑ p ∈ S, ‖c p‖^2)/cut^2)^q := by
  have hp : Continuous (poly S c) := by
    unfold poly wave
    apply continuous_finsetSum
    intro n hn
    apply continuous_const.mul
    exact Continuous.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast (hP n hn).ne_zero))
  let f := fun t => ‖poly S c t‖^(2*q)
  have hfi : Integrable f (sample T) := (hp.norm.pow _).integrableOn_Icc
  have hprob := mul_meas_ge_le_integral_of_nonneg (f := f) (μ := sample T)
    (Eventually.of_forall (fun t => pow_nonneg (norm_nonneg _) _)) hfi (cut^(2*q))
  have hm := prime_block_moment T X q S c hT hP hX hPX hlen
  have hm' := measureReal_mono (μ := sample T) (s₁ := {t | cut < ‖poly S c t‖})
    (s₂ := {t | cut^(2*q) ≤ f t}) (fun x hx => pow_le_pow_left₀ hl.le (le_of_lt hx) _)
  have hf' : (q.factorial:ℝ) ≤ (q:ℝ)^q := by exact_mod_cast Nat.factorial_le_pow q
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf'
    (by positivity : 0 ≤ 16*Real.pi*T)) (by positivity : 0 ≤ (∑ p ∈ S, ‖c p‖^2)^q)
  have hbound := (mul_le_mul_of_nonneg_left hm' (pow_nonneg hl.le _)).trans (hprob.trans (hm.trans hmul))
  rw [div_pow, mul_pow, ← pow_mul]
  rw [← mul_div_assoc, le_div_iff₀ (pow_pos hl _)]
  linarith only [hbound]
end SingleLinePrime

namespace SingleLineMass
open MeasureTheory Real Finset Set SingleLineWeight SingleLinePrime

noncomputable def Y (η t : ℝ) := -log ‖riemannZeta ((1/2+η:ℝ)+(t:ℂ)*Complex.I)‖

theorem gw (rh : RiemannHypothesis) : ∃ A : ℝ, 1 ≤ A ∧ ∀ {η h t T K : ℝ},
    0 < η → η ≤ 1 → 0 < h → h ≤ log T → 10 ≤ T → T ≤ t → t ≤ 2*T →
    1 ≤ K → h⁻¹ ≤ K → Y η t ≤ log T * H (η*h)/h - (full η h t).re +
      A*(1+H (η*h))*K^2 := by
  obtain ⟨C,hC,HG⟩ := Conjectures.NegMoments.ZetaGuinandWeilInequality rh
  refine ⟨10*(C+1), by linarith, fun {η h t T K} hη hη1 hh hhT hT htt ht2 hK hi => ?_⟩
  have ht : 0<t := by linarith
  have hT' : 0<T := by linarith
  have hv := HG η h t hη hη1 hh (by rw [abs_of_pos ht]; linarith)
  let L := H (η*h)
  have hL : 0 ≤ L := neg_nonneg.mpr (log_nonpos
    (sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith [mul_pos hη hh])))
    (by linarith [exp_pos (-(η*h))]))
  let b := fun y : ℝ => if |y| ≤ h then y*∫ u in Set.Icc η 2, sinh ((h-|y|)*u)/(cosh (h*u)-1) else 0
  let S := Finset.Icc 2 ⌊exp h⌋₊
  let P := |t|^(-2:ℤ)*(1+(1+exp (h/2))*(1+L)/h^2)
  change Y η t ≤ log (2+|t|)*L/h -
    (∑ n ∈ S, ((b (log n)*ArithmeticFunction.vonMangoldt n/(log n*sqrt n):ℝ):ℂ)*wave n t).re +
      C*(1+L/h+(1+L)/h^2+P) at hv
  have hp : (∑ n ∈ S, ((b (log n)*ArithmeticFunction.vonMangoldt n/(log n*sqrt n):ℝ):ℂ)*wave n t) =
      full η h t := by
    apply Finset.sum_congr rfl
    intro n hn
    obtain ⟨hn2,hnN⟩ := Finset.mem_Icc.mp hn
    have hn1 : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
    have hlog := log_pos hn1
    have hlog' := (log_le_iff_le_exp (by linarith : 0<(n:ℝ))).mpr ((Nat.cast_le.mpr hnN).trans (Nat.floor_le (exp_pos _).le))
    simp only [b, abs_of_pos hlog, hlog', ite_true, term, weight]
  rw [hp] at hv
  have hlog : log (2+|t|) ≤ log T+2 := by
    rw [abs_of_pos ht]
    apply (log_le_iff_le_exp (by linarith)).mpr
    rw [exp_add, exp_log hT']
    nlinarith [mul_nonneg (sub_nonneg.mpr (add_one_le_exp (2:ℝ))) hT'.le]
  let Z := (1+L)*K^2
  have hKsq : K ≤ K^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hK) (by linarith : 0 ≤ K)]
  have hZ : 1 ≤ Z := one_le_mul_of_one_le_of_one_le (by linarith) (hK.trans hKsq)
  have h2 : (1+L)/h^2 ≤ Z := by
    dsimp [Z]; rw [div_eq_mul_inv, ← inv_pow]; gcongr
  have h1 : L/h ≤ Z := by
    rw [div_eq_mul_inv]
    exact mul_le_mul (by linarith : L ≤ 1+L) (hi.trans hKsq) (by positivity) (by linarith)
  have hpt : P ≤ 3*Z := by
    dsimp only [P]
    rw [abs_of_pos ht, zpow_neg, zpow_ofNat, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
    rw [mul_div_assoc]
    have hexp := (exp_le_exp.mpr (by linarith : h/2 ≤ log T)).trans_eq (exp_log hT')
    have hterm := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1+exp (h/2))
    have hsq : 2+T ≤ t^2 := by nlinarith [sq_nonneg (t-1)]
    nlinarith only [hterm, mul_le_mul_of_nonneg_right hexp (by linarith : 0 ≤ Z),
      hZ, mul_le_mul_of_nonneg_right hsq (by linarith : 0 ≤ Z), mul_nonneg (sq_nonneg t) (by linarith : 0 ≤ Z)]
  have hmain := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlog hL) hh.le
  have herror := mul_le_mul_of_nonneg_left (by linarith : 1+L/h+(1+L)/h^2+P ≤ 6*Z) hC.le
  change Y η t ≤ log T*L/h-(full η h t).re+10*(C+1)*(1+L)*K^2
  rw [mul_assoc (10*(C+1)) (1+L)]
  rw [add_mul,add_div] at hmain
  linarith only [hv, hmain, herror, h1, show 2*L/h = 2*(L/h) by ring,
    mul_nonneg hC.le (by linarith : 0 ≤ Z), hZ]
end SingleLineMass

namespace SingleLineMass
open MeasureTheory Real Finset Filter SingleLineWeight SingleLinePrime

lemma Hpos {z : ℝ} (hz : 0 < z) : 0 ≤ SingleLineWeight.H z := (MertensRH.H_pos hz).le

private lemma logH_bound {a h : ℝ} (ha : 0 ≤ a) (hh : 1 ≤ h) :
    H (exp (-a)*h) ≤ a+1 := by
  let u := exp (-a)
  have hu : 0 < u := exp_pos _
  have hu1 : u ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr ha)
  have hug : u ≤ u*h := le_mul_of_one_le_right hu.le hh
  have hanti := MertensRH.H_strictAnti.antitoneOn hu (hu.trans_le hug) hug
  apply hanti.trans
  change -log (1-exp (-u)) ≤ a+1
  have he := add_one_le_exp u
  have hdiv : u/2 ≤ 1-exp (-u) := by
    rw [exp_neg, le_sub_comm, inv_le_comm₀ (exp_pos _) (by linarith : 0 < 1-u/2), inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-u/2)]
    nlinarith [mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ 1-u/2),
      mul_nonneg hu.le (sub_nonneg.mpr hu1)]
  have hl := log_le_log (by positivity : 0 < u/2) hdiv
  rw [log_div hu.ne' (by norm_num), show log u = -a from log_exp _] at hl
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

private lemma full_bound {η h : ℝ} (hη : 0 < η) (hη2 : η ≤ 2) (hh : 0 < h) (t : ℝ) :
    -(full η h t).re ≤ exp h * (4+18*H (η*h)) := by
  let S := Finset.Icc 2 ⌊exp h⌋₊
  let B := 4+18*H (η*h)
  have hL := Hpos (mul_pos hη hh)
  have hB : 0 ≤ B := by dsimp [B]; linarith
  have hterm {n : ℕ} (hn : n ∈ S) : ‖(term η h n : ℂ)*wave n t‖ ≤ B := by
    obtain ⟨hn2,hnH⟩ := mem_Icc.mp hn
    have hn1 : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
    have hp : (0:ℝ)<n := by linarith
    let y := log (n : ℝ)
    have hy : 0 < y := log_pos hn1
    have hyh : y ≤ h := (log_le_iff_le_exp hp).mpr ((Nat.cast_le.mpr hnH).trans (Nat.floor_le (exp_pos _).le))
    have hv := weight_bound hh hy hyh hη hη2
    have he : exp (-(η*y)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [mul_pos hη hy])
    have hcor := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (y/h-1/2)] : y/h*(1-y/h) ≤ 1) hL
    have hb : weight η h y ≤ B := by dsimp [B]; linear_combination hv + 4*he + 18*hcor
    have hlog : ArithmeticFunction.vonMangoldt n ≤ y := ArithmeticFunction.vonMangoldt_le_log
    have hs : 1 ≤ sqrt (n:ℝ) := (Real.one_le_sqrt.mpr hn1.le)
    have hnw := weight_nonneg hy.le hyh hη
    have hpos : 0 ≤ term η h n := div_nonneg (mul_nonneg hnw ArithmeticFunction.vonMangoldt_nonneg) (mul_nonneg hy.le (sqrt_nonneg _))
    have hphase : ‖wave n t‖ = 1 := by
      unfold wave
      rw [← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hp]; simp
    rw [norm_mul, hphase, mul_one, Complex.norm_real, Real.norm_of_nonneg hpos]
    apply (div_le_iff₀ (mul_pos hy (sqrt_pos.mpr hp))).mpr
    exact (mul_le_mul hb hlog ArithmeticFunction.vonMangoldt_nonneg hB).trans
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hy.le hs) hB)
  have hcard : (S.card:ℝ) ≤ exp h := by
    apply le_trans _ (Nat.floor_le (exp_pos _).le)
    exact_mod_cast (show S.card ≤ ⌊exp h⌋₊ by simp [S,Nat.card_Icc])
  apply le_trans ((neg_le_abs _).trans (Complex.abs_re_le_norm _))
  apply le_trans (norm_sum_le ..)
  apply le_trans (Finset.sum_le_sum (fun n (hn : n ∈ S) => hterm hn))
  simpa using mul_le_mul_of_nonneg_right hcard hB

theorem eventual_scales {r : ℝ} (hr : 0 < r) (k : ℕ) (K : ℝ) :
    ∀ᶠ a : ℝ in atTop, K*a^k ≤ MertensRH.E r a := by
  let B := max 1 K
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  filter_upwards [eventually_ge_atTop (1:ℝ), MertensRH.eventually_linear_log hr
    ((k:ℝ)+(r+1)) (log B)] with a ha h
  have hap : 0 < a := by linarith
  apply (mul_le_mul_of_nonneg_right (le_max_right 1 K) (pow_nonneg hap.le _)).trans
  change B*a^k ≤ _
  rw [← exp_log hB, ← rpow_natCast, rpow_def_of_pos hap, ← exp_add, MertensRH.E]
  apply exp_le_exp.mpr
  linarith only [h]

theorem cutoff {r : ℝ} (hr : 0 < r) (rh : RiemannHypothesis) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ᶠ a : ℝ in atTop, ∀ T t : ℝ, 10 ≤ T → T ≤ t → t ≤ 2*T →
      MertensRH.E r a ≤ log T → Y (exp (-a)) t ≤ C₀ * log T := by
  obtain ⟨A,hA,Hg⟩ := gw rh
  refine ⟨8/r+40+4*A,by linarith [show 0 ≤ 8/r by positivity],?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),eventual_scales hr 2 4,
    eventual_scales hr 0 (exp 2), MertensRH.eventually_linear_log (half_pos hr) (r+1) 0] with a ha hE h2 hl
  intro T t hT htt ht2 hD
  let D := log T
  have hD2 : exp 2 ≤ D := by simpa using h2.trans hD
  have hDp : 0 < D := (exp_pos _).trans_le hD2
  let h := log D/2
  have hh : 1 ≤ h := by dsimp [h]; linarith [log_exp 2, log_le_log (exp_pos 2) hD2]
  have hh0 : 0<h := by linarith
  have hhu : h ≤ D := by dsimp [h]; linarith [log_le_sub_one_of_pos hDp]
  have hlD := log_le_log (MertensRH.E_pos r a) hD
  rw [MertensRH.log_E] at hlD
  have hscale : r*a/4 ≤ h := by dsimp [h,D]; linarith only [hlD,hl]
  let η := exp (-a)
  have hη : 0<η := exp_pos _
  have hη1 : η ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hL := logH_bound (a := a) (by linarith) hh
  have hL0 := Hpos (mul_pos hη hh0)
  have hmain : H (η*h)/h ≤ 8/r := by
    rw [div_le_div_iff₀ hh0 hr]
    nlinarith [mul_le_mul_of_nonneg_right hL hr.le]
  have he : exp h * exp h = D := by rw [← exp_add,show h+h = log D by dsimp [h]; ring, exp_log hDp]
  have hDa : 2*a ≤ exp h := by
    have hh := hE.trans hD
    change _ ≤ D at hh
    nlinarith [exp_pos h, sq_nonneg (exp h - 2*a)]
  have hpoly := full_bound hη (by linarith : η ≤ 2) hh0 t
  have hp : -(full η h t).re ≤ 40*D := by
    apply hpoly.trans
    rw [← he]
    have hx : 4+18*H (η*h) ≤ 40*exp h := by linarith only [hL,hDa,ha]
    nlinarith only [mul_le_mul_of_nonneg_left hx (exp_pos h).le]
  have hd : a+2 ≤ D := by have := hE.trans hD; change _ ≤ D at this; nlinarith
  have hg := Hg hη hη1 hh0 hhu hT htt ht2 (K := 1) le_rfl (inv_le_one_of_one_le₀ hh)
  simp only [one_pow, mul_one] at hg
  have hm := mul_le_mul_of_nonneg_left hmain hDp.le
  change Y η t ≤ (8/r+40+4*A)*D
  change Y η t ≤ D*H (η*h)/h-(full η h t).re + A*(1+H (η*h)) at hg
  rw [← mul_div_assoc] at hm
  nlinarith only [hg,hp,hm,mul_le_mul_of_nonneg_left (by linarith only [hd,hL] : 1+H (η*h) ≤ D) (by linarith : 0 ≤ A),
    mul_nonneg (by linarith : 0 ≤ A) hDp.le]
end SingleLineMass

namespace SingleLineMass
open MeasureTheory Real Filter Finset SingleLineWeight SingleLinePrime

noncomputable def Z : ℝ := 1 + ∑' n : ℕ, (1/(n:ℝ)^2)
lemma Zpos : 0 < Z := by unfold Z; positivity
noncomputable def cut (V : ℝ) (J j : ℕ) := V/(Z*J*((J-j:ℕ):ℝ)^2)

lemma total_cut {V : ℝ} (hV : 0 ≤ V) {J : ℕ} (_hJ : 0 < J) :
    ∑ j ∈ range J, cut V J j ≤ V/J := by
  let F := fun n : ℕ => 1/(n:ℝ)^2
  have hs : Summable F := Real.summable_one_div_nat_pow.mpr (by norm_num)
  have he : ∑ j ∈ range J, F (J-j) = ∑ n ∈ (range J).image (fun j => J-j), F n :=
    (sum_image (by intro i hi j hj h; have := mem_range.mp hi; have := mem_range.mp hj; omega)).symm
  have hm := hs.sum_le_tsum ((range J).image (fun j => J-j)) (fun n _ => by dsimp [F]; positivity)
  have hm' : ∑ j ∈ range J, F (J-j) ≤ Z := by rw [he]; unfold Z; dsimp [F] at hm ⊢; linarith
  have eq (j : ℕ) : cut V J j = (V/J/Z)*F (J-j) := by unfold cut F; ring
  simp_rw [eq, ← Finset.mul_sum]
  have hh := mul_le_mul_of_nonneg_left hm' (div_nonneg (div_nonneg hV (Nat.cast_nonneg J)) Zpos.le)
  rwa [div_mul_cancel₀ _ Zpos.ne'] at hh

theorem event_cover {r A C₀ : ℝ} (hr : 0 < r) (hA : 1 ≤ A) (hC : 1 ≤ C₀)
    (hgw : ∀ {η h t T K : ℝ}, 0 < η → η ≤ 1 → 0 < h → h ≤ log T → 10 ≤ T →
      T ≤ t → t ≤ 2*T → 1 ≤ K → h⁻¹ ≤ K →
      Y η t ≤ log T * H (η*h)/h - (full η h t).re + A*(1+H (η*h))*K^2) :
    ∀ᶠ a : ℝ in atTop, ∀ T V : ℝ, 10 ≤ T → MertensRH.E r a ≤ V → V ≤ C₀*log T →
      ∀ (J : ℕ), 0 < J → (J:ℝ) ≤ 2*a →
      let w := log T/V
      let h := J*w
      let η := exp (-a)
      H (η*h) ≤ J-2 →
      ∀ t ∈ Set.Icc T (2*T), V < Y η t → ∃ j ∈ range J, cut V J j < ‖block η h w j t‖ := by
  let B := 48 + 144*log 4*(C₀+1) + 3*A*C₀^2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  filter_upwards [eventually_ge_atTop (1:ℝ), powers_cost, eventual_scales hr 2 (2*B+2)] with a ha hp hE
  intro T V hT hEV hVC J hJ hJa w h η hH t ht hY
  have hV := (MertensRH.E_pos r a).trans_le hEV
  have hD : 0 < log T := log_pos (by linarith)
  have hw : 0 < w := div_pos hD hV
  have hJr : (0:ℝ)<J := by exact_mod_cast hJ
  have hJ1 : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have hh : 0<h := mul_pos hJr hw
  have hη : 0<η := exp_pos _
  have hη1 : η ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hL := Hpos (mul_pos hη hh)
  have hw' : w⁻¹ ≤ C₀ := by dsimp [w]; rw [inv_div, div_le_iff₀ hD]; linarith
  have hi : h⁻¹ ≤ C₀ := (inv_anti₀ hw (le_mul_of_one_le_left hw.le hJ1)).trans hw'
  have hVa := hE.trans hEV
  have hJV : (J : ℝ) ≤ V := by nlinarith [mul_nonneg hB (sq_nonneg a), sq_nonneg (a-1)]
  have hhD : h ≤ log T := by dsimp [h,w]; rw [← mul_div_assoc, div_le_iff₀ hV]; nlinarith [mul_le_mul_of_nonneg_right hJV hD.le]
  have hg := hgw hη hη1 hh hhD hT ht.1 ht.2 hC hi
  have hdc := decompose J hw rfl hη t
  have hpp := hp h hh
  have hpt : 72*H (η*h)/h*log 4*(1+h) = 72*H (η*h)*log 4*(h⁻¹+1) := by field_simp
  have hpow : 16*(a+2)+72*H (η*h)/h*log 4*(1+h) ≤ 48*a + 144*log 4*(C₀+1)*a := by
    rw [hpt]
    have ht1 := mul_le_mul (show H (η*h) ≤ 2*a by linarith) (show h⁻¹+1 ≤ C₀+1 by linarith)
      (by positivity : 0 ≤ h⁻¹+1) (by linarith)
    nlinarith only [mul_le_mul_of_nonneg_left ht1 (by positivity : 0 ≤ 72*log 4),ha]
  have herr : A*(1+H (η*h))*C₀^2 ≤ 3*A*C₀^2*a := by
    nlinarith only [mul_le_mul_of_nonneg_right (by linarith : 1+H (η*h) ≤ 3*a)
      (by positivity : 0 ≤ A*C₀^2)]
  have hab : B*a ≤ V/J := by rw [le_div_iff₀ hJr]; nlinarith [mul_le_mul_of_nonneg_left hJa (by positivity : 0 ≤ B*a)]
  have hhcalc : log T * H (η*h)/h = (V/J)*H (η*h) := by dsimp [h,w]; field_simp
  have hmain : log T*H (η*h)/h ≤ V-2*(V/J) := by
    rw [hhcalc]; have e := mul_le_mul_of_nonneg_left hH (div_nonneg hV.le hJr.le)
    nlinarith only [e,div_mul_cancel₀ V hJr.ne']
  by_contra! hn
  have hz := (Finset.sum_le_sum hn).trans (total_cut hV.le hJ)
  change -(full η h t).re ≤ (∑ j ∈ range J, ‖block η h w j t‖) + _ at hdc
  change _ ≤ 16*(a+2)+72*H (η*h)/h*log 4*(1+h) at hpp
  dsimp only [B] at hab
  linarith only [hY,hg,hdc,hpp,hpow,herr,hab,hmain,hz]

end SingleLineMass

namespace SingleLineMass
open MeasureTheory Real Filter Finset SingleLineWeight SingleLinePrime MertensRH

private lemma q_upper {V s : ℝ} (hV : 0 ≤ V) (hs : 1 ≤ s) (j : ℕ) :
    (qBlock V s j:ℝ) ≤ V/(j+1) := by
  have hsp : 0<s := by linarith
  have h1 : 0 ≤ 1-1/s := sub_nonneg.mpr ((div_le_one hsp).mpr hs)
  apply (Nat.floor_le (div_nonneg (mul_nonneg h1 hV) (by positivity))).trans
  gcongr
  nlinarith [mul_nonneg (one_div_nonneg.mpr hsp.le) hV]

private lemma zero_order {V s : ℝ} (hV : 6 ≤ V) (hs : 4 ≤ s) :
    V/3 ≤ qBlock V s 0 := by
  have H := Nat.lt_floor_add_one ((1-1/s)*V/(0+1:ℝ))
  have he : 1/s ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  simp only [zero_add,div_one] at H
  unfold qBlock
  simp only [Nat.cast_zero,zero_add,div_one]
  nlinarith [mul_le_mul_of_nonneg_right he (by linarith : 0≤V)]

noncomputable def longC (C₀ : ℝ) := 968*log 4*(1+C₀)*Z^2
noncomputable def shortC (C₀ : ℝ) := 96+648*log 4*(1+C₀)

private lemma exponent_eq {C V r : ℝ} {J j : ℕ} (hC : 0<C) (hV : 0<V) (hj : j<J) :
    let q := qBlock V (log V) j
    exp (r*V) * (C*((J-j : ℕ):ℝ)^6/V)^q =
      exp (r*V-q*blockLog (log V) C J j) := by
  intro q
  have hd : 0 < ((J-j:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hj
  have he : blockLog (log V) C J j = -log (C*((J-j : ℕ):ℝ)^6/V) := by
    rw [log_div (by positivity) hV.ne',log_mul hC.ne' (by positivity),log_pow]
    unfold blockLog
    ring
  rw [he,mul_neg,sub_neg_eq_add,exp_add,exp_nat_mul,exp_log (by positivity)]

theorem block_tails {r C₀ C : ℝ} (hr : 0<r) (hC₀ : 1 ≤ C₀) (hC : 0<C) (hCC : longC C₀ ≤ C) :
    ∀ᶠ a : ℝ in atTop, ∀ T V : ℝ, 10 ≤ T → E r a ≤ V → V ≤ C₀*log T →
      ∀ J : ℕ, 1 ≤ J → (J:ℝ) ≤ 2*a →
      let w := log T/V
      let h := J*w
      let η := exp (-a)
      SingleLineWeight.H (η*h) ≤ J →
      ∀ j ∈ range J, exp (r*V)/T * (sample T).real {t | cut V J j < ‖block η h w j t‖} ≤
        if j=0 then (16*π)*exp (-2*V)
        else (16*π)*exp (r*V-(qBlock V (log V) j:ℝ)*blockLog (log V) C J j) := by
  let K := shortC C₀*Z^2*2^6
  have hshort : 0 ≤ shortC C₀ := by unfold shortC; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  filter_upwards [first_block_variance, eventually_ge_atTop (1:ℝ), eventual_scales hr 0 (exp 4),
    eventual_scales hr 7 (K*exp (3*(r+2)))] with a hfirst ha hVmin hbig
  intro T V hT hEV hVC J hJ hJa w h η hc j hj
  let s := log V
  let q := qBlock V s j
  have hV := (E_pos r a).trans_le hEV
  have hmin : exp 4 ≤ V := by simpa using hVmin.trans hEV
  have hs : 4 ≤ s := by simpa [s] using log_le_log (exp_pos _) hmin
  have hT' : 1 ≤ T := by linarith
  have hD : 0 < log T := log_pos (by linarith)
  have hw : 0 < w := div_pos hD hV
  have hwi : w⁻¹ ≤ C₀ := by dsimp [w]; rw [inv_div, div_le_iff₀ hD]; linarith
  have hjJ := mem_range.mp hj
  have hJp : 0<(J:ℝ) := by exact_mod_cast hJ
  have hd : 0 < ((J-j:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hjJ
  have hη : 0<η := exp_pos _
  have hη2 : η ≤ 2 := by dsimp [η]; linarith [exp_le_one_iff.mpr (by linarith : -a ≤ 0)]
  have hq : (q:ℝ) ≤ V/(j+1) := q_upper hV.le (by linarith : 1 ≤ s) j
  let S := primes (j*w) ((j+1)*w)
  let X := exp ((j+1)*w)
  have hx : ∀ p ∈ S, (p:ℝ) ≤ X := fun p hp => (log_le_iff_le_exp (by exact_mod_cast (mem_primes.mp hp).1.pos)).mp (mem_primes.mp hp).2.2
  have hlen : X^q ≤ T := by
    dsimp [X]
    rw [← exp_nat_mul, ← exp_log (by linarith : 0<T)]
    apply exp_le_exp.mpr
    dsimp only [w]
    have hx := (le_div_iff₀ (by positivity)).mp hq
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hV]
    nlinarith only [mul_le_mul_of_nonneg_right hx hD.le]
  have hcut : 0 < cut V J j := div_pos hV (mul_pos (mul_pos Zpos hJp) (sq_pos_of_pos hd))
  let var := ∑ p ∈ S, ‖primeCoeff η h p‖^2
  have hvar : 0 ≤ var := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hb := markov T X q S (primeCoeff η h) hT' (fun p hp => (mem_primes.mp hp).1)
    (exp_pos _).le hx hlen hcut
  have hm := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ exp (r*V)/T)
  change _ ≤ exp (r*V)/T*(16*π*T*((q:ℝ)*var/(cut V J j)^2)^q) at hm
  rw [show exp (r*V)/T*(16*π*T*((q:ℝ)*var/(cut V J j)^2)^q) =
    (16*π)*(exp (r*V)*((q:ℝ)*var/(cut V J j)^2)^q) by field_simp] at hm
  apply hm.trans
  by_cases hj0 : j=0
  · rw [ite_eq_left hj0]
    have hq0 : (q:ℝ) ≤ V := by simpa [hj0] using hq
    have hqlo : V/3 ≤ (q:ℝ) := by
      have e : 6 ≤ exp 4 := by have := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤4) 3; norm_num [Finset.sum_range_succ] at this; linarith
      simpa [q,hj0] using zero_order (e.trans hmin) hs
    have hvs : var ≤ shortC C₀*a := by
      have h0 := hfirst J w (by exact_mod_cast hJ) hw hc
      change _ ≤ 32*(a+2)+648*log 4*(1+w)/w at h0
      have he : (1+w)/w = 1+w⁻¹ := by field_simp; ring
      rw [mul_div_assoc,he] at h0
      have hv0 : var ≤ 32*(a+2)+648*log 4*(1+w⁻¹) := by simpa [var,S,hj0,h,η] using h0
      dsimp [shortC]
      have he' := mul_le_mul_of_nonneg_left (show 1+w⁻¹ ≤ (1+C₀)*a by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (by linarith : 0 ≤ 1+C₀)])
        (by positivity : 0 ≤ 648*log 4)
      nlinarith only [hv0,he',ha]
    have hb0 : (q:ℝ)*var/(cut V J j)^2 ≤ K*a^7/V := by
      have he : cut V J j = V/(Z*(J:ℝ)^3) := by simp [cut,hj0]; ring
      rw [he]
      have hpow := pow_le_pow_left₀ hJp.le hJa 6
      have hprod := mul_le_mul hq0 hvs hvar hV.le
      have hh := mul_le_mul hprod hpow (pow_nonneg hJp.le 6) (mul_nonneg hV.le (mul_nonneg hshort (by linarith)))
      dsimp [K]
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg Z)]
    have he : K*a^7/V ≤ exp (-(3*(r+2))) := by
      rw [exp_neg,div_le_iff₀ hV,← div_eq_inv_mul,le_div_iff₀ (exp_pos _)]
      nlinarith only [hbig.trans hEV]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hvar) (sq_nonneg _)) (hb0.trans he) q) (exp_pos _).le).trans
    rw [← exp_nat_mul, ← exp_add]
    exact exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hqlo) (by linarith : 0 ≤ 3*(r+2))])
  · rw [ite_eq_right hj0]
    have hlong := long_block_variance hη hη2 hw (show (1:ℝ) ≤ j by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj0)
      (show (j:ℝ)+1 ≤ J by exact_mod_cast hjJ) hc
    have hv : var ≤ 968*log 4*(1+C₀)*(j+1)*(J-j:ℕ)^2/(J:ℝ)^2 := by
      rw [Nat.cast_sub (by omega : j ≤ J)]
      apply hlong.trans
      gcongr
    have hd' : (0:ℝ) < Z := Zpos
    have hbase : (q:ℝ)*var/(cut V J j)^2 ≤ C*((J-j:ℕ):ℝ)^6/V := by
      have hjp : (0:ℝ)<j+1 := by positivity
      have hmul := mul_le_mul hq hv hvar (div_nonneg hV.le hjp.le)
      have he : (V/(j+1))*(968*log 4*(1+C₀)*(j+1)*((J-j:ℕ):ℝ)^2/(J:ℝ)^2)/(cut V J j)^2 =
          longC C₀*((J-j:ℕ):ℝ)^6/V := by unfold cut longC; field_simp
      apply (div_le_div_of_nonneg_right hmul (sq_nonneg _)).trans
      rw [he]
      gcongr
    rw [← exponent_eq hC hV hjJ]
    gcongr
end SingleLineMass

namespace SingleLineMass
open MeasureTheory Real Filter Finset Set SingleLinePrime MertensRH SingleLineLayer

lemma sample_mem (T : ℝ) : ∀ᵐ t ∂sample T, t ∈ Set.Icc T (2*T) := ae_restrict_mem measurableSet_Icc

theorem tail_envelope {r : ℝ} (hr : 0 < r) (rh : RiemannHypothesis) :
    ∃ c : MomentConstants r, ∀ᶠ a : ℝ in atTop, ∀ T : ℝ, 10 ≤ T → E r a ≤ log T →
      let F := Y (exp (-a))
      (∀ᵐ t ∂sample T, F t ≤ c.C0*log T) ∧
      ∀ V : ℝ, E r a ≤ V → V ≤ c.C0*log T →
        ∀ (hD : 0<log T) (hV : 0<V),
        tail (sample T) F r T (E r a) V ≤
          fejerEnvelope r c.B V (log V) c.C (leastJ a (log T) V hD hV) := by
  obtain ⟨A,hA,hgw⟩ := gw rh
  obtain ⟨C₀,hC₀,hmax⟩ := cutoff hr rh
  let C := max 1 (longC C₀)
  have hC : 1 ≤ C := le_max_left ..
  let Cp := max 0 (log C + 6*log (6/kappa r) - 6 + kappa r)
  let c : MomentConstants r := ⟨C₀,16*π,C,Cp,Cp+12,hr,by linarith,by positivity,
    hC,le_max_left ..,le_max_right ..,le_rfl⟩
  refine ⟨c,?_⟩
  filter_upwards [hmax,event_cover hr hA hC₀ hgw,block_tails hr hC₀ (by linarith : 0<C) (le_max_right ..),
    good_moment_eventually c] with a hm he hb hgood
  intro T hT hDE F
  constructor
  · filter_upwards [sample_mem T] with t ht
    exact hm T t hT ht.1 ht.2 hDE
  intro V hEV hVC hD hV
  let J := leastJ a (log T) V hD hV
  let w := log T/V
  let h := J*w
  let η := exp (-a)
  have hspec := leastJ_spec a hD hV
  have hj4 : 4 ≤ J := hspec.1
  have hj : (0:ℕ)<J := by omega
  have hlim : (J:ℝ) ≤ 2*a := by
    have hd := hgood.dynamic (log T) V hD hV (by nlinarith only [hVC,mul_nonneg c.C0_pos.le hD.le])
    have hl := log_nonneg hgood.one_le
    linarith only [hd, hgood.bandwidth_le,hl]
  have hH : SingleLineWeight.H (η*h) ≤ (J:ℝ)-2 := by
    have e : η*h = exp (-a)*log T*J/V := by dsimp [η,h,w]; ring
    rw [e]
    have hraw : 2 ≤ (J:ℝ) - SingleLineWeight.H (exp (-a)*log T*J/V) := hspec.2
    linarith only [hraw]
  let U := fun j => {t : ℝ | cut V J j < ‖block η h w j t‖}
  have hc := he T V hT hEV hVC J hj hlim hH
  have hp : (sample T).real {t | V < F t} ≤ ∑ j ∈ range J, (sample T).real (U j) := by
    apply le_trans _ (measureReal_biUnion_finset_le (μ := sample T) (range J) U)
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [sample_mem T] with t ht
    intro htv
    obtain ⟨j,hj,hjt⟩ := hc t ht htv
    exact mem_iUnion₂.mpr ⟨j,hj,hjt⟩
  let s := log V
  let b := 16*π
  have hbounds := hb T V hT hEV hVC J hj hlim (by linarith only [hH])
  simp only [tail,ite_eq_left hEV]
  apply (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ exp (r*V)/T)).trans
  rw [Finset.mul_sum]
  apply (Finset.sum_le_sum hbounds).trans_eq
  rw [Finset.sum_range_eq_add_Ico _ hj]
  simp only [ite_true]
  unfold fejerEnvelope
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  simp only [ite_eq_right (by have := (Finset.mem_Ico.mp hj).1; omega : j ≠ 0)]
  rfl
end SingleLineMass

namespace SingleLineMass
open MeasureTheory Set Filter Real MertensRH SingleLinePrime SingleLineLayer

private theorem combine {r a T m : ℝ} (c : MomentConstants r) (hp : GoodMomentParameter c a)
    (hT : 10 ≤ T) (f : ℝ → ℝ) (hint : Integrable f)
    (hfejer : ∀ V : ℝ, E r a ≤ V → V ≤ c.C0 * log T → ∀ hD : 0 < log T, ∀ hV : 0 < V,
      f V ≤ fejerEnvelope r c.B V (log V) c.C (leastJ a (log T) V hD hV))
    (hcutoff : ∀ V, V < E r a ∨ c.C0 * log T < V → f V = 0)
    (hm : m ≤ exp (r*E r a) + r*∫ V, f V) : m ≤ exp (momentConstant c * E r a) := by
  have hB := c.B_pos
  have ha0 : 0 ≤ a := zero_le_one.trans hp.one_le
  have hA : 0 ≤ c.B * (2 * a + 1) * Real.exp (middleD c * E r a) := by positivity
  have hM : 0 ≤ middleK c * U r a := mul_nonneg (Real.exp_nonneg _) (U_pos r a).le
  have hdom (V : ℝ) : f V ≤
      (Icc 0 (middleK c * U r a)).indicator
        (fun _ => c.B * (2 * a + 1) * Real.exp (middleD c * E r a)) V +
        2 * c.B * highKernel V := by
    by_cases hEV : E r a ≤ V
    · have hVp : 0 < V := (E_pos r a).trans_le hEV
      by_cases hcut : V ≤ c.C0 * Real.log T
      · have hf := hfejer V hEV hcut (Real.log_pos (by linarith)) hVp
        have hmax : V ≤ 2 * c.C0 * Real.log T := by
          have ht : 0 ≤ c.C0 * Real.log T := by
            exact mul_nonneg c.C0_pos.le (Real.log_pos (by linarith only [hT] : 1 < T)).le
          linarith only [hcut, ht]
        have hb := block_tail_controls c hp (Real.log_pos (by linarith only [hT] : 1 < T)) hVp hEV hmax
        have ht := hf.trans hb
        by_cases hVM : V ≤ middleK c * U r a
        · simpa only [ite_eq_left hVM, indicator_of_mem (show V ∈ Icc 0 (middleK c * U r a) from ⟨hVp.le, hVM⟩),
            highKernel, indicator_of_mem (show V ∈ Ioi 0 from hVp)] using ht
        · simpa only [ite_eq_right hVM, indicator_of_notMem (show V ∉ Icc 0 (middleK c * U r a) from
            fun hv => hVM hv.2), highKernel, indicator_of_mem (show V ∈ Ioi 0 from hVp)] using ht
      · rw [hcutoff V (Or.inr (lt_of_not_ge hcut))]
        exact add_nonneg (indicator_nonneg (fun _ _ => hA) _)
          (mul_nonneg (by positivity) (highKernel_nonneg V))
    · rw [hcutoff V (Or.inl (lt_of_not_ge hEV))]
      exact add_nonneg (indicator_nonneg (fun _ _ => hA) _)
        (mul_nonneg (by positivity) (highKernel_nonneg V))
  have hi := layered_integral_bound hint hM hdom
  have hraw : m ≤ Real.exp (r * E r a) + r *
      (c.B * (2 * a + 1) * Real.exp (middleD c * E r a) * (middleK c * U r a) +
        2 * c.B * highTailMass) := by
    have ht := mul_le_mul_of_nonneg_left hi c.r_pos.le
    linarith only [hm, ht]
  exact absorb_layered_cost c.r_pos c.B_pos.le (Real.exp_nonneg _) (middleD_nonneg c)
    hp.one_le hp.le_scale hraw


private noncomputable def line (η t : ℝ) : ℂ := ((1/2+η:ℝ):ℂ)+(t:ℂ)*Complex.I
private lemma line_im (η t : ℝ) : (line η t).im = t := by simp [line]
private lemma line_ne {η t : ℝ} (ht : 0 < t) : line η t ≠ 1 := by
  intro e
  have he := congrArg Complex.im e
  simp only [line_im, Complex.one_im] at he
  linarith

private lemma nonzero (rh : RiemannHypothesis) {η t : ℝ} (hη : 0 < η) (ht : 0<t) :
    riemannZeta (line η t) ≠ 0 := by
  intro hz
  have he := rh _ hz (by
    rintro ⟨n,e⟩
    have eq := congrArg Complex.im e
    simp [line_im, Complex.mul_im] at eq
    linarith) (line_ne ht)
  simp [line] at he
  linarith

theorem proved (rh : RiemannHypothesis) {r : ℝ} (hr : 0 < r) :
    ∃ c a₀ : ℝ, 0 < c ∧ 1 ≤ a₀ ∧ ∀ a T, a₀ ≤ a → 10 ≤ T → E r a ≤ log T →
      (∫ t in Icc T (2*T), ‖riemannZeta (line (exp (-a)) t)‖^(-r))/T ≤ exp (c*E r a) := by
  obtain ⟨c,h⟩ := tail_envelope hr rh
  obtain ⟨a₀,ha₀⟩ := eventually_atTop.mp (h.and (good_moment_eventually c))
  refine ⟨momentConstant c+1,max 1 a₀,by linarith [momentConstant_nonneg c], le_max_left ..,?_⟩
  intro a T ha hT hET
  obtain ⟨he,hgood⟩ := ha₀ a ((le_max_right _ _).trans ha)
  obtain ⟨hmax,hfejer⟩ := he T hT hET
  let μ := sample T
  let F := Y (exp (-a))
  let f := tail μ F r T (E r a)
  have ht0 : 0<T := by linarith
  have hm : μ.real univ = T := by
    rw [show μ.real univ = volume.real (Icc T (2*T)) from measureReal_restrict_apply_univ _,
      Real.volume_real_Icc_of_le (by linarith)]; ring
  have hη := exp_pos (-a)
  have hcont : ContinuousOn F (Icc T (2*T)) := by
    intro t ht
    have htp := ht0.trans_le ht.1
    have hs := (differentiableAt_riemannZeta (line_ne (η := exp (-a)) htp)).continuousAt
    have hz := nonzero rh hη htp
    have hl : Continuous (line (exp (-a))) := by unfold line; fun_prop
    exact ((hs.comp hl.continuousAt).norm.log (norm_ne_zero_iff.mpr hz)).neg.continuousWithinAt
  have hi : Integrable (fun t => exp (r*F t)) μ :=
    (show ContinuousOn (fun t => exp (r*F t)) (Icc T (2*T)) by fun_prop).integrableOn_Icc
  have hL := layer μ (E := E r a) hr ht0 hm hi hmax
  have hh := tail_integrable μ F hr ht0 hmax (E := E r a)
  have hz (V : ℝ) (hV : V < E r a ∨ c.C0*log T < V) : f V = 0 := by
    rcases hV with hV|hV
    · simp [f,tail,not_le.mpr hV]
    · have hnull : μ {t | V < F t} = 0 := measure_eq_zero_iff_ae_notMem.mpr (by
        filter_upwards [hmax] with t ht
        exact not_lt.mpr (ht.trans hV.le))
      simp [f,tail,measureReal_def,hnull]
  have hb := combine c hgood hT f hh hfejer hz hL
  have heq : (∫ t in Icc T (2*T), ‖riemannZeta (line (exp (-a)) t)‖^(-r)) =
      ∫ t, exp (r*F t) ∂μ := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    have hn := norm_pos_iff.mpr (nonzero rh hη (ht0.trans_le ht.1))
    change ‖riemannZeta (line (exp (-a)) t)‖^(-r) = exp (r*F t)
    rw [Real.rpow_def_of_pos hn]
    unfold F Y line
    congr 1
    ring
  rw [heq]
  apply hb.trans
  apply exp_le_exp.mpr
  nlinarith only [E_pos r a]

end SingleLineMass

theorem Conjectures.NegMoments.ZetaSingleLineMoment :
open MeasureTheory in RiemannHypothesis → ∀ r : ℝ, 0 < r → ∃ C a0 : ℝ, 0 < C ∧ 1 ≤ a0 ∧ ∀ a T : ℝ, a0 ≤ a → 10 ≤ T → Real.exp (r * a) / a ^ (r + 1) ≤ Real.log T → (∫ t in Set.Icc T (2 * T), ‖riemannZeta ((1 / 2 + Real.exp (-a) : ℝ) + (t : ℂ) * Complex.I)‖ ^ (-r)) / T ≤ Real.exp (C * (Real.exp (r * a) / a ^ (r + 1))) := by
  intro rh r hr
  obtain ⟨C,a₀,hC,h₀,h⟩ := SingleLineMass.proved rh hr
  refine ⟨C,a₀,hC,h₀,?_⟩
  intro a T ha hT he
  have hE := MertensRH.E_eq_exp_div_rpow (r := r) (by linarith : 0<a)
  simpa only [hE, SingleLineMass.line] using h a T ha hT (hE ▸ he)
