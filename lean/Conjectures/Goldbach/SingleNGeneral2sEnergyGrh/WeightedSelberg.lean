import Mathlib
import Conjectures.Goldbach.SingleNGeneral2sEnergyGrh.GallagherCore
import Conjectures.Goldbach.SingleNGeneral2sEnergyGrh.SelbergGrhMeanSquare

/-!
Tent-weighted Selberg mean-square bound for arbitrary (possibly imprimitive) Dirichlet characters.
-/

open Complex Real MeasureTheory Set Filter Finset DirichletCharacter
open SingleN2sSelberg
open scoped BigOperators

noncomputable section

namespace SingleN2sMain

/-- Unweighted imprimitive Selberg mean square on `[X/8, 2X]` for ALL `0 ≤ L ≤ h` (`1 ≤ h ≤ X/100`). -/
private lemma selberg_imprimitive_unweighted_L2 (hGRH : GRHProp) :
    ∃ C_U : ℝ, 0 < C_U ∧ ∀ (X M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M) (h L : ℝ),
      1000 ≤ X → M ≤ X → 1 ≤ h → h ≤ (X : ℝ) / 100 → 0 ≤ L → L ≤ h →
      let U (z : ℝ) : ℂ :=
        ∑ n ∈ Finset.Icc 1 (4 * X),
          if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then
            (χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ) - if χ = 1 then 1 else 0) else 0
      ∫ z in ((X : ℝ) / 8)..(2 * (X : ℝ)), ‖U z‖ ^ 2 ≤ C_U * h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨C_S, hCS_pos, hCS⟩ := selberg_primitive_mean_square hGRH
  refine ⟨4 * C_S + 1000, by positivity, ?_⟩
  intro X M _ χ h L hX hMX hh1 hhX hL0 hLh U
  have hXR : (1000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hlogX_ge4 : 4 ≤ Real.log (X : ℝ) := by
    have h2 : Real.exp 4 < 100 := by
      have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      calc (Real.exp 1) ^ 4 < (2.72 : ℝ) ^ 4 := pow_lt_pow_left₀ he1 (Real.exp_pos _).le (by omega)
        _ < 100 := by norm_num
    have h3 : 4 < Real.log 100 := by rw [← Real.log_exp 4]; exact Real.log_lt_log (Real.exp_pos 4) h2
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 100) (show (100 : ℝ) ≤ (X : ℝ) by linarith)]
  have hlog_sq_le : (Real.log (X : ℝ)) ^ 2 ≤ 4 * (X : ℝ) := by
    have hsq : Real.log (X : ℝ) ≤ 2 * Real.sqrt (X : ℝ) := by
      have h1 : Real.log (Real.sqrt (X : ℝ)) ≤ Real.sqrt (X : ℝ) :=
        (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hXpos)).trans (by linarith)
      rw [Real.log_sqrt hXpos.le] at h1; linarith
    have h2 := pow_le_pow_left₀ (by linarith) hsq 2
    rw [mul_pow, Real.sq_sqrt hXpos.le] at h2; linarith
  have hU_int : IntervalIntegrable (fun z : ℝ => ‖U z‖ ^ 2) volume ((X : ℝ) / 8) (2 * (X : ℝ)) := by
    have hmeas : Measurable U := Finset.measurable_sum _ fun n _ =>
      Measurable.ite ((measurableSet_lt measurable_id measurable_const).inter
        (measurableSet_le measurable_const (measurable_id.add measurable_const))) measurable_const measurable_const
    refine (intervalIntegrable_const (c := (∑ n ∈ Finset.Icc 1 (4 * X), (ArithmeticFunction.vonMangoldt n + 1)) ^ 2)).mono_fun'
      (hmeas.norm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)) 2
    by_cases hc : z < (n : ℝ) ∧ (n : ℝ) ≤ z + L
    · rw [if_pos hc]
      refine (norm_sub_le _ _).trans ?_
      have h1 : ‖χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤ ArithmeticFunction.vonMangoldt n := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact (mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ _) ArithmeticFunction.vonMangoldt_nonneg).trans_eq (one_mul _)
      have h2 : ‖(if χ = 1 then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
      linarith
    · rw [if_neg hc, norm_zero]; linarith [ArithmeticFunction.vonMangoldt_nonneg (n := n)]
  by_cases hL1 : L < 1
  · have hpt : ∀ z ∈ Set.Icc ((X : ℝ) / 8) (2 * (X : ℝ)), ‖U z‖ ^ 2 ≤ (3 * Real.log (X : ℝ)) ^ 2 := by
      intro z _
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      have hcard : ((Finset.Icc (1 : ℕ) (4 * X)).filter (fun n : ℕ => z < (n : ℝ) ∧ (n : ℝ) ≤ z + L)).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun a ha b hb => ?_
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        have hab1 : (a : ℝ) < (b : ℝ) + 1 := by linarith
        have hab2 : (b : ℝ) < (a : ℝ) + 1 := by linarith
        have hlt1 : a < b + 1 := by exact_mod_cast hab1
        have hlt2 : b < a + 1 := by exact_mod_cast hab2
        omega
      dsimp only [U]; rw [← Finset.sum_filter]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ n ∈ (Finset.Icc (1 : ℕ) (4 * X)).filter (fun n : ℕ => z < (n : ℝ) ∧ (n : ℝ) ≤ z + L),
            ‖χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ) - if χ = 1 then 1 else 0‖
          ≤ ∑ _n ∈ (Finset.Icc (1 : ℕ) (4 * X)).filter (fun n : ℕ => z < (n : ℝ) ∧ (n : ℝ) ≤ z + L), (3 * Real.log (X : ℝ)) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
            have h4X : (4 * X : ℝ) ≤ (X : ℝ) ^ 2 := by nlinarith only [hXR]
            have hv : ArithmeticFunction.vonMangoldt n ≤ 2 * Real.log (X : ℝ) := by
              have h1 := ArithmeticFunction.vonMangoldt_le_log (n := n)
              have h2 : (n : ℝ) ≤ (X : ℝ) ^ 2 := (show (n : ℝ) ≤ (4 * X : ℝ) by exact_mod_cast hnI.2).trans h4X
              have h3 := Real.log_le_log (by exact_mod_cast hnI.1) h2
              rw [Real.log_pow] at h3; push_cast at h3; linarith
            refine (norm_sub_le _ _).trans ?_
            have h1 : ‖χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤ ArithmeticFunction.vonMangoldt n := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
              exact (mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ _) ArithmeticFunction.vonMangoldt_nonneg).trans_eq (one_mul _)
            have h2 : ‖(if χ = 1 then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
            linarith
        _ = ((Finset.Icc (1 : ℕ) (4 * X)).filter (fun n : ℕ => z < (n : ℝ) ∧ (n : ℝ) ≤ z + L)).card * (3 * Real.log (X : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 * (3 * Real.log (X : ℝ)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by linarith)
        _ = 3 * Real.log (X : ℝ) := one_mul _
    calc ∫ z in ((X : ℝ) / 8)..(2 * (X : ℝ)), ‖U z‖ ^ 2
        ≤ ∫ _z in ((X : ℝ) / 8)..(2 * (X : ℝ)), (3 * Real.log (X : ℝ)) ^ 2 :=
          intervalIntegral.integral_mono_on (by linarith) hU_int intervalIntegrable_const hpt
      _ = (2 * (X : ℝ) - (X : ℝ) / 8) * (9 * (Real.log (X : ℝ)) ^ 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ (4 * C_S + 1000) * h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
          have hsq_nn : 0 ≤ (Real.log (X : ℝ)) ^ 2 := sq_nonneg _
          have h1 : (2 * (X : ℝ) - (X : ℝ) / 8) * 9 ≤ 1000 * h * (X : ℝ) := by nlinarith only [hXR, hh1]
          have h2 : (2 * (X : ℝ) - (X : ℝ) / 8) * (9 * (Real.log (X : ℝ)) ^ 2) ≤
              1000 * h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by nlinarith only [h1, hsq_nn]
          have hnn : 0 ≤ h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by positivity
          nlinarith only [h2, hCS_pos, hnn]
  · push_neg at hL1
    let q₀ : ℕ := χ.conductor
    haveI : NeZero q₀ := ⟨χ.conductor_ne_zero⟩
    let χ₀ : DirichletCharacter ℂ q₀ := χ.primitiveCharacter
    have hq₀_dvd : q₀ ∣ M := χ.conductor_dvd_level
    have hMpos : 1 ≤ M := Nat.pos_of_ne_zero (NeZero.ne M)
    have hq₀_leX : (q₀ : ℝ) ≤ (X : ℝ) := by exact_mod_cast (Nat.le_of_dvd hMpos hq₀_dvd).trans hMX
    have hχ_one_iff : χ = 1 ↔ q₀ = 1 := DirichletCharacter.eq_one_iff_conductor_eq_one
    have hfloor4X : ⌊4 * (X : ℝ)⌋₊ = 4 * X := by
      have : (4 * (X : ℝ)) = ((4 * X : ℕ) : ℝ) := by push_cast; ring
      rw [this, Nat.floor_natCast]
    have hprim := hCS q₀ χ₀ χ.primitiveCharacter_isPrimitive (X : ℝ) L hXR hq₀_leX hL1 (hLh.trans hhX)
    simp only [hfloor4X] at hprim
    let S_prim (z : ℝ) : ℂ :=
      ∑ n ∈ Finset.Icc 1 (4 * X),
        if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then
          (χ₀ (n : ZMod q₀) * (ArithmeticFunction.vonMangoldt n : ℂ)) else 0
    let Bad : Finset ℕ := (Finset.Icc 1 (4 * X)).filter (fun n => ¬ Nat.Coprime n M)
    let B (z : ℝ) : ℝ := ∑ n ∈ Bad, if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then ArithmeticFunction.vonMangoldt n else 0
    have hpt : ∀ z ∈ Set.Icc ((X : ℝ) / 8) (2 * (X : ℝ)),
        ‖U z‖ ^ 2 ≤ 4 * ‖S_prim z - (if q₀ = 1 then (L : ℂ) else 0)‖ ^ 2 + 4 * (B z) ^ 2 + 4 := by
      intro z hz
      have hcnt : ‖(∑ n ∈ Finset.Icc 1 (4 * X), if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then (if χ = 1 then (1 : ℂ) else 0) else 0) -
          (if q₀ = 1 then (L : ℂ) else 0)‖ ≤ 1 := by
        by_cases h1 : χ = 1
        · have hq1 : q₀ = 1 := hχ_one_iff.mp h1
          rw [if_pos hq1]
          simp only [if_pos h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hcard_eq : ((Finset.Icc (1 : ℕ) (4 * X)).filter (fun n : ℕ => z < (n : ℝ) ∧ (n : ℝ) ≤ z + L)).card =
              ⌊z + L⌋₊ - ⌊z⌋₊ := by
            have hset : (Finset.Icc (1 : ℕ) (4 * X)).filter (fun n : ℕ => z < (n : ℝ) ∧ (n : ℝ) ≤ z + L) =
                Finset.Ioc ⌊z⌋₊ ⌊z + L⌋₊ := by
              ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
              have hz_nn : 0 ≤ z := by linarith [hz.1]
              have hzL_nn : 0 ≤ z + L := by linarith [hz.1]
              constructor
              · rintro ⟨_, hlt, hle⟩
                exact ⟨(Nat.floor_lt hz_nn).mpr hlt, (Nat.le_floor_iff hzL_nn).mpr hle⟩
              · rintro ⟨h1', h2'⟩
                have hlt : z < (n : ℝ) := (Nat.floor_lt hz_nn).mp h1'
                have hle : (n : ℝ) ≤ z + L := (Nat.le_floor_iff hzL_nn).mp h2'
                have hn1 : 1 ≤ n := by omega
                have hn4 : (n : ℝ) ≤ ((4 * X : ℕ) : ℝ) := by push_cast; linarith [hz.2]
                exact ⟨⟨hn1, by exact_mod_cast hn4⟩, hlt, hle⟩
            rw [hset, Nat.card_Ioc]
          rw [hcard_eq]
          have hfl_le : ⌊z⌋₊ ≤ ⌊z + L⌋₊ := Nat.floor_mono (by linarith)
          have hcast : ((⌊z + L⌋₊ - ⌊z⌋₊ : ℕ) : ℂ) - (L : ℂ) = (((⌊z + L⌋₊ : ℝ) - (⌊z⌋₊ : ℝ) - L : ℝ) : ℂ) := by
            rw [Nat.cast_sub hfl_le]; push_cast; ring
          rw [hcast, Complex.norm_real, Real.norm_eq_abs]
          have h1a : (⌊z⌋₊ : ℝ) ≤ z := Nat.floor_le (by linarith [hz.1])
          have h1b : z < (⌊z⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one z
          have h2a : (⌊z + L⌋₊ : ℝ) ≤ z + L := Nat.floor_le (by linarith [hz.1])
          have h2b : z + L < (⌊z + L⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (z + L)
          rw [abs_le]; constructor <;> linarith
        · have hqne : q₀ ≠ 1 := fun hq1 => h1 (hχ_one_iff.mpr hq1)
          simp [if_neg h1, if_neg hqne]
      have hdiff_eu : ‖(∑ n ∈ Finset.Icc 1 (4 * X),
            if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then
              (χ (n : ZMod M) - χ₀ (n : ZMod q₀)) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0)‖ ≤ B z := by
        refine (norm_sum_le _ _).trans ?_
        have hsub :
            (∑ n ∈ Finset.Icc 1 (4 * X),
              ‖if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then
                (χ (n : ZMod M) - χ₀ (n : ZMod q₀)) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0‖) =
            ∑ n ∈ Bad,
              ‖if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then
                (χ (n : ZMod M) - χ₀ (n : ZMod q₀)) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0‖ := by
          symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnb => ?_
          have hcop : Nat.Coprime n M := by
            by_contra hnc; exact hnb (Finset.mem_filter.mpr ⟨hn, hnc⟩)
          have hcopZ : IsCoprime (n : ℤ) (M : ℤ) := by exact_mod_cast hcop.isCoprime
          have heq := DirichletCharacter.primitiveCharacter_apply_of_isCoprime χ hcopZ
          simp only [Int.cast_natCast] at heq
          dsimp only [χ₀]; rw [heq, sub_self, zero_mul]; split_ifs <;> simp
        rw [hsub]
        refine Finset.sum_le_sum fun n hn => ?_
        have hncop : ¬ Nat.Coprime n M := (Finset.mem_filter.mp hn).2
        have hχ0 : χ (n : ZMod M) = 0 := by
          apply MulChar.map_nonunit
          intro hu
          exact hncop ((ZMod.isUnit_iff_coprime n M).mp hu)
        rw [hχ0, zero_sub]
        split_ifs
        · rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          exact (mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ₀ _) ArithmeticFunction.vonMangoldt_nonneg).trans_eq (one_mul _)
        · rw [norm_zero]
      have hdecomp : U z =
          (S_prim z - (if q₀ = 1 then (L : ℂ) else 0)) +
          (∑ n ∈ Finset.Icc 1 (4 * X),
            if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then
              (χ (n : ZMod M) - χ₀ (n : ZMod q₀)) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0) -
          ((∑ n ∈ Finset.Icc 1 (4 * X), if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then (if χ = 1 then (1 : ℂ) else 0) else 0) -
            (if q₀ = 1 then (L : ℂ) else 0)) := by
        dsimp only [U, S_prim]
        have hcancel : ∀ a b c d : ℂ, (a - c) + b - (d - c) = a + b - d := fun a b c d => by ring
        rw [hcancel, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        split_ifs <;> ring
      have htri : ‖U z‖ ≤ ‖S_prim z - (if q₀ = 1 then (L : ℂ) else 0)‖ + B z + 1 := by
        rw [hdecomp]
        have h1 := norm_sub_le
          ((S_prim z - (if q₀ = 1 then (L : ℂ) else 0)) +
            ∑ n ∈ Finset.Icc 1 (4 * X),
              if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then
                (χ (n : ZMod M) - χ₀ (n : ZMod q₀)) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0)
          ((∑ n ∈ Finset.Icc 1 (4 * X), if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then (if χ = 1 then (1 : ℂ) else 0) else 0) -
            (if q₀ = 1 then (L : ℂ) else 0))
        have h2 := norm_add_le
          (S_prim z - (if q₀ = 1 then (L : ℂ) else 0))
          (∑ n ∈ Finset.Icc 1 (4 * X),
            if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then
              (χ (n : ZMod M) - χ₀ (n : ZMod q₀)) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0)
        linarith only [h1, h2, hdiff_eu, hcnt]
      have h3sq : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 4 * a ^ 2 + 4 * b ^ 2 + 4 * c ^ 2 := fun a b c => by
        nlinarith only [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c),
          sq_nonneg a, sq_nonneg b, sq_nonneg c]
      calc ‖U z‖ ^ 2 ≤ (‖S_prim z - (if q₀ = 1 then (L : ℂ) else 0)‖ + B z + 1) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ 4 * ‖S_prim z - (if q₀ = 1 then (L : ℂ) else 0)‖ ^ 2 + 4 * (B z) ^ 2 + 4 * 1 ^ 2 := h3sq _ _ _
        _ = _ := by ring
    -- Bound ∫ B(z)^2 dz ≤ L * (∑_{n ∈ Bad} Λ n)^2 ≤ 16 L (log X)^4 ≤ 64 h X (log X)^2!
    have hB_int : IntervalIntegrable (fun z : ℝ => (B z) ^ 2) volume ((X : ℝ) / 8) (2 * (X : ℝ)) := by
      have hmeas : Measurable B := Finset.measurable_sum _ fun n _ =>
        Measurable.ite ((measurableSet_lt measurable_id measurable_const).inter
          (measurableSet_le measurable_const (measurable_id.add measurable_const))) measurable_const measurable_const
      refine (intervalIntegrable_const (c := (∑ n ∈ Bad, ArithmeticFunction.vonMangoldt n) ^ 2)).mono_fun'
        (hmeas.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
      dsimp only
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hBnn : 0 ≤ B z := Finset.sum_nonneg fun n _ => by split_ifs <;> [exact ArithmeticFunction.vonMangoldt_nonneg; exact le_rfl]
      exact pow_le_pow_left₀ hBnn (Finset.sum_le_sum fun n _ => by split_ifs <;> [exact le_rfl; exact ArithmeticFunction.vonMangoldt_nonneg]) 2
    have hB_L2 : ∫ z in ((X : ℝ) / 8)..(2 * (X : ℝ)), (B z) ^ 2 ≤ 64 * h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
      have hexpB : ∀ z : ℝ, (B z) ^ 2 ≤
          (∑ n ∈ Bad, ArithmeticFunction.vonMangoldt n) * B z := fun z => by
        have hBnn : 0 ≤ B z := Finset.sum_nonneg fun n _ => by split_ifs <;> [exact ArithmeticFunction.vonMangoldt_nonneg; exact le_rfl]
        have hBle : B z ≤ ∑ n ∈ Bad, ArithmeticFunction.vonMangoldt n :=
          Finset.sum_le_sum fun n _ => by split_ifs <;> [exact le_rfl; exact ArithmeticFunction.vonMangoldt_nonneg]
        nlinarith only [hBnn, hBle]
      have hB1_int : ∀ n ∈ Bad, IntervalIntegrable
          (fun z : ℝ => if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then ArithmeticFunction.vonMangoldt n else 0)
          volume ((X : ℝ) / 8) (2 * (X : ℝ)) := fun n _ => by
        have hmeas : Measurable (fun z : ℝ => if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then ArithmeticFunction.vonMangoldt n else 0) :=
          Measurable.ite ((measurableSet_lt measurable_id measurable_const).inter
            (measurableSet_le measurable_const (measurable_id.add measurable_const))) measurable_const measurable_const
        refine (intervalIntegrable_const (c := ArithmeticFunction.vonMangoldt n)).mono_fun' hmeas.aestronglyMeasurable
          (Filter.Eventually.of_forall fun z => ?_)
        dsimp only
        split_ifs
        · rw [Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        · rw [norm_zero]; exact ArithmeticFunction.vonMangoldt_nonneg
      have hB_int1 : IntervalIntegrable B volume ((X : ℝ) / 8) (2 * (X : ℝ)) :=
        intervalIntegrable_sum_finset Bad _ _ _ hB1_int
      have hB_L1 : ∫ z in ((X : ℝ) / 8)..(2 * (X : ℝ)), B z ≤ L * ∑ n ∈ Bad, ArithmeticFunction.vonMangoldt n := by
        dsimp only [B]
        rw [intervalIntegral_sum_finset Bad _ _ _ hB1_int, Finset.mul_sum]
        refine Finset.sum_le_sum fun n _ => ?_
        rw [intervalIntegral.integral_of_le (by linarith)]
        have hind : ∀ z : ℝ, (if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then ArithmeticFunction.vonMangoldt n else 0) =
            (Set.Ico ((n : ℝ) - L) (n : ℝ)).indicator (fun _ => ArithmeticFunction.vonMangoldt n) z := fun z => by
          by_cases hc : z < (n : ℝ) ∧ (n : ℝ) ≤ z + L
          · rw [if_pos hc, Set.indicator_of_mem (s := Set.Ico ((n : ℝ) - L) (n : ℝ)) ⟨by linarith [hc.2], hc.1⟩]
          · rw [if_neg hc, Set.indicator_of_notMem (s := Set.Ico ((n : ℝ) - L) (n : ℝ)) (fun hx => hc ⟨hx.2, by linarith [hx.1]⟩)]
        simp_rw [hind]
        calc ∫ z in Set.Ioc ((X : ℝ) / 8) (2 * (X : ℝ)), (Set.Ico ((n : ℝ) - L) (n : ℝ)).indicator (fun _ => ArithmeticFunction.vonMangoldt n) z
            ≤ ∫ z in Set.Ico ((n : ℝ) - L) (n : ℝ), ArithmeticFunction.vonMangoldt n := by
              rw [MeasureTheory.setIntegral_indicator measurableSet_Ico]
              exact MeasureTheory.setIntegral_mono_set
                (integrableOn_const (by simp [Real.volume_Ico]))
                (Filter.Eventually.of_forall fun _ => ArithmeticFunction.vonMangoldt_nonneg)
                (Filter.Eventually.of_forall fun _ hx => hx.2)
          _ = L * ArithmeticFunction.vonMangoldt n := by
              rw [MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Ico,
                ENNReal.toReal_ofReal (by linarith), smul_eq_mul]; ring
      have heu := euler_loss_sum_le (by omega : 100 ≤ X) hMpos hMX
      have hBad_nn : 0 ≤ ∑ n ∈ Bad, ArithmeticFunction.vonMangoldt n :=
        Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
      calc ∫ z in ((X : ℝ) / 8)..(2 * (X : ℝ)), (B z) ^ 2
          ≤ ∫ z in ((X : ℝ) / 8)..(2 * (X : ℝ)), (∑ n ∈ Bad, ArithmeticFunction.vonMangoldt n) * B z :=
            intervalIntegral.integral_mono_on (by linarith) hB_int (hB_int1.const_mul _) fun z _ => hexpB z
        _ = (∑ n ∈ Bad, ArithmeticFunction.vonMangoldt n) * ∫ z in ((X : ℝ) / 8)..(2 * (X : ℝ)), B z :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ (∑ n ∈ Bad, ArithmeticFunction.vonMangoldt n) * (L * ∑ n ∈ Bad, ArithmeticFunction.vonMangoldt n) :=
            mul_le_mul_of_nonneg_left hB_L1 hBad_nn
        _ = L * (∑ n ∈ Bad, ArithmeticFunction.vonMangoldt n) ^ 2 := by ring
        _ ≤ h * (4 * (Real.log (X : ℝ)) ^ 2) ^ 2 :=
            mul_le_mul hLh (pow_le_pow_left₀ hBad_nn heu 2) (sq_nonneg _) (by linarith)
        _ = 16 * h * (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ 2 := by ring
        _ ≤ 16 * h * (4 * (X : ℝ)) * (Real.log (X : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_sq_le (by positivity)) (sq_nonneg _)
        _ = 64 * h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by ring
    have hSp_int : IntervalIntegrable (fun z : ℝ => ‖S_prim z - (if q₀ = 1 then (L : ℂ) else 0)‖ ^ 2)
        volume ((X : ℝ) / 8) (2 * (X : ℝ)) := by
      have hmeas : Measurable S_prim := Finset.measurable_sum _ fun n _ =>
        Measurable.ite ((measurableSet_lt measurable_id measurable_const).inter
          (measurableSet_le measurable_const (measurable_id.add measurable_const))) measurable_const measurable_const
      refine (intervalIntegrable_const (c := ((∑ n ∈ Finset.Icc 1 (4 * X), ArithmeticFunction.vonMangoldt n) + L) ^ 2)).mono_fun'
        ((hmeas.sub measurable_const).norm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
      dsimp only
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
      have h1 : ‖S_prim z‖ ≤ ∑ n ∈ Finset.Icc 1 (4 * X), ArithmeticFunction.vonMangoldt n :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => by
          split_ifs
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            exact (mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ₀ _) ArithmeticFunction.vonMangoldt_nonneg).trans_eq (one_mul _)
          · rw [norm_zero]; exact ArithmeticFunction.vonMangoldt_nonneg)
      have h2 : ‖if q₀ = 1 then (L : ℂ) else 0‖ ≤ L := by split_ifs <;> [rw [Complex.norm_real, Real.norm_of_nonneg hL0]; simp [hL0]]
      linarith
    have hmono := intervalIntegral.integral_mono_on (by linarith : (X : ℝ) / 8 ≤ 2 * (X : ℝ)) hU_int
      (((hSp_int.const_mul 4).add (hB_int.const_mul 4)).add intervalIntegrable_const) hpt
    rw [intervalIntegral.integral_add ((hSp_int.const_mul 4).add (hB_int.const_mul 4)) intervalIntegrable_const,
      intervalIntegral.integral_add (hSp_int.const_mul 4) (hB_int.const_mul 4),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hprim_h : ∫ z in ((X : ℝ) / 8)..(2 * (X : ℝ)), ‖S_prim z - (if q₀ = 1 then (L : ℂ) else 0)‖ ^ 2 ≤
        C_S * h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 :=
      hprim.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLh hCS_pos.le) hXpos.le) (sq_nonneg _))
    have h4_bd : (2 * (X : ℝ) - (X : ℝ) / 8) * 4 ≤ 10 * h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
      have hsq : 1 ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith only [hlogX_ge4]
      have h1 : 1 ≤ h * (Real.log (X : ℝ)) ^ 2 := by nlinarith only [hh1, hsq]
      nlinarith only [h1, hXpos]
    have hnn_tot : 0 ≤ h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by positivity
    linarith only [hmono, hprim_h, hB_L2, h4_bd, hnn_tot]

/-- Tent-weighted Selberg mean square on `[-h, X]` via `tentW_sub_eq_integral` + Fubini. -/
theorem selberg_imprimitive_weighted_L2 (hGRH : GRHProp) :
    ∃ C_W : ℝ, 0 < C_W ∧ ∀ (X M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M) (h : ℝ),
      1000 ≤ X → M ≤ X → 1 ≤ h → h ≤ (X : ℝ) / 100 →
      let T (x : ℝ) : ℂ :=
        ∑ n ∈ Finset.Icc 1 X,
          if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then
            ((tentW ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
              (χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ) - if χ = 1 then 1 else 0) else 0
      ∫ x in (-h)..(X : ℝ), ‖T x‖ ^ 2 ≤ C_W * h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨C_U, hCU_pos, hCU⟩ := selberg_imprimitive_unweighted_L2 hGRH
  refine ⟨4 * C_U, by positivity, ?_⟩
  intro X M _ χ h hX hMX hh1 hhX T
  have hXR : (1000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  let f (n : ℕ) : ℂ := χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ) - if χ = 1 then 1 else 0
  let U (z L : ℝ) : ℂ := ∑ n ∈ Finset.Icc 1 (4 * X), if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then f n else 0
  -- T x = 0 outside [X/8, 4*X/5] because tentW(n/X) = 0 for n ≤ X/5 or n ≥ 4X/5!
  have hT_zero_lo : ∀ x : ℝ, x < (X : ℝ) / 8 → T x = 0 := by
    intro x hx
    refine Finset.sum_eq_zero fun n _ => ?_
    by_cases hc : x < (n : ℝ) ∧ (n : ℝ) ≤ x + h
    · rw [if_pos hc]
      have hle : (n : ℝ) / (X : ℝ) ≤ 1 / 5 := by
        rw [div_le_iff₀ hXpos]; linarith [hc.2, hhX, hx]
      rw [tentW_eq_zero_of_le hle, Complex.ofReal_zero, zero_mul]
    · rw [if_neg hc]
  have hT_zero_hi : ∀ x : ℝ, 4 * (X : ℝ) / 5 < x → T x = 0 := by
    intro x hx
    refine Finset.sum_eq_zero fun n _ => ?_
    by_cases hc : x < (n : ℝ) ∧ (n : ℝ) ≤ x + h
    · rw [if_pos hc]
      have hge : 4 / 5 ≤ (n : ℝ) / (X : ℝ) := by
        rw [le_div_iff₀ hXpos]; linarith [hc.1, hx]
      rw [tentW_eq_zero_of_ge hge, Complex.ofReal_zero, zero_mul]
    · rw [if_neg hc]
  have hT_int_all : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => ‖T x‖ ^ 2) volume a b := fun a b => by
    have hmeas : Measurable T := Finset.measurable_sum _ fun n _ =>
      Measurable.ite ((measurableSet_lt measurable_id measurable_const).inter
        (measurableSet_le measurable_const (measurable_id.add measurable_const))) measurable_const measurable_const
    refine (intervalIntegrable_const (c := (∑ n ∈ Finset.Icc 1 X, ‖f n‖) ^ 2)).mono_fun'
      (hmeas.norm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)) 2
    by_cases hc : x < (n : ℝ) ∧ (n : ℝ) ≤ x + h
    · rw [if_pos hc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (tentW_nonneg _)]
      exact (mul_le_mul_of_nonneg_right (tentW_le_one _) (norm_nonneg _)).trans_eq (one_mul _)
    · rw [if_neg hc, norm_zero]; exact norm_nonneg _
  have hred : ∫ x in (-h)..(X : ℝ), ‖T x‖ ^ 2 = ∫ x in ((X : ℝ) / 8)..(4 * (X : ℝ) / 5), ‖T x‖ ^ 2 := by
    have h1 := (intervalIntegral.integral_add_adjacent_intervals (hT_int_all (-h) ((X : ℝ) / 8)) (hT_int_all ((X : ℝ) / 8) (X : ℝ))).symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals (hT_int_all ((X : ℝ) / 8) (4 * (X : ℝ) / 5)) (hT_int_all (4 * (X : ℝ) / 5) (X : ℝ))).symm
    have hz1 : ∫ x in (-h)..((X : ℝ) / 8), ‖T x‖ ^ 2 = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      have hae : ∀ᵐ x ∂volume.restrict (Set.Ioc (-h) ((X : ℝ) / 8)), ‖T x‖ ^ 2 = 0 := by
        have hne : ∀ᵐ x ∂volume, x ≠ (X : ℝ) / 8 := by rw [ae_iff]; simp
        filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Ioc] with x hne' hx
        rw [hT_zero_lo x (lt_of_le_of_ne hx.2 hne'), norm_zero, zero_pow two_ne_zero]
      exact MeasureTheory.integral_eq_zero_of_ae hae
    have hz2 : ∫ x in (4 * (X : ℝ) / 5)..(X : ℝ), ‖T x‖ ^ 2 = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx => by
        rw [hT_zero_hi x hx.1, norm_zero, zero_pow two_ne_zero]
    linarith
  rw [hred]
  -- Pointwise decomposition on x ∈ [X/8, 4*X/5] via tentW_sub_eq_integral!
  have hpt : ∀ x ∈ Set.Icc ((X : ℝ) / 8) (4 * (X : ℝ) / 5),
      ‖T x‖ ^ 2 ≤ 2 * ‖U x h‖ ^ 2 + 2 * ((10 / 3 : ℝ) / (X : ℝ)) ^ 2 * h * ∫ s in (0 : ℝ)..h, ‖U (x + s) (h - s)‖ ^ 2 := by
    intro x hx
    have htd_meas : Measurable (fun s : ℝ => tentWDeriv ((x + s) / (X : ℝ))) := by
      unfold tentWDeriv
      have hm : Measurable (fun s : ℝ => (x + s) / (X : ℝ)) := (measurable_const.add measurable_id).div_const _
      exact Measurable.ite (measurableSet_Ioo.preimage hm) measurable_const
        (Measurable.ite (measurableSet_Ioo.preimage hm) measurable_const measurable_const)
    have htd_bd : ∀ s : ℝ, ‖tentWDeriv ((x + s) / (X : ℝ))‖ ≤ 10 / 3 := fun s => by
      unfold tentWDeriv; split_ifs <;> norm_num
    have htent_rep : ∀ n ∈ Finset.Icc 1 X, x < (n : ℝ) → (n : ℝ) ≤ x + h →
        tentW ((n : ℝ) / (X : ℝ)) = tentW (x / (X : ℝ)) +
          (1 / (X : ℝ)) * ∫ s in (0 : ℝ)..h, if x + s < (n : ℝ) then tentWDeriv ((x + s) / (X : ℝ)) else 0 := by
      intro n _ hlt hle
      have hsub := tentW_sub_eq_integral (x / (X : ℝ)) ((n : ℝ) / (X : ℝ))
      have hch : ∫ t in (x / (X : ℝ))..((n : ℝ) / (X : ℝ)), tentWDeriv t =
          (1 / (X : ℝ)) * ∫ s in (0 : ℝ)..((n : ℝ) - x), tentWDeriv ((x + s) / (X : ℝ)) := by
        have hc1 := intervalIntegral.integral_comp_div (f := tentWDeriv) (a := x) (b := (n : ℝ)) (c := (X : ℝ))
        have hc2 := intervalIntegral.integral_comp_add_left (f := fun y : ℝ => tentWDeriv (y / (X : ℝ))) (d := x) (a := 0) (b := (n : ℝ) - x)
        rw [add_zero, add_sub_cancel] at hc2
        rw [← hc2, smul_eq_mul] at hc1
        rw [hc1 hXpos.ne', ← mul_assoc, one_div_mul_cancel hXpos.ne', one_mul]
      have hind : ∫ s in (0 : ℝ)..h, (if x + s < (n : ℝ) then tentWDeriv ((x + s) / (X : ℝ)) else 0) =
          ∫ s in (0 : ℝ)..((n : ℝ) - x), tentWDeriv ((x + s) / (X : ℝ)) := by
        have hint_fn : IntervalIntegrable (fun s : ℝ => if x + s < (n : ℝ) then tentWDeriv ((x + s) / (X : ℝ)) else 0) volume 0 h := by
          refine (intervalIntegrable_const (c := (10 / 3 : ℝ))).mono_fun'
            (Measurable.ite (measurableSet_lt (measurable_const.add measurable_id) measurable_const) htd_meas measurable_const).aestronglyMeasurable
            (Filter.Eventually.of_forall fun s => by dsimp only; split_ifs <;> [exact htd_bd s; norm_num])
        have hsub1 : Set.uIcc (0 : ℝ) ((n : ℝ) - x) ⊆ Set.uIcc (0 : ℝ) h := by
          rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
          exact Set.Icc_subset_Icc_right (by linarith)
        have hsub2 : Set.uIcc ((n : ℝ) - x) h ⊆ Set.uIcc (0 : ℝ) h := by
          rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
          exact Set.Icc_subset_Icc_left (by linarith)
        have hsp := (intervalIntegral.integral_add_adjacent_intervals (hint_fn.mono_set hsub1) (hint_fn.mono_set hsub2)).symm
        rw [hsp]
        have h1 : ∫ s in (0 : ℝ)..((n : ℝ) - x), (if x + s < (n : ℝ) then tentWDeriv ((x + s) / (X : ℝ)) else 0) =
            ∫ s in (0 : ℝ)..((n : ℝ) - x), tentWDeriv ((x + s) / (X : ℝ)) := by
          rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith)]
          have hne : ∀ᵐ s ∂volume, s ≠ (n : ℝ) - x := by rw [ae_iff]; simp
          refine MeasureTheory.integral_congr_ae ?_
          filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Ioc] with s hne' hs
          rw [if_pos (by have := lt_of_le_of_ne hs.2 hne'; linarith)]
        have h2 : ∫ s in ((n : ℝ) - x)..h, (if x + s < (n : ℝ) then tentWDeriv ((x + s) / (X : ℝ)) else 0) = 0 := by
          rw [intervalIntegral.integral_of_le (by linarith)]
          exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun s hs => by rw [if_neg (by linarith [hs.1])]
        linarith
      rw [hind, ← hch, ← hsub]; ring
    have hT_eq : T x = ((tentW (x / (X : ℝ)) : ℝ) : ℂ) * U x h +
        ((1 / (X : ℝ) : ℝ) : ℂ) * ∫ s in (0 : ℝ)..h, ((tentWDeriv ((x + s) / (X : ℝ)) : ℝ) : ℂ) * U (x + s) (h - s) := by
      -- First note Icc 1 X and Icc 1 (4*X) give identical sums on (x + s, x + h] since x + h < X!
      have hU_eq : ∀ s : ℝ, 0 ≤ s → s ≤ h →
          U (x + s) (h - s) = ∑ n ∈ Finset.Icc 1 X, if x + s < (n : ℝ) ∧ (n : ℝ) ≤ x + h then f n else 0 := by
        intro s hs0 hsh
        dsimp only [U]
        have hsub : Finset.Icc 1 X ⊆ Finset.Icc 1 (4 * X) := Finset.Icc_subset_Icc_right (by omega)
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun n _ => by rw [show x + s + (h - s) = x + h by ring]
        · intro n hn hnx
          have hnI := Finset.mem_Icc.mp hn
          have hngt : X < n := by by_contra hle; exact hnx (Finset.mem_Icc.mpr ⟨hnI.1, by omega⟩)
          have hngtR : (X : ℝ) < (n : ℝ) := by exact_mod_cast hngt
          rw [if_neg (fun hc => by linarith [hc.2, hx.2, hhX])]
      have hUh : U x h = ∑ n ∈ Finset.Icc 1 X, if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then f n else 0 := by
        simpa using hU_eq 0 le_rfl (by linarith)
      have hterm_int : ∀ n ∈ Finset.Icc 1 X, IntervalIntegrable
          (fun s : ℝ => (if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then
            (if x + s < (n : ℝ) then ((tentWDeriv ((x + s) / (X : ℝ)) : ℝ) : ℂ) else 0) * f n else 0)) volume 0 h := by
        intro n _
        have hmeas : Measurable (fun s : ℝ => if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then
            (if x + s < (n : ℝ) then ((tentWDeriv ((x + s) / (X : ℝ)) : ℝ) : ℂ) else 0) * f n else 0) :=
          Measurable.ite (by by_cases h' : x < (n : ℝ) ∧ (n : ℝ) ≤ x + h <;> simp [h'])
            ((Measurable.ite (measurableSet_lt (measurable_const.add measurable_id) measurable_const)
              (Complex.continuous_ofReal.measurable.comp htd_meas) measurable_const).mul measurable_const)
            measurable_const
        refine (intervalIntegrable_const (c := (10 / 3 : ℝ) * ‖f n‖)).mono_fun' hmeas.aestronglyMeasurable
          (Filter.Eventually.of_forall fun s => ?_)
        dsimp only
        split_ifs
        · rw [norm_mul, Complex.norm_real]; exact mul_le_mul_of_nonneg_right (htd_bd s) (norm_nonneg _)
        · rw [zero_mul, norm_zero]; positivity
        · rw [norm_zero]; positivity
      have hsum_int :
          (∫ s in (0 : ℝ)..h, ((tentWDeriv ((x + s) / (X : ℝ)) : ℝ) : ℂ) * U (x + s) (h - s)) =
          ∑ n ∈ Finset.Icc 1 X,
            if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then
              ((∫ s in (0 : ℝ)..h, if x + s < (n : ℝ) then tentWDeriv ((x + s) / (X : ℝ)) else 0 : ℝ) : ℂ) * f n else 0 := by
        have hcongr : ∀ s ∈ Set.uIcc (0 : ℝ) h,
            ((tentWDeriv ((x + s) / (X : ℝ)) : ℝ) : ℂ) * U (x + s) (h - s) =
            ∑ n ∈ Finset.Icc 1 X,
              if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then
                (if x + s < (n : ℝ) then ((tentWDeriv ((x + s) / (X : ℝ)) : ℝ) : ℂ) else 0) * f n else 0 := by
          intro s hs
          rw [Set.uIcc_of_le (by linarith)] at hs
          rw [hU_eq s hs.1 hs.2, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          by_cases h1 : x + s < (n : ℝ) ∧ (n : ℝ) ≤ x + h
          · rw [if_pos h1, if_pos ⟨by linarith [h1.1, hs.1], h1.2⟩, if_pos h1.1]
          · rw [if_neg h1, mul_zero]
            by_cases h2 : x < (n : ℝ) ∧ (n : ℝ) ≤ x + h
            · rw [if_pos h2, if_neg (fun h3 => h1 ⟨h3, h2.2⟩), zero_mul]
            · rw [if_neg h2]
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral_sum_finset _ _ _ _ hterm_int]
        refine Finset.sum_congr rfl fun n _ => ?_
        by_cases h2 : x < (n : ℝ) ∧ (n : ℝ) ≤ x + h
        · rw [if_pos h2]
          simp only [if_pos h2, intervalIntegral.integral_mul_const]
          congr 1
          rw [← intervalIntegral.integral_ofReal]
          exact intervalIntegral.integral_congr fun s _ => by split_ifs <;> simp
        · simp [if_neg h2]
      rw [hUh, hsum_int, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      by_cases h2 : x < (n : ℝ) ∧ (n : ℝ) ≤ x + h
      · rw [if_pos h2, if_pos h2, if_pos h2, htent_rep n hn h2.1 h2.2]
        push_cast; ring
      · simp [if_neg h2]
    rw [hT_eq]
    have htri : ‖((tentW (x / (X : ℝ)) : ℝ) : ℂ) * U x h +
        ((1 / (X : ℝ) : ℝ) : ℂ) * ∫ s in (0 : ℝ)..h, ((tentWDeriv ((x + s) / (X : ℝ)) : ℝ) : ℂ) * U (x + s) (h - s)‖ ≤
        ‖U x h‖ + ((10 / 3 : ℝ) / (X : ℝ)) * ∫ s in (0 : ℝ)..h, ‖U (x + s) (h - s)‖ := by
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖((tentW (x / (X : ℝ)) : ℝ) : ℂ) * U x h‖ ≤ ‖U x h‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (tentW_nonneg _)]
        exact (mul_le_mul_of_nonneg_right (tentW_le_one _) (norm_nonneg _)).trans_eq (one_mul _)
      have hU_s_int : IntervalIntegrable (fun s : ℝ => ‖U (x + s) (h - s)‖) volume 0 h := by
        have hmeas : Measurable (fun s : ℝ => U (x + s) (h - s)) := Finset.measurable_sum _ fun n _ => by
          simp_rw [show ∀ s : ℝ, x + s + (h - s) = x + h by intro s; ring]
          exact Measurable.ite ((measurableSet_lt (f := fun s : ℝ => x + s) (g := fun _ => (n : ℝ))
            (measurable_const.add measurable_id) measurable_const).inter (MeasurableSet.const _))
            measurable_const measurable_const
        refine (intervalIntegrable_const (c := ∑ n ∈ Finset.Icc 1 (4 * X), ‖f n‖)).mono_fun' hmeas.norm.aestronglyMeasurable
          (Filter.Eventually.of_forall fun s => ?_)
        dsimp only
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => by split_ifs <;> simp)
      have h2 : ‖((1 / (X : ℝ) : ℝ) : ℂ) * ∫ s in (0 : ℝ)..h, ((tentWDeriv ((x + s) / (X : ℝ)) : ℝ) : ℂ) * U (x + s) (h - s)‖ ≤
          ((10 / 3 : ℝ) / (X : ℝ)) * ∫ s in (0 : ℝ)..h, ‖U (x + s) (h - s)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hni := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := (0 : ℝ)) (b := h) (by linarith)
          (f := fun s => ((tentWDeriv ((x + s) / (X : ℝ)) : ℝ) : ℂ) * U (x + s) (h - s))
        have htdU_int : IntervalIntegrable (fun s : ℝ => ‖((tentWDeriv ((x + s) / (X : ℝ)) : ℝ) : ℂ) * U (x + s) (h - s)‖) volume 0 h := by
          have hmeas : Measurable (fun s : ℝ => ((tentWDeriv ((x + s) / (X : ℝ)) : ℝ) : ℂ) * U (x + s) (h - s)) := by
            refine (Complex.continuous_ofReal.measurable.comp htd_meas).mul (Finset.measurable_sum _ fun n _ => ?_)
            simp_rw [show ∀ s : ℝ, x + s + (h - s) = x + h by intro s; ring]
            exact Measurable.ite ((measurableSet_lt (f := fun s : ℝ => x + s) (g := fun _ => (n : ℝ))
              (measurable_const.add measurable_id) measurable_const).inter (MeasurableSet.const _))
              measurable_const measurable_const
          refine (intervalIntegrable_const (c := (10 / 3 : ℝ) * ∑ n ∈ Finset.Icc 1 (4 * X), ‖f n‖)).mono_fun'
            hmeas.norm.aestronglyMeasurable (Filter.Eventually.of_forall fun s => ?_)
          dsimp only
          rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_real]
          exact mul_le_mul (htd_bd s) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => by split_ifs <;> simp))
            (norm_nonneg _) (by positivity)
        have hmono_s : ∫ s in (0 : ℝ)..h, ‖((tentWDeriv ((x + s) / (X : ℝ)) : ℝ) : ℂ) * U (x + s) (h - s)‖ ≤
            (10 / 3 : ℝ) * ∫ s in (0 : ℝ)..h, ‖U (x + s) (h - s)‖ := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on (by linarith) htdU_int (hU_s_int.const_mul _) fun s _ => ?_
          rw [norm_mul, Complex.norm_real]; exact mul_le_mul_of_nonneg_right (htd_bd s) (norm_nonneg _)
        have hcomb := hni.trans hmono_s
        have hmul := mul_le_mul_of_nonneg_left hcomb (show (0 : ℝ) ≤ 1 / (X : ℝ) by positivity)
        linarith [show (1 / (X : ℝ)) * ((10 / 3 : ℝ) * ∫ s in (0 : ℝ)..h, ‖U (x + s) (h - s)‖) =
          ((10 / 3 : ℝ) / (X : ℝ)) * ∫ s in (0 : ℝ)..h, ‖U (x + s) (h - s)‖ by ring]
      linarith
    have hcs : (∫ s in (0 : ℝ)..h, ‖U (x + s) (h - s)‖) ^ 2 ≤ h * ∫ s in (0 : ℝ)..h, ‖U (x + s) (h - s)‖ ^ 2 := by
      have hmeas : Measurable (fun s : ℝ => U (x + s) (h - s)) := Finset.measurable_sum _ fun n _ => by
        simp_rw [show ∀ s : ℝ, x + s + (h - s) = x + h by intro s; ring]
        exact Measurable.ite ((measurableSet_lt (f := fun s : ℝ => x + s) (g := fun _ => (n : ℝ))
          (measurable_const.add measurable_id) measurable_const).inter (MeasurableSet.const _))
          measurable_const measurable_const
      have hI1 : IntervalIntegrable (fun s : ℝ => ‖U (x + s) (h - s)‖) volume 0 h :=
        (intervalIntegrable_const (c := ∑ n ∈ Finset.Icc 1 (4 * X), ‖f n‖)).mono_fun' hmeas.norm.aestronglyMeasurable
          (Filter.Eventually.of_forall fun s => by dsimp only; rw [Real.norm_of_nonneg (norm_nonneg _)]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => by split_ifs <;> simp))
      have hI2 : IntervalIntegrable (fun s : ℝ => ‖U (x + s) (h - s)‖ ^ 2) volume 0 h :=
        (intervalIntegrable_const (c := (∑ n ∈ Finset.Icc 1 (4 * X), ‖f n‖) ^ 2)).mono_fun' (hmeas.norm.pow_const 2).aestronglyMeasurable
          (Filter.Eventually.of_forall fun s => by dsimp only; rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => by split_ifs <;> simp)) 2)
      set I := ∫ t in (0 : ℝ)..h, ‖U (x + t) (h - t)‖
      have hvar : 0 ≤ ∫ s in (0 : ℝ)..h, (h * ‖U (x + s) (h - s)‖ - I) ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
      have hexp : ∀ s, (h * ‖U (x + s) (h - s)‖ - I) ^ 2 =
          h ^ 2 * ‖U (x + s) (h - s)‖ ^ 2 - 2 * h * I * ‖U (x + s) (h - s)‖ + I ^ 2 := fun s => by ring
      simp_rw [hexp] at hvar
      rw [intervalIntegral.integral_add ((hI2.const_mul _).sub (hI1.const_mul _)) intervalIntegrable_const,
        intervalIntegral.integral_sub (hI2.const_mul _) (hI1.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hvar
      nlinarith only [hvar, hh1]
    have h2sq : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b => by nlinarith only [sq_nonneg (a - b)]
    calc _ ≤ (‖U x h‖ + ((10 / 3 : ℝ) / (X : ℝ)) * ∫ s in (0 : ℝ)..h, ‖U (x + s) (h - s)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ 2 * ‖U x h‖ ^ 2 + 2 * (((10 / 3 : ℝ) / (X : ℝ)) * ∫ s in (0 : ℝ)..h, ‖U (x + s) (h - s)‖) ^ 2 := h2sq _ _
      _ = 2 * ‖U x h‖ ^ 2 + 2 * ((10 / 3 : ℝ) / (X : ℝ)) ^ 2 * (∫ s in (0 : ℝ)..h, ‖U (x + s) (h - s)‖) ^ 2 := by ring
      _ ≤ 2 * ‖U x h‖ ^ 2 + 2 * ((10 / 3 : ℝ) / (X : ℝ)) ^ 2 * (h * ∫ s in (0 : ℝ)..h, ‖U (x + s) (h - s)‖ ^ 2) := by
          have := mul_le_mul_of_nonneg_left hcs (show (0 : ℝ) ≤ 2 * ((10 / 3 : ℝ) / (X : ℝ)) ^ 2 by positivity)
          linarith
      _ = _ := by ring
  -- Fubini on Ioc (X/8) (4*X/5) ×ˢ Ioc 0 h
  have hjoint_int : Integrable (Function.uncurry fun x s : ℝ => ‖U (x + s) (h - s)‖ ^ 2)
      ((volume.restrict (Set.Ioc ((X : ℝ) / 8) (4 * (X : ℝ) / 5))).prod (volume.restrict (Set.Ioc 0 h))) := by
    rw [Measure.prod_restrict]
    have hmeas2 : Measurable (Function.uncurry fun x s : ℝ => U (x + s) (h - s)) := by
      change Measurable (fun p : ℝ × ℝ => ∑ n ∈ Finset.Icc 1 (4 * X), if p.1 + p.2 < (n : ℝ) ∧ (n : ℝ) ≤ p.1 + p.2 + (h - p.2) then f n else 0)
      refine Finset.measurable_sum _ fun n _ => ?_
      simp_rw [show ∀ p : ℝ × ℝ, p.1 + p.2 + (h - p.2) = p.1 + h by intro p; ring]
      exact Measurable.ite ((measurableSet_lt (measurable_fst.add measurable_snd) measurable_const).inter
        (measurableSet_le measurable_const (measurable_fst.add measurable_const))) measurable_const measurable_const
    have hfin : (volume.prod volume) (Set.Ioc ((X : ℝ) / 8) (4 * (X : ℝ) / 5) ×ˢ Set.Ioc 0 h) < ⊤ := by
      rw [Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    haveI : IsFiniteMeasure ((volume.prod volume).restrict (Set.Ioc ((X : ℝ) / 8) (4 * (X : ℝ) / 5) ×ˢ Set.Ioc 0 h)) :=
      ⟨by simpa [Measure.restrict_apply_univ] using hfin⟩
    refine (integrable_const ((∑ n ∈ Finset.Icc 1 (4 * X), ‖f n‖) ^ 2)).mono'
      (hmeas2.norm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [Function.uncurry]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => by split_ifs <;> simp)) 2
  have hU_h_int : IntervalIntegrable (fun x : ℝ => ‖U x h‖ ^ 2) volume ((X : ℝ) / 8) (4 * (X : ℝ) / 5) := by
    have hmeas : Measurable (fun x : ℝ => U x h) := Finset.measurable_sum _ fun n _ =>
      Measurable.ite ((measurableSet_lt measurable_id measurable_const).inter
        (measurableSet_le measurable_const (measurable_id.add measurable_const))) measurable_const measurable_const
    refine (intervalIntegrable_const (c := (∑ n ∈ Finset.Icc 1 (4 * X), ‖f n‖) ^ 2)).mono_fun'
      (hmeas.norm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => by split_ifs <;> simp)) 2
  have hinner_int : IntervalIntegrable (fun x : ℝ => ∫ s in (0 : ℝ)..h, ‖U (x + s) (h - s)‖ ^ 2)
      volume ((X : ℝ) / 8) (4 * (X : ℝ) / 5) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    simp_rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ h by linarith)]
    exact hjoint_int.integral_prod_left
  have houter_int : IntervalIntegrable (fun s : ℝ => ∫ x in ((X : ℝ) / 8)..(4 * (X : ℝ) / 5), ‖U (x + s) (h - s)‖ ^ 2)
      volume 0 h := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    simp_rw [intervalIntegral.integral_of_le (show (X : ℝ) / 8 ≤ 4 * (X : ℝ) / 5 by linarith)]
    exact hjoint_int.integral_prod_right
  have hFub :
      ∫ x in ((X : ℝ) / 8)..(4 * (X : ℝ) / 5), (∫ s in (0 : ℝ)..h, ‖U (x + s) (h - s)‖ ^ 2) =
      ∫ s in (0 : ℝ)..h, (∫ x in ((X : ℝ) / 8)..(4 * (X : ℝ) / 5), ‖U (x + s) (h - s)‖ ^ 2) := by
    simp_rw [intervalIntegral.integral_of_le (show (X : ℝ) / 8 ≤ 4 * (X : ℝ) / 5 by linarith),
      intervalIntegral.integral_of_le (show (0 : ℝ) ≤ h by linarith)]
    exact MeasureTheory.integral_integral_swap hjoint_int
  have hterm1 : ∫ x in ((X : ℝ) / 8)..(4 * (X : ℝ) / 5), ‖U x h‖ ^ 2 ≤ C_U * h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    have hU_big_int : IntervalIntegrable (fun x : ℝ => ‖U x h‖ ^ 2) volume ((X : ℝ) / 8) (2 * (X : ℝ)) := by
      have hmeas : Measurable (fun x : ℝ => U x h) := Finset.measurable_sum _ fun n _ =>
        Measurable.ite ((measurableSet_lt measurable_id measurable_const).inter
          (measurableSet_le measurable_const (measurable_id.add measurable_const))) measurable_const measurable_const
      refine (intervalIntegrable_const (c := (∑ n ∈ Finset.Icc 1 (4 * X), ‖f n‖) ^ 2)).mono_fun'
        (hmeas.norm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => by split_ifs <;> simp)) 2
    exact (intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) hU_big_int).trans (hCU X M χ h h hX hMX hh1 hhX (by linarith) le_rfl)
  have hterm2 : ∫ s in (0 : ℝ)..h, (∫ x in ((X : ℝ) / 8)..(4 * (X : ℝ) / 5), ‖U (x + s) (h - s)‖ ^ 2) ≤
      h * (C_U * h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2) := by
    calc ∫ s in (0 : ℝ)..h, (∫ x in ((X : ℝ) / 8)..(4 * (X : ℝ) / 5), ‖U (x + s) (h - s)‖ ^ 2)
        ≤ ∫ _s in (0 : ℝ)..h, (C_U * h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2) := by
          refine intervalIntegral.integral_mono_on (by linarith) houter_int intervalIntegrable_const fun s hs => ?_
          rw [intervalIntegral.integral_comp_add_right (fun z => ‖U z (h - s)‖ ^ 2) s]
          have hU_s_big : IntervalIntegrable (fun z : ℝ => ‖U z (h - s)‖ ^ 2) volume ((X : ℝ) / 8) (2 * (X : ℝ)) := by
            have hmeas : Measurable (fun z : ℝ => U z (h - s)) := Finset.measurable_sum _ fun n _ =>
              Measurable.ite ((measurableSet_lt measurable_id measurable_const).inter
                (measurableSet_le measurable_const (measurable_id.add measurable_const))) measurable_const measurable_const
            refine (intervalIntegrable_const (c := (∑ n ∈ Finset.Icc 1 (4 * X), ‖f n‖) ^ 2)).mono_fun'
              (hmeas.norm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
            dsimp only
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => by split_ifs <;> simp)) 2
          exact (intervalIntegral.integral_mono_interval (by linarith [hs.1]) (by linarith [hs.2, hhX]) (by linarith [hs.2, hhX])
            (Filter.Eventually.of_forall fun _ => sq_nonneg _) hU_s_big).trans
            (hCU X M χ h (h - s) hX hMX hh1 hhX (by linarith [hs.2]) (by linarith [hs.1]))
      _ = h * (C_U * h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hmono := intervalIntegral.integral_mono_on (by linarith : (X : ℝ) / 8 ≤ 4 * (X : ℝ) / 5)
    (hT_int_all _ _) ((hU_h_int.const_mul 2).add (hinner_int.const_mul (2 * ((10 / 3 : ℝ) / (X : ℝ)) ^ 2 * h))) hpt
  rw [intervalIntegral.integral_add (hU_h_int.const_mul 2) (hinner_int.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hFub] at hmono
  have hcoef : 2 * ((10 / 3 : ℝ) / (X : ℝ)) ^ 2 * h * h ≤ 1 := by
    have h1 : h / (X : ℝ) ≤ 1 / 100 := (div_le_iff₀ hXpos).mpr (by linarith)
    have h2 : (h / (X : ℝ)) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have h3 : 2 * ((10 / 3 : ℝ) / (X : ℝ)) ^ 2 * h * h = (200 / 9 : ℝ) * (h / (X : ℝ)) ^ 2 := by
      field_simp [hXpos.ne']; ring
    rw [h3]; nlinarith only [h2]
  have h2_bd : 2 * ((10 / 3 : ℝ) / (X : ℝ)) ^ 2 * h * (h * (C_U * h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2)) ≤
      C_U * h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    have hnn : 0 ≤ C_U * h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by positivity
    nlinarith only [hcoef, hnn]
  have hterm2_scaled := mul_le_mul_of_nonneg_left hterm2 (show (0 : ℝ) ≤ 2 * ((10 / 3 : ℝ) / (X : ℝ)) ^ 2 * h by positivity)
  have hnn_tot : 0 ≤ C_U * h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by positivity
  linarith only [hmono, hterm1, hterm2_scaled, h2_bd, hnn_tot]


end SingleN2sMain
