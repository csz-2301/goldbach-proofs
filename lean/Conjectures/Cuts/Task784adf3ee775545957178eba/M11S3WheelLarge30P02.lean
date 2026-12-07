import Mathlib
import Main
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae
import Conjectures.Cuts.Taskc98e29c7c40440bfed306184
import Conjectures.Cuts.Task784adf3ee775545957178eba.M10S3WheelLarge30P01

noncomputable section

namespace T784G4.Stage3.WheelLarge30
open Finset MeasureTheory intervalIntegral ArithmeticFunction
open scoped Interval ArithmeticFunction.zeta ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt
def MobState.init : MobState := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

theorem MobState.init_valid (mu : ℕ → ℤ) : MobState.init.Valid mu := by
  simp [MobState.Valid, MobState.init, H_real, M_real, L_real, A_real, AL_real]

def stepMob (mu : ℕ → ℤ) (logBounds : ℕ → ℕ × ℕ) (logBLo56 logBHi56 : ℕ)
    (st : MobState) : Bool × MobState :=
  let d := st.D + 1
  if DMax < d then (false, st)
  else
    let m := mu d
    if m = 0 then (true, { st with D := d })
    else
      let invLo := Q56 / d
      let invHi := cdiv Q56 d
      let (llo, lhi) := logBounds d
      if m = 1 then
        (true, ⟨d, st.H_lo + invLo, st.H_hi + invHi, st.M_int + 1,
          st.L_lo + ((logBLo56 + llo : ℕ) : ℤ),
          st.L_hi + ((logBHi56 + lhi : ℕ) : ℤ),
          st.A_int + 1, st.AL_lo + llo⟩)
      else if m = -1 then
        if invHi ≤ st.H_lo ∧ invLo ≤ st.H_hi then
          (true, ⟨d, st.H_lo - invHi, st.H_hi - invLo, st.M_int - 1,
            st.L_lo - ((logBHi56 + lhi : ℕ) : ℤ),
            st.L_hi - ((logBLo56 + llo : ℕ) : ℤ),
            st.A_int + 1, st.AL_lo + llo⟩)
        else (false, st)
      else (false, st)

theorem stepMob_sound
    {mu : ℕ → ℤ} {logBounds : ℕ → ℕ × ℕ} {logBLo56 logBHi56 : ℕ}
    (hlogB_lo : (logBLo56 : ℝ) ≤ (Q56 : ℝ) * Real.log (B : ℝ))
    (hlogB_hi : (Q56 : ℝ) * Real.log (B : ℝ) ≤ (logBHi56 : ℝ))
    (hlog_spec : ∀ n, 1 ≤ n →
      ((logBounds n).1 : ℝ) ≤ (Q56 : ℝ) * Real.log (n : ℝ) ∧
      (Q56 : ℝ) * Real.log (n : ℝ) ≤ ((logBounds n).2 : ℝ))
    {st st' : MobState} (hv : st.Valid mu)
    (hok : stepMob mu logBounds logBLo56 logBHi56 st = (true, st')) :
    st'.Valid mu ∧ st'.D = st.D + 1 := by
  unfold stepMob at hok
  dsimp only at hok
  set d := st.D + 1 with hd_def
  have hd_pos : 0 < d := by omega
  have hd_ge1 : 1 ≤ d := by omega
  have hdR_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hQ56 : (0 : ℝ) < (Q56 : ℝ) := by norm_num [Q56]
  have hIcc : Icc 1 d = insert d (Icc 1 st.D) := by
    ext k; simp only [mem_Icc, mem_insert]; omega
  have hnotmem : d ∉ Icc 1 st.D := by simp [hd_def]
  have hH_step : H_real mu d = H_real mu st.D + (mu d : ℝ) / (d : ℝ) := by
    unfold H_real; rw [hIcc, Finset.sum_insert hnotmem, add_comm]
  have hM_step : M_real mu d = M_real mu st.D + (mu d : ℝ) := by
    unfold M_real; rw [hIcc, Finset.sum_insert hnotmem, add_comm]
  have hL_step : L_real mu d = L_real mu st.D + (mu d : ℝ) * (Real.log (B : ℝ) + Real.log (d : ℝ)) := by
    unfold L_real; rw [hIcc, Finset.sum_insert hnotmem, add_comm]
  have hA_step : A_real mu d = A_real mu st.D + |(mu d : ℝ)| := by
    unfold A_real; rw [hIcc, Finset.sum_insert hnotmem, add_comm]
  have hAL_step : AL_real mu d = AL_real mu st.D + |(mu d : ℝ)| * Real.log (d : ℝ) := by
    unfold AL_real; rw [hIcc, Finset.sum_insert hnotmem, add_comm]
  by_cases hdmax : DMax < d
  · simp [hdmax] at hok
  · simp only [hdmax, ↓reduceIte] at hok
    have hd_le : d ≤ DMax := by omega
    by_cases hmu0 : mu d = 0
    · simp only [hmu0, ↓reduceIte, Prod.mk.injEq, true_and] at hok
      subst hok
      obtain ⟨_, hHlo, hHhi, hM, hLlo, hLhi, hA, hAL⟩ := hv
      refine ⟨⟨hd_le, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
      · rw [hH_step, hmu0]; simpa using hHlo
      · rw [hH_step, hmu0]; simpa using hHhi
      · rw [hM_step, hmu0]; simpa using hM
      · rw [hL_step, hmu0]; simpa using hLlo
      · rw [hL_step, hmu0]; simpa using hLhi
      · rw [hA_step, hmu0]; simpa using hA
      · rw [hAL_step, hmu0]; simpa using hAL
    · simp only [hmu0, ↓reduceIte] at hok
      have hinvLo : ((Q56 / d : ℕ) : ℝ) / (Q56 : ℝ) ≤ (1 : ℝ) / (d : ℝ) := by
        have h1 : ((Q56 / d : ℕ) : ℝ) ≤ (Q56 : ℝ) / (d : ℝ) := Nat.cast_div_le
        have h2 := div_le_div_of_nonneg_right h1 hQ56.le
        have h3 : (Q56 : ℝ) / (d : ℝ) / (Q56 : ℝ) = (1 : ℝ) / (d : ℝ) := by field_simp [hQ56.ne', hdR_pos.ne']
        linarith
      have hinvHi : (1 : ℝ) / (d : ℝ) ≤ (cdiv Q56 d : ℝ) / (Q56 : ℝ) := by
        have h1 : (Q56 : ℝ) / (d : ℝ) ≤ (cdiv Q56 d : ℝ) := le_cdiv_real hd_pos
        have h2 := div_le_div_of_nonneg_right h1 hQ56.le
        have h3 : (Q56 : ℝ) / (d : ℝ) / (Q56 : ℝ) = (1 : ℝ) / (d : ℝ) := by field_simp [hQ56.ne', hdR_pos.ne']
        linarith
      have hlogd := hlog_spec d hd_ge1
      have hllo_le : ((logBounds d).1 : ℝ) / (Q56 : ℝ) ≤ Real.log (d : ℝ) := by
        rw [div_le_iff₀ hQ56]; linarith [hlogd.1]
      have hlhi_ge : Real.log (d : ℝ) ≤ ((logBounds d).2 : ℝ) / (Q56 : ℝ) := by
        rw [le_div_iff₀ hQ56]; linarith [hlogd.2]
      have hlB_lo : (logBLo56 : ℝ) / (Q56 : ℝ) ≤ Real.log (B : ℝ) := by
        rw [div_le_iff₀ hQ56]; linarith
      have hlB_hi : Real.log (B : ℝ) ≤ (logBHi56 : ℝ) / (Q56 : ℝ) := by
        rw [le_div_iff₀ hQ56]; linarith
      obtain ⟨_, hHlo, hHhi, hM, hLlo, hLhi, hA, hAL⟩ := hv
      by_cases hmu1 : mu d = 1
      · simp only [hmu1, ↓reduceIte, Prod.mk.injEq, true_and] at hok
        subst hok
        refine ⟨⟨hd_le, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
        · rw [hH_step, hmu1]; push_cast; rw [add_div]; linarith
        · rw [hH_step, hmu1]; push_cast; rw [add_div]; linarith
        · rw [hM_step, hmu1]; push_cast; linarith
        · rw [hL_step, hmu1]; push_cast; rw [add_div, add_div]; linarith
        · rw [hL_step, hmu1]; push_cast; rw [add_div, add_div]; linarith
        · rw [hA_step, hmu1]; norm_num; linarith
        · rw [hAL_step, hmu1]; norm_num; rw [add_div]; linarith
      · simp only [hmu1, ↓reduceIte] at hok
        by_cases hmum1 : mu d = -1
        · simp only [hmum1, ↓reduceIte] at hok
          by_cases hsub : cdiv Q56 d ≤ st.H_lo ∧ Q56 / d ≤ st.H_hi
          · simp only [hsub, and_self, ↓reduceIte, Prod.mk.injEq, true_and] at hok
            subst hok
            refine ⟨⟨hd_le, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
            · rw [hH_step, hmum1]; simp only [Int.cast_neg, Int.cast_one, neg_div]
              rw [Nat.cast_sub hsub.1, sub_div]; linarith
            · rw [hH_step, hmum1]; simp only [Int.cast_neg, Int.cast_one, neg_div]
              rw [Nat.cast_sub hsub.2, sub_div]; linarith
            · rw [hM_step, hmum1]; push_cast; linarith
            · rw [hL_step, hmum1]; push_cast; rw [sub_div, add_div]; linarith
            · rw [hL_step, hmum1]; push_cast; rw [sub_div, add_div]; linarith
            · rw [hA_step, hmum1]; norm_num; linarith
            · rw [hAL_step, hmum1]; norm_num; rw [add_div]; linarith
          · simp [hsub] at hok
        · simp [hmum1] at hok

def advanceMobLoop (mu : ℕ → ℤ) (logBounds : ℕ → ℕ × ℕ) (logBLo56 logBHi56 : ℕ) :
    ℕ → MobState → Bool × MobState
  | 0, st => (true, st)
  | k + 1, st =>
      let (ok, st1) := stepMob mu logBounds logBLo56 logBHi56 st
      if ok then advanceMobLoop mu logBounds logBLo56 logBHi56 k st1
      else (false, st1)

def advanceMob (mu : ℕ → ℤ) (logBounds : ℕ → ℕ × ℕ) (logBLo56 logBHi56 targetD : ℕ)
    (st : MobState) : Bool × MobState :=
  if st.D ≤ targetD then
    advanceMobLoop mu logBounds logBLo56 logBHi56 (targetD - st.D) st
  else (false, st)

theorem advanceMobLoop_sound
    {mu : ℕ → ℤ} {logBounds : ℕ → ℕ × ℕ} {logBLo56 logBHi56 : ℕ}
    (hlogB_lo : (logBLo56 : ℝ) ≤ (Q56 : ℝ) * Real.log (B : ℝ))
    (hlogB_hi : (Q56 : ℝ) * Real.log (B : ℝ) ≤ (logBHi56 : ℝ))
    (hlog_spec : ∀ n, 1 ≤ n →
      ((logBounds n).1 : ℝ) ≤ (Q56 : ℝ) * Real.log (n : ℝ) ∧
      (Q56 : ℝ) * Real.log (n : ℝ) ≤ ((logBounds n).2 : ℝ)) :
    ∀ (k : ℕ) (st st' : MobState),
      st.Valid mu →
      advanceMobLoop mu logBounds logBLo56 logBHi56 k st = (true, st') →
      st'.Valid mu ∧ st'.D = st.D + k := by
  intro k
  induction k with
  | zero =>
    intro st st' hv hok
    simp only [advanceMobLoop, Prod.mk.injEq, true_and] at hok
    subst hok; exact ⟨hv, by omega⟩
  | succ k ih =>
    intro st st' hv hok
    unfold advanceMobLoop at hok
    cases hst : stepMob mu logBounds logBLo56 logBHi56 st with
    | mk ok st1 =>
      rw [hst] at hok
      cases ok with
      | false => simp at hok
      | true =>
        simp only [↓reduceIte] at hok
        have hs := stepMob_sound hlogB_lo hlogB_hi hlog_spec hv hst
        have hr := ih st1 st' hs.1 hok
        exact ⟨hr.1, by omega⟩

theorem advanceMob_sound
    {mu : ℕ → ℤ} {logBounds : ℕ → ℕ × ℕ} {logBLo56 logBHi56 targetD : ℕ}
    (hlogB_lo : (logBLo56 : ℝ) ≤ (Q56 : ℝ) * Real.log (B : ℝ))
    (hlogB_hi : (Q56 : ℝ) * Real.log (B : ℝ) ≤ (logBHi56 : ℝ))
    (hlog_spec : ∀ n, 1 ≤ n →
      ((logBounds n).1 : ℝ) ≤ (Q56 : ℝ) * Real.log (n : ℝ) ∧
      (Q56 : ℝ) * Real.log (n : ℝ) ≤ ((logBounds n).2 : ℝ))
    {st st' : MobState} (hv : st.Valid mu)
    (hok : advanceMob mu logBounds logBLo56 logBHi56 targetD st = (true, st')) :
    st'.Valid mu ∧ st'.D = targetD := by
  unfold advanceMob at hok
  by_cases hle : st.D ≤ targetD
  · rw [ite_eq_left hle] at hok
    have hr := advanceMobLoop_sound hlogB_lo hlogB_hi hlog_spec (targetD - st.D) st st' hv hok
    exact ⟨hr.1, by omega⟩
  · rw [ite_eq_right hle] at hok; simp at hok

def nextNonZeroMuLoop (mu : ℕ → ℤ) : ℕ → ℕ → ℕ
  | 0, d => d
  | fuel + 1, d =>
      if DMax + 1 ≤ d then d
      else if mu d = 0 then nextNonZeroMuLoop mu fuel (d + 1)
      else d

theorem nextNonZeroMuLoop_spec (mu : ℕ → ℤ) :
    ∀ (fuel start : ℕ),
      start ≤ nextNonZeroMuLoop mu fuel start ∧
      ∀ k, start ≤ k → k < nextNonZeroMuLoop mu fuel start → mu k = 0 := by
  intro fuel
  induction fuel with
  | zero => intro start; simp only [nextNonZeroMuLoop]; exact ⟨le_rfl, fun _ h1 h2 => by omega⟩
  | succ fuel ih =>
    intro start
    unfold nextNonZeroMuLoop
    by_cases h9 : DMax + 1 ≤ start
    · rw [ite_eq_left h9]; exact ⟨le_rfl, fun _ h1 h2 => by omega⟩
    · rw [ite_eq_right h9]
      by_cases hz : mu start = 0
      · rw [ite_eq_left hz]
        have hr := ih (start + 1)
        refine ⟨by omega, ?_⟩
        intro k hk1 hk2
        by_cases heq : k = start
        · subst heq; exact hz
        · exact hr.2 k (by omega) hk2
      · rw [ite_eq_right hz]; exact ⟨le_rfl, fun _ h1 h2 => by omega⟩

theorem mobius_const_of_zero {mu : ℕ → ℤ} {D0 D1 : ℕ} (hle : D0 ≤ D1)
    (hz : ∀ d, D0 < d → d ≤ D1 → mu d = 0) :
    H_real mu D1 = H_real mu D0 ∧
    M_real mu D1 = M_real mu D0 ∧
    L_real mu D1 = L_real mu D0 ∧
    A_real mu D1 = A_real mu D0 ∧
    AL_real mu D1 = AL_real mu D0 := by
  have hsub (g : ℕ → ℝ) (hg0 : ∀ d, mu d = 0 → g d = 0) :
      ∑ d ∈ Icc 1 D1, g d = ∑ d ∈ Icc 1 D0, g d := by
    symm
    apply Finset.sum_subset
    · intro d hd; simp only [mem_Icc] at hd ⊢; omega
    · intro d hd hnot
      simp only [mem_Icc] at hd hnot
      exact hg0 d (hz d (by omega) hd.2)
  refine ⟨hsub _ (fun d h => by simp [h]), hsub _ (fun d h => by simp [h]),
    hsub _ (fun d h => by simp [h]), hsub _ (fun d h => by simp [h]),
    hsub _ (fun d h => by simp [h])⟩

def abelCount (c : ℕ → ℝ) (t : ℝ) : ℝ := ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k

theorem abel_weighted (c : ℕ → ℝ) {b u ρ E L : ℝ} (hb : 0 < b) (hu : b ≤ u)
    (hlog : 0 ≤ L + Real.log u)
    (h : ∀ t ∈ Set.Icc b u, |abelCount c t - ρ * t| ≤ E) :
    |(∑ k ∈ Finset.Ioc ⌊b⌋₊ ⌊u⌋₊, (L + Real.log k) * c k) -
      ((L + Real.log u) * ρ * u - (L + Real.log b) * abelCount c b - ρ * (u - b))| ≤
      E * (L + Real.log u + Real.log (u / b)) := by
  have hup : 0 < u := hb.trans_le hu
  have hc : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Icc b u) :=
    continuousOn_id.inv₀ fun t ht => (hb.trans_le ht.1).ne'
  have hi : IntegrableOn (fun t : ℝ => t⁻¹) (Set.Icc b u) volume := hc.integrableOn_Icc
  have hd : deriv (fun t : ℝ => L + Real.log t) = fun t => t⁻¹ := by
    ext t
    simp [Real.deriv_log]
  have abel := sum_mul_eq_sub_sub_integral_mul (f := fun t : ℝ => L + Real.log t) c hb.le hu
    (fun t ht => ((Real.hasDerivAt_log (hb.trans_le ht.1).ne').const_add L).differentiableAt) (hd ▸ hi)
  rw [hd, ← intervalIntegral.integral_of_le hu] at abel
  change _ = (L + Real.log u) * abelCount c u - (L + Real.log b) * abelCount c b -
    ∫ t in b..u, t⁻¹ * abelCount c t at abel
  have intR : IntervalIntegrable (fun t : ℝ => t⁻¹ * abelCount c t) volume b u :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hu).2 (integrableOn_mul_sum_Icc c hb.le hi)
  have intE : IntervalIntegrable (fun t : ℝ => E * t⁻¹) volume b u :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hu).2 hi).const_mul E
  have con : IntervalIntegrable (fun _ : ℝ => ρ) volume b u := intervalIntegrable_const
  have estimates (t : ℝ) (ht : t ∈ Set.Icc b u) :
      ρ - E * t⁻¹ ≤ t⁻¹ * abelCount c t ∧ t⁻¹ * abelCount c t ≤ ρ + E * t⁻¹ := by
    rcases abs_le.mp (h t ht) with ⟨low, high⟩
    have pos := hb.trans_le ht.1
    have hcanc : t * t⁻¹ = 1 := mul_inv_cancel₀ pos.ne'
    have hid : ρ * (t * t⁻¹) = ρ := by rw [hcanc, mul_one]
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_right low (inv_nonneg.mpr pos.le), hid]
    · nlinarith only [mul_le_mul_of_nonneg_right high (inv_nonneg.mpr pos.le), hid]
  have ilo := integral_mono_on hu (con.sub intE) intR (fun t ht => (estimates t ht).1)
  have ihi := integral_mono_on hu intR (con.add intE) (fun t ht => (estimates t ht).2)
  have eval : (∫ t in b..u, E * t⁻¹) = E * Real.log (u / b) := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hb hup]
  simp only [intervalIntegral.integral_sub con intE, intervalIntegral.integral_add con intE,
    intervalIntegral.integral_const, smul_eq_mul, eval] at ilo ihi
  rcases abs_le.mp (h u ⟨hu, le_rfl⟩) with ⟨low, high⟩
  rw [abel]
  exact abs_le.mpr ⟨by linarith only [mul_le_mul_of_nonneg_left low hlog, ihi],
    by linarith only [mul_le_mul_of_nonneg_left high hlog, ilo]⟩

abbrev AF := ArithmeticFunction ℝ

def D (f : AF) : AF := f.pmul ArithmeticFunction.log

theorem deriv_sub (f g : AF) : D (f - g) = D f - D g := by
  ext n
  simp [D, ArithmeticFunction.pmul_apply, sub_mul]

theorem deriv_one : D 1 = 0 := by
  ext n
  by_cases hn : n = 1 <;> simp [D, ArithmeticFunction.pmul_apply, hn]

theorem deriv_mul (f g : AF) : D (f * g) = D f * g + f * D g := by
  ext n
  simp only [D, ArithmeticFunction.pmul_apply, add_apply,
    ArithmeticFunction.log_apply, ArithmeticFunction.mul_apply, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨a, b⟩ hab
  have ha := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hab
  have hb := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hab
  have eq := (Nat.mem_divisorsAntidiagonal.mp hab).1
  dsimp at ha hb eq ⊢
  rw [← eq, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr ha) (Nat.cast_ne_zero.mpr hb)]
  ring

def above (f : AF) (cut : ℕ) : Prop := ∀ n < cut, f n = 0

theorem above_mul {f g : AF} {a b : ℕ} (hf : above f a) (hg : above g b) :
    above (f * g) (a * b) := by
  intro n hn
  rw [ArithmeticFunction.mul_apply]
  apply sum_eq_zero
  rintro ⟨i, j⟩ h
  have eq := (Nat.mem_divisorsAntidiagonal.mp h).1
  dsimp at eq ⊢
  by_cases hi : i < a
  · rw [hf i hi, zero_mul]
  · have hj : j < b := by
      by_contra! hj
      exact (not_le.mpr hn) (eq ▸ Nat.mul_le_mul (Nat.le_of_not_gt hi) hj)
    rw [hg j hj, mul_zero]

theorem above_one (f : AF) : above f 1 := by
  intro n hn
  have : n = 0 := by omega
  simp [this]

theorem above_D {f : AF} {a : ℕ} (h : above f a) : above (D f) a := by
  intro n hn
  simp [D, ArithmeticFunction.pmul_apply, h _ hn]

def shortFactors (f : AF) (B0 : ℕ) : AF :=
  ⟨fun n => if n ≤ B0 then f n else 0, by simp⟩

def largeFactors (f : AF) (B0 : ℕ) : AF := f - shortFactors f B0

theorem above_large (f : AF) (B0 : ℕ) : above (largeFactors f B0) (B0 + 1) := by
  intro n hn
  have h : n ≤ B0 := by omega
  change f n - (if n ≤ B0 then f n else 0) = 0
  simp [h]

theorem logarithm_split {F U V : AF} {B0 : ℕ}
    (hF : F * U = 1) (hS : shortFactors F B0 * V = 1) {n : ℕ} (hn : n < (B0 + 1) * (B0 + 1)) :
    (D F * U) n = (D (shortFactors F B0) * V) n + D (U * largeFactors F B0) n := by
  let S := shortFactors F B0
  let T := largeFactors F B0
  let Q := U * T
  have hs : S = F - T := by dsimp [S, T, largeFactors]; abel
  have diff := deriv_mul F U
  rw [hF, deriv_one] at diff
  have cancel : D U * F = -(D F * U) := by linear_combination -diff
  have dQ : D Q * F = D T - (D F * U) * T := by
    calc
      _ = (D U * F) * T + (F * U) * D T := by dsimp [Q]; rw [deriv_mul]; ring
      _ = _ := by rw [cancel, hF]; ring
  have fact : (D F * U - D Q) * S - D S = D Q * T := by
    rw [hs, deriv_sub]
    calc
      _ = (D F) * (F * U) - (D F * U) * T - D Q * F + D Q * T - D F + D T := by ring
      _ = _ := by rw [hF, dQ]; ring
  have identity : D F * U - D Q - D S * V = D Q * T * V := by
    calc
      _ = (D F * U - D Q) * (S * V) - D S * V := by
        change _ = _ * (shortFactors F B0 * V) - _; rw [hS]; ring
      _ = ((D F * U - D Q) * S - D S) * V := by ring
      _ = _ := by rw [fact]
  have hT : above T (B0 + 1) := above_large F B0
  have hQ : above Q (B0 + 1) := by simpa using above_mul (above_one U) hT
  have hzero : above (D Q * T * V) ((B0 + 1) * (B0 + 1)) := by
    simpa using above_mul (above_mul (above_D hQ) hT) (above_one V)
  have e := congrArg (fun g : AF => g n) identity
  change (D F * U) n - D Q n - (D S * V) n = (D Q * T * V) n at e
  rw [hzero n hn] at e
  change (D F * U) n = (D S * V) n + D Q n
  linarith only [e]

def rough (W : ℕ) (f : AF) : AF :=
  ⟨fun n => if n.Coprime W then f n else 0, by simp⟩

theorem rough_mul (W : ℕ) (f g : AF) : rough W (f * g) = rough W f * rough W g := by
  ext n
  change (if n.Coprime W then (f * g) n else 0) = _
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  by_cases hn : n.Coprime W
  · rw [ite_eq_left hn]
    apply sum_congr rfl
    rintro ⟨a, b⟩ hab
    have e := (Nat.mem_divisorsAntidiagonal.mp hab).1
    dsimp at e ⊢
    obtain ⟨ha, hb⟩ := Nat.coprime_mul_iff_left.mp (e.symm ▸ hn : (a * b).Coprime W)
    change f a * g b = (if a.Coprime W then f a else 0) * (if b.Coprime W then g b else 0)
    rw [ite_eq_left ha, ite_eq_left hb]
  · rw [ite_eq_right hn]
    symm
    apply sum_eq_zero
    rintro ⟨a, b⟩ hab
    have e := (Nat.mem_divisorsAntidiagonal.mp hab).1
    dsimp at e ⊢
    by_cases ha : a.Coprime W
    · have hb : ¬ b.Coprime W := fun hb => hn (e ▸ Nat.coprime_mul_iff_left.mpr ⟨ha, hb⟩)
      simp [rough, hb]
    · simp [rough, ha]

theorem rough_one (W : ℕ) : rough W 1 = 1 := by
  ext n
  by_cases hn : n = 1 <;> simp [rough, ArithmeticFunction.one_apply, hn]

theorem rough_zeta_derivative (W : ℕ) : D (rough W ζ) = rough W ArithmeticFunction.log := by
  ext n
  change (if n.Coprime W then ((ζ n : ℕ) : ℝ) else 0) * Real.log n =
    (if n.Coprime W then Real.log n else 0)
  rw [ArithmeticFunction.zeta_apply]
  by_cases h : n.Coprime W <;> by_cases hn : n = 0 <;> simp [h, hn]

theorem rough_vonMangoldt_split (W B0 : ℕ) (hB : 1 ≤ B0) :
    ∃ V : AF, shortFactors (rough W ζ) B0 * V = 1 ∧
      ∀ n < (B0 + 1) * (B0 + 1), rough W ArithmeticFunction.vonMangoldt n =
        (D (shortFactors (rough W ζ) B0) * V) n + D (rough W μ * largeFactors (rough W ζ) B0) n := by
  have hF : rough W ζ * rough W μ = 1 := by
    rw [← rough_mul, ArithmeticFunction.coe_zeta_mul_coe_moebius, rough_one]
  have at_one : shortFactors (rough W ζ) B0 1 = 1 := by
    simp [shortFactors, rough, hB, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply]
  have unit : IsUnit (shortFactors (rough W ζ) B0) := by
    apply ArithmeticFunction.isUnit_iff_isUnit_apply_one.mpr
    rw [at_one]
    exact isUnit_one
  obtain ⟨u, hu⟩ := unit
  have inv : shortFactors (rough W ζ) B0 * (↑u⁻¹ : AF) = 1 := by rw [← hu, Units.mul_inv]
  refine ⟨_, inv, ?_⟩
  intro n hn
  have eq := logarithm_split hF inv hn
  rwa [rough_zeta_derivative, ← rough_mul, ArithmeticFunction.log_mul_moebius_eq_vonMangoldt] at eq

def atoms (B0 : ℕ) : AF := shortFactors (rough wheel ζ) B0 - 1

theorem atoms_above (B0 : ℕ) (hB : 1 ≤ B0) : above (atoms B0) 41 := by
  have small : ∀ k : Fin 41, k.val.Coprime wheel → k.val = 1 := by decide +kernel
  intro n hn
  change (if n ≤ B0 then (if n.Coprime wheel then (ζ : AF) n else 0) else 0) - (1 : AF) n = 0
  by_cases hc : n.Coprime wheel
  · have eq : n = 1 := small ⟨n, hn⟩ hc
    simp [eq, hB, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply]
  · have hn1 : n ≠ 1 := by intro e; simp [e] at hc
    by_cases h : n ≤ B0 <;> simp [hc, hn1, h]

theorem above_pow {A : AF} (ha : above A 41) (k : ℕ) :
    above (A ^ k) (41 ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using above_one (1 : AF)
  | succ k ih => simpa only [pow_succ] using above_mul ih ha

theorem power_rule (A : AF) (k : ℕ) :
    D (A ^ (k + 1)) = (k + 1 : ℕ) • (D A * A ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ A (k + 1), deriv_mul, ih, pow_succ A k]
    simp only [nsmul_eq_mul, Nat.cast_succ]
    ring

theorem coefficient (A : AF) (n k : ℕ) :
    (D A * A ^ k) n = 1 / ((k : ℝ) + 1) * Real.log n * (A ^ (k + 1)) n := by
  have h := congrArg (fun f : AF => f n) (power_rule A k)
  have eval_smul (j : ℕ) (f : AF) : (j • f) n = (j : ℝ) * f n := by
    induction j with
    | zero => simp
    | succ j ih => rw [succ_nsmul, add_apply, ih, Nat.cast_succ]; ring
  rw [eval_smul] at h
  change (A ^ (k + 1)) n * Real.log n = ((k + 1 : ℕ) : ℝ) * (D A * A ^ k) n at h
  push_cast at h
  field_simp
  linarith only [h]

theorem short_expansion (B0 : ℕ) (hB : 1 ≤ B0) (V : AF)
    (hV : shortFactors (rough wheel ζ) B0 * V = 1) (n : ℕ) (hn : n < 41 ^ 9) :
    (D (shortFactors (rough wheel ζ) B0) * V) n =
      ∑ k ∈ range 8, (-1 : ℝ) ^ k / ((k : ℝ) + 1) * Real.log n * (atoms B0 ^ (k + 1)) n := by
  let A := atoms B0
  let G : AF := 1 - A + A ^ 2 - A ^ 3 + A ^ 4 - A ^ 5 + A ^ 6 - A ^ 7
  have ha : above A 41 := atoms_above B0 hB
  have hD : D A = D (shortFactors (rough wheel ζ) B0) := by
    dsimp [A, atoms]; rw [deriv_sub, deriv_one, sub_zero]
  have hAV : (1 + A) * V = 1 := by simpa [A, atoms] using hV
  have hpoly : G * (1 + A) = 1 - A ^ 8 := by dsimp [G]; ring
  have diff : D A * V - D A * G = D A * A ^ 8 * V := by
    calc
      _ = D A * V - D A * G * ((1 + A) * V) := by rw [hAV, mul_one]
      _ = D A * (1 - G * (1 + A)) * V := by ring
      _ = _ := by rw [hpoly]; ring
  have hz : above (D A * A ^ 8 * V) (41 ^ 9) := by
    simpa only [Nat.mul_one, show 41 * 41 ^ 8 = (41 : ℕ) ^ 9 by decide] using
      above_mul (above_mul (above_D ha) (above_pow ha 8)) (above_one V)
  have hz' := hz n (by omega)
  have point := congrArg (fun f : AF => f n) diff
  change (D A * V) n - (D A * G) n = (D A * A ^ 8 * V) n at point
  rw [hz', sub_eq_zero] at point
  rw [← hD, point]
  calc
    _ = ∑ k ∈ range 8, (-1 : ℝ) ^ k * (D A * A ^ k) n := by
      simp only [G, mul_add, mul_sub, mul_one, add_apply, sub_apply,
        Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_mul]
      ring
    _ = _ := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [coefficient]
      dsimp [A]
      ring

theorem abelCount_eq_wheelCount (t : ℝ) :
    abelCount (fun k => if 0 < k ∧ k.Coprime wheel then (1 : ℝ) else 0) t = (wheelCount wheel t : ℝ) := by
  unfold abelCount wheelCount
  rw [Finset.card_filter, Nat.cast_sum]
  have hsplit : Finset.Icc 0 ⌊t⌋₊ = insert 0 (Finset.Icc 1 ⌊t⌋₊) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  simp only [lt_self_iff_false, false_and, ↓reduceIte, zero_add]
  apply Finset.sum_congr rfl
  intro k hk
  have hk1 : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
  simp [hk1]

theorem mul_lower_of_abs {a b m e : ℝ} (h : |b - m| ≤ e) :
    a * m - |a| * e ≤ a * b := by
  have h1 : a * m - a * b = a * (m - b) := by ring
  have h2 : a * (m - b) ≤ |a * (m - b)| := le_abs_self _
  rw [abs_mul, abs_sub_comm] at h2
  have h3 : |a| * |b - m| ≤ |a| * e := mul_le_mul_of_nonneg_left h (abs_nonneg a)
  linarith

theorem large_lower_bound_of
    (mu : ℕ → ℤ)
    (hmu_eq : ∀ d ≤ DMax, mu d = if d.Coprime wheel then (ArithmeticFunction.moebius d : ℤ) else 0)
    (hwheel : ∀ t : ℝ, 0 ≤ t → |(wheelCount wheel t : ℝ) - alpha37 * t| ≤ err37)
    {x : ℕ} (hxB : B ≤ x) (hxD : x / B ≤ DMax) :
    alpha37 * (x : ℝ) * (Real.log (x : ℝ) - 1) * H_real mu (x / B)
    + alpha37 * (B : ℝ) * M_real mu (x / B)
    - (wheelCount wheel (B : ℝ) : ℝ) * L_real mu (x / B)
    - err37 * ((2 * Real.log (x : ℝ) - Real.log (B : ℝ)) * A_real mu (x / B) - AL_real mu (x / B)) ≤
      ∑ n ∈ range (x + 1), D (rough wheel (ArithmeticFunction.moebius : AF) *
        largeFactors (rough wheel (ArithmeticFunction.zeta : AF)) B) n := by
  let c : ℕ → ℝ := fun k => if 0 < k ∧ k.Coprime wheel then (1 : ℝ) else 0
  let F : ℕ × ℕ → ℝ := fun p =>
    (rough wheel (ArithmeticFunction.moebius : AF) p.1) *
      (largeFactors (rough wheel (ArithmeticFunction.zeta : AF)) B p.2) *
      (Real.log (p.1 : ℝ) + Real.log (p.2 : ℝ))
  have hsum_eq :
      (∑ n ∈ range (x + 1), D (rough wheel (ArithmeticFunction.moebius : AF) *
          largeFactors (rough wheel (ArithmeticFunction.zeta : AF)) B) n) =
      ∑ d ∈ Icc 1 (x / B), (mu d : ℝ) *
        ∑ m ∈ Ioc B (x / d), (Real.log (d : ℝ) + Real.log (m : ℝ)) * c m := by
    have hrange : range (x + 1) = insert 0 (Icc 1 x) := by
      ext n; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
    let S := (Icc 1 x ×ˢ Icc 1 x).filter (fun p => p.1 * p.2 ≤ x)
    have hmaps : ∀ p ∈ S, p.1 * p.2 ∈ Icc 1 x := by
      intro p hp
      simp only [S, mem_filter, mem_product, mem_Icc] at hp ⊢
      exact ⟨Nat.mul_pos hp.1.1.1 hp.1.2.1, hp.2⟩
    have hfib : ∀ n ∈ Icc 1 x,
        D (rough wheel (ArithmeticFunction.moebius : AF) *
          largeFactors (rough wheel (ArithmeticFunction.zeta : AF)) B) n =
        ∑ p ∈ S.filter (fun p => p.1 * p.2 = n), F p := by
      intro n hn
      simp only [D]
      change (∑ p ∈ n.divisorsAntidiagonal, rough wheel (ArithmeticFunction.moebius : AF) p.1 *
          largeFactors (rough wheel (ArithmeticFunction.zeta : AF)) B p.2) * Real.log (n : ℝ) = _
      rw [Finset.sum_mul]
      have hset : n.divisorsAntidiagonal = S.filter (fun p => p.1 * p.2 = n) := by
        ext p
        simp only [Nat.mem_divisorsAntidiagonal, S, mem_filter, mem_product, mem_Icc]
        have hn1 := (mem_Icc.mp hn).1
        have hnx := (mem_Icc.mp hn).2
        constructor
        · rintro ⟨hmul, hne⟩
          have hp1 : 0 < p.1 := by by_contra h; simp [show p.1 = 0 by omega] at hmul; omega
          have hp2 : 0 < p.2 := by by_contra h; simp [show p.2 = 0 by omega] at hmul; omega
          have h1x : p.1 ≤ x := by nlinarith
          have h2x : p.2 ≤ x := by nlinarith
          exact ⟨⟨⟨⟨hp1, h1x⟩, ⟨hp2, h2x⟩⟩, by omega⟩, hmul⟩
        · rintro ⟨⟨⟨⟨hp1, _⟩, ⟨hp2, _⟩⟩, _⟩, hmul⟩
          exact ⟨hmul, by omega⟩
      rw [hset]
      apply Finset.sum_congr rfl
      intro p hp
      have hmul : p.1 * p.2 = n := (mem_filter.mp hp).2
      have hS := (mem_filter.mp hp).1
      simp only [S, mem_filter, mem_product, mem_Icc] at hS
      have hp1 : (p.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hp2 : (p.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp [F]
      rw [← hmul, Nat.cast_mul, Real.log_mul hp1 hp2]
    rw [Finset.sum_congr rfl hfib, Finset.sum_fiberwise_of_maps_to hmaps]
    let SB := S.filter (fun p => B < p.2)
    have hrestrict : ∑ p ∈ S, F p = ∑ p ∈ SB, F p := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p hp hnot
      simp only [mem_filter] at hnot
      have hle : ¬ B < p.2 := fun h => hnot ⟨hp, h⟩
      have hle' : p.2 ≤ B := by omega
      have hzero : largeFactors (rough wheel (ArithmeticFunction.zeta : AF)) B p.2 = 0 := by
        change rough wheel (ArithmeticFunction.zeta : AF) p.2 -
          (if p.2 ≤ B then rough wheel (ArithmeticFunction.zeta : AF) p.2 else 0) = 0
        simp [hle']
      simp [F, hzero]
    rw [hrestrict]
    have hbij : ∑ p ∈ SB, F p = ∑ d ∈ Icc 1 (x / B), ∑ m ∈ Ioc B (x / d), F (d, m) := by
      rw [show (∑ d ∈ Icc 1 (x / B), ∑ m ∈ Ioc B (x / d), F (d, m)) =
          ∑ q ∈ (Icc 1 (x / B)).sigma (fun d => Ioc B (x / d)), F (q.1, q.2) from
        Finset.sum_sigma' _ _ _]
      refine Finset.sum_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [SB, S, mem_filter, mem_product, mem_Icc] at hp
        simp only [mem_sigma, mem_Icc, mem_Ioc]
        have hd : p.1 ≤ x / B := by
          have : p.1 * B ≤ x := by nlinarith [hp.1.2, hp.2]
          exact (Nat.le_div_iff_mul_le (by decide : 0 < B)).mpr this
        have hm : p.2 ≤ x / p.1 :=
          (Nat.le_div_iff_mul_le hp.1.1.1.1).mpr (by rw [mul_comm]; exact hp.1.2)
        exact ⟨⟨hp.1.1.1.1, hd⟩, ⟨hp.2, hm⟩⟩
      · intro a _ b _ h
        exact Prod.ext (congrArg Sigma.fst h) (by simpa using congrArg Sigma.snd h)
      · intro q hq
        simp only [mem_sigma, mem_Icc, mem_Ioc] at hq
        refine ⟨(q.1, q.2), ?_, rfl⟩
        simp only [SB, S, mem_filter, mem_product, mem_Icc]
        have hmul : q.1 * q.2 ≤ x := by
          have := (Nat.le_div_iff_mul_le hq.1.1).mp hq.2.2
          linarith
        have h1x : q.1 ≤ x := by nlinarith [hq.2.1, show 0 < B by decide]
        have h2x : q.2 ≤ x := by nlinarith [hq.1.1]
        exact ⟨⟨⟨⟨hq.1.1, h1x⟩, ⟨Nat.succ_le_of_lt (lt_trans (by decide : 0 < B) hq.2.1), h2x⟩⟩, hmul⟩, hq.2.1⟩
      · intro p _; rfl
    rw [hbij]
    apply Finset.sum_congr rfl
    intro d hd
    have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
    have hdle : d ≤ x / B := (mem_Icc.mp hd).2
    have hdDMax : d ≤ DMax := le_trans hdle hxD
    have hmu_d : rough wheel (ArithmeticFunction.moebius : AF) d = (mu d : ℝ) := by
      rw [hmu_eq d hdDMax]
      change (if d.Coprime wheel then (ArithmeticFunction.moebius d : ℝ) else 0) = _
      split_ifs <;> simp
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hmB : B < m := (mem_Ioc.mp hm).1
    have hm0 : 0 < m := lt_trans (by decide) hmB
    have hle_m : ¬ m ≤ B := by omega
    have hlarge : largeFactors (rough wheel (ArithmeticFunction.zeta : AF)) B m = c m := by
      change (if m.Coprime wheel then (ArithmeticFunction.zeta : AF) m else 0) -
        (if m ≤ B then if m.Coprime wheel then (ArithmeticFunction.zeta : AF) m else 0 else 0) = c m
      dsimp [c]
      simp [hle_m, hm0, hm0.ne']
    dsimp [F]
    rw [hmu_d, hlarge]
    ring
  rw [hsum_eq]
  have hBpos : (0 : ℝ) < (B : ℝ) := by norm_num [B]
  have hxpos : (0 : ℝ) < (x : ℝ) := by
    have : 0 < B := by decide
    exact_mod_cast (lt_of_lt_of_le this hxB)
  have hterm : ∀ d ∈ Icc 1 (x / B),
      (mu d : ℝ) * (alpha37 * (x : ℝ) * (Real.log (x : ℝ) - 1) / (d : ℝ) +
          alpha37 * (B : ℝ) - (wheelCount wheel (B : ℝ) : ℝ) * (Real.log (B : ℝ) + Real.log (d : ℝ))) -
      |(mu d : ℝ)| * (err37 * (2 * Real.log (x : ℝ) - Real.log (B : ℝ) - Real.log (d : ℝ))) ≤
      (mu d : ℝ) * (∑ m ∈ Ioc B (x / d), (Real.log (d : ℝ) + Real.log (m : ℝ)) * c m) := by
    intro d hd
    have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
    have hdle : d ≤ x / B := (mem_Icc.mp hd).2
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hBu : (B : ℝ) ≤ (x : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hdpos]
      have : B * d ≤ x := by
        have := (Nat.le_div_iff_mul_le (by decide : 0 < B)).mp hdle
        linarith
      exact_mod_cast this
    have hlog_eq : Real.log (d : ℝ) + Real.log ((x : ℝ) / (d : ℝ)) = Real.log (x : ℝ) := by
      rw [Real.log_div hxpos.ne' hdpos.ne']; ring
    have hlog_nn : 0 ≤ Real.log (d : ℝ) + Real.log ((x : ℝ) / (d : ℝ)) := by
      rw [hlog_eq]
      apply Real.log_nonneg
      have : 1 ≤ B := by decide
      exact_mod_cast (this.trans hxB)
    have hab := abel_weighted c hBpos hBu hlog_nn (fun t ht => by
      rw [abelCount_eq_wheelCount]
      exact hwheel t (hBpos.le.trans ht.1))
    rw [Nat.floor_natCast, Nat.floor_div_eq_div, abelCount_eq_wheelCount, hlog_eq] at hab
    have hlog_div : Real.log ((x : ℝ) / (d : ℝ) / (B : ℝ)) =
        Real.log (x : ℝ) - Real.log (B : ℝ) - Real.log (d : ℝ) := by
      rw [Real.log_div (div_pos hxpos hdpos).ne' hBpos.ne', Real.log_div hxpos.ne' hdpos.ne']
      ring
    rw [hlog_div] at hab
    have hmain_eq : Real.log (x : ℝ) * alpha37 * ((x : ℝ) / (d : ℝ)) -
        (Real.log (d : ℝ) + Real.log (B : ℝ)) * (wheelCount wheel (B : ℝ) : ℝ) -
        alpha37 * ((x : ℝ) / (d : ℝ) - (B : ℝ)) =
        alpha37 * (x : ℝ) * (Real.log (x : ℝ) - 1) / (d : ℝ) +
          alpha37 * (B : ℝ) - (wheelCount wheel (B : ℝ) : ℝ) * (Real.log (B : ℝ) + Real.log (d : ℝ)) := by
      ring
    have herr_eq : err37 * (Real.log (x : ℝ) + (Real.log (x : ℝ) - Real.log (B : ℝ) - Real.log (d : ℝ))) =
        err37 * (2 * Real.log (x : ℝ) - Real.log (B : ℝ) - Real.log (d : ℝ)) := by
      ring
    rw [hmain_eq, herr_eq] at hab
    exact mul_lower_of_abs hab
  calc
    alpha37 * (x : ℝ) * (Real.log (x : ℝ) - 1) * H_real mu (x / B)
        + alpha37 * (B : ℝ) * M_real mu (x / B)
        - (wheelCount wheel (B : ℝ) : ℝ) * L_real mu (x / B)
        - err37 * ((2 * Real.log (x : ℝ) - Real.log (B : ℝ)) * A_real mu (x / B) - AL_real mu (x / B))
      = ∑ d ∈ Icc 1 (x / B),
          ((mu d : ℝ) * (alpha37 * (x : ℝ) * (Real.log (x : ℝ) - 1) / (d : ℝ) +
              alpha37 * (B : ℝ) - (wheelCount wheel (B : ℝ) : ℝ) * (Real.log (B : ℝ) + Real.log (d : ℝ))) -
          |(mu d : ℝ)| * (err37 * (2 * Real.log (x : ℝ) - Real.log (B : ℝ) - Real.log (d : ℝ)))) := by
          unfold H_real M_real L_real A_real AL_real
          simp only [mul_sub, Finset.mul_sum]
          simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro d _
          ring
    _ ≤ ∑ d ∈ Icc 1 (x / B), (mu d : ℝ) *
          ∑ m ∈ Ioc B (x / d), (Real.log (d : ℝ) + Real.log (m : ℝ)) * c m :=
          Finset.sum_le_sum hterm

theorem large_lower_bound {x : ℕ} (hxB : B ≤ x) (hxD : x / B ≤ DMax) :
    alpha37 * (x : ℝ) * (Real.log (x : ℝ) - 1) * H_real roughMu (x / B)
    + alpha37 * (B : ℝ) * M_real roughMu (x / B)
    - (wheelCount wheel (B : ℝ) : ℝ) * L_real roughMu (x / B)
    - err37 * ((2 * Real.log (x : ℝ) - Real.log (B : ℝ)) * A_real roughMu (x / B) - AL_real roughMu (x / B)) ≤
      ∑ n ∈ range (x + 1), D (rough wheel (ArithmeticFunction.moebius : AF) *
        largeFactors (rough wheel (ArithmeticFunction.zeta : AF)) B) n :=
  large_lower_bound_of roughMu (fun _ hd => roughMu_eq hd) wheel37_error hxB hxD

end T784G4.Stage3.WheelLarge30

end
