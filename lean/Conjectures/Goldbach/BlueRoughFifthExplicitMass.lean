import Conjectures.Goldbach.RoughFifthMass

import Conjectures.Cuts.Refute381823bab84c203ff962aeb2

section

open Filter
open scoped Topology NNReal

namespace ExplicitRoughFifth

noncomputable def cutoff (N : ℕ) : ℕ := ⌊(N : ℝ) ^ (1 / 5 : ℝ)⌋₊ + 1

noncomputable def levelFor (s : ℝ) (N : ℕ) : ℕ := ⌊(cutoff N : ℝ) ^ s⌋₊

theorem cutoff_pos (N : ℕ) : 0 < cutoff N := Nat.zero_lt_succ _

theorem cutoff_tendsto : Tendsto cutoff atTop atTop := by
  apply tendsto_atTop_mono (g := cutoff)
    (fun N => Nat.le_succ ⌊(N : ℝ) ^ (1 / 5 : ℝ)⌋₊)
  exact tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))

theorem pow_five_le_iff_lt_cutoff {p N : ℕ} : p ^ 5 ≤ N ↔ p < cutoff N := by
  have hpow : ((p : ℝ) ^ (5 : ℕ)) ^ (1 / 5 : ℝ) = p := by
    rw [← Real.rpow_natCast_mul (by positivity)]
    norm_num
  have hN : (0 : ℝ) ≤ N := by positivity
  rw [cutoff, Nat.lt_succ_iff]
  rw [Nat.le_floor_iff (Real.rpow_nonneg hN _)]
  constructor
  · intro h
    rw [← hpow]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by norm_num)
  · intro h
    rw [← hpow] at h
    exact_mod_cast (Real.rpow_le_rpow_iff (by positivity : 0 ≤ (p : ℝ) ^ 5) hN
      (by norm_num : (0 : ℝ) < 1 / 5)).mp h

theorem levelFor_tendsto {s : ℝ} (hs : 0 < s) : Tendsto (levelFor s) atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop hs).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp cutoff_tendsto))

theorem ceil_level (N : ℕ) {s : ℝ} (hs : 1 ≤ s) :
    ⌈(levelFor s N : ℝ) ^ (1 / s)⌉₊ = cutoff N := by
  let q := cutoff N - 1
  let y := levelFor s N
  have hq : (q : ℝ) + 1 = (cutoff N : ℝ) := by
    exact_mod_cast (Nat.sub_add_cancel (cutoff_pos N))
  have hg : (q : ℝ) ^ s + 1 ≤ (cutoff N : ℝ) ^ s := by
    have h := NNReal.add_rpow_le_rpow_add (q : ℝ≥0) 1 hs
    have h' : (((q : ℝ≥0) ^ s + 1 : ℝ≥0) : ℝ) ≤ (((q : ℝ≥0) + 1) ^ s : ℝ≥0) :=
      NNReal.coe_le_coe.mpr (by simpa using h)
    simpa [NNReal.coe_rpow, hq] using h'
  have h0 : 0 < 1 / s := one_div_pos.mpr (by linarith)
  have hinv (x : ℝ) (hx : (0 : ℝ) ≤ x) : (x ^ s) ^ (1 / s) = x := by
    rw [← Real.rpow_mul hx, show s * (1 / s) = 1 by field_simp, Real.rpow_one]
  refine (Nat.ceil_eq_iff (cutoff_pos N).ne').mpr ⟨?_, ?_⟩
  · have hfloor : (cutoff N : ℝ) ^ s < (y : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlt : (q : ℝ) ^ s < (y : ℝ) := by linarith
    change (q : ℝ) < (y : ℝ) ^ (1 / s)
    rw [← hinv q (by positivity)]
    exact Real.rpow_lt_rpow (by positivity) hlt h0
  · have hfloor : (y : ℝ) ≤ (cutoff N : ℝ) ^ s := Nat.floor_le (by positivity)
    change (y : ℝ) ^ (1 / s) ≤ cutoff N
    conv_rhs => rw [← hinv (cutoff N) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hfloor h0.le

theorem eventually_level_le {s σ : ℝ} (hs : 0 ≤ s) (hσ : s / 5 < σ) :
    ∀ᶠ N : ℕ in atTop, (levelFor s N : ℝ) ≤ (N : ℝ) ^ σ := by
  have h := ((tendsto_rpow_atTop (sub_pos.mpr hσ)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop ((2 : ℝ) ^ s)
  filter_upwards [h, eventually_ge_atTop 1] with N hbound hN
  have hpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hbase : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
  have hz : (cutoff N : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 5 : ℝ) := by
    have hfloor := Nat.floor_le (Real.rpow_nonneg hpos.le (1 / 5 : ℝ))
    dsimp [cutoff]
    push_cast
    linarith
  change (2 : ℝ) ^ s ≤ (N : ℝ) ^ (σ - s / 5) at hbound
  calc
    (levelFor s N : ℝ) ≤ (cutoff N : ℝ) ^ s := Nat.floor_le (by positivity)
    _ ≤ (2 * (N : ℝ) ^ (1 / 5 : ℝ)) ^ s := Real.rpow_le_rpow (by positivity) hz hs
    _ = (2 : ℝ) ^ s * (N : ℝ) ^ (s / 5) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hpos.le]
      congr 2
      ring
    _ ≤ (N : ℝ) ^ (σ - s / 5) * (N : ℝ) ^ (s / 5) :=
      mul_le_mul_of_nonneg_right hbound (by positivity)
    _ = (N : ℝ) ^ σ := by rw [← Real.rpow_add hpos]; congr 1; ring

end ExplicitRoughFifth

end

section

open Filter
open scoped Topology

namespace ExplicitRoughFifth

def centralLength (N : ℕ) : ℝ := (((2*N-1)/3 : ℕ) : ℝ) - ((N/3 : ℕ) : ℝ)

theorem centralLength_ratio : Tendsto (fun N : ℕ => centralLength N / N) atTop (𝓝 (1/3)) := by
  have hzero := tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) 2
  have ha : Tendsto (fun N : ℕ => 1/3 - 2 / (N : ℝ)) atTop (𝓝 (1/3)) := by
    simpa using hzero.const_sub (1/3 : ℝ)
  have hb : Tendsto (fun N : ℕ => 1/3 + 2 / (N : ℝ)) atTop (𝓝 (1/3)) := by
    simpa using hzero.const_add (1/3 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ha hb ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hu : 2 * (N : ℝ) - 4 ≤ 3 * (((2*N-1)/3 : ℕ) : ℝ) := by
      have h : 2*N ≤ 3*((2*N-1)/3) + 4 := by omega
      have hc : (2 : ℝ)*N ≤ 3*(((2*N-1)/3 : ℕ) : ℝ) + 4 := by exact_mod_cast h
      linarith
    have hl : 3 * ((N / 3 : ℕ) : ℝ) ≤ N := by
      exact_mod_cast (by omega : 3*(N/3) ≤ N)
    apply (le_div_iff₀ hpos).2
    rw [sub_mul, div_mul_cancel₀ _ hpos.ne']
    dsimp [centralLength]
    linarith
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hu : 3 * (((2*N-1)/3 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
      exact_mod_cast (by omega : 3*((2*N-1)/3) ≤ 2*N)
    have hl : (N : ℝ) ≤ 3 * ((N / 3 : ℕ) : ℝ) + 3 := by
      exact_mod_cast (by omega : N ≤ 3*(N/3)+3)
    apply (div_le_iff₀ hpos).2
    rw [add_mul, div_mul_cancel₀ _ hpos.ne']
    dsimp [centralLength]
    linarith

noncomputable def explicitConstant (s : ℝ) : ℝ := (10 / (3*s)) * Real.log (s - 1)

theorem exists_parameter (ε : ℝ) (hε : 0 < ε) :
    ∃ s : ℝ, 2 < s ∧ s < 5/2 ∧ (4/3 : ℝ) * Real.log (3/2) - ε < explicitConstant s := by
  have hc : ContinuousAt explicitConstant (5/2 : ℝ) := by
    unfold explicitConstant
    exact (continuousAt_const.div (continuousAt_const.mul continuousAt_id) (show (3 : ℝ) * (5/2) ≠ 0 by norm_num)).mul
      ((continuousAt_id.sub continuousAt_const).log (show (5/2 : ℝ) - 1 ≠ 0 by norm_num))
  have heq : explicitConstant (5/2 : ℝ) = (4/3 : ℝ) * Real.log (3/2) := by
    unfold explicitConstant
    norm_num
  have he : ∀ᶠ s in 𝓝[<] (5/2 : ℝ),
      (4/3 : ℝ) * Real.log (3/2) - ε < explicitConstant s :=
    (show Tendsto explicitConstant (𝓝[<] (5/2 : ℝ)) (𝓝 (explicitConstant (5/2))) from
      hc.mono_left nhdsWithin_le_nhds).eventually_const_lt (by rw [heq]; linarith)
  have h2 : ∀ᶠ s in 𝓝[<] (5/2 : ℝ), (2 : ℝ) < s :=
    (eventually_gt_nhds (by norm_num : (2 : ℝ) < 5/2)).filter_mono nhdsWithin_le_nhds
  have h5 : ∀ᶠ s in 𝓝[<] (5/2 : ℝ), s < 5/2 := self_mem_nhdsWithin
  exact (h2.and (h5.and he)).exists

end ExplicitRoughFifth

end

section

/-!
The reduction of Mertens' product to odd primes is adapted from the proof
`pan_V_full_mul_log_tendsto` in Conjectures.Goldbach.PandingEndpointBound
in goldbach-proofs (Apache-2.0), with the twin-prime product over ℕ.
-/


open Filter Finset
open scoped Topology

namespace ExplicitRoughFifth

noncomputable def twinFactor (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

noncomputable def twinConstant : ℝ := ∏' p : ℕ, twinFactor p

private theorem twinFactor_pos (p : ℕ) : 0 < twinFactor p := by
  unfold twinFactor
  split_ifs with hp
  · have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p from hp.2)
    have hp4 : 4 ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hp4
    linarith
  · norm_num

private theorem twinFactor_log_summable : Summable (fun p : ℕ => Real.log (twinFactor p)) := by
  let a : ℕ → ℝ := fun p => if p.Prime ∧ 2 < p then 1 / ((p : ℝ) - 1) ^ 2 else 0
  have hs : Summable (fun p : ℕ => 4 / (p : ℝ)^2) := by
    simpa [div_eq_mul_inv, mul_comm] using
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left 4
  have ha : Summable a := by
    refine Summable.of_norm_bounded hs fun p => ?_
    dsimp [a]
    split_ifs with hp
    · have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p from hp.2)
      rw [abs_of_nonneg (by positivity)]
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hpp : (0 : ℝ) < p := by linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (show 0 ≤ (p : ℝ) - 2 by linarith)
        (show 0 ≤ 3 * (p : ℝ) - 2 by linarith)]
    · simpa using (show 0 ≤ 4 / (p : ℝ)^2 by positivity)
  refine (Real.summable_log_one_add_of_summable ha.neg).congr (fun p => ?_)
  simp only [twinFactor, a]
  split_ifs <;> simp [sub_eq_add_neg]

theorem twinConstant_pos : 0 < twinConstant := by
  rw [twinConstant, ← Real.rexp_tsum_eq_tprod twinFactor_pos twinFactor_log_summable]
  exact Real.exp_pos _

theorem twinConstant_tendsto :
    Tendsto (fun y : ℕ => ∏ p ∈ (Finset.Ico 3 y).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1)^2))
      atTop (𝓝 twinConstant) := by
  have ht := (Real.multipliable_of_summable_log twinFactor_pos twinFactor_log_summable).tendsto_prod_tprod_nat
  refine ht.congr (fun y => ?_)
  change (∏ p ∈ range y, twinFactor p) = _
  have hset : (range y).filter (fun p => p.Prime ∧ 2 < p) = (Ico 3 y).filter Nat.Prime := by
    ext p
    simp only [mem_filter, mem_range, mem_Ico]
    exact ⟨fun ⟨hpy, hp, hp2⟩ => ⟨⟨by omega, hpy⟩, hp⟩,
      fun ⟨⟨hp3, hpy⟩, hp⟩ => ⟨hpy, hp, by omega⟩⟩
  simp only [twinFactor]
  rw [← prod_filter, hset]

open Asymptotics

theorem mertens_odd :
    Tendsto (fun y : ℕ => (∏ p ∈ (Finset.Ico 3 y).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1))) * Real.log (y : ℝ)) atTop
      (nhds (2 * twinConstant * Real.exp (-Real.eulerMascheroniConstant))) := by
  have hmert_eq : (fun x : ℝ => ∏ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, (1 - (1 : ℝ) / p)) ~[atTop]
      (fun x : ℝ => Real.exp (-Real.eulerMascheroniConstant) / Real.log x) :=
    Mertens.E₃.bound''
  have hmert_lim : Tendsto (fun x : ℝ =>
      (∏ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, (1 - (1 : ℝ) / p)) * Real.log x) atTop
      (nhds (Real.exp (-Real.eulerMascheroniConstant))) := by
    have hnon : ∀ᶠ x : ℝ in atTop, Real.exp (-Real.eulerMascheroniConstant) / Real.log x ≠ 0 := by
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      have hlog : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
      exact div_ne_zero (Real.exp_ne_zero _) hlog
    have ht1 := (Asymptotics.isEquivalent_iff_tendsto_one hnon).mp hmert_eq
    have ht2 : Tendsto (fun x : ℝ =>
        ((∏ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, (1 - (1 : ℝ) / p)) /
          (Real.exp (-Real.eulerMascheroniConstant) / Real.log x)) *
          Real.exp (-Real.eulerMascheroniConstant)) atTop
        (nhds (1 * Real.exp (-Real.eulerMascheroniConstant))) :=
      ht1.mul_const _
    rw [one_mul] at ht2
    refine ht2.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hlog : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hexp : Real.exp (-Real.eulerMascheroniConstant) ≠ 0 := Real.exp_ne_zero _
    field_simp [hlog, hexp]
  have hy_sub_atTop : Tendsto (fun y : ℕ => ((y - 1 : ℕ) : ℝ)) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨⌈b⌉₊ + 1, fun y hy => ?_⟩
    have hb : b ≤ (⌈b⌉₊ : ℝ) := Nat.le_ceil b
    have h1 : ⌈b⌉₊ ≤ y - 1 := by omega
    exact le_trans hb (by exact_mod_cast h1)
  have hmert_nat : Tendsto (fun y : ℕ =>
      (∏ p ∈ (Finset.Ioc 0 (y - 1)).filter Nat.Prime, (1 - (1 : ℝ) / p)) *
        Real.log ((y - 1 : ℕ) : ℝ)) atTop
      (nhds (Real.exp (-Real.eulerMascheroniConstant))) := by
    refine (hmert_lim.comp hy_sub_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with y _
    simp [Nat.floor_natCast]
  have hlog_ratio : Tendsto (fun y : ℕ => Real.log (y : ℝ) / Real.log ((y - 1 : ℕ) : ℝ))
      atTop (nhds 1) := by
    have hsub : Tendsto (fun y : ℕ => Real.log (y : ℝ) - Real.log ((y - 1 : ℕ) : ℝ)) atTop (nhds 0) := by
      have hdiv : Tendsto (fun y : ℕ => (y : ℝ) / ((y - 1 : ℕ) : ℝ)) atTop (nhds 1) := by
        have h1 : Tendsto (fun y : ℕ => 1 + 1 / ((y - 1 : ℕ) : ℝ)) atTop (nhds (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hy_sub_atTop)
        rw [add_zero] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop 2] with y hy
        have hy1 : ((y - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : y - 1 ≠ 0)
        have hcast : (y : ℝ) = ((y - 1 : ℕ) : ℝ) + 1 := by
          have : y = (y - 1) + 1 := by omega
          conv_lhs => rw [this]
          push_cast; ring
        rw [hcast]
        field_simp [hy1]
      have hlog := (Real.continuousAt_log (by norm_num)).tendsto.comp hdiv
      rw [Real.log_one] at hlog
      refine hlog.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with y hy
      have hypos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
      have hy1pos : (0 : ℝ) < ((y - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < y - 1)
      dsimp only [Function.comp_apply]
      exact Real.log_div hypos.ne' hy1pos.ne'
    have hinv_log : Tendsto (fun y : ℕ => (Real.log ((y - 1 : ℕ) : ℝ))⁻¹) atTop (nhds 0) :=
      (Real.tendsto_log_atTop.comp hy_sub_atTop).inv_tendsto_atTop
    have hprod := hsub.mul hinv_log
    rw [mul_zero] at hprod
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add hprod
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with y hy
    have hlog1 : Real.log ((y - 1 : ℕ) : ℝ) ≠ 0 := by
      have : (1 : ℝ) < ((y - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < y - 1)
      exact (Real.log_pos this).ne'
    field_simp [hlog1]
    ring
  have hprod_p : Tendsto (fun y : ℕ =>
      (∏ p ∈ (Finset.Ico 3 y).filter Nat.Prime, (1 - 1 / (p : ℝ))) * Real.log (y : ℝ)) atTop
      (nhds (2 * Real.exp (-Real.eulerMascheroniConstant))) := by
    have hcomb := ((tendsto_const_nhds (x := (2 : ℝ))).mul hmert_nat).mul hlog_ratio
    rw [mul_one] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with y hy
    have hlog1 : Real.log ((y - 1 : ℕ) : ℝ) ≠ 0 := by
      have : (1 : ℝ) < ((y - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < y - 1)
      exact (Real.log_pos this).ne'
    have hpart : (Finset.Ioc 0 (y - 1)).filter Nat.Prime =
        insert 2 ((Finset.Ico 3 y).filter Nat.Prime) := by
      ext p
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ico]
      by_cases hp : p.Prime
      · have hp2 := hp.two_le
        by_cases hp_eq : p = 2
        · subst hp_eq; simp [Nat.prime_two]; omega
        · simp [hp, hp_eq]; omega
      · simp [hp]; rintro rfl; exact absurd Nat.prime_two hp
    have hnot2 : 2 ∉ (Finset.Ico 3 y).filter Nat.Prime := by
      intro hmem
      have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hmem).1).1
      omega
    rw [hpart, Finset.prod_insert hnot2]
    have hhalf : (1 - (1 : ℝ) / (2 : ℕ)) = 1 / 2 := by norm_num
    rw [hhalf]
    field_simp [hlog1]
  have hfinal := hprod_p.mul twinConstant_tendsto
  have heq_lim : 2 * Real.exp (-Real.eulerMascheroniConstant) * twinConstant =
      2 * twinConstant * Real.exp (-Real.eulerMascheroniConstant) := by ring
  rw [heq_lim] at hfinal
  refine hfinal.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with y _
  have hsplit : (∏ p ∈ (Finset.Ico 3 y).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1))) =
      (∏ p ∈ (Finset.Ico 3 y).filter Nat.Prime, (1 - 1 / (p : ℝ))) *
        (∏ p ∈ (Finset.Ico 3 y).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hp0, hp1]
    ring
  rw [hsplit]
  ring

end ExplicitRoughFifth

end

section

open Filter Finset
open scoped BigOperators Topology

namespace ExplicitRoughFifth


private noncomputable def correctionFactor (p : ℕ) : ℝ := ((p : ℝ) - 1) / ((p : ℝ) - 2)

noncomputable def divisorCorrection (N : ℕ) : ℝ :=
  ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), correctionFactor p

private lemma one_le_correctionFactor {p : ℕ} (hp : 2 < p) : 1 ≤ correctionFactor p := by
  have hpR : (2 : ℝ) < p := by exact_mod_cast hp
  exact (one_le_div (by linarith)).2 (by linarith)

theorem one_le_divisorCorrection (N : ℕ) : 1 ≤ divisorCorrection N := by
  unfold divisorCorrection
  exact Finset.one_le_prod₀ fun p hp => one_le_correctionFactor (Finset.mem_filter.mp hp).2

private def root (N : ℕ) : ℕ := Nat.nthRoot 5 N

private theorem tendsto_root : Tendsto root atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop (k^5)] with N hN
  exact (Nat.le_nthRoot_iff (by norm_num)).2 hN

private theorem tendsto_root_succ : Tendsto (fun N => root N + 1) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_succ (root n)) tendsto_root

private theorem log_root_ratio :
    Tendsto (fun N : ℕ => Real.log N / Real.log ((root N + 1 : ℕ) : ℝ)) atTop (𝓝 5) := by
  have hl := Real.tendsto_log_atTop.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_root_succ)
  have he := (tendsto_const_nhds (x := (5 : ℝ))).sub
    ((tendsto_const_nhds (x := 5 * Real.log 2)).div_atTop hl)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun N : ℕ => 5 - (5 * Real.log 2) / Real.log ((root N + 1 : ℕ) : ℝ))
      atTop (𝓝 5) by simpa using he) tendsto_const_nhds ?_ ?_
  · filter_upwards [tendsto_root.eventually_ge_atTop 2] with N hr
    have hrR : (2 : ℝ) ≤ root N := by exact_mod_cast hr
    have hp : (root N)^5 ≤ N := Nat.pow_nthRoot_le_iff.mpr (Or.inl (by norm_num))
    have hpr : ((root N : ℕ) : ℝ)^5 ≤ N := by exact_mod_cast hp
    have hlog := Real.log_le_log (show 0 < ((root N : ℕ) : ℝ)^5 by positivity) hpr
    have hlog' := Real.log_le_log (show (0 : ℝ) < ((root N + 1 : ℕ) : ℝ) by positivity)
      (show (((root N + 1 : ℕ) : ℝ)) ≤ 2 * (root N : ℝ) by push_cast; linarith)
    rw [Real.log_pow] at hlog
    rw [Real.log_mul (by norm_num) (by positivity)] at hlog'
    have hlpos : 0 < Real.log ((root N + 1 : ℕ) : ℝ) :=
      Real.log_pos (by push_cast; linarith)
    apply (le_div_iff₀ hlpos).2
    calc
      _ = 5 * Real.log ((root N + 1 : ℕ) : ℝ) - 5 * Real.log 2 := by
        field_simp
      _ ≤ _ := by push_cast at hlog; linarith
  · filter_upwards [tendsto_root.eventually_ge_atTop 2, eventually_ge_atTop 1] with N hr hN
    have hrR : (2 : ℝ) ≤ root N := by exact_mod_cast hr
    have hp : N < (root N + 1)^5 := Nat.lt_pow_nthRoot_add_one (by norm_num) N
    have hpr : (N : ℝ) ≤ (((root N + 1 : ℕ) : ℝ))^5 := by exact_mod_cast hp.le
    have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN
    have hlog := Real.log_le_log hNpos hpr
    rw [Real.log_pow] at hlog
    have hlpos : 0 < Real.log ((root N + 1 : ℕ) : ℝ) :=
      Real.log_pos (by push_cast; linarith)
    exact (div_le_iff₀ hlpos).2 (by simpa using hlog)

private noncomputable def smallCorrection (N : ℕ) : ℝ :=
  ∏ p ∈ (N.primeFactors.filter (fun p => 2 < p)).filter (fun p => p ≤ root N),
    correctionFactor p

private noncomputable def largeCorrection (N : ℕ) : ℝ :=
  ∏ p ∈ (N.primeFactors.filter (fun p => 2 < p)).filter (fun p => ¬ p ≤ root N),
    correctionFactor p

private lemma correction_split (N : ℕ) :
    smallCorrection N * largeCorrection N = divisorCorrection N :=
  Finset.prod_filter_mul_prod_filter_not _ _ _

/-- Five distinct divisors greater than the fifth root would have product exceeding the target. -/
private lemma largePrimeFactors_card (N : ℕ) (hN : 0 < N) :
    ((N.primeFactors.filter (fun p => 2 < p)).filter (fun p => ¬ p ≤ root N)).card ≤ 4 := by
  let T := (N.primeFactors.filter (fun p => 2 < p)).filter (fun p => ¬ p ≤ root N)
  have hsub : T ⊆ N.primeFactors :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hd : (∏ p ∈ T, p) ∣ N :=
    (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd N)
  have hp : (root N + 1)^T.card ≤ ∏ p ∈ T, p := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    intro p hp
    exact Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2
  by_contra h
  change ¬ T.card ≤ 4 at h
  have hfive : 5 ≤ T.card := Nat.lt_of_not_ge h
  have hle : (root N + 1)^5 ≤ (root N + 1)^T.card :=
    Nat.pow_le_pow_right (by omega) hfive
  exact (not_lt_of_ge (hle.trans (hp.trans (Nat.le_of_dvd hN hd))))
    (Nat.lt_pow_nthRoot_add_one (by norm_num) N)

private theorem tendsto_largeCorrection : Tendsto largeCorrection atTop (𝓝 1) := by
  let bound := fun N : ℕ => 1 + 1 / ((root N : ℝ) - 1)
  have hrootReal : Tendsto (fun N : ℕ => (root N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_root
  have hden := hrootReal.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
  have hb : Tendsto bound atTop (𝓝 1) := by
    simpa [bound, sub_eq_add_neg] using
      (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun N => bound N ^ 4) atTop (𝓝 1) by simpa using hb.pow 4) ?_ ?_
  · exact Eventually.of_forall fun N => Finset.one_le_prod₀ fun p hp =>
      one_le_correctionFactor (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  · filter_upwards [tendsto_root.eventually_ge_atTop 2, eventually_ge_atTop 1] with N hr hN
    let T := (N.primeFactors.filter (fun p => 2 < p)).filter (fun p => ¬ p ≤ root N)
    have hrR : (2 : ℝ) ≤ root N := by exact_mod_cast hr
    have hr1 : 0 < (root N : ℝ) - 1 := by linarith
    have hbN : 1 ≤ bound N := by
      dsimp [bound]
      exact le_add_of_nonneg_right (one_div_nonneg.mpr hr1.le)
    change (∏ p ∈ T, correctionFactor p) ≤ bound N ^ 4
    calc
      _ ≤ ∏ _p ∈ T, bound N := by
        apply Finset.prod_le_prod₀ (fun p hp => (le_trans zero_le_one
          (one_le_correctionFactor (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2)))
        intro p hp
        have hpR : (root N : ℝ) + 1 ≤ p := by
          exact_mod_cast (Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2)
        have hdenp : 0 < (p : ℝ) - 2 := by linarith
        have hc : correctionFactor p = 1 + 1 / ((p : ℝ) - 2) := by
          unfold correctionFactor
          field_simp
          ring
        rw [hc]
        have hle : (root N : ℝ) - 1 ≤ (p : ℝ) - 2 := by linarith
        have hbound := add_le_add_left (one_div_le_one_div_of_le hr1 hle) 1
        simpa only [bound, add_comm] using hbound
      _ = bound N ^ T.card := by rw [Finset.prod_const]
      _ ≤ _ := pow_le_pow_right₀ hbN (largePrimeFactors_card N hN)

private lemma sieveDensity_split (N : ℕ) (hN : 0 < N) (he : Even N) :
    GoldbachRoughFifth.sieveDensity N =
      (∏ p ∈ (Ico 3 (root N + 1)).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1))) *
        smallCorrection N := by
  let P := (Ico 3 (root N + 1)).filter Nat.Prime
  let v := fun p : ℕ => 1 - 1 / ((p : ℝ) - 1)
  have hP {p : ℕ} : p ∈ P ↔ 2 < p ∧ p ≤ root N ∧ p.Prime := by
    simp [P, Finset.mem_Ico, show ∀ p : ℕ, 3 ≤ p ↔ 2 < p by omega, and_assoc]
  have hroot {p : ℕ} : p ≤ root N ↔ p^5 ≤ N := Nat.le_nthRoot_iff (by decide)
  have hsieve : GoldbachRoughFifth.sievingPrimes N = P.filter (fun p => ¬ p ∣ N) := by
    ext p
    rcases Nat.eq_zero_or_pos p with rfl | hp0
    · simp [GoldbachRoughFifth.sievingPrimes, hP, Nat.not_prime_zero]
    have hp_power : p ≤ p^5 := by
      calc
        p = p^1 := by simp
        _ ≤ p^5 := Nat.pow_le_pow_right hp0 (by decide)
    simp only [GoldbachRoughFifth.sievingPrimes, Finset.mem_filter, Finset.mem_range, hP, hroot]
    constructor
    · rintro ⟨_, hp, hp5, hnd⟩
      have hp2 : 2 < p := by
        have hne : p ≠ 2 := fun heq => hnd (heq ▸ even_iff_two_dvd.mp he)
        have htwo := hp.two_le
        omega
      exact ⟨⟨hp2, hp5, hp⟩, hnd⟩
    · rintro ⟨⟨_, hp5, hp⟩, hnd⟩
      exact ⟨by omega, hp, hp5, hnd⟩
  have hsmall : (N.primeFactors.filter (fun p => 2 < p)).filter (fun p => p ≤ root N) =
      P.filter (fun p => p ∣ N) := by
    ext p
    simp [hP, Nat.mem_primeFactors, hN.ne', and_assoc, and_left_comm, and_comm]
  unfold GoldbachRoughFifth.sieveDensity smallCorrection
  rw [hsieve, hsmall]
  change (∏ p ∈ P.filter (fun p => ¬ p ∣ N), v p) =
    (∏ p ∈ P, v p) * (∏ p ∈ P.filter (fun p => p ∣ N), correctionFactor p)
  rw [← Finset.prod_filter_not_mul_prod_filter P (fun p => p ∣ N) v]
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  have hw : (∏ p ∈ P.filter (fun p => p ∣ N), v p * correctionFactor p) = 1 := by
    apply Finset.prod_eq_one
    intro p hp
    have hp2 := (hP.mp (Finset.mem_filter.mp hp).1).1
    have hpR : (2 : ℝ) < p := by exact_mod_cast hp2
    have h₁ : (p : ℝ) - 1 ≠ 0 := by linarith
    have h₂ : (p : ℝ) - 2 ≠ 0 := by linarith
    dsimp [v, correctionFactor]
    field_simp
    ring
  rw [hw, mul_one]

/-- Uniform prime-sieve density along the even targets. -/
theorem density_normalization :
    Tendsto (fun N : ℕ => Real.log N * GoldbachRoughFifth.sieveDensity N /
      (2 * twinConstant * divisorCorrection N))
      (atTop ⊓ 𝓟 {N : ℕ | Even N}) (𝓝 (5 * Real.exp (-Real.eulerMascheroniConstant))) := by
  let oddProduct := fun y : ℕ =>
    ∏ p ∈ (Ico 3 y).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1))
  have hodd := mertens_odd.comp tendsto_root_succ
  have hC : (2 : ℝ) * twinConstant ≠ 0 :=
    mul_ne_zero (by norm_num) twinConstant_pos.ne'
  have hprod :
      Tendsto (fun N : ℕ =>
        (Real.log N / Real.log ((root N + 1 : ℕ) : ℝ)) *
        (oddProduct (root N + 1) * Real.log ((root N + 1 : ℕ) : ℝ)) /
          (2 * twinConstant * largeCorrection N))
        atTop (𝓝 (5 * Real.exp (-Real.eulerMascheroniConstant))) := by
    have hden := (tendsto_const_nhds (x := 2 * twinConstant)).mul tendsto_largeCorrection
    have h := (log_root_ratio.mul hodd).div hden (by simpa using hC)
    have hlim : (5 : ℝ) * (2 * twinConstant * Real.exp (-Real.eulerMascheroniConstant)) /
        (2 * twinConstant * 1) = 5 * Real.exp (-Real.eulerMascheroniConstant) := by
      rw [mul_one]
      field_simp [twinConstant_pos.ne']
    rw [hlim] at h
    exact h
  refine (hprod.mono_left inf_le_left).congr' ?_
  have hEven : ∀ᶠ N : ℕ in atTop ⊓ 𝓟 {N : ℕ | Even N}, Even N :=
    (Filter.eventually_principal.mpr (fun _ h => h)).filter_mono inf_le_right
  filter_upwards [hEven, (tendsto_root.eventually_ge_atTop 2).filter_mono inf_le_left,
    (eventually_ge_atTop (1 : ℕ)).filter_mono inf_le_left] with N he hr hN
  have hN0 : 0 < N := hN
  have hlarge : 0 < largeCorrection N := by
    unfold largeCorrection
    exact Finset.prod_pos fun p hp => zero_lt_one.trans_le
      (one_le_correctionFactor (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2)
  have hrc : (1 : ℝ) < ((root N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < root N + 1)
  have hl := (Real.log_pos hrc).ne'
  rw [sieveDensity_split N hN0 he, ← correction_split N]
  have hsmall : 0 < smallCorrection N := by
    unfold smallCorrection
    exact Finset.prod_pos fun p hp => zero_lt_one.trans_le
      (one_le_correctionFactor (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2)
  change (_ / _) * (oddProduct (root N + 1) * _) / _ =
    _ * (oddProduct (root N + 1) * smallCorrection N) / _
  field_simp [hl, hsmall.ne', hlarge.ne', twinConstant_pos.ne']

end ExplicitRoughFifth

end

section

open Filter Set MeasureTheory
open scoped Topology Interval
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open MathlibNt.SieveTheory.LinearSieve
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open GoldbachRoughFifth

namespace ExactRoughFifth

noncomputable def sieveFactor (s : ℝ) : ℝ :=
  2 * Real.exp Real.eulerMascheroniConstant * Real.log (s - 1) / s

private lemma jr_constant_pos : 0 < jr1965DelayConstant := by
  unfold jr1965DelayConstant
  positivity

private noncomputable def amplitudeRatio : ℝ :=
  suzukiLowerSieveAmplitude / jr1965DelayConstant

private lemma upper_initial {s : ℝ} (h1 : 1 < s) (h3 : s ≤ 3) :
    1 + suzukiProposition118SourceTPlus s = amplitudeRatio * jr1965F s := by
  have hweighted := mul_suzukiProposition118SourceTPlus_eq_amplitude_sub
    jr1965Section13HatSourceContract h1 h3
  rw [jr1965F_eq_of_le_three h3]
  change 1 + suzukiProposition118SourceTPlus s =
    suzukiLowerSieveAmplitude / jr1965DelayConstant * (jr1965DelayConstant / s)
  have hs : s ≠ 0 := by linarith
  have hJ := jr_constant_pos.ne'
  field_simp [hs, hJ]
  nlinarith

private lemma lower_initial :
    1 - suzukiProposition118SourceTMinus 2 = amplitudeRatio * jr1965f 2 := by
  rw [suzukiProposition118SourceTMinus_at_two_eq_one jr1965Section13HatSourceContract,
    jr1965f_initial le_rfl]
  simp

/-- The source upper and lower factors obey the same delay recurrences as the
    Jurkat–Richert functions, with the initial amplitude as a scale factor. -/
private lemma source_scaled_JR (n : ℕ) :
    (∀ s : ℝ, 1 < s → s ≤ (n : ℝ) + 2 →
      1 + suzukiProposition118SourceTPlus s = amplitudeRatio * jr1965F s) ∧
    (∀ s : ℝ, 2 ≤ s → s ≤ (n : ℝ) + 2 →
      1 - suzukiProposition118SourceTMinus s = amplitudeRatio * jr1965f s) := by
  induction n with
  | zero =>
    constructor
    · intro s h1 hs
      exact upper_initial h1 (by norm_num at hs; linarith)
    · intro s h2 hs
      have : s = 2 := by norm_num at hs; linarith
      rw [this]
      exact lower_initial
  | succ n ih =>
    constructor
    · intro s h1 hs
      by_cases h3 : s ≤ 3
      · exact upper_initial h1 h3
      have h3' : 3 ≤ s := le_of_lt (lt_of_not_ge h3)
      have hcont : ContinuousOn (fun t : ℝ => jr1965f (t - 1)) (uIcc 3 s) := by
        apply continuousOn_jr1965f.comp (continuousOn_id.sub continuousOn_const)
        intro t ht
        rw [uIcc_of_le h3'] at ht
        change 0 < t - 1
        linarith [ht.1]
      have hIntegral :
          (∫ t in (3 : ℝ)..s, suzukiProposition118SourceTMinus (t - 1)) =
            (s - 3) - amplitudeRatio * (∫ t in (3 : ℝ)..s, jr1965f (t - 1)) := by
        calc
          _ = ∫ t in (3 : ℝ)..s, (1 - amplitudeRatio * jr1965f (t - 1)) := by
            apply intervalIntegral.integral_congr
            intro t ht
            rw [uIcc_of_le h3'] at ht
            have h := ih.2 (t - 1) (by linarith [ht.1])
              (by push_cast at hs; linarith [ht.2])
            linarith
          _ = _ := by
            rw [intervalIntegral.integral_sub intervalIntegrable_const
              (hcont.intervalIntegrable.const_mul _), intervalIntegral.integral_const_mul]
            simp
      have hWeighted := suzukiProposition118SourceTPlus_weighted_sub
        (x := 3) (y := s) jr1965Section13HatSourceContract le_rfl h3'
      rw [hIntegral] at hWeighted
      have hComp := jr1965F_integral_recurrence (v := 3) (u := s) (by norm_num) h3'
      have hBase := upper_initial (s := 3) (by norm_num) le_rfl
      have hCancel : s * ((1 + suzukiProposition118SourceTPlus s) -
          amplitudeRatio * jr1965F s) = 0 := by
        nlinarith [congrArg (fun x : ℝ => amplitudeRatio * x) hComp]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hCancel).resolve_left (by linarith))
    · intro s h2 hs
      have hcont : ContinuousOn (fun t : ℝ => jr1965F (t - 1)) (uIcc 2 s) := by
        apply continuousOn_jr1965F.comp (continuousOn_id.sub continuousOn_const)
        intro t ht
        rw [uIcc_of_le h2] at ht
        change 0 < t - 1
        linarith [ht.1]
      have hIntegral :
          (∫ t in (2 : ℝ)..s, suzukiProposition118SourceTPlus (t - 1)) =
            amplitudeRatio * (∫ t in (2 : ℝ)..s, jr1965F (t - 1)) - (s - 2) := by
        calc
          _ = ∫ t in (2 : ℝ)..s, (amplitudeRatio * jr1965F (t - 1) - 1) := by
            apply intervalIntegral.integral_congr_ae
            apply Filter.Eventually.of_forall
            intro t ht
            rw [uIoc_of_le h2] at ht
            have h := ih.1 (t - 1) (by linarith [ht.1])
              (by push_cast at hs; linarith [ht.2])
            linarith
          _ = _ := by
            rw [intervalIntegral.integral_sub (hcont.intervalIntegrable.const_mul _)
              intervalIntegrable_const, intervalIntegral.integral_const_mul]
            simp
      have hWeighted := suzukiProposition118SourceTMinus_weighted_sub
        (x := 2) (y := s) jr1965Section13HatSourceContract le_rfl h2
      rw [hIntegral] at hWeighted
      have hComp := jr1965f_integral_recurrence (v := 2) (u := s) le_rfl h2
      have hCancel : s * ((1 - suzukiProposition118SourceTMinus s) -
          amplitudeRatio * jr1965f s) = 0 := by
        nlinarith [lower_initial, congrArg (fun x : ℝ => amplitudeRatio * x) hComp]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hCancel).resolve_left (by linarith))

theorem suzuki_amplitude_eq :
    suzukiLowerSieveAmplitude = 2 * Real.exp Real.eulerMascheroniConstant := by
  obtain ⟨D, _, hQ⟩ :=
    suzukiProposition118SourceQ_eventually_le_mul_exp jr1965Section13HatSourceContract
  have htend : Tendsto suzukiProposition118SourceTPlus atTop (𝓝 0) := by
    have hExp : Tendsto (fun s : ℝ => D * s * Real.exp (-s)) atTop (𝓝 0) := by
      simpa only [pow_one, mul_assoc, mul_zero] using
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul D
    apply squeeze_zero' _ _ hExp
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with s hs
      exact tsum_nonneg (suzukiLayer_one_two_odd_nonneg (by linarith))
    · filter_upwards [eventually_ge_atTop (2 : ℝ), hQ] with s hs hQs
      have hm : 0 ≤ suzukiProposition118SourceTMinus s :=
        tsum_nonneg (fun k => suzukiLayer_one_two_even_nonneg hs k)
      have hle := hQs.2
      rw [suzukiProposition118SourceQ, ite_eq_right (not_lt.mpr hs)] at hle
      linarith
  have hleft : Tendsto (fun s : ℝ => 1 + suzukiProposition118SourceTPlus s)
      atTop (𝓝 1) := by simpa using htend.const_add 1
  have hright : Tendsto (fun s : ℝ => amplitudeRatio * jr1965F s)
      atTop (𝓝 amplitudeRatio) := by
    simpa [jr1965CommonLimit_eq_one] using tendsto_jr1965F_commonLimit.const_mul amplitudeRatio
  have hEq : (fun s : ℝ => amplitudeRatio * jr1965F s) =ᶠ[atTop]
      (fun s : ℝ => 1 + suzukiProposition118SourceTPlus s) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with s hs
    obtain ⟨n, hn⟩ := exists_nat_ge s
    exact ((source_scaled_JR n).1 s (by linarith) (by linarith)).symm
  have hRatio : amplitudeRatio = 1 := tendsto_nhds_unique (hright.congr' hEq) hleft
  unfold amplitudeRatio at hRatio
  exact (div_eq_one_iff_eq jr_constant_pos.ne').mp hRatio

theorem continuousLowerFactor_exact {s : ℝ} (hs2 : 2 ≤ s) (hs4 : s ≤ 4) :
    suzukiContinuousLowerFactor s = sieveFactor s := by
  unfold suzukiContinuousLowerFactor suzukiContinuousLowerTail
  rw [one_sub_suzukiProposition118SourceTMinus_eq_lowerSieveFactorFirstInterval
      jr1965Section13HatSourceContract hs2 hs4,
    suzukiLowerSieveFactorFirstInterval_eq_log hs2 hs4, suzuki_amplitude_eq]
  rfl

theorem rosser_main_eventually {s ρ : ℝ} (hs : 2 ≤ s) (hs4 : s ≤ 4) (hρ : 0 < ρ) :
    ∀ᶠ D : ℕ in atTop, ∀ (N z : ℕ) (he : Even N),
      z = ⌈(D : ℝ) ^ (1 / s)⌉₊ → 2 ≤ z →
      (∀ p ∈ (GoldbachRoughFifth.primorial N).primeFactors, p < z) →
      (sieveFactor s - ρ) * sieveDensity N ≤
        (centralSieve N he).mainSum (lowerRosserWeight (GoldbachRoughFifth.primorial N) D) := by
  obtain ⟨K, hK, hlocal⟩ := short_interval_product_input
  have hsrc : SuzukiClaim145SourceParameters (16 : ℝ) (1 / 2 : ℝ) (7 : ℝ) := by
    constructor <;> norm_num
  obtain ⟨C₁, _, h⟩ :=
    exists_lowerRosserDensity_continuousLowerFactor_of_suzuki_literal_allDepth_uniform_in_S_of_source
      jr1965Section13HatLayers jr1965Section13HatSourceContract hsrc
  obtain ⟨_, _, C, _, _, hC, h⟩ := h C₁ le_rfl
  obtain ⟨Dσ, _, hσ⟩ := exists_sourceSigma_fixed_lower_threshold 16 s (by norm_num)
  have hσnat := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop Dσ)
  have hEnat := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_all_depth_suzuki_error_half jr1965Section13HatLayers
      (C := C) (K := K) (s := s)
      jr1965Section13HatSourceContract.toSection13HatContract (by linarith) (by linarith) ρ hρ)
  filter_upwards [eventually_ge_atTop (2 : ℕ), hσnat, hEnat] with D hD hDσ hDE
  intro N z he hz htwo hcut
  subst z
  obtain ⟨hprod, htab⟩ := local_sieve_table N he D _ hcut
  rw [htab, ← hprod, ← continuousLowerFactor_exact hs hs4, mul_comm]
  have hMain := h (centralSieve N he) K hK (hlocal N he) D hD s hs
    (hσ (D : ℝ) hDσ) htwo
  refine le_trans ?_ hMain
  apply mul_le_mul_of_nonneg_left _ (suzukiVProduct_pos _ _).le
  exact sub_le_sub_left (hDE _).2.le _


end ExactRoughFifth

end

section

namespace GoldbachRoughFifth

open Finset Filter OAI.LargePrimeGaps

-- The endpoint and prime-power arguments follow RoughFifthMass, with variable exponents.
theorem explicit_bvPrimePower_cost (σ A ε : ℝ) (hσ : σ < 1/2) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ D : ℕ, (D : ℝ) ≤ (N : ℝ)^σ →
      (D : ℝ) * (Chebyshev.psi N - Chebyshev.theta N) ≤ ε * N / (Real.log N)^A := by
  have hg := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((isLittleO_log_rpow_rpow_atTop (A + 1) (sub_pos.mpr hσ)).bound
      (show 0 < ε / 2 by positivity))
  filter_upwards [hg, eventually_ge_atTop 2] with N hN htwo
  intro D hD
  have hpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hgt : 1 < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlog := Real.log_pos hgt
  have hLA := Real.rpow_pos_of_pos hlog A
  change ‖Real.log (N : ℝ) ^ (A+1)‖ ≤ ε/2 * ‖(N : ℝ) ^ (1/2 - σ : ℝ)‖ at hN
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hlog _),
    abs_of_pos (Real.rpow_pos_of_pos hpos _)] at hN
  apply (le_div_iff₀ hLA).mpr
  have h20 : σ + 1/2 + (1/2 - σ) = 1 := by ring
  calc
    _ ≤ ((N : ℝ)^σ) * (2 * Real.sqrt N * Real.log N) * (Real.log N)^A := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul hD (Chebyshev.psi_sub_theta_le hgt.le)
        (sub_nonneg.mpr (Chebyshev.theta_le_psi _)) (Real.rpow_nonneg hpos.le _)) hLA.le
    _ = (2 * ((N : ℝ)^σ * (N : ℝ)^(1/2 : ℝ))) * (Real.log N)^(A+1) := by
      rw [Real.rpow_add hlog, Real.rpow_one, ← Real.sqrt_eq_rpow]
      ring
    _ ≤ (2 * ((N : ℝ)^σ * (N : ℝ)^(1/2 : ℝ))) * ((ε/2)*(N : ℝ)^(1/2 - σ : ℝ)) := by
      gcongr
    _ = ε * (((N : ℝ)^σ * (N : ℝ)^(1/2 : ℝ)) * (N : ℝ)^(1/2 - σ : ℝ)) := by ring
    _ = ε * N := by rw [← Real.rpow_add hpos, ← Real.rpow_add hpos, h20, Real.rpow_one]


private theorem explicit_bv_cutoff_eventually {σ τ : ℝ} (hσ : 0 ≤ σ) (hστ : σ < τ) :
    ∀ᶠ x : ℕ in atTop, ∀ N : ℕ, N ≤ 4*x →
      (N : ℝ)^σ ≤ (x : ℝ)^τ := by
  have h := ((tendsto_rpow_atTop (sub_pos.mpr hστ)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop ((4 : ℝ)^σ)
  filter_upwards [h, eventually_ge_atTop 1] with x hx hx1
  intro N hN
  have hxpos : 0 < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  change (4 : ℝ)^σ ≤ (x : ℝ)^(τ - σ) at hx
  calc
    (N : ℝ)^σ ≤ (4*(x : ℝ))^σ :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hN) hσ
    _ = (4 : ℝ)^σ * (x : ℝ)^σ := Real.mul_rpow (by norm_num) hxpos.le
    _ ≤ (x : ℝ)^(τ - σ) * (x : ℝ)^σ := by gcongr
    _ = (x : ℝ)^τ := by rw [← Real.rpow_add hxpos]; congr 1; ring

private theorem explicit_bv_log_compare {x N : ℕ} (hx : 4 ≤ x) (hN : N ≤ 4*x) (hNgt : 1 < N)
    (A : ℝ) (hA : 0 < A) :
    (Real.log (x : ℝ))^(-A) ≤ 2^A * (Real.log N)^(-A) := by
  have hx4 : 4 ≤ (x : ℝ) := by exact_mod_cast hx
  have hNx : (N : ℝ) ≤ 4*(x : ℝ) := by exact_mod_cast hN
  have hNpos : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hxpos : (1 : ℝ) < x := by linarith
  have hlogx := Real.log_pos hxpos
  have hlogN := Real.log_pos hNpos
  have hlogs : Real.log (N : ℝ) ≤ 2*Real.log x := by
    have : (N : ℝ) ≤ (x : ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx4) (by linarith : (0:ℝ) ≤ x)]
    exact (Real.log_le_log (by positivity) this).trans_eq (by rw [Real.log_pow]; norm_num)
  rw [Real.rpow_neg hlogx.le, Real.rpow_neg hlogN.le, ← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hlogN _)).mpr
  rw [inv_mul_eq_div, div_le_iff₀ (Real.rpow_pos_of_pos hlogx A)]
  exact (Real.rpow_le_rpow hlogN.le hlogs hA.le).trans_eq (Real.mul_rpow (by norm_num) hlogx.le)

private theorem explicit_bv_prefix_bound {τ : ℝ} {x N D P : ℕ} (hcop : N.Coprime P)
    (hD : (D : ℝ) ≤ (x : ℝ)^τ) :
    (∑ d ∈ (Icc 1 D).filter (fun d => d ∣ P),
      |bvAPMass ArithmeticFunction.vonMangoldt 0 x d N - ((x : ℝ)/d.totient)|) ≤
    ∑ d ∈ Icc 1 ⌊(x : ℝ)^τ⌋₊, (endpointError x d : ℝ) := by
  let G := (Icc 1 D).filter (fun d => d ∣ P)
  calc
    _ ≤ ∑ d ∈ G, (endpointError x d : ℝ) := by
      apply sum_le_sum
      intro d hd
      obtain ⟨hi, hdP⟩ := mem_filter.mp hd
      have hdpos : 0 < d := (mem_Icc.mp hi).1
      have hmod : (Nat.mod N d).Coprime d := by
        have hc := hcop.coprime_dvd_right hdP
        unfold Nat.Coprime at *
        exact (Nat.gcd_rec d N).symm.trans ((Nat.gcd_comm d N).trans hc)
      exact endpointClassError_le x (Nat.mod_lt N hdpos) hmod
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact (filter_subset _ _).trans (Icc_subset_Icc_right ((Nat.le_floor_iff (by positivity)).mpr hD))
      · exact fun d _ _ => (endpointError x d).coe_nonneg

theorem explicit_central_prime_distribution (σ : ℝ) (hσ₀ : 0 ≤ σ) (hσ : σ < 1/2) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ D P : ℕ,
      (D : ℝ) ≤ (N : ℝ)^σ → N.Coprime P →
      let u := (2*N-1)/3
      let l := N/3
      (∑ d ∈ (Icc 1 D).filter (fun d => d ∣ P),
        |bvAPMass bvPrimeWeight l u d N - ((u : ℝ) - l)/d.totient|) ≤
          C*N/(Real.log N)^A := by
  let τ := (σ + 1/2) / 2
  have hστ : σ < τ := by dsimp [τ]; linarith
  have hτ : τ < 1/2 := by dsimp [τ]; linarith
  obtain ⟨M, hM, hBV⟩ := roughFifthBVSubHalf τ A hτ hA
  have hev := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hBV
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hev.and (explicit_bv_cutoff_eventually hσ₀ hστ))
  refine ⟨2*M*2^A + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (3*T + 20), explicit_bvPrimePower_cost σ A 1 hσ zero_lt_one]
    with N hNL hcost
  intro D P hD hcop
  dsimp only
  let l := N/3
  let u := (2*N-1)/3
  let G := (Icc 1 D).filter (fun d => d ∣ P)
  let b := fun (x d : ℕ) => |bvAPMass ArithmeticFunction.vonMangoldt 0 x d N - (x:ℝ)/d.totient|
  have hlu : l ≤ u := by dsimp [l, u]; omega
  have huN : u ≤ N := by dsimp [u]; omega
  have hNpos : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hlNp := Real.log_pos hNpos
  have hend (x : ℕ) (hTx : T ≤ x) (h4x : 4 ≤ x) (hNx : N ≤ 4*x) (hxN : x ≤ N) :
      (∑ d ∈ G, b x d) ≤ M*(N:ℝ)*(2^A * (Real.log N)^(-A)) := by
    obtain ⟨hb, hc⟩ := hT x hTx
    apply (explicit_bv_prefix_bound hcop (hD.trans (hc N hNx))).trans
    apply hb.trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast hxN) hM.le)
      (explicit_bv_log_compare h4x hNx (by omega) A hA) (Real.rpow_nonneg
        (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x))) _) (by positivity)
  have hl := hend l (by dsimp [l]; omega) (by dsimp [l]; omega)
    (by dsimp [l]; omega) (hlu.trans huN)
  have hu := hend u (by dsimp [u]; omega) (by dsimp [u]; omega)
    (by dsimp [u]; omega) huN
  have hpp : ((G.card : ℝ) * (Chebyshev.psi N - Chebyshev.theta N)) ≤
      (1:ℝ)*N/(Real.log N)^A := by
    apply le_trans _ (hcost D hD)
    apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (Chebyshev.theta_le_psi _))
    exact_mod_cast ((card_le_card (filter_subset _ _)).trans_eq
      (by simp [Nat.card_Icc] : (Icc 1 D).card = D) : G.card ≤ D)
  have hs := sum_le_sum (s := G) (fun d _ => bvAPMass_prime_error_from_prefix hlu huN d N
    (fun x => (x : ℝ)/d.totient))
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← sub_div] at hs
  change (∑ d ∈ G, |bvAPMass bvPrimeWeight l u d N - ((u:ℝ)-l)/d.totient|) ≤ _
  refine hs.trans ((add_le_add (add_le_add hu hl) hpp).trans_eq ?_)
  rw [Real.rpow_neg hlNp.le]
  ring

theorem explicit_centralSieve_siftedSum_le_count (N : ℕ) (hN : 6 ≤ N) (he : Even N) :
    (centralSieve N he).siftedSum ≤ ((hits N).card : ℝ) * Real.log N := by
  rw [centralSieve_siftedSum N hN he]
  calc
    _ ≤ ∑ _p ∈ hits N, Real.log N := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hr, hprime, _⟩ := mem_filter.mp hp
      exact Real.log_le_log (by exact_mod_cast hprime.pos)
        (by exact_mod_cast (mem_range.mp hr).le)
    _ = _ := by simp


end GoldbachRoughFifth

end

section

open Filter Finset GoldbachRoughFifth
open scoped Topology
open MathlibNt.SieveTheory.LinearSieve

namespace ExplicitRoughFifth

theorem cutoff_support (N : ℕ) :
    ∀ p ∈ (GoldbachRoughFifth.primorial N).primeFactors, p < cutoff N := by
  intro p hp
  rw [primorial_factors] at hp
  exact pow_five_le_iff_lt_cutoff.mp (mem_filter.mp hp).2.2.1

theorem eventually_support_lt_level {s : ℝ} (hs : 1 ≤ s) :
    ∀ᶠ N : ℕ in atTop, ∀ p ∈ (GoldbachRoughFifth.primorial N).primeFactors, p < levelFor s N := by
  filter_upwards [cutoff_tendsto.eventually_ge_atTop 1] with N hN p hp
  have hq : (1 : ℝ) ≤ cutoff N := by exact_mod_cast hN
  have hle : cutoff N ≤ levelFor s N :=
    (Nat.le_floor_iff (by positivity)).2 (by
      simpa using Real.rpow_le_rpow_of_exponent_le hq hs)
  exact (cutoff_support N p hp).trans_le hle

theorem exp_cancel_sieveFactor (s : ℝ) :
    ExactRoughFifth.sieveFactor s * (1/3 : ℝ) * (5 * Real.exp (-Real.eulerMascheroniConstant)) =
      explicitConstant s := by
  unfold ExactRoughFifth.sieveFactor explicitConstant
  have h : Real.exp Real.eulerMascheroniConstant * Real.exp (-Real.eulerMascheroniConstant) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    _ = Real.exp Real.eulerMascheroniConstant * Real.exp (-Real.eulerMascheroniConstant) *
          (10 / (3*s) * Real.log (s - 1)) := by ring
    _ = _ := by rw [h, one_mul]

noncomputable def model (N : ℕ) : ℝ :=
  2 * twinConstant * divisorCorrection N * N / (Real.log N)^2

theorem count_lower (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N →
      ((4/3 : ℝ) * Real.log (3/2) - ε) * model N ≤ ((hits N).card : ℝ) := by
  obtain ⟨s, hs, hs5, hnear⟩ := exists_parameter (ε/2) (by positivity)
  let σ : ℝ := (s/5 + 1/2) / 2
  have hσ : σ < 1/2 := by dsimp [σ]; linarith
  have hsσ : s/5 < σ := by dsimp [σ]; linarith
  let e := Real.exp (-Real.eulerMascheroniConstant)
  have hepos : 0 < e := Real.exp_pos _
  let ρ := (ε/2) / ((1/3 : ℝ) * (5*e))
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  let k := ExactRoughFifth.sieveFactor s - ρ
  have hk : k * (1/3 : ℝ) * (5*e) = explicitConstant s - ε/2 := by
    have hden : (1/3 : ℝ) * (5*e) ≠ 0 := by positivity
    dsimp only [k]
    calc
      _ = ExactRoughFifth.sieveFactor s * (1/3 : ℝ) * (5*e) -
          ρ * ((1/3 : ℝ) * (5*e)) := by ring
      _ = _ := by rw [exp_cancel_sieveFactor, show ρ * _ = ε/2 from div_mul_cancel₀ _ hden]
  obtain ⟨E, hE, hdist⟩ :=
    explicit_central_prime_distribution σ (by dsimp [σ]; linarith) hσ 2 (by norm_num)
  let lower := fun N : ℕ => k * (centralLength N / N) *
    (Real.log N * sieveDensity N / (2 * twinConstant * divisorCorrection N))
  let error := fun N : ℕ => (E / (2*twinConstant)) / Real.log N
  let F : Filter ℕ := atTop ⊓ 𝓟 {N : ℕ | Even N}
  have hlower : Tendsto lower F (𝓝 (explicitConstant s - ε/2)) := by
    rw [← hk]
    exact ((centralLength_ratio.mono_left inf_le_left).const_mul k).mul density_normalization
  have herr : Tendsto error F (𝓝 0) := by
    simpa only [error, div_eq_mul_inv, mul_zero, Function.comp_def] using (tendsto_inv_atTop_zero.const_mul (E / (2*twinConstant))).comp
      ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).mono_left inf_le_left)
  have hfinal : ∀ᶠ N : ℕ in atTop, Even N →
      (4/3 : ℝ) * Real.log (3/2) - ε < lower N - error N := by
    change ∀ᶠ N : ℕ in atTop, N ∈ ({n : ℕ | Even n} : Set ℕ) →
      (4/3 : ℝ) * Real.log (3/2) - ε < lower N - error N
    refine (eventually_inf_principal (s := {n : ℕ | Even n})).mp ?_
    have h := hlower.sub herr
    rw [sub_zero] at h
    exact h.eventually_const_lt (by linarith only [hnear])
  have hros := (levelFor_tendsto (show 0 < s by linarith)).eventually
    (ExactRoughFifth.rosser_main_eventually hs.le (by linarith) hρ)
  filter_upwards [hfinal, hros, hdist, eventually_level_le (show 0 ≤ s by linarith) hsσ,
    cutoff_tendsto.eventually_ge_atTop 2, eventually_support_lt_level (show 1 ≤ s by linarith),
    eventually_ge_atTop 6] with N hf hr hd hlevel hcut hsupport hN he
  let Y := levelFor s N
  have hmain := hr N (cutoff N) he (ceil_level N (by linarith)).symm hcut (cutoff_support N)
  have hsieve := finite_lower_for_central N hN he Y hsupport hmain
  have hsum := hd Y (GoldbachRoughFifth.primorial N) hlevel (primorial_coprime N).symm
  rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast] at hsum
  have hsum' : (∑ d ∈ (Icc 1 Y).filter (fun d => d ∣ GoldbachRoughFifth.primorial N),
        |(centralSieve N he).rem d|) ≤ E * N / (Real.log N)^2 := by
    simpa only [centralSieve_rem_bv hN he] using hsum
  have hweighted := (sub_le_sub_left hsum' _).trans
    (hsieve.trans (explicit_centralSieve_siftedSum_le_count N hN he))
  change k * centralLength N * sieveDensity N -
    E * N / (Real.log N)^2 ≤ ((hits N).card : ℝ) * Real.log N at hweighted
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hl : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hC : 0 < twinConstant := twinConstant_pos
  have hD := one_le_divisorCorrection N
  have hDpos : 0 < divisorCorrection N := by linarith
  let M := model N * Real.log N
  have hm : M = 2 * twinConstant * divisorCorrection N * N / Real.log N := by
    dsimp [M, model]
    field_simp [hl.ne', hn.ne', hC.ne', hDpos.ne']
  have hmpos : 0 < M := by rw [hm]; positivity
  have hmL : M * lower N = k * centralLength N * sieveDensity N := by
    rw [hm]
    dsimp [lower]
    field_simp [hl.ne', hn.ne', hC.ne', hDpos.ne']
  have hmE : E * N / (Real.log N)^2 ≤ M * error N := by
    rw [hm]
    have hnonneg : 0 ≤ E * N / (Real.log N)^2 := by positivity
    calc
      _ ≤ (E * N / (Real.log N)^2) * divisorCorrection N := le_mul_of_one_le_right hnonneg hD
      _ = _ := by dsimp [error]; field_simp [hl.ne', hC.ne']
  apply (le_of_mul_le_mul_right ?_ hl)
  calc
    _ = M * ((4/3 : ℝ) * Real.log (3/2) - ε) := by dsimp [M]; ring
    _ ≤ M * (lower N - error N) := mul_le_mul_of_nonneg_left (hf he).le hmpos.le
    _ ≤ k * centralLength N * sieveDensity N - E * N / (Real.log N)^2 := by
      rw [mul_sub, hmL]
      exact sub_le_sub_left hmE _
    _ ≤ _ := hweighted

end ExplicitRoughFifth

end

section

open Filter

theorem Conjectures.Goldbach.BlueRoughFifthExplicitMass : (
by
  classical
  exact
    let D := fun N : ℕ => ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2)
    let H := fun N : ℕ => 2*(∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1)*D N*N/(Real.log N)^2
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
    let C := (Finset.range N).filter (fun p => p.Prime ∧ N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p ∧ N < (N-p).minFac^5)
    ((4/3:ℝ)*Real.log (3/2)-ε)*H N ≤ (C.card:ℝ)

) := by
  classical
  intro D H ε hε
  have h := (ExplicitRoughFifth.count_lower ε hε).and (eventually_ge_atTop (4 : ℕ))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp h
  refine ⟨max N₀ 4, le_max_right _ _, ?_⟩
  intro N hN he
  exact (hN₀ N (le_max_left _ _ |>.trans hN)).1 he

end
