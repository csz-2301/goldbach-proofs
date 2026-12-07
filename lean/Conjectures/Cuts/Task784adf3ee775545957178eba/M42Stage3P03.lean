import Mathlib
import Main
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae
import Conjectures.Cuts.Taskc98e29c7c40440bfed306184
import Conjectures.Cuts.Task784adf3ee775545957178eba.M41Stage3P02

noncomputable section

namespace T784G4.Stage3
open Finset MeasureTheory intervalIntegral ArithmeticFunction
open T784G4.Const T784G4.Spec
open scoped Interval ArithmeticFunction.zeta ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt
lemma step_from_normal_tile
    {ctx : Ctx} (hctx : ctx = mkCtx)
    {wcB : ℕ} (hwcB : wcB = Spec.wheelCount wheel (B : ℝ))
    (hjMaxB : (T784G4.Stage1.expBracket56 jMax).2 < (DMax + 1) * B * Q56)
    {b off remSteps rem K : ℕ} {st : WalkState} {mob1 : WheelLarge30.MobState}
    (hrem : blkRemValid b off remSteps rem) (hK1 : 1 ≤ K) (hKrem : K ≤ remSteps) (hKmax : K ≤ tileMaxK)
    (hst : st.Ok) (hr_eq : st.r = streamBlk * b + off)
    (hmob1 : mob1.Valid WheelLarge30.roughMu ∧ 1 ≤ mob1.D ∧
      mob1.D ≤ ⌊Real.exp (((gridU st.r - L : ℕ) : ℝ) / (M : ℝ))⌋₊ / B)
    (hhi : (T784G4.Stage1.expBracket56 (gridU st.r + K - 1)).2 <
      WheelLarge30.nextNonZeroMuLoop WheelLarge30.roughMu (DMax + 1) (mob1.D + 1) * B * Q56)
    (hokT : (tileCheck ctx K
      (tileAffineUpper wcB ctx.logBLo56 ctx.M2 ctx.M4 (gridU st.r) K
        (bracketInts (gridU st.r)).1 (bracketInts (gridU st.r)).2
        mob1.H_lo mob1.H_hi mob1.M_int mob1.L_hi mob1.A_int mob1.AL_lo).1
      (tileAffineUpper wcB ctx.logBLo56 ctx.M2 ctx.M4 (gridU st.r) K
        (bracketInts (gridU st.r)).1 (bracketInts (gridU st.r)).2
        mob1.H_lo mob1.H_hi mob1.M_int mob1.L_hi mob1.A_int mob1.AL_lo).2
      st.net (rem &&& ctx.mask60_1024)).1 = true) :
    let sumK := (tileCheck ctx K
      (tileAffineUpper wcB ctx.logBLo56 ctx.M2 ctx.M4 (gridU st.r) K
        (bracketInts (gridU st.r)).1 (bracketInts (gridU st.r)).2
        mob1.H_lo mob1.H_hi mob1.M_int mob1.L_hi mob1.A_int mob1.AL_lo).1
      (tileAffineUpper wcB ctx.logBLo56 ctx.M2 ctx.M4 (gridU st.r) K
        (bracketInts (gridU st.r)).1 (bracketInts (gridU st.r)).2
        mob1.H_lo mob1.H_hi mob1.M_int mob1.L_hi mob1.A_int mob1.AL_lo).2
      st.net (rem &&& ctx.mask60_1024)).2
    let st' : WalkState := ⟨st.r + K, st.net + Int.ofNat sumK - Int.ofNat (K * deltaBias), mob1⟩
    1 ≤ K ∧ K ≤ remSteps ∧ st'.Ok ∧ st'.r = st.r + K ∧
    (∀ u < K, (1 - 2964e-9 : ℝ) * (g (st.r + u + 1) : ℝ) -
      0.83 * Real.sqrt (g (st.r + u) : ℝ) ≤ Chebyshev.psi (g (st.r + u) : ℝ)) := by
  have hQ56 : (0 : ℝ) < (Q56 : ℝ) := by unfold Q56; positivity
  have hM : (0 : ℝ) < (M : ℝ) := by unfold M; positivity
  have hB : 0 < B := by unfold B; positivity
  have hjMin : jMin ≤ gridU st.r := by dsimp [gridU, gStep]; omega
  have hr_next : st.r + K ≤ nGrid := by rcases hrem with ⟨_, hgrid, _⟩; omega
  have hjMax_K : gridU st.r + (K - 1) ≤ jMax := by
    have h1 : st.r + K ≤ nGrid := hr_next
    dsimp only [gridU, gStep, nGrid, jMin, jMax] at h1 ⊢; omega
  have hj_anc : gridU st.r / R < nAnchors := by
    have h1 : gridU st.r + (K - 1) ≤ jMax := hjMax_K
    dsimp only [gridU, gStep, R, nAnchors, jMin, jMax] at h1 ⊢; omega
  have hbr0 := bracketInts_spec hj_anc
  have hnode_lt : node (gridU st.r + (K - 1)) / B <
      WheelLarge30.nextNonZeroMuLoop WheelLarge30.roughMu (DMax + 1) (mob1.D + 1) := by
    have hj_ancK : (gridU st.r + (K - 1)) / R < nAnchors := by
      have h1 : gridU st.r + (K - 1) ≤ jMax := hjMax_K
      dsimp only [R, nAnchors, jMin, jMax] at h1 ⊢; omega
    have hbrK := T784G4.Stage1.expBracket56_spec hj_ancK
    have h_eq : gridU st.r + K - 1 = gridU st.r + (K - 1) := by omega
    rw [h_eq] at hhi
    have hnode_le : (node (gridU st.r + (K - 1)) : ℝ) <
        ((WheelLarge30.nextNonZeroMuLoop WheelLarge30.roughMu (DMax + 1) (mob1.D + 1) * B : ℕ) : ℝ) := by
      have h1 := (Nat.floor_le (Real.exp_pos _).le).trans hbrK.2
      have h2 : ((T784G4.Stage1.expBracket56 (gridU st.r + (K - 1))).2 : ℝ) <
          ((WheelLarge30.nextNonZeroMuLoop WheelLarge30.roughMu (DMax + 1) (mob1.D + 1) * B * Q56 : ℕ) : ℝ) := by
        exact_mod_cast hhi
      have h3 : ((T784G4.Stage1.expBracket56 (gridU st.r + (K - 1))).2 : ℝ) / (Q56 : ℝ) <
          ((WheelLarge30.nextNonZeroMuLoop WheelLarge30.roughMu (DMax + 1) (mob1.D + 1) * B : ℕ) : ℝ) := by
        rw [div_lt_iff₀ hQ56]; push_cast at h2 ⊢; linarith
      exact h1.trans_lt h3
    have hnat : node (gridU st.r + (K - 1)) <
        WheelLarge30.nextNonZeroMuLoop WheelLarge30.roughMu (DMax + 1) (mob1.D + 1) * B := by
      exact_mod_cast hnode_le
    exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hz_hi : ∀ d, mob1.D < d → d ≤ node (gridU st.r + (K - 1)) / B → WheelLarge30.roughMu d = 0 := by
    intro d hd1 hd2
    exact (WheelLarge30.nextNonZeroMuLoop_spec WheelLarge30.roughMu (DMax + 1) (mob1.D + 1)).2 d
      hd1 (hd2.trans_lt hnode_lt)
  have hjMax_b := jmax_bounds_of_bracket hjMaxB hjMax_K
  have hlogB : (ctx.logBLo56 : ℝ) ≤ (Q56 : ℝ) * Real.log (B : ℝ) := by
    subst hctx; change ((30 * WheelLarge30.log2Lo56 : ℕ) : ℝ) ≤ _
    have hb := WheelLarge30.logB_bounds56.1; rw [wl_Q56_eq, wl_B_eq] at hb; push_cast at hb ⊢; exact hb
  have hM2 : ctx.M2 = M ^ 2 := by subst hctx; rfl
  have hM4 : ctx.M4 = ctx.M2 ^ 2 := by subst hctx; rfl
  have haff := tileAffineUpper_spec hK1 hKmax hjMin hjMax_K hbr0.1 hbr0.2 hmob1.1 hmob1.2.1
    hmob1.2.2 hz_hi hjMax_b.1 hwcB hlogB hM2 hM4
  have hslice := blkRemValid_mask1024 hrem hKrem
  have hmask_rw : rem &&& ctx.mask60_1024 = rem &&& mkCtx.mask60_1024 := by subst hctx; rfl
  rw [hmask_rw] at hokT
  have htile := tileCheck_sound ctx hctx K _ _ st.net _ hslice.1 (rem &&& mkCtx.mask60_1024) hslice.2.1 hokT
  have hsum_congr : ∑ v ∈ Finset.range K, (fun u =>
      if u < streamBlk - off then
        (if streamBlk * b + off + u < nGrid then
          T784G4.Stage2.powerData.deltaAt (streamBlk * b + off + u) else deltaBias)
      else 0) v =
      ∑ v ∈ Finset.range K, T784G4.Stage2.powerData.deltaAt (st.r + v) := by
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [hr_eq]; exact hslice.2.2 v (Finset.mem_range.mp hv)
  let ab := tileAffineUpper wcB ctx.logBLo56 ctx.M2 ctx.M4 (gridU st.r) K
    (bracketInts (gridU st.r)).1 (bracketInts (gridU st.r)).2
    mob1.H_lo mob1.H_hi mob1.M_int mob1.L_hi mob1.A_int mob1.AL_lo
  have hst_ok : (⟨st.r + K, st.net + Int.ofNat (tileCheck ctx K ab.1 ab.2 st.net (rem &&& ctx.mask60_1024)).2 -
      Int.ofNat (K * deltaBias), mob1⟩ : WalkState).Ok := by
    refine ⟨hr_next, ?_, hmob1.1, hmob1.2.1, ?_⟩
    · dsimp only
      rw [hmask_rw, htile.2.2.1, hsum_congr, hst.2.1, T784G4.Stage2.PowerData.shortAt_telescope]
      simp only [Int.ofNat_eq_natCast]
    · refine hmob1.2.2.trans (Nat.div_le_div_right (Nat.floor_mono (Real.exp_le_exp.mpr ?_)))
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast (by dsimp [gridU, gStep]; omega : gridU st.r - L ≤ gridU (st.r + K) - L)) hM.le
  refine ⟨hK1, hKrem, hst_ok, rfl, ?_⟩
  intro u hu
  have hu_grid : st.r + u ≤ nGrid := by omega
  have hU_eq : g (st.r + u) = node (gridU st.r + u) := by dsimp [g, gridU, gStep]; congr 1; omega
  have hU1_eq : g (st.r + u + 1) = node (gridU st.r + u + 1) := by dsimp [g, gridU, gStep]; congr 1; omega
  have hshort_le := T784G4.Stage2.powerData_valid.2.2.2 (st.r + u) hu_grid
  have hshort_eq : T784G4.Stage2.powerData.shortAt (st.r + u) =
      st.net + ((∑ v ∈ Finset.range u, T784G4.Stage2.powerData.deltaAt (st.r + v) : ℕ) : ℤ) -
        ((u * deltaBias : ℕ) : ℤ) := by
    rw [hst.2.1, T784G4.Stage2.PowerData.shortAt_telescope]
  have hsum_u : ∑ v ∈ Finset.range u, (fun u =>
      if u < streamBlk - off then
        (if streamBlk * b + off + u < nGrid then
          T784G4.Stage2.powerData.deltaAt (streamBlk * b + off + u) else deltaBias)
      else 0) v =
      ∑ v ∈ Finset.range u, T784G4.Stage2.powerData.deltaAt (st.r + v) := by
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [hr_eq]; exact hslice.2.2 v (lt_trans (Finset.mem_range.mp hv) hu)
  have htile_u := htile.2.2.2 u hu
  rw [hsum_u, ← hshort_eq] at htile_u
  have hscale_pos : (0 : ℝ) < (commonScale : ℝ) * (M : ℝ) := by unfold commonScale M; positivity
  have hdiv_short : (((tileAffineUpper wcB ctx.logBLo56 ctx.M2 ctx.M4 (gridU st.r) K
      (bracketInts (gridU st.r)).1 (bracketInts (gridU st.r)).2
      mob1.H_lo mob1.H_hi mob1.M_int mob1.L_hi mob1.A_int mob1.AL_lo).1 +
      (tileAffineUpper wcB ctx.logBLo56 ctx.M2 ctx.M4 (gridU st.r) K
        (bracketInts (gridU st.r)).1 (bracketInts (gridU st.r)).2
        mob1.H_lo mob1.H_hi mob1.M_int mob1.L_hi mob1.A_int mob1.AL_lo).2 * (u : ℤ) : ℤ) : ℝ) /
      ((commonScale : ℝ) * (M : ℝ)) ≤ shortRampSum (gridU (st.r + u)) :=
    ((div_le_div_of_nonneg_right htile_u hscale_pos.le).trans hshort_le)
  have hdiv_aff := (le_div_iff₀' hscale_pos).mpr (haff u hu)
  have h41_u : node (gridU st.r + u) < 41 ^ 9 :=
    (jmax_bounds_of_bracket hjMaxB (by omega : gridU st.r + u ≤ jMax)).2
  have hpsi_u := psi_ge_shortRamp_add_largeRamp (gridU st.r + u) h41_u
  rw [hU_eq, hU1_eq]
  have hgu : gridU (st.r + u) = gridU st.r + u := by dsimp [gridU, gStep]; omega
  rw [hgu] at hdiv_short
  linarith

lemma step_from_cross_tile
    {ctx : Ctx} (hctx : ctx = mkCtx)
    {wcB : ℕ} (hwcB : wcB = Spec.wheelCount wheel (B : ℝ))
    (hjMaxB : (T784G4.Stage1.expBracket56 jMax).2 < (DMax + 1) * B * Q56)
    {b off remSteps rem : ℕ} {st : WalkState} {mob1 : WheelLarge30.MobState}
    (hrem : blkRemValid b off remSteps rem) (hrem_pos : 1 ≤ remSteps)
    (hst : st.Ok) (hr_eq : st.r = streamBlk * b + off)
    (hjMin : jMin ≤ gridU st.r) (hjMax : gridU st.r ≤ jMax)
    (hmob1 : WheelLarge30.MobState.Valid WheelLarge30.roughMu mob1 ∧ 1 ≤ mob1.D ∧
      mob1.D ≤ ⌊Real.exp (((gridU st.r - L : ℕ) : ℝ) / (M : ℝ))⌋₊ / B)
    (hd_max : WheelLarge30.nextNonZeroMuLoop WheelLarge30.roughMu (DMax + 1) (mob1.D + 1) ≤ DMax)
    (hhi2 : (T784G4.Stage1.expBracket56 (gridU st.r)).2 <
      WheelLarge30.nextNonZeroMuLoop WheelLarge30.roughMu (DMax + 1)
        (WheelLarge30.nextNonZeroMuLoop WheelLarge30.roughMu (DMax + 1) (mob1.D + 1) + 1) * B * Q56)
    (hmu_nz : WheelLarge30.roughMu
      (WheelLarge30.nextNonZeroMuLoop WheelLarge30.roughMu (DMax + 1) (mob1.D + 1)) = 1 ∨
      WheelLarge30.roughMu
        (WheelLarge30.nextNonZeroMuLoop WheelLarge30.roughMu (DMax + 1) (mob1.D + 1)) = -1)
    (hQ56_logB : Q56 ≤ ctx.logBLo56)
    (hnet_le : (tileAffineUpper wcB ctx.logBLo56 ctx.M2 ctx.M4 (gridU st.r) 1
        (bracketInts (gridU st.r)).1 (bracketInts (gridU st.r)).2
        mob1.H_lo mob1.H_hi mob1.M_int mob1.L_hi mob1.A_int mob1.AL_lo).1 +
      Int.ofNat (crossPenUpper wcB ctx.logBLo56 ctx.logBHi56 (gridU st.r)
        (bracketInts (gridU st.r)).2
        (WheelLarge30.nextNonZeroMuLoop WheelLarge30.roughMu (DMax + 1) (mob1.D + 1))
        (WheelLarge30.logNatBounds56
          (WheelLarge30.nextNonZeroMuLoop WheelLarge30.roughMu (DMax + 1) (mob1.D + 1))).1
        (WheelLarge30.logNatBounds56
          (WheelLarge30.nextNonZeroMuLoop WheelLarge30.roughMu (DMax + 1) (mob1.D + 1))).2) ≤ st.net) :
    let st' : WalkState := ⟨st.r + 1, st.net + Int.ofNat (rem &&& ((1 <<< 60) - 1)) - Int.ofNat deltaBias, mob1⟩
    1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ remSteps ∧ st'.Ok ∧ st'.r = st.r + 1 ∧
    blkRemValid b (off + 1) (remSteps - 1) (rem >>> 60) ∧
    (∀ u < 1, (1 - 2964e-9 : ℝ) * (g (st.r + u + 1) : ℝ) -
      0.83 * Real.sqrt (g (st.r + u) : ℝ) ≤ Chebyshev.psi (g (st.r + u) : ℝ)) := by
  have hQ56 : (0 : ℝ) < (Q56 : ℝ) := by unfold Q56; positivity
  have hM : (0 : ℝ) < (M : ℝ) := by unfold M; positivity
  let dNext := WheelLarge30.nextNonZeroMuLoop WheelLarge30.roughMu (DMax + 1) (mob1.D + 1)
  have hd_gt : mob1.D < dNext :=
    (WheelLarge30.nextNonZeroMuLoop_spec WheelLarge30.roughMu (DMax + 1) (mob1.D + 1)).1
  have hz_mid : ∀ d', mob1.D < d' → d' < dNext → WheelLarge30.roughMu d' = 0 :=
    (WheelLarge30.nextNonZeroMuLoop_spec WheelLarge30.roughMu (DMax + 1) (mob1.D + 1)).2
  have hst_r : st.r ≤ nGrid := hst.1
  have hj_anc : gridU st.r / R < nAnchors := by
    dsimp only [gridU, gStep, nGrid, R, nAnchors, jMin, jMax] at hst_r ⊢; omega
  have hbr0 := bracketInts_spec hj_anc
  have hbr0_raw := T784G4.Stage1.expBracket56_spec hj_anc
  have hnode_lt2 : node (gridU st.r) / B <
      WheelLarge30.nextNonZeroMuLoop WheelLarge30.roughMu (DMax + 1) (dNext + 1) := by
    have h1 := (Nat.floor_le (Real.exp_pos _).le).trans hbr0_raw.2
    have h2 : ((T784G4.Stage1.expBracket56 (gridU st.r)).2 : ℝ) / (Q56 : ℝ) <
        ((WheelLarge30.nextNonZeroMuLoop WheelLarge30.roughMu (DMax + 1) (dNext + 1) * B : ℕ) : ℝ) := by
      rw [div_lt_iff₀ hQ56]
      have hcast : ((T784G4.Stage1.expBracket56 (gridU st.r)).2 : ℝ) <
          ((WheelLarge30.nextNonZeroMuLoop WheelLarge30.roughMu (DMax + 1) (dNext + 1) * B * Q56 : ℕ) : ℝ) :=
        by exact_mod_cast hhi2
      push_cast at hcast ⊢; linarith
    have hnat : node (gridU st.r) <
        WheelLarge30.nextNonZeroMuLoop WheelLarge30.roughMu (DMax + 1) (dNext + 1) * B :=
      by exact_mod_cast (h1.trans_lt h2)
    exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hz_hi : ∀ d', dNext < d' → d' ≤ node (gridU st.r) / B → WheelLarge30.roughMu d' = 0 := fun d' hd1 hd2 =>
    (WheelLarge30.nextNonZeroMuLoop_spec WheelLarge30.roughMu (DMax + 1) (dNext + 1)).2 d' hd1 (hd2.trans_lt hnode_lt2)
  have hjMax_b := jmax_bounds_of_bracket hjMaxB hjMax
  have hlogB : (ctx.logBLo56 : ℝ) ≤ (Q56 : ℝ) * Real.log (B : ℝ) ∧
      (Q56 : ℝ) * Real.log (B : ℝ) ≤ (ctx.logBHi56 : ℝ) := by
    subst hctx
    have hb1 := WheelLarge30.logB_bounds56.1; rw [wl_Q56_eq, wl_B_eq] at hb1
    have hb2 := WheelLarge30.logB_bounds56.2; rw [wl_Q56_eq, wl_B_eq] at hb2
    exact ⟨by change ((30 * WheelLarge30.log2Lo56 : ℕ) : ℝ) ≤ _; push_cast at hb1 ⊢; exact hb1,
           by change _ ≤ ((30 * WheelLarge30.log2Hi56 : ℕ) : ℝ); push_cast at hb2 ⊢; exact hb2⟩
  have hM2 : ctx.M2 = M ^ 2 := by subst hctx; rfl
  have hM4 : ctx.M4 = ctx.M2 ^ 2 := by subst hctx; rfl
  have hcross := crossStep_spec hjMin hjMax hbr0.1 hbr0.2 hmob1.1 hmob1.2.1 hd_gt hd_max
    hz_mid hz_hi hmob1.2.2 hjMax_b.1 hmu_nz (WheelLarge30.logNatBounds56_spec (by omega : 1 ≤ dNext))
    hlogB hQ56_logB hwcB hM2 hM4
  have hr_next : st.r + 1 ≤ nGrid := by rcases hrem with ⟨_, hgrid, _⟩; omega
  have hdelta0 : rem &&& ((1 <<< 60) - 1) = T784G4.Stage2.powerData.deltaAt st.r := by
    rw [hr_eq]; exact blkRemValid_delta0 hrem hrem_pos
  have hst_ok : (⟨st.r + 1, st.net + Int.ofNat (rem &&& ((1 <<< 60) - 1)) - Int.ofNat deltaBias, mob1⟩ :
      WalkState).Ok := by
    refine ⟨hr_next, ?_, hmob1.1, hmob1.2.1, ?_⟩
    · dsimp only
      rw [hdelta0, hst.2.1]
      have ht := T784G4.Stage2.PowerData.shortAt_telescope T784G4.Stage2.powerData st.r 1
      simpa only [Finset.sum_range_one, Nat.add_zero, one_mul, Int.ofNat_eq_natCast] using ht.symm
    · refine hmob1.2.2.trans (Nat.div_le_div_right (Nat.floor_mono (Real.exp_le_exp.mpr ?_)))
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast (by dsimp [gridU, gStep]; omega : gridU st.r - L ≤ gridU (st.r + 1) - L)) hM.le
  have hrem'_v : blkRemValid b (off + 1) (remSteps - 1) (rem >>> 60) := by
    simpa only [mul_one] using blkRemValid_shift hrem hrem_pos
  refine ⟨le_rfl, hrem_pos, hst_ok, rfl, hrem'_v, ?_⟩
  intro u hu
  have hu0 : u = 0 := by omega
  subst hu0
  simp only [Nat.add_zero]
  have hshort_le := T784G4.Stage2.powerData_valid.2.2.2 st.r (by omega)
  rw [← hst.2.1] at hshort_le
  have hscale_pos : (0 : ℝ) < (commonScale : ℝ) * (M : ℝ) := by unfold commonScale M; positivity
  have hnet_R : ((tileAffineUpper wcB ctx.logBLo56 ctx.M2 ctx.M4 (gridU st.r) 1
      (bracketInts (gridU st.r)).1 (bracketInts (gridU st.r)).2
      mob1.H_lo mob1.H_hi mob1.M_int mob1.L_hi mob1.A_int mob1.AL_lo).1 +
      Int.ofNat (crossPenUpper wcB ctx.logBLo56 ctx.logBHi56 (gridU st.r)
        (bracketInts (gridU st.r)).2 dNext
        (WheelLarge30.logNatBounds56 dNext).1 (WheelLarge30.logNatBounds56 dNext).2) : ℝ) /
      ((commonScale : ℝ) * (M : ℝ)) ≤ shortRampSum (gridU st.r) :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hnet_le) hscale_pos.le).trans hshort_le
  have hcross_div := (le_div_iff₀' hscale_pos).mpr hcross
  rw [Int.cast_add] at hcross_div
  have hpsi_0 := psi_ge_shortRamp_add_largeRamp (gridU st.r) hjMax_b.2
  have hg0 : g st.r = node (gridU st.r) := rfl
  have hg1 : g (st.r + 1) = node (gridU st.r + 1) := by dsimp [g, gridU, gStep]; congr 1
  rw [hg0, hg1]
  linarith

lemma walkStepAux_sound
    {ctx : Ctx} (hctx : ctx = mkCtx)
    {wcB : ℕ} (hwcB : wcB = Spec.wheelCount wheel (B : ℝ))
    (hjMaxB : (T784G4.Stage1.expBracket56 jMax).2 < (DMax + 1) * B * Q56)
    {b off remSteps rem used : ℕ} {st st' : WalkState} {rem' : ℕ}
    (hb : b < nStreamBlks) (hrem : blkRemValid b off remSteps rem) (hrem_pos : 0 < remSteps)
    (hst : st.Ok) (hr_eq : st.r = streamBlk * b + off)
    (sm : Bool × WheelLarge30.MobState)
    (hsm : syncMob ctx (T784G4.Stage1.expBracket56 (gridU st.r - L)).1 st.mob = sm)
    (hok : walkStepAux ctx wcB remSteps rem st sm = (true, st', used, rem')) :
    1 ≤ used ∧ used ≤ remSteps ∧ st'.Ok ∧ st'.r = st.r + used ∧
    blkRemValid b (off + used) (remSteps - used) rem' ∧
    ∀ u < used, (1 - 2964e-9 : ℝ) * (g (st.r + u + 1) : ℝ) -
      0.83 * Real.sqrt (g (st.r + u) : ℝ) ≤ Chebyshev.psi (g (st.r + u) : ℝ) := by
  have hrem_nz : (remSteps == 0) = false := beq_false_of_ne (by omega)
  unfold walkStepAux at hok
  rw [ite_eq_right (by rw [hrem_nz]; exact Bool.false_ne_true)] at hok
  rcases sm with ⟨okS, mob1⟩
  cases okS with
  | false =>
    have hf : ((!(false, mob1).1) = true) := by simp only [Bool.not_false]
    rw [ite_eq_left hf] at hok
    exact absurd (congrArg Prod.fst hok) Bool.false_ne_true
  | true =>
    have ht : ¬((!(true, mob1).1) = true) := by simp only [Bool.not_true, Bool.false_eq_true, not_false_eq_true]
    rw [ite_eq_right ht] at hok
    have hjMin : jMin ≤ gridU st.r := Nat.le_add_right jMin _
    have hjMax : gridU st.r ≤ jMax := by
      change jMin + 1 * st.r ≤ jMax
      calc jMin + 1 * st.r = jMin + st.r := by rw [one_mul]
        _ ≤ jMin + (jMax - jMin) := Nat.add_le_add_left (by change st.r ≤ nGrid; exact hst.1) jMin
        _ = jMax := Nat.add_sub_cancel' (by decide : jMin ≤ jMax)
    have hmob1 := syncMob_sound hctx hjMin hjMax hst.2.2.1 hst.2.2.2.1 hst.2.2.2.2 hsm
    let dNext := WheelLarge30.nextNonZeroMuLoop WheelLarge30.roughMu (DMax + 1) (mob1.D + 1)
    let maxK := min tileMaxK remSteps
    by_cases hfull : (T784G4.Stage1.expBracket56 (gridU st.r + maxK - 1)).2 < dNext * B * Q56
    · rw [ite_eq_left hfull] at hok
      dsimp only [walkStepNormal] at hok
      simp only [Prod.mk.injEq] at hok
      rcases hok with ⟨hokT, rfl, rfl, rfl⟩
      have hK1 : 1 ≤ maxK := Nat.le_min.mpr ⟨by dsimp [tileMaxK]; decide, hrem_pos⟩
      have hKrem : maxK ≤ remSteps := Nat.min_le_right _ _
      have hKmax : maxK ≤ tileMaxK := Nat.min_le_left _ _
      have hs_tile := step_from_normal_tile hctx hwcB hjMaxB hrem hK1 hKrem hKmax hst hr_eq
        hmob1 hfull hokT
      exact ⟨hs_tile.1, hs_tile.2.1, hs_tile.2.2.1, hs_tile.2.2.2.1,
        blkRemValid_shift hrem hKrem, hs_tile.2.2.2.2⟩
    · rw [ite_eq_right hfull] at hok
      by_cases hpart : (T784G4.Stage1.expBracket56 (gridU st.r)).2 < dNext * B * Q56
      · rw [ite_eq_left hpart] at hok
        dsimp only [walkStepNormal] at hok
        simp only [Prod.mk.injEq] at hok
        rcases hok with ⟨hokT, rfl, rfl, rfl⟩
        have hK_sp := findSafeKLoop_spec dNext (gridU st.r) 11 1 maxK (by decide)
          (Nat.le_min.mpr ⟨by dsimp [tileMaxK]; decide, hrem_pos⟩) (by simpa only [Nat.add_sub_cancel] using hpart)
        let K := findSafeKLoop dNext (gridU st.r) 11 1 maxK
        have hKrem : K ≤ remSteps := hK_sp.2.1.trans (Nat.min_le_right _ _)
        have hKmax : K ≤ tileMaxK := hK_sp.2.1.trans (Nat.min_le_left _ _)
        have hs_tile := step_from_normal_tile hctx hwcB hjMaxB hrem hK_sp.1 hKrem hKmax hst hr_eq
          hmob1 hK_sp.2.2 hokT
        exact ⟨hs_tile.1, hs_tile.2.1, hs_tile.2.2.1, hs_tile.2.2.2.1,
          blkRemValid_shift hrem hKrem, hs_tile.2.2.2.2⟩
      · rw [ite_eq_right hpart] at hok
        dsimp only [walkStepCross] at hok
        simp only [Prod.mk.injEq] at hok
        rcases hok with ⟨hokC, rfl, rfl, rfl⟩
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hokC
        rcases hokC with ⟨⟨⟨⟨hd_max, hhi2⟩, hmu_nz⟩, hQ56_logB⟩, hnet_le⟩
        exact step_from_cross_tile hctx hwcB hjMaxB hrem hrem_pos hst hr_eq hjMin hjMax hmob1
          hd_max hhi2 hmu_nz hQ56_logB hnet_le

lemma walkStep_sound
    {ctx : Ctx} (hctx : ctx = mkCtx)
    {wcB : ℕ} (hwcB : wcB = Spec.wheelCount wheel (B : ℝ))
    (hjMaxB : (T784G4.Stage1.expBracket56 jMax).2 < (DMax + 1) * B * Q56)
    {b off remSteps rem used : ℕ} {st st' : WalkState} {rem' : ℕ}
    (hb : b < nStreamBlks) (hrem : blkRemValid b off remSteps rem) (hrem_pos : 0 < remSteps)
    (hst : st.Ok) (hr_eq : st.r = streamBlk * b + off)
    (hok : walkStep ctx wcB remSteps rem st = (true, st', used, rem')) :
    1 ≤ used ∧ used ≤ remSteps ∧ st'.Ok ∧ st'.r = st.r + used ∧
    blkRemValid b (off + used) (remSteps - used) rem' ∧
    ∀ u < used, (1 - 2964e-9 : ℝ) * (g (st.r + u + 1) : ℝ) -
      0.83 * Real.sqrt (g (st.r + u) : ℝ) ≤ Chebyshev.psi (g (st.r + u) : ℝ) :=
  walkStepAux_sound hctx hwcB hjMaxB hb hrem hrem_pos hst hr_eq _ rfl hok

def walkBlkLoop (ctx : Ctx) (wcB : ℕ) : ℕ → ℕ → ℕ → WalkState → Bool × WalkState
  | 0, remSteps, _, st => (remSteps == 0, st)
  | fuel + 1, remSteps, rem, st =>
      if remSteps == 0 then (true, st)
      else
        let (ok, st', used, rem') := walkStep ctx wcB remSteps rem st
        if ok then walkBlkLoop ctx wcB fuel (remSteps - used) rem' st'
        else (false, st')

lemma walkBlkLoop_sound
    {ctx : Ctx} (hctx : ctx = mkCtx)
    {wcB : ℕ} (hwcB : wcB = Spec.wheelCount wheel (B : ℝ))
    (hjMaxB : (T784G4.Stage1.expBracket56 jMax).2 < (DMax + 1) * B * Q56)
    (b : ℕ) (hb : b < nStreamBlks) :
    ∀ (fuel off remSteps rem : ℕ) (st st' : WalkState),
      blkRemValid b off remSteps rem → st.Ok → st.r = streamBlk * b + off →
      walkBlkLoop ctx wcB fuel remSteps rem st = (true, st') →
      st'.Ok ∧ st'.r = st.r + remSteps ∧
      ∀ u < remSteps, (1 - 2964e-9 : ℝ) * (g (st.r + u + 1) : ℝ) -
        0.83 * Real.sqrt (g (st.r + u) : ℝ) ≤ Chebyshev.psi (g (st.r + u) : ℝ) := by
  intro fuel
  induction fuel with
  | zero =>
    intro off remSteps rem st st' _ hst _ hok
    simp only [walkBlkLoop, Prod.mk.injEq, beq_iff_eq] at hok
    rcases hok with ⟨h0, hst_eq⟩
    subst h0 hst_eq
    exact ⟨hst, rfl, fun u hu => by omega⟩
  | succ fuel ih =>
    intro off remSteps rem st st' hrem hst hr_eq hok
    unfold walkBlkLoop at hok
    by_cases hz : remSteps = 0
    · subst hz
      simp only [beq_self_eq_true, ↓reduceIte, Prod.mk.injEq, true_and] at hok
      subst hok
      exact ⟨hst, rfl, fun u hu => by omega⟩
    · have hnz : (remSteps == 0) = false := beq_false_of_ne hz
      rw [hnz] at hok
      dsimp only at hok
      cases hs : walkStep ctx wcB remSteps rem st with
      | mk ok1 p1 =>
        rcases p1 with ⟨st1, used, rem1⟩
        rw [hs] at hok
        cases ok1 with
        | false => simp at hok
        | true =>
          dsimp only [↓reduceIte] at hok
          have hpos : 0 < remSteps := Nat.pos_of_ne_zero hz
          have hstep := walkStep_sound hctx hwcB hjMaxB hb hrem hpos hst hr_eq hs
          have hr_rest := ih (off + used) (remSteps - used) rem1 st1 st'
            hstep.2.2.2.2.1 hstep.2.2.1 (by omega) hok
          refine ⟨hr_rest.1, by omega, ?_⟩
          intro u hu
          by_cases hu_used : u < used
          · exact hstep.2.2.2.2.2 u hu_used
          · have hsub : u - used < remSteps - used := by omega
            have h1 := hr_rest.2.2 (u - used) hsub
            rwa [show st1.r + (u - used) = st.r + u from by omega] at h1

def walkSegGo (ctx : Ctx) (wcB : ℕ) (blks : List ℕ) : ℕ → ℕ → WalkState → Bool × WalkState
  | 0, _, st => (true, st)
  | k + 1, b, st =>
      let steps := if b == nStreamBlks - 1 then nGrid - streamBlk * b else streamBlk
      let (ok, st') := walkBlkLoop ctx wcB steps steps (blks.getD b 0) st
      if ok then walkSegGo ctx wcB blks k (b + 1) st' else (false, st')

def walkSeg (ctx : Ctx) (wcB : ℕ) (blks : List ℕ) (cpStart cpEnd : GridCheckpoint)
    (bStart bCount : ℕ) : Bool :=
  let (ok, stEnd) := walkSegGo ctx wcB blks bCount bStart (cpToWalk cpStart)
  ok && cpEq (walkToCp stEnd) cpEnd

lemma walkSeg_sound
    {wcB : ℕ} (hwcB : wcB = Spec.wheelCount wheel (B : ℝ))
    (hjMaxB : (T784G4.Stage1.expBracket56 jMax).2 < (DMax + 1) * B * Q56)
    (bStart bCount : ℕ) (hb_le : bStart + bCount ≤ nStreamBlks)
    (cpStart cpEnd : GridCheckpoint)
    (hstart_ok : (cpToWalk cpStart).Ok) (hstart_r : cpStart.r = streamBlk * bStart)
    (hok : walkSeg cachedCtx.val wcB T784G4.Stage2.powerData.deltaBlks cpStart cpEnd bStart bCount = true) :
    (cpToWalk cpEnd).Ok ∧
    cpEnd.r = min nGrid (streamBlk * (bStart + bCount)) ∧
    ∀ r, cpStart.r ≤ r → r < cpEnd.r →
      (1 - 2964e-9 : ℝ) * (g (r + 1) : ℝ) - 0.83 * Real.sqrt (g r : ℝ) ≤ Chebyshev.psi (g r : ℝ) := by
  dsimp only [walkSeg] at hok
  cases hgo : walkSegGo cachedCtx.val wcB T784G4.Stage2.powerData.deltaBlks bCount bStart (cpToWalk cpStart) with
  | mk okG stEnd =>
    rw [hgo] at hok
    have hsplit := Bool.and_eq_true_iff.mp hok
    rcases hsplit with ⟨hokG, hcp_eq⟩
    subst hokG
    have heq_cp : walkToCp stEnd = cpEnd := cpEq_eq hcp_eq
    have hloop : ∀ (k b : ℕ) (st stEnd' : WalkState),
        b + k ≤ nStreamBlks → st.Ok → st.r = min nGrid (streamBlk * b) →
        walkSegGo cachedCtx.val wcB T784G4.Stage2.powerData.deltaBlks k b st = (true, stEnd') →
        stEnd'.Ok ∧ stEnd'.r = min nGrid (streamBlk * (b + k)) ∧
        ∀ r, st.r ≤ r → r < stEnd'.r →
          (1 - 2964e-9 : ℝ) * (g (r + 1) : ℝ) - 0.83 * Real.sqrt (g r : ℝ) ≤ Chebyshev.psi (g r : ℝ) := by
      intro k
      induction k with
      | zero =>
        intro b st stEnd' _ hst hsr h1
        simp only [walkSegGo, Prod.mk.injEq, true_and] at h1
        subst h1
        exact ⟨hst, by simpa using hsr, fun r h1 h2 => by omega⟩
      | succ k ih =>
        intro b st stEnd' hbk hst hsr h1
        unfold walkSegGo at h1
        dsimp only at h1
        have hb : b < nStreamBlks := by omega
        let steps := if b == nStreamBlks - 1 then nGrid - streamBlk * b else streamBlk
        have hnG : nGrid = 10563176 := rfl
        have hSB : streamBlk = 65536 := rfl
        have hNS : nStreamBlks = 162 := rfl
        have hb_lt162 : b < 162 := hNS ▸ hb
        have hsteps_eq : streamBlk * b + steps = min nGrid (streamBlk * (b + 1)) := by
          dsimp [steps]
          split_ifs with hlast
          · have hb_eq : b = 161 := by have h := beq_iff_eq.mp hlast; rw [hNS] at h; exact h
            rw [hb_eq, hnG, hSB]; decide
          · have hb_lt : b < 161 := by
              have hne : b ≠ nStreamBlks - 1 := fun heq => hlast (beq_iff_eq.mpr heq)
              rw [hNS] at hne; exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hb_lt162) hne
            rw [hnG, hSB]
            have hle : 65536 * (b + 1) ≤ 10563176 :=
              (Nat.mul_le_mul_left 65536 (Nat.succ_le_of_lt hb_lt)).trans (by decide)
            rw [Nat.min_eq_right hle, Nat.mul_add, Nat.mul_one]
        have hsr_min : st.r = streamBlk * b := by
          have hle : streamBlk * b ≤ nGrid := by
            rw [hSB, hnG]; exact (Nat.mul_le_mul_left 65536 (Nat.le_of_lt_succ hb_lt162)).trans (by decide)
          exact hsr.trans (Nat.min_eq_right hle)
        have hrem_b : blkRemValid b 0 steps (T784G4.Stage2.powerData.deltaBlks.getD b 0) := by
          refine ⟨?_, ?_, ?_⟩
          · dsimp [steps]; split_ifs with hlast
            · have hb_eq : b = 161 := by have h := beq_iff_eq.mp hlast; rw [hNS] at h; exact h
              rw [hb_eq, hnG, hSB]; decide
            · exact le_rfl
          · rw [Nat.add_zero, hsteps_eq]; exact Nat.min_le_left _ _
          · have hpw := T784G4.Stage2.powerData_valid.2.1 b hb
            change T784G4.Stage2.powerData.deltaBlks.getD b 0 =
              WheelLarge30.word (2 ^ 60) streamBlk (fun u =>
                if streamBlk * b + u < nGrid then T784G4.Stage2.powerData.deltaAt (streamBlk * b + u)
                else deltaBias) at hpw
            simpa only [Nat.sub_zero, Nat.add_zero] using hpw
        cases hw : walkBlkLoop cachedCtx.val wcB steps steps (T784G4.Stage2.powerData.deltaBlks.getD b 0) st with
        | mk okB st1 =>
          rw [hw] at h1
          cases okB with
          | false => simp at h1
          | true =>
            dsimp only [↓reduceIte] at h1
            have hblk := walkBlkLoop_sound cachedCtx.prop hwcB hjMaxB b hb
              steps 0 steps (T784G4.Stage2.powerData.deltaBlks.getD b 0) st st1 hrem_b hst hsr_min hw
            have hbk' : b + 1 + k ≤ nStreamBlks := by rwa [Nat.add_right_comm]
            have hsr1 : st1.r = min nGrid (streamBlk * (b + 1)) := by
              rw [hblk.2.1, hsr_min, hsteps_eq]
            have hrest := ih (b + 1) st1 stEnd' hbk' hblk.1 hsr1 h1
            have hr_eq' : stEnd'.r = min nGrid (streamBlk * (b + (k + 1))) := by
              have hr := hrest.2.1; rwa [Nat.add_right_comm b 1 k] at hr
            refine ⟨hrest.1, hr_eq', ?_⟩
            intro r hr1 hr2
            by_cases hr_split : r < st1.r
            · have hsub : r - st.r < steps := Nat.sub_lt_left_of_lt_add hr1 (hblk.2.1 ▸ hr_split)
              have hu := hblk.2.2 (r - st.r) hsub
              rwa [Nat.add_sub_cancel' hr1] at hu
            · exact hrest.2.2 r (Nat.le_of_not_lt hr_split) hr2
    have hsr0 : (cpToWalk cpStart).r = min nGrid (streamBlk * bStart) := by
      have : streamBlk * bStart ≤ nGrid := by
        rw [← hstart_r]
        exact hstart_ok.1
      rw [show (cpToWalk cpStart).r = cpStart.r from rfl, hstart_r]
      exact (Nat.min_eq_right this).symm
    have hres := hloop bCount bStart (cpToWalk cpStart) stEnd hb_le hstart_ok hsr0 hgo
    have heq_walk : cpToWalk cpEnd = stEnd := by rw [← heq_cp]; cases stEnd; rfl
    rw [heq_walk]
    exact ⟨hres.1, by rw [← heq_cp]; exact hres.2.1, by rw [← heq_cp]; exact hres.2.2⟩

def checkBrackets : Bool :=
  decide ((T784G4.Stage1.expBracket56 jMin).2 ≤ 1000000000000 * Q56) &&
  decide (10000000000000 * Q56 ≤ (T784G4.Stage1.expBracket56 jMax).1) &&
  decide ((T784G4.Stage1.expBracket56 jMax).2 < (DMax + 1) * B * Q56) &&
  decide (931 * B * Q56 ≤ (T784G4.Stage1.expBracket56 (jMin - L)).1)

theorem ok_brackets : checkBrackets = true := by decide +kernel

lemma bracket_jmin_le :
    (T784G4.Stage1.expBracket56 jMin).2 ≤ 1000000000000 * Q56 := by
  have h := ok_brackets
  dsimp only [checkBrackets] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1

lemma bracket_jmax_ge :
    10000000000000 * Q56 ≤ (T784G4.Stage1.expBracket56 jMax).1 := by
  have h := ok_brackets
  dsimp only [checkBrackets] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.2

lemma bracket_jmax_lt :
    (T784G4.Stage1.expBracket56 jMax).2 < (DMax + 1) * B * Q56 := by
  have h := ok_brackets
  dsimp only [checkBrackets] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

lemma bracket_jminL_ge :
    931 * B * Q56 ≤ (T784G4.Stage1.expBracket56 (jMin - L)).1 := by
  have h := ok_brackets
  dsimp only [checkBrackets] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem ok_cp0_adv :
    (WheelLarge30.advanceMob WheelLarge30.roughMu WheelLarge30.logNatBounds56
      cachedCtx.val.logBLo56 cachedCtx.val.logBHi56 931 WheelLarge30.MobState.init).1 = true := by
  decide +kernel

def cp00 : GridCheckpoint := ⟨0, -4621717699972801430716, 931, 29183028275918456, 29183028275918602, -145, -279083858903563631389, -279083858903563625651, 147, 61816504971409128131⟩
theorem ok_cp00_match : cpEq cp00 (let m := WheelLarge30.advanceMob WheelLarge30.roughMu WheelLarge30.logNatBounds56 cachedCtx.val.logBLo56 cachedCtx.val.logBHi56 931 WheelLarge30.MobState.init; ⟨0, T784G4.Stage2.powerData.baseShort0, m.2.D, m.2.H_lo, m.2.H_hi, m.2.M_int, m.2.L_lo, m.2.L_hi, m.2.A_int, m.2.AL_lo⟩) = true := by decide +kernel
def cp01 : GridCheckpoint := ⟨524288, -4917078578868387531011, 1039, 27944241407933141, 27944241407933304, -162, -313005382808087507664, -313005382808087501239, 164, 70265304621818338489⟩
def cp02 : GridCheckpoint := ⟨1048576, -5213958284466002496676, 1163, 26830068321679284, 26830068321679464, -179, -347056703974290278794, -347056703974290271669, 181, 78843901533906443689⟩
def cp03 : GridCheckpoint := ⟨1572864, -5513596641946393865405, 1307, 25556514154195189, 25556514154195391, -201, -391320089187730043409, -391320089187730035378, 203, 90142584771433111218⟩
def cp04 : GridCheckpoint := ⟨2097152, -5812310307168128301496, 1471, 24580728137269665, 24580728137269886, -220, -429711425120700019853, -429711425120700011041, 222, 100064405361569049271⟩
def cp05 : GridCheckpoint := ⟨2621440, -6101098524855705177064, 1637, 23377695034800998, 23377695034801245, -246, -482442228261998746056, -482442228261998736176, 248, 113836924349515933466⟩
def cp06 : GridCheckpoint := ⟨3145728, -6377014572674682446698, 1847, 22426517240521463, 22426517240521735, -269, -529274830223421869644, -529274830223421858737, 273, 127283656989556718404⟩
def cp07 : GridCheckpoint := ⟨3670016, -6639323363838907894193, 2069, 21432252469251680, 21432252469251983, -296, -584478081947622555161, -584478081947622542972, 304, 144217186706416821320⟩
def cp08 : GridCheckpoint := ⟨4194304, -6877447642461898590799, 2311, 20445263329340529, 20445263329340866, -326, -646058741763673090839, -646058741763673077216, 338, 163067567122242442119⟩
def cp09 : GridCheckpoint := ⟨4718592, -7082971980204990019398, 2593, 19559768890558644, 19559768890559019, -356, -707873907214758872541, -707873907214758857317, 376, 184438030201153373592⟩
def cp10 : GridCheckpoint := ⟨5242880, -7248423691460508456514, 2917, 18562876328127408, 18562876328127833, -394, -786495652493143359461, -786495652493143342132, 426, 212983681526405265111⟩
def cp11 : GridCheckpoint := ⟨5767168, -7367381856020792492362, 3271, 17794283759931498, 17794283759931970, -427, -855055714509832415264, -855055714509832395954, 473, 240217066407590777369⟩
def cp12 : GridCheckpoint := ⟨6291456, -7427758429478125040031, 3659, 16941885115239833, 16941885115240362, -468, -940571652084655866967, -940571652084655845254, 530, 273704052267810646760⟩
def cp13 : GridCheckpoint := ⟨6815744, -7407341951258039921259, 4111, 16069753742058511, 16069753742059103, -515, -1038987463874698960390, -1038987463874698936019, 593, 311223913599473763322⟩
def cp14 : GridCheckpoint := ⟨7340032, -7298806914477340515782, 4603, 15392920178164228, 15392920178164893, -556, -1125184880710068524202, -1125184880710068496681, 666, 355296548051468846406⟩
def cp15 : GridCheckpoint := ⟨7864320, -7086936517811276170864, 5171, 14642653698065265, 14642653698066011, -607, -1232829582987522065075, -1232829582987522034058, 747, 404871328668047649278⟩
def cp16 : GridCheckpoint := ⟨8388608, -6744481662246349659293, 5791, 13959341226245476, 13959341226246312, -659, -1343007686445765130491, -1343007686445765095592, 837, 460710601748547624070⟩
def cp17 : GridCheckpoint := ⟨8912896, -6244175796234194031299, 6499, 13276083844909797, 13276083844910739, -717, -1466355640038076669021, -1466355640038076629543, 943, 527343959066656928468⟩
def cp18 : GridCheckpoint := ⟨9437184, -5564468350850585162351, 7283, 12616510045464198, 12616510045465251, -780, -1600872468744948147342, -1600872468744948103072, 1054, 598029611811995945967⟩
def cp19 : GridCheckpoint := ⟨9961472, -4676468456618943725776, 8167, 12055822133405652, 12055822133406837, -840, -1729474788469261458784, -1729474788469261408819, 1186, 683176242994454180627⟩
def cp20 : GridCheckpoint := ⟨10485760, -3542273592178819524703, 9157, 11414598611526507, 11414598611527835, -917, -1895154356842850657311, -1895154356842850601030, 1329, 776599343243319830725⟩
def cp21 : GridCheckpoint := ⟨10563176, -3350666813734121236008, 9313, 11359859743009472, 11359859743010827, -924, -1910247598635392024297, -1910247598635391966823, 1356, 794364000589173779929⟩

lemma cp00_ok : (cpToWalk cp00).Ok ∧ cp00.r = 0 := by
  have hm := cpEq_eq ok_cp00_match
  have hlogB_lo : (cachedCtx.val.logBLo56 : ℝ) ≤ (Q56 : ℝ) * Real.log (B : ℝ) := by
    rw [cachedCtx.prop]; change ((30 * WheelLarge30.log2Lo56 : ℕ) : ℝ) ≤ _
    have hb := WheelLarge30.logB_bounds56.1; rw [wl_Q56_eq, wl_B_eq] at hb; push_cast at hb ⊢; exact hb
  have hlogB_hi : (Q56 : ℝ) * Real.log (B : ℝ) ≤ (cachedCtx.val.logBHi56 : ℝ) := by
    rw [cachedCtx.prop]; change _ ≤ ((30 * WheelLarge30.log2Hi56 : ℕ) : ℝ)
    have hb := WheelLarge30.logB_bounds56.2; rw [wl_Q56_eq, wl_B_eq] at hb; push_cast at hb ⊢; exact hb
  cases hadv : WheelLarge30.advanceMob WheelLarge30.roughMu WheelLarge30.logNatBounds56
      cachedCtx.val.logBLo56 cachedCtx.val.logBHi56 931 WheelLarge30.MobState.init with
  | mk okM stM =>
    have hok : okM = true := by have := ok_cp0_adv; rw [hadv] at this; exact this
    subst hok
    have hs := WheelLarge30.advanceMob_sound hlogB_lo hlogB_hi
      (fun n hn => WheelLarge30.logNatBounds56_spec hn) (WheelLarge30.MobState.init_valid _) hadv
    have hcp_eq : cpToWalk cp00 = ⟨0, T784G4.Stage2.powerData.baseShort0, stM⟩ := by
      rw [hm]; simp only [cpToWalk, cpToMob, hadv]
    have hr0 : cp00.r = 0 := by rw [hm]
    have hjL_anc : (jMin - L) / R < nAnchors := by dsimp [R, nAnchors, L, jMin]; decide
    have hbrL := T784G4.Stage1.expBracket56_spec hjL_anc
    have hQ56 : (0 : ℝ) < (Q56 : ℝ) := by unfold Q56; positivity
    have hB : 0 < B := by unfold B; positivity
    have h931_le : 931 ≤ ⌊Real.exp (((jMin - L : ℕ) : ℝ) / (M : ℝ))⌋₊ / B := by
      have h1 : ((931 * B : ℕ) : ℝ) * (Q56 : ℝ) ≤ ((T784G4.Stage1.expBracket56 (jMin - L)).1 : ℝ) := by
        have hnat : ((931 * B * Q56 : ℕ) : ℝ) ≤ ((T784G4.Stage1.expBracket56 (jMin - L)).1 : ℝ) := by exact_mod_cast bracket_jminL_ge
        push_cast at hnat ⊢; linarith
      have h2 : ((931 * B : ℕ) : ℝ) ≤ Real.exp (((jMin - L : ℕ) : ℝ) / (M : ℝ)) := by
        have hd := div_le_div_of_nonneg_right h1 hQ56.le; rw [mul_div_cancel_right₀ _ hQ56.ne'] at hd; exact hd.trans hbrL.1
      have hfl := (Nat.le_floor_iff (Real.exp_pos _).le).mpr h2
      have hdm := Nat.div_le_div_right (c := B) hfl
      rwa [Nat.mul_div_cancel _ hB] at hdm
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hr0⟩
    · rw [hcp_eq]; exact Nat.zero_le _
    · rw [hcp_eq]; simp [T784G4.Stage2.PowerData.shortAt]
    · rw [hcp_eq]; exact hs.1
    · rw [hcp_eq]; dsimp only; omega
    · rw [hcp_eq]; dsimp only [gridU]; simp only [mul_zero, add_zero]; omega

theorem ok_w00 :
    walkSeg cachedCtx.val T784G4.Stage1.baseData.wcB
      T784G4.Stage2.powerData.deltaBlks cp00 cp01 0 8 = true := by
  decide +kernel

theorem ok_w01 :
    walkSeg cachedCtx.val T784G4.Stage1.baseData.wcB
      T784G4.Stage2.powerData.deltaBlks cp01 cp02 8 8 = true := by
  decide +kernel

theorem ok_w02 :
    walkSeg cachedCtx.val T784G4.Stage1.baseData.wcB
      T784G4.Stage2.powerData.deltaBlks cp02 cp03 16 8 = true := by
  decide +kernel

theorem ok_w03 :
    walkSeg cachedCtx.val T784G4.Stage1.baseData.wcB
      T784G4.Stage2.powerData.deltaBlks cp03 cp04 24 8 = true := by
  decide +kernel

theorem ok_w04 :
    walkSeg cachedCtx.val T784G4.Stage1.baseData.wcB
      T784G4.Stage2.powerData.deltaBlks cp04 cp05 32 8 = true := by
  decide +kernel

theorem ok_w05 :
    walkSeg cachedCtx.val T784G4.Stage1.baseData.wcB
      T784G4.Stage2.powerData.deltaBlks cp05 cp06 40 8 = true := by
  decide +kernel

theorem ok_w06 :
    walkSeg cachedCtx.val T784G4.Stage1.baseData.wcB
      T784G4.Stage2.powerData.deltaBlks cp06 cp07 48 8 = true := by
  decide +kernel

theorem ok_w07 :
    walkSeg cachedCtx.val T784G4.Stage1.baseData.wcB
      T784G4.Stage2.powerData.deltaBlks cp07 cp08 56 8 = true := by
  decide +kernel

theorem ok_w08 :
    walkSeg cachedCtx.val T784G4.Stage1.baseData.wcB
      T784G4.Stage2.powerData.deltaBlks cp08 cp09 64 8 = true := by
  decide +kernel

theorem ok_w09 :
    walkSeg cachedCtx.val T784G4.Stage1.baseData.wcB
      T784G4.Stage2.powerData.deltaBlks cp09 cp10 72 8 = true := by
  decide +kernel

theorem ok_w10 :
    walkSeg cachedCtx.val T784G4.Stage1.baseData.wcB
      T784G4.Stage2.powerData.deltaBlks cp10 cp11 80 8 = true := by
  decide +kernel

theorem ok_w11 :
    walkSeg cachedCtx.val T784G4.Stage1.baseData.wcB
      T784G4.Stage2.powerData.deltaBlks cp11 cp12 88 8 = true := by
  decide +kernel

theorem ok_w12 :
    walkSeg cachedCtx.val T784G4.Stage1.baseData.wcB
      T784G4.Stage2.powerData.deltaBlks cp12 cp13 96 8 = true := by
  decide +kernel

theorem ok_w13 :
    walkSeg cachedCtx.val T784G4.Stage1.baseData.wcB
      T784G4.Stage2.powerData.deltaBlks cp13 cp14 104 8 = true := by
  decide +kernel

theorem ok_w14 :
    walkSeg cachedCtx.val T784G4.Stage1.baseData.wcB
      T784G4.Stage2.powerData.deltaBlks cp14 cp15 112 8 = true := by
  decide +kernel

theorem ok_w15 :
    walkSeg cachedCtx.val T784G4.Stage1.baseData.wcB
      T784G4.Stage2.powerData.deltaBlks cp15 cp16 120 8 = true := by
  decide +kernel

theorem ok_w16 :
    walkSeg cachedCtx.val T784G4.Stage1.baseData.wcB
      T784G4.Stage2.powerData.deltaBlks cp16 cp17 128 8 = true := by
  decide +kernel

theorem ok_w17 :
    walkSeg cachedCtx.val T784G4.Stage1.baseData.wcB
      T784G4.Stage2.powerData.deltaBlks cp17 cp18 136 8 = true := by
  decide +kernel

theorem ok_w18 :
    walkSeg cachedCtx.val T784G4.Stage1.baseData.wcB
      T784G4.Stage2.powerData.deltaBlks cp18 cp19 144 8 = true := by
  decide +kernel

theorem ok_w19 :
    walkSeg cachedCtx.val T784G4.Stage1.baseData.wcB
      T784G4.Stage2.powerData.deltaBlks cp19 cp20 152 8 = true := by
  decide +kernel

theorem ok_w20 :
    walkSeg cachedCtx.val T784G4.Stage1.baseData.wcB
      T784G4.Stage2.powerData.deltaBlks cp20 cp21 160 2 = true := by
  decide +kernel

lemma segChain_00 :
    (cpToWalk cp01).Ok ∧ cp01.r = 524288 ∧
    (∀ r, 0 ≤ r → r < 524288 →
      (1 - 2964e-9 : ℝ) * (g (r + 1) : ℝ) - 0.83 * Real.sqrt (g r : ℝ) ≤ Chebyshev.psi (g r : ℝ)) := by
  have hwcB : T784G4.Stage1.baseData.wcB = Spec.wheelCount wheel (B : ℝ) :=
    T784G4.Stage1.baseData_valid.2.2.2.2.2
  have hs := walkSeg_sound hwcB bracket_jmax_lt 0 8 (by decide) cp00 cp01 cp00_ok.1 (by rw [cp00_ok.2]; rfl) ok_w00
  have hr1 : min nGrid (streamBlk * (0 + 8)) = 524288 := by dsimp [nGrid, streamBlk, jMax, jMin, gStep]; decide
  refine ⟨hs.1, hr1 ▸ hs.2.1, ?_⟩
  intro r ha hb
  exact hs.2.2 r (by rw [cp00_ok.2]; exact ha) (by rw [hs.2.1, hr1]; exact hb)

lemma segChain_01 :
    (cpToWalk cp02).Ok ∧ cp02.r = 1048576 ∧
    (∀ r, 524288 ≤ r → r < 1048576 →
      (1 - 2964e-9 : ℝ) * (g (r + 1) : ℝ) - 0.83 * Real.sqrt (g r : ℝ) ≤ Chebyshev.psi (g r : ℝ)) := by
  have hwcB : T784G4.Stage1.baseData.wcB = Spec.wheelCount wheel (B : ℝ) :=
    T784G4.Stage1.baseData_valid.2.2.2.2.2
  have hs := walkSeg_sound hwcB bracket_jmax_lt 8 8 (by decide) cp01 cp02 segChain_00.1 (by rw [segChain_00.2.1]; rfl) ok_w01
  have hr1 : min nGrid (streamBlk * (8 + 8)) = 1048576 := by dsimp [nGrid, streamBlk, jMax, jMin, gStep]; decide
  refine ⟨hs.1, hr1 ▸ hs.2.1, ?_⟩
  intro r ha hb
  exact hs.2.2 r (by rw [segChain_00.2.1]; exact ha) (by rw [hs.2.1, hr1]; exact hb)

lemma segChain_02 :
    (cpToWalk cp03).Ok ∧ cp03.r = 1572864 ∧
    (∀ r, 1048576 ≤ r → r < 1572864 →
      (1 - 2964e-9 : ℝ) * (g (r + 1) : ℝ) - 0.83 * Real.sqrt (g r : ℝ) ≤ Chebyshev.psi (g r : ℝ)) := by
  have hwcB : T784G4.Stage1.baseData.wcB = Spec.wheelCount wheel (B : ℝ) :=
    T784G4.Stage1.baseData_valid.2.2.2.2.2
  have hs := walkSeg_sound hwcB bracket_jmax_lt 16 8 (by decide) cp02 cp03 segChain_01.1 (by rw [segChain_01.2.1]; rfl) ok_w02
  have hr1 : min nGrid (streamBlk * (16 + 8)) = 1572864 := by dsimp [nGrid, streamBlk, jMax, jMin, gStep]; decide
  refine ⟨hs.1, hr1 ▸ hs.2.1, ?_⟩
  intro r ha hb
  exact hs.2.2 r (by rw [segChain_01.2.1]; exact ha) (by rw [hs.2.1, hr1]; exact hb)

lemma segChain_03 :
    (cpToWalk cp04).Ok ∧ cp04.r = 2097152 ∧
    (∀ r, 1572864 ≤ r → r < 2097152 →
      (1 - 2964e-9 : ℝ) * (g (r + 1) : ℝ) - 0.83 * Real.sqrt (g r : ℝ) ≤ Chebyshev.psi (g r : ℝ)) := by
  have hwcB : T784G4.Stage1.baseData.wcB = Spec.wheelCount wheel (B : ℝ) :=
    T784G4.Stage1.baseData_valid.2.2.2.2.2
  have hs := walkSeg_sound hwcB bracket_jmax_lt 24 8 (by decide) cp03 cp04 segChain_02.1 (by rw [segChain_02.2.1]; rfl) ok_w03
  have hr1 : min nGrid (streamBlk * (24 + 8)) = 2097152 := by dsimp [nGrid, streamBlk, jMax, jMin, gStep]; decide
  refine ⟨hs.1, hr1 ▸ hs.2.1, ?_⟩
  intro r ha hb
  exact hs.2.2 r (by rw [segChain_02.2.1]; exact ha) (by rw [hs.2.1, hr1]; exact hb)

lemma segChain_04 :
    (cpToWalk cp05).Ok ∧ cp05.r = 2621440 ∧
    (∀ r, 2097152 ≤ r → r < 2621440 →
      (1 - 2964e-9 : ℝ) * (g (r + 1) : ℝ) - 0.83 * Real.sqrt (g r : ℝ) ≤ Chebyshev.psi (g r : ℝ)) := by
  have hwcB : T784G4.Stage1.baseData.wcB = Spec.wheelCount wheel (B : ℝ) :=
    T784G4.Stage1.baseData_valid.2.2.2.2.2
  have hs := walkSeg_sound hwcB bracket_jmax_lt 32 8 (by decide) cp04 cp05 segChain_03.1 (by rw [segChain_03.2.1]; rfl) ok_w04
  have hr1 : min nGrid (streamBlk * (32 + 8)) = 2621440 := by dsimp [nGrid, streamBlk, jMax, jMin, gStep]; decide
  refine ⟨hs.1, hr1 ▸ hs.2.1, ?_⟩
  intro r ha hb
  exact hs.2.2 r (by rw [segChain_03.2.1]; exact ha) (by rw [hs.2.1, hr1]; exact hb)

lemma segChain_05 :
    (cpToWalk cp06).Ok ∧ cp06.r = 3145728 ∧
    (∀ r, 2621440 ≤ r → r < 3145728 →
      (1 - 2964e-9 : ℝ) * (g (r + 1) : ℝ) - 0.83 * Real.sqrt (g r : ℝ) ≤ Chebyshev.psi (g r : ℝ)) := by
  have hwcB : T784G4.Stage1.baseData.wcB = Spec.wheelCount wheel (B : ℝ) :=
    T784G4.Stage1.baseData_valid.2.2.2.2.2
  have hs := walkSeg_sound hwcB bracket_jmax_lt 40 8 (by decide) cp05 cp06 segChain_04.1 (by rw [segChain_04.2.1]; rfl) ok_w05
  have hr1 : min nGrid (streamBlk * (40 + 8)) = 3145728 := by dsimp [nGrid, streamBlk, jMax, jMin, gStep]; decide
  refine ⟨hs.1, hr1 ▸ hs.2.1, ?_⟩
  intro r ha hb
  exact hs.2.2 r (by rw [segChain_04.2.1]; exact ha) (by rw [hs.2.1, hr1]; exact hb)

lemma segChain_06 :
    (cpToWalk cp07).Ok ∧ cp07.r = 3670016 ∧
    (∀ r, 3145728 ≤ r → r < 3670016 →
      (1 - 2964e-9 : ℝ) * (g (r + 1) : ℝ) - 0.83 * Real.sqrt (g r : ℝ) ≤ Chebyshev.psi (g r : ℝ)) := by
  have hwcB : T784G4.Stage1.baseData.wcB = Spec.wheelCount wheel (B : ℝ) :=
    T784G4.Stage1.baseData_valid.2.2.2.2.2
  have hs := walkSeg_sound hwcB bracket_jmax_lt 48 8 (by decide) cp06 cp07 segChain_05.1 (by rw [segChain_05.2.1]; rfl) ok_w06
  have hr1 : min nGrid (streamBlk * (48 + 8)) = 3670016 := by dsimp [nGrid, streamBlk, jMax, jMin, gStep]; decide
  refine ⟨hs.1, hr1 ▸ hs.2.1, ?_⟩
  intro r ha hb
  exact hs.2.2 r (by rw [segChain_05.2.1]; exact ha) (by rw [hs.2.1, hr1]; exact hb)

lemma segChain_07 :
    (cpToWalk cp08).Ok ∧ cp08.r = 4194304 ∧
    (∀ r, 3670016 ≤ r → r < 4194304 →
      (1 - 2964e-9 : ℝ) * (g (r + 1) : ℝ) - 0.83 * Real.sqrt (g r : ℝ) ≤ Chebyshev.psi (g r : ℝ)) := by
  have hwcB : T784G4.Stage1.baseData.wcB = Spec.wheelCount wheel (B : ℝ) :=
    T784G4.Stage1.baseData_valid.2.2.2.2.2
  have hs := walkSeg_sound hwcB bracket_jmax_lt 56 8 (by decide) cp07 cp08 segChain_06.1 (by rw [segChain_06.2.1]; rfl) ok_w07
  have hr1 : min nGrid (streamBlk * (56 + 8)) = 4194304 := by dsimp [nGrid, streamBlk, jMax, jMin, gStep]; decide
  refine ⟨hs.1, hr1 ▸ hs.2.1, ?_⟩
  intro r ha hb
  exact hs.2.2 r (by rw [segChain_06.2.1]; exact ha) (by rw [hs.2.1, hr1]; exact hb)

lemma segChain_08 :
    (cpToWalk cp09).Ok ∧ cp09.r = 4718592 ∧
    (∀ r, 4194304 ≤ r → r < 4718592 →
      (1 - 2964e-9 : ℝ) * (g (r + 1) : ℝ) - 0.83 * Real.sqrt (g r : ℝ) ≤ Chebyshev.psi (g r : ℝ)) := by
  have hwcB : T784G4.Stage1.baseData.wcB = Spec.wheelCount wheel (B : ℝ) :=
    T784G4.Stage1.baseData_valid.2.2.2.2.2
  have hs := walkSeg_sound hwcB bracket_jmax_lt 64 8 (by decide) cp08 cp09 segChain_07.1 (by rw [segChain_07.2.1]; rfl) ok_w08
  have hr1 : min nGrid (streamBlk * (64 + 8)) = 4718592 := by dsimp [nGrid, streamBlk, jMax, jMin, gStep]; decide
  refine ⟨hs.1, hr1 ▸ hs.2.1, ?_⟩
  intro r ha hb
  exact hs.2.2 r (by rw [segChain_07.2.1]; exact ha) (by rw [hs.2.1, hr1]; exact hb)

lemma segChain_09 :
    (cpToWalk cp10).Ok ∧ cp10.r = 5242880 ∧
    (∀ r, 4718592 ≤ r → r < 5242880 →
      (1 - 2964e-9 : ℝ) * (g (r + 1) : ℝ) - 0.83 * Real.sqrt (g r : ℝ) ≤ Chebyshev.psi (g r : ℝ)) := by
  have hwcB : T784G4.Stage1.baseData.wcB = Spec.wheelCount wheel (B : ℝ) :=
    T784G4.Stage1.baseData_valid.2.2.2.2.2
  have hs := walkSeg_sound hwcB bracket_jmax_lt 72 8 (by decide) cp09 cp10 segChain_08.1 (by rw [segChain_08.2.1]; rfl) ok_w09
  have hr1 : min nGrid (streamBlk * (72 + 8)) = 5242880 := by dsimp [nGrid, streamBlk, jMax, jMin, gStep]; decide
  refine ⟨hs.1, hr1 ▸ hs.2.1, ?_⟩
  intro r ha hb
  exact hs.2.2 r (by rw [segChain_08.2.1]; exact ha) (by rw [hs.2.1, hr1]; exact hb)

lemma segChain_10 :
    (cpToWalk cp11).Ok ∧ cp11.r = 5767168 ∧
    (∀ r, 5242880 ≤ r → r < 5767168 →
      (1 - 2964e-9 : ℝ) * (g (r + 1) : ℝ) - 0.83 * Real.sqrt (g r : ℝ) ≤ Chebyshev.psi (g r : ℝ)) := by
  have hwcB : T784G4.Stage1.baseData.wcB = Spec.wheelCount wheel (B : ℝ) :=
    T784G4.Stage1.baseData_valid.2.2.2.2.2
  have hs := walkSeg_sound hwcB bracket_jmax_lt 80 8 (by decide) cp10 cp11 segChain_09.1 (by rw [segChain_09.2.1]; rfl) ok_w10
  have hr1 : min nGrid (streamBlk * (80 + 8)) = 5767168 := by dsimp [nGrid, streamBlk, jMax, jMin, gStep]; decide
  refine ⟨hs.1, hr1 ▸ hs.2.1, ?_⟩
  intro r ha hb
  exact hs.2.2 r (by rw [segChain_09.2.1]; exact ha) (by rw [hs.2.1, hr1]; exact hb)

lemma segChain_11 :
    (cpToWalk cp12).Ok ∧ cp12.r = 6291456 ∧
    (∀ r, 5767168 ≤ r → r < 6291456 →
      (1 - 2964e-9 : ℝ) * (g (r + 1) : ℝ) - 0.83 * Real.sqrt (g r : ℝ) ≤ Chebyshev.psi (g r : ℝ)) := by
  have hwcB : T784G4.Stage1.baseData.wcB = Spec.wheelCount wheel (B : ℝ) :=
    T784G4.Stage1.baseData_valid.2.2.2.2.2
  have hs := walkSeg_sound hwcB bracket_jmax_lt 88 8 (by decide) cp11 cp12 segChain_10.1 (by rw [segChain_10.2.1]; rfl) ok_w11
  have hr1 : min nGrid (streamBlk * (88 + 8)) = 6291456 := by dsimp [nGrid, streamBlk, jMax, jMin, gStep]; decide
  refine ⟨hs.1, hr1 ▸ hs.2.1, ?_⟩
  intro r ha hb
  exact hs.2.2 r (by rw [segChain_10.2.1]; exact ha) (by rw [hs.2.1, hr1]; exact hb)

lemma segChain_12 :
    (cpToWalk cp13).Ok ∧ cp13.r = 6815744 ∧
    (∀ r, 6291456 ≤ r → r < 6815744 →
      (1 - 2964e-9 : ℝ) * (g (r + 1) : ℝ) - 0.83 * Real.sqrt (g r : ℝ) ≤ Chebyshev.psi (g r : ℝ)) := by
  have hwcB : T784G4.Stage1.baseData.wcB = Spec.wheelCount wheel (B : ℝ) :=
    T784G4.Stage1.baseData_valid.2.2.2.2.2
  have hs := walkSeg_sound hwcB bracket_jmax_lt 96 8 (by decide) cp12 cp13 segChain_11.1 (by rw [segChain_11.2.1]; rfl) ok_w12
  have hr1 : min nGrid (streamBlk * (96 + 8)) = 6815744 := by dsimp [nGrid, streamBlk, jMax, jMin, gStep]; decide
  refine ⟨hs.1, hr1 ▸ hs.2.1, ?_⟩
  intro r ha hb
  exact hs.2.2 r (by rw [segChain_11.2.1]; exact ha) (by rw [hs.2.1, hr1]; exact hb)

lemma segChain_13 :
    (cpToWalk cp14).Ok ∧ cp14.r = 7340032 ∧
    (∀ r, 6815744 ≤ r → r < 7340032 →
      (1 - 2964e-9 : ℝ) * (g (r + 1) : ℝ) - 0.83 * Real.sqrt (g r : ℝ) ≤ Chebyshev.psi (g r : ℝ)) := by
  have hwcB : T784G4.Stage1.baseData.wcB = Spec.wheelCount wheel (B : ℝ) :=
    T784G4.Stage1.baseData_valid.2.2.2.2.2
  have hs := walkSeg_sound hwcB bracket_jmax_lt 104 8 (by decide) cp13 cp14 segChain_12.1 (by rw [segChain_12.2.1]; rfl) ok_w13
  have hr1 : min nGrid (streamBlk * (104 + 8)) = 7340032 := by dsimp [nGrid, streamBlk, jMax, jMin, gStep]; decide
  refine ⟨hs.1, hr1 ▸ hs.2.1, ?_⟩
  intro r ha hb
  exact hs.2.2 r (by rw [segChain_12.2.1]; exact ha) (by rw [hs.2.1, hr1]; exact hb)

lemma segChain_14 :
    (cpToWalk cp15).Ok ∧ cp15.r = 7864320 ∧
    (∀ r, 7340032 ≤ r → r < 7864320 →
      (1 - 2964e-9 : ℝ) * (g (r + 1) : ℝ) - 0.83 * Real.sqrt (g r : ℝ) ≤ Chebyshev.psi (g r : ℝ)) := by
  have hwcB : T784G4.Stage1.baseData.wcB = Spec.wheelCount wheel (B : ℝ) :=
    T784G4.Stage1.baseData_valid.2.2.2.2.2
  have hs := walkSeg_sound hwcB bracket_jmax_lt 112 8 (by decide) cp14 cp15 segChain_13.1 (by rw [segChain_13.2.1]; rfl) ok_w14
  have hr1 : min nGrid (streamBlk * (112 + 8)) = 7864320 := by dsimp [nGrid, streamBlk, jMax, jMin, gStep]; decide
  refine ⟨hs.1, hr1 ▸ hs.2.1, ?_⟩
  intro r ha hb
  exact hs.2.2 r (by rw [segChain_13.2.1]; exact ha) (by rw [hs.2.1, hr1]; exact hb)

lemma segChain_15 :
    (cpToWalk cp16).Ok ∧ cp16.r = 8388608 ∧
    (∀ r, 7864320 ≤ r → r < 8388608 →
      (1 - 2964e-9 : ℝ) * (g (r + 1) : ℝ) - 0.83 * Real.sqrt (g r : ℝ) ≤ Chebyshev.psi (g r : ℝ)) := by
  have hwcB : T784G4.Stage1.baseData.wcB = Spec.wheelCount wheel (B : ℝ) :=
    T784G4.Stage1.baseData_valid.2.2.2.2.2
  have hs := walkSeg_sound hwcB bracket_jmax_lt 120 8 (by decide) cp15 cp16 segChain_14.1 (by rw [segChain_14.2.1]; rfl) ok_w15
  have hr1 : min nGrid (streamBlk * (120 + 8)) = 8388608 := by dsimp [nGrid, streamBlk, jMax, jMin, gStep]; decide
  refine ⟨hs.1, hr1 ▸ hs.2.1, ?_⟩
  intro r ha hb
  exact hs.2.2 r (by rw [segChain_14.2.1]; exact ha) (by rw [hs.2.1, hr1]; exact hb)

lemma segChain_16 :
    (cpToWalk cp17).Ok ∧ cp17.r = 8912896 ∧
    (∀ r, 8388608 ≤ r → r < 8912896 →
      (1 - 2964e-9 : ℝ) * (g (r + 1) : ℝ) - 0.83 * Real.sqrt (g r : ℝ) ≤ Chebyshev.psi (g r : ℝ)) := by
  have hwcB : T784G4.Stage1.baseData.wcB = Spec.wheelCount wheel (B : ℝ) :=
    T784G4.Stage1.baseData_valid.2.2.2.2.2
  have hs := walkSeg_sound hwcB bracket_jmax_lt 128 8 (by decide) cp16 cp17 segChain_15.1 (by rw [segChain_15.2.1]; rfl) ok_w16
  have hr1 : min nGrid (streamBlk * (128 + 8)) = 8912896 := by dsimp [nGrid, streamBlk, jMax, jMin, gStep]; decide
  refine ⟨hs.1, hr1 ▸ hs.2.1, ?_⟩
  intro r ha hb
  exact hs.2.2 r (by rw [segChain_15.2.1]; exact ha) (by rw [hs.2.1, hr1]; exact hb)

lemma segChain_17 :
    (cpToWalk cp18).Ok ∧ cp18.r = 9437184 ∧
    (∀ r, 8912896 ≤ r → r < 9437184 →
      (1 - 2964e-9 : ℝ) * (g (r + 1) : ℝ) - 0.83 * Real.sqrt (g r : ℝ) ≤ Chebyshev.psi (g r : ℝ)) := by
  have hwcB : T784G4.Stage1.baseData.wcB = Spec.wheelCount wheel (B : ℝ) :=
    T784G4.Stage1.baseData_valid.2.2.2.2.2
  have hs := walkSeg_sound hwcB bracket_jmax_lt 136 8 (by decide) cp17 cp18 segChain_16.1 (by rw [segChain_16.2.1]; rfl) ok_w17
  have hr1 : min nGrid (streamBlk * (136 + 8)) = 9437184 := by dsimp [nGrid, streamBlk, jMax, jMin, gStep]; decide
  refine ⟨hs.1, hr1 ▸ hs.2.1, ?_⟩
  intro r ha hb
  exact hs.2.2 r (by rw [segChain_16.2.1]; exact ha) (by rw [hs.2.1, hr1]; exact hb)

lemma segChain_18 :
    (cpToWalk cp19).Ok ∧ cp19.r = 9961472 ∧
    (∀ r, 9437184 ≤ r → r < 9961472 →
      (1 - 2964e-9 : ℝ) * (g (r + 1) : ℝ) - 0.83 * Real.sqrt (g r : ℝ) ≤ Chebyshev.psi (g r : ℝ)) := by
  have hwcB : T784G4.Stage1.baseData.wcB = Spec.wheelCount wheel (B : ℝ) :=
    T784G4.Stage1.baseData_valid.2.2.2.2.2
  have hs := walkSeg_sound hwcB bracket_jmax_lt 144 8 (by decide) cp18 cp19 segChain_17.1 (by rw [segChain_17.2.1]; rfl) ok_w18
  have hr1 : min nGrid (streamBlk * (144 + 8)) = 9961472 := by dsimp [nGrid, streamBlk, jMax, jMin, gStep]; decide
  refine ⟨hs.1, hr1 ▸ hs.2.1, ?_⟩
  intro r ha hb
  exact hs.2.2 r (by rw [segChain_17.2.1]; exact ha) (by rw [hs.2.1, hr1]; exact hb)

lemma segChain_19 :
    (cpToWalk cp20).Ok ∧ cp20.r = 10485760 ∧
    (∀ r, 9961472 ≤ r → r < 10485760 →
      (1 - 2964e-9 : ℝ) * (g (r + 1) : ℝ) - 0.83 * Real.sqrt (g r : ℝ) ≤ Chebyshev.psi (g r : ℝ)) := by
  have hwcB : T784G4.Stage1.baseData.wcB = Spec.wheelCount wheel (B : ℝ) :=
    T784G4.Stage1.baseData_valid.2.2.2.2.2
  have hs := walkSeg_sound hwcB bracket_jmax_lt 152 8 (by decide) cp19 cp20 segChain_18.1 (by rw [segChain_18.2.1]; rfl) ok_w19
  have hr1 : min nGrid (streamBlk * (152 + 8)) = 10485760 := by dsimp [nGrid, streamBlk, jMax, jMin, gStep]; decide
  refine ⟨hs.1, hr1 ▸ hs.2.1, ?_⟩
  intro r ha hb
  exact hs.2.2 r (by rw [segChain_18.2.1]; exact ha) (by rw [hs.2.1, hr1]; exact hb)

lemma segChain_20 :
    (cpToWalk cp21).Ok ∧ cp21.r = 10563176 ∧
    (∀ r, 10485760 ≤ r → r < 10563176 →
      (1 - 2964e-9 : ℝ) * (g (r + 1) : ℝ) - 0.83 * Real.sqrt (g r : ℝ) ≤ Chebyshev.psi (g r : ℝ)) := by
  have hwcB : T784G4.Stage1.baseData.wcB = Spec.wheelCount wheel (B : ℝ) :=
    T784G4.Stage1.baseData_valid.2.2.2.2.2
  have hs := walkSeg_sound hwcB bracket_jmax_lt 160 2 (by decide) cp20 cp21 segChain_19.1 (by rw [segChain_19.2.1]; rfl) ok_w20
  have hr1 : min nGrid (streamBlk * (160 + 2)) = 10563176 := by dsimp [nGrid, streamBlk, jMax, jMin, gStep]; decide
  refine ⟨hs.1, hr1 ▸ hs.2.1, ?_⟩
  intro r ha hb
  exact hs.2.2 r (by rw [segChain_19.2.1]; exact ha) (by rw [hs.2.1, hr1]; exact hb)

def seg00_p : Prop := ∀ r, 0 ≤ r → r < 524288 →
  (1 - 2964e-9 : ℝ) * (g (r + 1) : ℝ) - 0.83 * Real.sqrt (g r : ℝ) ≤ Chebyshev.psi (g r : ℝ)
def seg01_p : Prop := ∀ r, 524288 ≤ r → r < 1048576 →
  (1 - 2964e-9 : ℝ) * (g (r + 1) : ℝ) - 0.83 * Real.sqrt (g r : ℝ) ≤ Chebyshev.psi (g r : ℝ)
def seg02_p : Prop := ∀ r, 1048576 ≤ r → r < 1572864 →
  (1 - 2964e-9 : ℝ) * (g (r + 1) : ℝ) - 0.83 * Real.sqrt (g r : ℝ) ≤ Chebyshev.psi (g r : ℝ)
def seg03_p : Prop := ∀ r, 1572864 ≤ r → r < 2097152 →
  (1 - 2964e-9 : ℝ) * (g (r + 1) : ℝ) - 0.83 * Real.sqrt (g r : ℝ) ≤ Chebyshev.psi (g r : ℝ)
def seg04_p : Prop := ∀ r, 2097152 ≤ r → r < 2621440 →
  (1 - 2964e-9 : ℝ) * (g (r + 1) : ℝ) - 0.83 * Real.sqrt (g r : ℝ) ≤ Chebyshev.psi (g r : ℝ)
def seg05_p : Prop := ∀ r, 2621440 ≤ r → r < 3145728 →
  (1 - 2964e-9 : ℝ) * (g (r + 1) : ℝ) - 0.83 * Real.sqrt (g r : ℝ) ≤ Chebyshev.psi (g r : ℝ)
def seg06_p : Prop := ∀ r, 3145728 ≤ r → r < 3670016 →
  (1 - 2964e-9 : ℝ) * (g (r + 1) : ℝ) - 0.83 * Real.sqrt (g r : ℝ) ≤ Chebyshev.psi (g r : ℝ)
def seg07_p : Prop := ∀ r, 3670016 ≤ r → r < 4194304 →
  (1 - 2964e-9 : ℝ) * (g (r + 1) : ℝ) - 0.83 * Real.sqrt (g r : ℝ) ≤ Chebyshev.psi (g r : ℝ)
def seg08_p : Prop := ∀ r, 4194304 ≤ r → r < 4718592 →
  (1 - 2964e-9 : ℝ) * (g (r + 1) : ℝ) - 0.83 * Real.sqrt (g r : ℝ) ≤ Chebyshev.psi (g r : ℝ)
def seg09_p : Prop := ∀ r, 4718592 ≤ r → r < 5242880 →
  (1 - 2964e-9 : ℝ) * (g (r + 1) : ℝ) - 0.83 * Real.sqrt (g r : ℝ) ≤ Chebyshev.psi (g r : ℝ)
def seg10_p : Prop := ∀ r, 5242880 ≤ r → r < 5767168 →
  (1 - 2964e-9 : ℝ) * (g (r + 1) : ℝ) - 0.83 * Real.sqrt (g r : ℝ) ≤ Chebyshev.psi (g r : ℝ)
def seg11_p : Prop := ∀ r, 5767168 ≤ r → r < 6291456 →
  (1 - 2964e-9 : ℝ) * (g (r + 1) : ℝ) - 0.83 * Real.sqrt (g r : ℝ) ≤ Chebyshev.psi (g r : ℝ)
def seg12_p : Prop := ∀ r, 6291456 ≤ r → r < 6815744 →
  (1 - 2964e-9 : ℝ) * (g (r + 1) : ℝ) - 0.83 * Real.sqrt (g r : ℝ) ≤ Chebyshev.psi (g r : ℝ)
def seg13_p : Prop := ∀ r, 6815744 ≤ r → r < 7340032 →
  (1 - 2964e-9 : ℝ) * (g (r + 1) : ℝ) - 0.83 * Real.sqrt (g r : ℝ) ≤ Chebyshev.psi (g r : ℝ)
def seg14_p : Prop := ∀ r, 7340032 ≤ r → r < 7864320 →
  (1 - 2964e-9 : ℝ) * (g (r + 1) : ℝ) - 0.83 * Real.sqrt (g r : ℝ) ≤ Chebyshev.psi (g r : ℝ)
def seg15_p : Prop := ∀ r, 7864320 ≤ r → r < 8388608 →
  (1 - 2964e-9 : ℝ) * (g (r + 1) : ℝ) - 0.83 * Real.sqrt (g r : ℝ) ≤ Chebyshev.psi (g r : ℝ)
def seg16_p : Prop := ∀ r, 8388608 ≤ r → r < 8912896 →
  (1 - 2964e-9 : ℝ) * (g (r + 1) : ℝ) - 0.83 * Real.sqrt (g r : ℝ) ≤ Chebyshev.psi (g r : ℝ)
def seg17_p : Prop := ∀ r, 8912896 ≤ r → r < 9437184 →
  (1 - 2964e-9 : ℝ) * (g (r + 1) : ℝ) - 0.83 * Real.sqrt (g r : ℝ) ≤ Chebyshev.psi (g r : ℝ)
def seg18_p : Prop := ∀ r, 9437184 ≤ r → r < 9961472 →
  (1 - 2964e-9 : ℝ) * (g (r + 1) : ℝ) - 0.83 * Real.sqrt (g r : ℝ) ≤ Chebyshev.psi (g r : ℝ)
def seg19_p : Prop := ∀ r, 9961472 ≤ r → r < 10485760 →
  (1 - 2964e-9 : ℝ) * (g (r + 1) : ℝ) - 0.83 * Real.sqrt (g r : ℝ) ≤ Chebyshev.psi (g r : ℝ)
def seg20_p : Prop := ∀ r, 10485760 ≤ r → r < 10563176 →
  (1 - 2964e-9 : ℝ) * (g (r + 1) : ℝ) - 0.83 * Real.sqrt (g r : ℝ) ≤ Chebyshev.psi (g r : ℝ)

def w580_b0 : PLift (seg00_p ∧ seg01_p ∧ seg02_p ∧ seg03_p) := ⟨⟨segChain_00.2.2, ⟨segChain_01.2.2, ⟨segChain_02.2.2, segChain_03.2.2⟩⟩⟩⟩
def w580_b1 : PLift (seg04_p ∧ seg05_p ∧ seg06_p ∧ seg07_p) := ⟨⟨segChain_04.2.2, ⟨segChain_05.2.2, ⟨segChain_06.2.2, segChain_07.2.2⟩⟩⟩⟩
def w580_b2 : PLift (seg08_p ∧ seg09_p ∧ seg10_p ∧ seg11_p) := ⟨⟨segChain_08.2.2, ⟨segChain_09.2.2, ⟨segChain_10.2.2, segChain_11.2.2⟩⟩⟩⟩
def w580_b3 : PLift (seg12_p ∧ seg13_p ∧ seg14_p ∧ seg15_p) := ⟨⟨segChain_12.2.2, ⟨segChain_13.2.2, ⟨segChain_14.2.2, segChain_15.2.2⟩⟩⟩⟩
def w580_b4 : PLift (seg16_p ∧ seg17_p ∧ seg18_p) := ⟨⟨segChain_16.2.2, ⟨segChain_17.2.2, segChain_18.2.2⟩⟩⟩
def w580_b5 : PLift (seg19_p ∧ seg20_p) := ⟨⟨segChain_19.2.2, segChain_20.2.2⟩⟩

theorem grid_endpoints : g 0 ≤ 10 ^ 12 ∧ 10 ^ 13 ≤ g nGrid := by
  have hQ56 : (0 : ℝ) < (Q56 : ℝ) := by unfold Q56; positivity
  have hj0 : jMin / R < nAnchors := by dsimp [R, nAnchors, jMin]; decide
  have hj1 : jMax / R < nAnchors := by dsimp [R, nAnchors, jMax]; decide
  have hb0 := T784G4.Stage1.expBracket56_spec hj0
  have hb1 := T784G4.Stage1.expBracket56_spec hj1
  constructor
  · have hbr : ((T784G4.Stage1.expBracket56 jMin).2 : ℝ) ≤ ((10 ^ 12 * Q56 : ℕ) : ℝ) := by
      exact_mod_cast (by simpa using bracket_jmin_le)
    have hexp : Real.exp ((jMin : ℝ) / (M : ℝ)) ≤ (10 ^ 12 : ℝ) := by
      have h1 : ((T784G4.Stage1.expBracket56 jMin).2 : ℝ) / (Q56 : ℝ) ≤ (10 ^ 12 : ℝ) := by
        rw [div_le_iff₀ hQ56]; push_cast at hbr ⊢; linarith
      exact hb0.2.trans h1
    have hfl : (g 0 : ℝ) ≤ (10 ^ 12 : ℝ) := by
      dsimp [g, gridU, node]
      exact (Nat.floor_le (Real.exp_pos _).le).trans hexp
    exact_mod_cast hfl
  · have hbr : ((10 ^ 13 * Q56 : ℕ) : ℝ) ≤ ((T784G4.Stage1.expBracket56 jMax).1 : ℝ) := by
      exact_mod_cast (by simpa using bracket_jmax_ge)
    have hexp : (10 ^ 13 : ℝ) ≤ Real.exp ((jMax : ℝ) / (M : ℝ)) := by
      have h1 : (10 ^ 13 : ℝ) ≤ ((T784G4.Stage1.expBracket56 jMax).1 : ℝ) / (Q56 : ℝ) := by
        rw [le_div_iff₀ hQ56]; push_cast at hbr ⊢; linarith
      exact h1.trans hb1.1
    dsimp [g, gridU, node]
    have hgm : jMin + gStep * nGrid = jMax := by rfl
    rw [hgm]
    exact_mod_cast (Nat.le_floor_iff (Real.exp_pos _).le).mpr (by exact_mod_cast hexp)

theorem all_grid_lower_ineqs :
    ∀ r < nGrid,
      (1 - 2964e-9 : ℝ) * (g (r + 1) : ℝ) - 0.83 * Real.sqrt (g r : ℝ) ≤
        Chebyshev.psi (g r : ℝ) := by
  have _hs2 := T784G4.Stage2.stage2_done_bar.down
  intro r hr
  have hnG : r < 10563176 := by dsimp [nGrid, jMax, jMin, gStep] at hr; exact hr
  rcases (w580_b0.down) with ⟨s0, s1, s2, s3⟩
  rcases (w580_b1.down) with ⟨s4, s5, s6, s7⟩
  rcases (w580_b2.down) with ⟨s8, s9, s10, s11⟩
  rcases (w580_b3.down) with ⟨s12, s13, s14, s15⟩
  rcases (w580_b4.down) with ⟨s16, s17, s18⟩
  rcases (w580_b5.down) with ⟨s19, s20⟩
  by_cases h0 : r < 524288
  · exact s0 r (by omega) h0
  by_cases h1 : r < 1048576
  · exact s1 r (by omega) h1
  by_cases h2 : r < 1572864
  · exact s2 r (by omega) h2
  by_cases h3 : r < 2097152
  · exact s3 r (by omega) h3
  by_cases h4 : r < 2621440
  · exact s4 r (by omega) h4
  by_cases h5 : r < 3145728
  · exact s5 r (by omega) h5
  by_cases h6 : r < 3670016
  · exact s6 r (by omega) h6
  by_cases h7 : r < 4194304
  · exact s7 r (by omega) h7
  by_cases h8 : r < 4718592
  · exact s8 r (by omega) h8
  by_cases h9 : r < 5242880
  · exact s9 r (by omega) h9
  by_cases h10 : r < 5767168
  · exact s10 r (by omega) h10
  by_cases h11 : r < 6291456
  · exact s11 r (by omega) h11
  by_cases h12 : r < 6815744
  · exact s12 r (by omega) h12
  by_cases h13 : r < 7340032
  · exact s13 r (by omega) h13
  by_cases h14 : r < 7864320
  · exact s14 r (by omega) h14
  by_cases h15 : r < 8388608
  · exact s15 r (by omega) h15
  by_cases h16 : r < 8912896
  · exact s16 r (by omega) h16
  by_cases h17 : r < 9437184
  · exact s17 r (by omega) h17
  by_cases h18 : r < 9961472
  · exact s18 r (by omega) h18
  by_cases h19 : r < 10485760
  · exact s19 r (by omega) h19
  · exact s20 r (by omega) hnG

theorem psi_lower_grid :
    ∀ n : ℕ, 10 ^ 12 ≤ n → n ≤ 10 ^ 13 →
      (1 - 2964e-9 : ℝ) * (n : ℝ) - 0.83 * Real.sqrt (n : ℝ) ≤ Chebyshev.psi (n : ℝ) :=
  T784.LogSplit.MonotonicityBridge.psi_lower_of_grid g nGrid (by decide)
    grid_endpoints.1 grid_endpoints.2 all_grid_lower_ineqs

end T784G4.Stage3

end
